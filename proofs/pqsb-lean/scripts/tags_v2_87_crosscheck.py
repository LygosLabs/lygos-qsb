#!/usr/bin/env python3
"""3-way bytecode & differential spend conformance harness for `tags-80-v2` and `tags-87`.

Bridges:
  1. Live Lean 4 bytecode emitters (`pqsb-script-check --emit-tagsv2` and `--emit-tags87`)
     against BOTH Rust `lygos_qsb::tags_v2` / `lygos_qsb::tags_87` builders AND independent
     `lygos_qsb::proven::tags_v2_script` / `lygos_qsb::proven::tags_87_script` across 25+
     fresh derived key sets each (production, test-length, 0x81, opcode-byte commitments,
     and parameterized limits), plus kernel-checked body constants in
     `TagV2Certificates.lean` and `Tag87Certificates.lean`.
  2. 3-way differential spend conformance:
       - Lean 4 (`pqsb-script-check --batch`, `PQSB.Script.Core.evalSegwitV0`)
       - Lygos Rust pure interpreter (`lygos_qsb::interp::verify_input`, PRE_TAPROOT)
       - Bitcoin Core 26.0 (`bitcoinconsensus::verify_with_flags`, VERIFY_ALL_PRE_TAPROOT)
     across thousands of valid and adversarial `tags-80-v2` (both Bank 0 / OP_IF and
     Bank 1 / OP_ELSE, production + test lengths, 0x01 and 0x81) and `tags-87` (single-bank
     N=84, m=5 deferred-tag margin, OP_15 multisig, production + test lengths, 0x01 and 0x81)
     cases, asserting 0 disagreements.

Usage:
  python3 proofs/pqsb-lean/scripts/tags_v2_87_crosscheck.py \
      [--v2-spend <path>] [--d87-spend <path>] [--bridge <path>] [--lean-bin <path>]
"""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
LEAN_DIR = SCRIPT_DIR.parent

DEFAULT_V2_SPEND = SCRIPT_DIR / "tags80v2_d80_spend.json"
DEFAULT_D87_SPEND = SCRIPT_DIR / "tags87_d87_spend.json"
DEFAULT_BRIDGE = (
    Path(os.environ.get("CARGO_TARGET_DIR", str(SCRIPT_DIR / "tags80-bridge" / "target")))
    / "release"
    / "tags80-bridge"
)
DEFAULT_LEAN_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "pqsb-script-check"

V2_D80 = [59, 59, 59, 59, 59, 57, 58, 59]
V2_DTEST = [59, 59, 59, 59, 59, 59, 59, 59]
T87_D87 = [58, 59, 59, 59, 59, 59, 57, 59, 59]
T87_DTEST = [58, 59, 59, 59, 59, 59, 59, 59, 59]


def extract_lean_byte_array(lean_path: Path, def_name: str) -> bytes:
    src = lean_path.read_text()
    needle = f"def {def_name} : ByteArray := ByteArray.mk #["
    start = src.find(needle)
    if start < 0:
        raise RuntimeError(f"missing {needle!r} in {lean_path}")
    end = src.find("]", start + len(needle))
    if end < 0:
        raise RuntimeError(f"unterminated ByteArray in {lean_path}")
    body = src[start + len(needle) : end]
    vals = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", body)]
    return bytes(vals)


def check_emit_tagsv2(lean_bin: Path, keysets: list[dict]) -> tuple[int, int]:
    """Verify `pqsb-script-check --emit-tagsv2` == Rust tags_v2 == proven::tags_v2_script."""
    cert_path = LEAN_DIR / "PQSB" / "Script" / "TagV2Certificates.lean"
    body_d80 = extract_lean_byte_array(cert_path, "tagV2BodyD80Expected")
    body_dtest = extract_lean_byte_array(cert_path, "tagV2BodyDTestExpected")
    assert len(body_d80) == 282 and len(body_dtest) == 282

    in_lines = []
    for idx, ks in enumerate(keysets):
        sh_csv = ",".join(ks["shared_coms"])
        b0_csv = ",".join(ks["bank0_coms"])
        b1_csv = ",".join(ks["bank1_coms"])
        # Exercise default 5-field mode on half of production D80 cases, explicit 6-field on the rest
        if ks["limits"] == V2_D80 and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {sh_csv} {b0_csv} {b1_csv} {ks['pad']}")
        else:
            lims_csv = ",".join(str(x) for x in ks["limits"])
            in_lines.append(f"{ks['pubkey']} {sh_csv} {b0_csv} {b1_csv} {ks['pad']} {lims_csv}")

    proc = subprocess.run(
        [str(lean_bin), "--emit-tagsv2"],
        input="\n".join(in_lines) + "\n",
        capture_output=True,
        text=True,
        timeout=60,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"pqsb-script-check --emit-tagsv2 failed ({proc.returncode}): {proc.stderr}"
        )
    out_lines = proc.stdout.splitlines()
    if len(out_lines) != len(keysets):
        raise RuntimeError(
            f"--emit-tagsv2 line count mismatch: expected {len(keysets)}, got {len(out_lines)}"
        )

    proven_checked = 0
    for ks, lean_hex in zip(keysets, out_lines):
        rust_hex = ks["script"]
        if lean_hex != rust_hex:
            raise AssertionError(
                f"Lean --emit-tagsv2 != Rust tags_v2 for {ks['label']} ({ks['source']})"
            )
        if ks["proven_script"] is not None:
            if lean_hex != ks["proven_script"]:
                raise AssertionError(
                    f"Lean --emit-tagsv2 != proven::tags_v2_script for {ks['label']}"
                )
            proven_checked += 1
        sc = bytes.fromhex(lean_hex)
        assert len(sc) == 3592, f"{ks['label']}: expected 3592 B, got {len(sc)}"
        # Offset: 35 (owner) + 3258 (dual-bank pool) = 3293; body = 282 B; pad = 17 B
        body = sc[3293 : 3293 + 282]
        if ks["limits"] == V2_D80:
            assert body == body_d80, f"{ks['label']}: body != tagV2BodyD80Expected"
        elif ks["limits"] == V2_DTEST:
            assert body == body_dtest, f"{ks['label']}: body != tagV2BodyDTestExpected"
    return len(keysets), proven_checked


def check_emit_tags87(lean_bin: Path, keysets: list[dict]) -> tuple[int, int]:
    """Verify `pqsb-script-check --emit-tags87` == Rust tags_87 == proven::tags_87_script."""
    cert_path = LEAN_DIR / "PQSB" / "Script" / "Tag87Certificates.lean"
    body_d87 = extract_lean_byte_array(cert_path, "tag87BodyD87Expected")
    body_dtest = extract_lean_byte_array(cert_path, "tag87BodyDTestExpected")
    assert len(body_d87) == 286 and len(body_dtest) == 286

    in_lines = []
    for idx, ks in enumerate(keysets):
        coms_csv = ",".join(ks["coms"])
        # Exercise default 3-field mode on half of production D87 cases, explicit 4-field on the rest
        if ks["limits"] == T87_D87 and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']}")
        else:
            lims_csv = ",".join(str(x) for x in ks["limits"])
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']} {lims_csv}")

    proc = subprocess.run(
        [str(lean_bin), "--emit-tags87"],
        input="\n".join(in_lines) + "\n",
        capture_output=True,
        text=True,
        timeout=60,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"pqsb-script-check --emit-tags87 failed ({proc.returncode}): {proc.stderr}"
        )
    out_lines = proc.stdout.splitlines()
    if len(out_lines) != len(keysets):
        raise RuntimeError(
            f"--emit-tags87 line count mismatch: expected {len(keysets)}, got {len(out_lines)}"
        )

    proven_checked = 0
    for ks, lean_hex in zip(keysets, out_lines):
        rust_hex = ks["script"]
        if lean_hex != rust_hex:
            raise AssertionError(
                f"Lean --emit-tags87 != Rust tags_87 for {ks['label']} ({ks['source']})"
            )
        if ks["proven_script"] is not None:
            if lean_hex != ks["proven_script"]:
                raise AssertionError(
                    f"Lean --emit-tags87 != proven::tags_87_script for {ks['label']}"
                )
            proven_checked += 1
        sc = bytes.fromhex(lean_hex)
        assert len(sc) == 2103, f"{ks['label']}: expected 2103 B, got {len(sc)}"
        # Offset: 35 (owner) + 84*21 (pool = 1764) = 1799; body = 286 B; pad = 18 B
        body = sc[1799 : 1799 + 286]
        if ks["limits"] == T87_D87:
            assert body == body_d87, f"{ks['label']}: body != tag87BodyD87Expected"
        elif ks["limits"] == T87_DTEST:
            assert body == body_dtest, f"{ks['label']}: body != tag87BodyDTestExpected"
    return len(keysets), proven_checked


def check_fixture_scripts(lean_bin: Path, v2_spend_path: Path | None, d87_spend_path: Path | None) -> None:
    if v2_spend_path is not None and v2_spend_path.is_file():
        v = json.loads(v2_spend_path.read_text())
        line = (
            f"{v['pubkey']} {','.join(v['shared_coms'])} "
            f"{','.join(v['bank0_coms'])} {','.join(v['bank1_coms'])} {v['pad']}\n"
        )
        proc = subprocess.run(
            [str(lean_bin), "--emit-tagsv2"],
            input=line,
            capture_output=True,
            text=True,
            timeout=30,
            shell=False,
        )
        if proc.returncode != 0 or proc.stdout.strip() != v["script"]:
            raise AssertionError(f"{v2_spend_path.name} script != Lean --emit-tagsv2")
        print(
            f"[ok] {v2_spend_path.name} matches Lean --emit-tagsv2 byte-for-byte "
            f"(3592 B, D={v['layout_d']}, bank0 txid={v['bank0']['txid']}, "
            f"bank1 txid={v['bank1']['txid']})"
        )

    if d87_spend_path is not None and d87_spend_path.is_file():
        v = json.loads(d87_spend_path.read_text())
        line = f"{v['pubkey']} {','.join(v['coms'])} {v['pad']}\n"
        proc = subprocess.run(
            [str(lean_bin), "--emit-tags87"],
            input=line,
            capture_output=True,
            text=True,
            timeout=30,
            shell=False,
        )
        if proc.returncode != 0 or proc.stdout.strip() != v["script"]:
            raise AssertionError(f"{d87_spend_path.name} script != Lean --emit-tags87")
        print(
            f"[ok] {d87_spend_path.name} matches Lean --emit-tags87 byte-for-byte "
            f"(2103 B, D={v['layout_d']}, txid={v['txid']})"
        )


def eval_lean_chunk(lean_bin: Path, chunk: list[dict]) -> list[bool]:
    payload = "\n".join(
        f"{r['spk']} {r['amount']} {r['tx']} {r['input_index']}" for r in chunk
    ) + "\n"
    proc = subprocess.run(
        [str(lean_bin), "--batch"],
        input=payload,
        capture_output=True,
        text=True,
        timeout=600,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"pqsb-script-check --batch failed ({proc.returncode}): {proc.stderr}")
    lines = proc.stdout.splitlines()
    if len(lines) != len(chunk):
        raise RuntimeError(
            f"pqsb-script-check --batch line count mismatch: expected {len(chunk)}, got {len(lines)}"
        )
    out = []
    for idx, tok in enumerate(lines):
        if tok not in ("0", "1"):
            raise RuntimeError(
                f"pqsb-script-check --batch invalid token {tok!r} on {chunk[idx]['name']}"
            )
        out.append(tok == "1")
    return out


def run_differential_suite(
    suite_name: str,
    bridge_args: list[str],
    lean_bin: Path,
    workers: int,
) -> dict:
    t0 = time.monotonic()
    proc_emit = subprocess.run(
        bridge_args,
        capture_output=True,
        text=True,
        timeout=600,
        shell=False,
    )
    if proc_emit.returncode != 0:
        raise RuntimeError(
            f"bridge {suite_name} failed ({proc_emit.returncode}): {proc_emit.stderr}"
        )
    records = [json.loads(line) for line in proc_emit.stdout.splitlines() if line.strip()]
    t_rust = time.monotonic() - t0
    if not records:
        raise AssertionError(f"bridge {suite_name} emitted 0 records")

    t1 = time.monotonic()
    chunk_size = 200
    chunks = [records[i : i + chunk_size] for i in range(0, len(records), chunk_size)]
    lean_results: list[bool] = []
    if workers > 1 and len(chunks) > 1:
        with ThreadPoolExecutor(max_workers=min(workers, len(chunks))) as pool:
            for res in pool.map(lambda c: eval_lean_chunk(lean_bin, c), chunks):
                lean_results.extend(res)
    else:
        for c in chunks:
            lean_results.extend(eval_lean_chunk(lean_bin, c))
    t_lean = time.monotonic() - t1

    by_cat = defaultdict(lambda: {"total": 0, "valid": 0, "adversarial": 0, "disagreements": 0})
    disagreements = []
    total_valid = 0
    total_adv = 0

    for r, lean_ok in zip(records, lean_results):
        cat = r["category"]
        exp = r["expected_valid"]
        lygos_ok = r["lygos_interp"]
        core_ok = r["libbitcoinconsensus"]
        by_cat[cat]["total"] += 1
        if exp:
            by_cat[cat]["valid"] += 1
            total_valid += 1
        else:
            by_cat[cat]["adversarial"] += 1
            total_adv += 1
        if not (lean_ok == lygos_ok == core_ok == exp):
            by_cat[cat]["disagreements"] += 1
            disagreements.append(
                {
                    "suite": suite_name,
                    "category": cat,
                    "name": r["name"],
                    "expected": exp,
                    "lean": lean_ok,
                    "lygos_interp": lygos_ok,
                    "libbitcoinconsensus": core_ok,
                }
            )

    if total_valid <= 0 or total_adv <= 0:
        raise AssertionError(
            f"suite {suite_name} missing valid or adversarial cases "
            f"(total={len(records)}, valid={total_valid}, adversarial={total_adv})"
        )

    return {
        "suite": suite_name,
        "total": len(records),
        "valid": total_valid,
        "adversarial": total_adv,
        "disagreements": disagreements,
        "by_category": dict(by_cat),
        "rust_emit_and_eval_sec": round(t_rust, 2),
        "lean_batch_sec": round(t_lean, 2),
    }


def print_report(report: dict) -> None:
    print(f"\n=== 3-Way Differential Conformance Report: {report['suite']} ===")
    print(
        f"Total cases: {report['total']} "
        f"(valid={report['valid']}, adversarial={report['adversarial']})"
    )
    print(
        f"Timings: Rust emit + lygos_qsb::interp + libbitcoinconsensus = "
        f"{report['rust_emit_and_eval_sec']}s; Lean pqsb-script-check --batch = "
        f"{report['lean_batch_sec']}s"
    )
    for cat, stats in report["by_category"].items():
        print(
            f"  {cat:34s}: total={stats['total']:5d}  valid={stats['valid']:3d}  "
            f"adv={stats['adversarial']:5d}  disagree={stats['disagreements']}"
        )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--v2-spend", type=Path, default=DEFAULT_V2_SPEND)
    ap.add_argument("--d87-spend", type=Path, default=DEFAULT_D87_SPEND)
    ap.add_argument(
        "--allow-missing-fixtures",
        action="store_true",
        help="Allow missing production spend fixtures instead of failing",
    )
    ap.add_argument("--bridge", type=Path, default=DEFAULT_BRIDGE)
    ap.add_argument("--lean-bin", type=Path, default=DEFAULT_LEAN_BIN)
    ap.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 1))
    args = ap.parse_args()

    if not args.bridge.is_file():
        raise RuntimeError(f"tags80-bridge binary not found at {args.bridge}")
    if not args.lean_bin.is_file():
        raise RuntimeError(f"pqsb-script-check binary not found at {args.lean_bin}")
    if not args.allow_missing_fixtures:
        if not args.v2_spend.is_file():
            raise RuntimeError(
                f"required tags-80-v2 spend fixture not found at {args.v2_spend} "
                "(pass --allow-missing-fixtures to skip)"
            )
        if not args.d87_spend.is_file():
            raise RuntimeError(
                f"required tags-87 spend fixture not found at {args.d87_spend} "
                "(pass --allow-missing-fixtures to skip)"
            )

    # 1. Bytecode emitter cross-check: Lean --emit-tagsv2 / --emit-tags87 == Rust builders == proven
    proc_ks = subprocess.run(
        [str(args.bridge), "emit-keysets-v2-87"],
        capture_output=True,
        text=True,
        timeout=60,
        shell=False,
    )
    if proc_ks.returncode != 0:
        raise RuntimeError(f"tags80-bridge emit-keysets-v2-87 failed: {proc_ks.stderr}")
    ks_data = json.loads(proc_ks.stdout)

    n_v2, n_v2_prov = check_emit_tagsv2(args.lean_bin, ks_data["tags_v2"])
    if n_v2 < 20 or n_v2_prov < 20:
        raise AssertionError(
            f"tags-80-v2 keyset coverage too small: n_v2={n_v2}, n_v2_prov={n_v2_prov} (need >= 20)"
        )
    print(
        f"[ok] pqsb-script-check --emit-tagsv2 == lygos_qsb::tags_v2 "
        f"byte-for-byte on all {n_v2} key sets "
        f"(and == proven::tags_v2_script on {n_v2_prov}/{n_v2_prov} certified sets)"
    )

    n_87, n_87_prov = check_emit_tags87(args.lean_bin, ks_data["tags_87"])
    if n_87 < 20 or n_87_prov < 20:
        raise AssertionError(
            f"tags-87 keyset coverage too small: n_87={n_87}, n_87_prov={n_87_prov} (need >= 20)"
        )
    print(
        f"[ok] pqsb-script-check --emit-tags87 == lygos_qsb::tags_87 "
        f"byte-for-byte on all {n_87} key sets "
        f"(and == proven::tags_87_script on {n_87_prov}/{n_87_prov} certified sets)"
    )

    v2_spend_opt = args.v2_spend if args.v2_spend.is_file() else None
    d87_spend_opt = args.d87_spend if args.d87_spend.is_file() else None
    check_fixture_scripts(args.lean_bin, v2_spend_opt, d87_spend_opt)

    # 2. 3-way differential spend conformance for tags-80-v2
    v2_args = [str(args.bridge), "emit-spends-v2"]
    if v2_spend_opt is not None:
        v2_args += ["--v2-spend", str(v2_spend_opt)]
    rep_v2 = run_differential_suite("tags-80-v2", v2_args, args.lean_bin, args.workers)
    print_report(rep_v2)
    if v2_spend_opt is not None:
        v2_prod_valid = rep_v2["by_category"].get("v2_valid_prod_d80", {}).get("valid", 0)
        if v2_prod_valid < 2:
            raise AssertionError(
                f"expected >= 2 valid cases in 'v2_valid_prod_d80', got {v2_prod_valid}"
            )

    # 3. 3-way differential spend conformance for tags-87
    t87_args = [str(args.bridge), "emit-spends-87"]
    if d87_spend_opt is not None:
        t87_args += ["--d87-spend", str(d87_spend_opt)]
    rep_87 = run_differential_suite("tags-87", t87_args, args.lean_bin, args.workers)
    print_report(rep_87)
    if d87_spend_opt is not None:
        t87_prod_valid = rep_87["by_category"].get("t87_valid_prod_d87", {}).get("valid", 0)
        if t87_prod_valid < 1:
            raise AssertionError(
                f"expected >= 1 valid case in 't87_valid_prod_d87', got {t87_prod_valid}"
            )

    all_disagreements = rep_v2["disagreements"] + rep_87["disagreements"]
    grand_total = rep_v2["total"] + rep_87["total"]
    grand_valid = rep_v2["valid"] + rep_87["valid"]
    grand_adv = rep_v2["adversarial"] + rep_87["adversarial"]
    if grand_valid <= 0 or grand_adv <= 0:
        raise AssertionError(
            f"combined suite empty: grand_valid={grand_valid}, grand_adv={grand_adv}"
        )

    print("\n=== Combined Summary (tags-80-v2 + tags-87) ===")
    print(
        f"Grand total: {grand_total} cases "
        f"(valid={grand_valid}, adversarial={grand_adv}, disagreements={len(all_disagreements)})"
    )
    if all_disagreements:
        print(f"\nFAIL: {len(all_disagreements)} disagreements detected!")
        for d in all_disagreements[:20]:
            print(json.dumps(d))
        return 1

    print("\nALL 3 ORACLES AGREED ON 100% OF CASES (0 disagreements)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
