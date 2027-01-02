#!/usr/bin/env python3
"""3-way bytecode & differential spend conformance harness for pure-SHA-256 N = 91, g = 4 locks:
`tags-79-h256-turbo` (`W1a`), `tags-85-h256` (`W2-Opt9`), and `tags-87-h256` (`W1a`).

Bridges:
  1. Live Lean 4 bytecode emitter (`pqsb-script-check --emit-tagsh256`) against BOTH Rust
     `lygos_qsb::tags_h256::build_script` AND independent `lygos_qsb::proven::tags_h256_script`
     across 25+ fresh derived key sets each for `tags-79-h256-turbo`, `tags-85-h256`, and
     `tags-87-h256` (production, test-length, 0x81, opcode-byte commitments with embedded
     0xa6/0xa7/0xa9 pushdata), plus kernel-checked 289-byte body & SHA-256 constants in
     `TagsH256Certificates.lean` and `TagH256Bytecode.lean`, and instruction-boundary pure-SHA-256
     (`0` OP_RIPEMD160 / `0` OP_SHA1 / `0` OP_HASH160) auditing.
  2. 3-way differential spend conformance:
       - Lean 4 (`pqsb-script-check --batch`, `PQSB.Script.Core.evalSegwitV0`)
       - Lygos Rust pure interpreter (`lygos_qsb::interp::verify_input`, PRE_TAPROOT)
       - Bitcoin Core 26.0 (`bitcoinconsensus::verify_with_flags`, VERIFY_ALL_PRE_TAPROOT)
     across 6,000+ valid and adversarial `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256`
     cases, asserting 0 disagreements.

Usage:
  python3 proofs/pqsb-lean/scripts/tags_h256_crosscheck.py \
      [--d79-spend <path>] [--d85-spend <path>] [--d87-spend <path>] \
      [--bridge <path>] [--lean-bin <path>]
"""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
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

DEFAULT_D79_SPEND = SCRIPT_DIR / "tags79_h256_turbo_d79_spend.json"
DEFAULT_D85_SPEND = SCRIPT_DIR / "tags85_h256_d85_spend.json"
DEFAULT_D87_SPEND = SCRIPT_DIR / "tags87_h256_d87_spend.json"
DEFAULT_BRIDGE = (
    Path(os.environ.get("CARGO_TARGET_DIR", str(SCRIPT_DIR / "tags80-bridge" / "target")))
    / "release"
    / "tags80-bridge"
)
DEFAULT_LEAN_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "pqsb-script-check"

H256_D79_TURBO = [58, 59, 59, 59, 59, 59, 58, 59, 59]
H256_D87 = [58, 59, 59, 59, 59, 59, 58, 59, 58]
H256_D85 = [58, 59, 59, 59, 59, 59, 58, 59, 58]
H256_DTEST = [58, 59, 59, 59, 59, 59, 59, 59, 59]

SCRIPT_BYTES = 3345
BODY_OFFSET = 35 + 91 * 33  # 3038
BODY_BYTES = 289

OP_1 = 0x51
OP_16 = 0x60
OP_RIPEMD160 = 0xA6
OP_SHA1 = 0xA7
OP_SHA256 = 0xA8
OP_HASH160 = 0xA9
OP_HASH256 = 0xAA
OP_CODESEPARATOR = 0xAB
OP_CHECKMULTISIG = 0xAE
OP_CHECKMULTISIGVERIFY = 0xAF


def extract_lean_byte_array(lean_path: Path, decl_prefix: str) -> bytes:
    src = lean_path.read_text()
    start = src.find(decl_prefix)
    if start < 0:
        raise RuntimeError(f"missing {decl_prefix!r} in {lean_path}")
    arr_start = src.find("ByteArray.mk #[", start)
    if arr_start < 0:
        raise RuntimeError(f"missing ByteArray.mk #[ after {decl_prefix!r} in {lean_path}")
    arr_end = src.find("]", arr_start)
    if arr_end < 0:
        raise RuntimeError(f"unterminated ByteArray after {decl_prefix!r} in {lean_path}")
    body = src[arr_start + len("ByteArray.mk #[") : arr_end]
    vals = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", body)]
    return bytes(vals)


def audit_script_opcodes(script: bytes, label: str) -> None:
    """Walk Bitcoin Script instruction boundaries and assert zero OP_HASH160/OP_RIPEMD160/OP_SHA1,
    exact 9 OP_HASH256, 4 OP_SHA256, 9 OP_CODESEPARATOR, and 201 consensus ops."""
    i = 0
    n = len(script)
    ops = 0
    last_small = None
    n_h256 = 0
    n_sha256 = 0
    n_sep = 0

    while i < n:
        op = script[i]
        i += 1
        if 1 <= op <= 0x4B:
            if i + op > n:
                raise AssertionError(f"{label}: truncated pushdata at {i - 1}")
            i += op
            last_small = None
            continue
        if op == 0x4C:
            if i >= n or i + 1 + script[i] > n:
                raise AssertionError(f"{label}: truncated PUSHDATA1 at {i - 1}")
            i += 1 + script[i]
            last_small = None
            continue
        if op == 0x4D:
            if i + 2 > n:
                raise AssertionError(f"{label}: truncated PUSHDATA2 at {i - 1}")
            plen = script[i] | (script[i + 1] << 8)
            if i + 2 + plen > n:
                raise AssertionError(f"{label}: truncated PUSHDATA2 payload at {i - 1}")
            i += 2 + plen
            last_small = None
            continue
        if op == 0x4E:
            if i + 4 > n:
                raise AssertionError(f"{label}: truncated PUSHDATA4 at {i - 1}")
            plen = (
                script[i]
                | (script[i + 1] << 8)
                | (script[i + 2] << 16)
                | (script[i + 3] << 24)
            )
            if i + 4 + plen > n:
                raise AssertionError(f"{label}: truncated PUSHDATA4 payload at {i - 1}")
            i += 4 + plen
            last_small = None
            continue

        if op in (OP_HASH160, OP_RIPEMD160, OP_SHA1):
            raise AssertionError(
                f"{label}: pure-SHA-256 violation: opcode 0x{op:02x} at byte {i - 1}"
            )
        if op > OP_16:
            ops += 1
            if op in (OP_CHECKMULTISIG, OP_CHECKMULTISIGVERIFY) and last_small is not None:
                ops += last_small
        if op == OP_HASH256:
            n_h256 += 1
        elif op == OP_SHA256:
            n_sha256 += 1
        elif op == OP_CODESEPARATOR:
            n_sep += 1

        if OP_1 <= op <= OP_16:
            last_small = op - 0x50
        else:
            last_small = None

    assert ops == 201, f"{label}: expected 201 consensus ops, got {ops}"
    assert n_h256 == 9, f"{label}: expected 9 OP_HASH256, got {n_h256}"
    assert n_sha256 == 4, f"{label}: expected 4 OP_SHA256, got {n_sha256}"
    assert n_sep == 9, f"{label}: expected 9 OP_CODESEPARATOR, got {n_sep}"


def check_emit_tagsh256(lean_bin: Path, suite_label: str, keysets: list[dict]) -> tuple[int, int]:
    """Verify `pqsb-script-check --emit-tagsh256` == Rust tags_h256 == proven::tags_h256_script."""
    cert_path = LEAN_DIR / "PQSB" / "Script" / "TagsH256Certificates.lean"
    h256_bytecode_path = LEAN_DIR / "PQSB" / "Script" / "TagH256Bytecode.lean"

    body_d79 = extract_lean_byte_array(h256_bytecode_path, "def tags79H256TurboBodyExpected")
    body_d85 = extract_lean_byte_array(cert_path, "def tags85H256BodyExpected")
    body_d87 = extract_lean_byte_array(cert_path, "def tags87H256BodyExpected")
    body_d85_test = extract_lean_byte_array(cert_path, "def tags85H256TestBodyExpected")
    body_d87_test = extract_lean_byte_array(cert_path, "def tags87H256TestBodyExpected")

    sha_d79 = extract_lean_byte_array(h256_bytecode_path, "theorem tagH256Body_d79_sha256")
    sha_d85 = extract_lean_byte_array(h256_bytecode_path, "theorem tagH256Body_d85_sha256")
    sha_d87 = extract_lean_byte_array(h256_bytecode_path, "theorem tagH256Body_d87_sha256")

    for name, b in [
        ("body_d79", body_d79),
        ("body_d85", body_d85),
        ("body_d87", body_d87),
        ("body_d85_test", body_d85_test),
        ("body_d87_test", body_d87_test),
    ]:
        assert len(b) == BODY_BYTES, f"{name}: expected {BODY_BYTES} B, got {len(b)}"
    assert len(sha_d79) == 32 and len(sha_d85) == 32 and len(sha_d87) == 32

    in_lines = []
    for idx, ks in enumerate(keysets):
        coms_csv = ",".join(ks["coms"])
        sched = ks["schedule"]
        lims = ks["limits"]
        lims_csv = ",".join(str(x) for x in lims)
        # Exercise default, named shorthands, and explicit schedule:limits modes
        if sched == "w1a" and lims == H256_D87 and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']}")
        elif sched == "w1a" and lims == H256_D79_TURBO and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']} turbo")
        elif sched == "w2opt9" and lims == H256_D85 and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']} 85")
        elif sched == "w2opt9" and lims == H256_DTEST and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']} 85-test")
        elif sched == "w1a" and lims == H256_DTEST and idx % 2 == 0:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']} 87-test")
        else:
            in_lines.append(f"{ks['pubkey']} {coms_csv} {ks['pad']} {sched}:{lims_csv}")

    proc = subprocess.run(
        [str(lean_bin), "--emit-tagsh256"],
        input="\n".join(in_lines) + "\n",
        capture_output=True,
        text=True,
        timeout=60,
        shell=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"pqsb-script-check --emit-tagsh256 ({suite_label}) failed "
            f"({proc.returncode}): {proc.stderr}"
        )
    out_lines = proc.stdout.splitlines()
    if len(out_lines) != len(keysets):
        raise RuntimeError(
            f"--emit-tagsh256 ({suite_label}) line count mismatch: "
            f"expected {len(keysets)}, got {len(out_lines)}"
        )

    proven_checked = 0
    for ks, lean_hex in zip(keysets, out_lines):
        rust_hex = ks["script"]
        if lean_hex != rust_hex:
            raise AssertionError(
                f"Lean --emit-tagsh256 != Rust tags_h256 for {ks['label']} ({ks['source']})"
            )
        if ks["proven_script"] is not None:
            if lean_hex != ks["proven_script"]:
                raise AssertionError(
                    f"Lean --emit-tagsh256 != proven::tags_h256_script for {ks['label']}"
                )
            proven_checked += 1
        sc = bytes.fromhex(lean_hex)
        assert len(sc) == SCRIPT_BYTES, f"{ks['label']}: expected {SCRIPT_BYTES} B, got {len(sc)}"
        audit_script_opcodes(sc, ks["label"])
        body = sc[BODY_OFFSET : BODY_OFFSET + BODY_BYTES]
        sched = ks["schedule"]
        lims = ks["limits"]
        if sched == "w1a" and lims == H256_D79_TURBO:
            assert body == body_d79, f"{ks['label']}: body != tags79H256TurboBodyExpected"
            assert hashlib.sha256(body).digest() == sha_d79, f"{ks['label']}: sha256 != d79_sha256"
        elif sched == "w2opt9" and lims == H256_D85:
            assert body == body_d85, f"{ks['label']}: body != tags85H256BodyExpected"
            assert hashlib.sha256(body).digest() == sha_d85, f"{ks['label']}: sha256 != d85_sha256"
        elif sched == "w1a" and lims == H256_D87:
            assert body == body_d87, f"{ks['label']}: body != tags87H256BodyExpected"
            assert hashlib.sha256(body).digest() == sha_d87, f"{ks['label']}: sha256 != d87_sha256"
        elif sched == "w2opt9" and lims == H256_DTEST:
            assert body == body_d85_test, f"{ks['label']}: body != tags85H256TestBodyExpected"
        elif sched == "w1a" and lims == H256_DTEST:
            assert body == body_d87_test, f"{ks['label']}: body != tags87H256TestBodyExpected"
    return len(keysets), proven_checked


def check_fixture_scripts(
    lean_bin: Path,
    d79_spend_path: Path | None,
    d85_spend_path: Path | None,
    d87_spend_path: Path | None,
) -> None:
    for path, expected_d, mode_arg in [
        (d79_spend_path, H256_D79_TURBO, "turbo"),
        (d85_spend_path, H256_D85, "85"),
        (d87_spend_path, H256_D87, "-"),
    ]:
        if path is None or not path.is_file():
            continue
        v = json.loads(path.read_text())
        assert v["layout_d"] == expected_d, f"{path.name}: unexpected layout_d {v['layout_d']}"
        line = f"{v['pubkey']} {','.join(v['coms'])} {v['pad']} {mode_arg}\n"
        proc = subprocess.run(
            [str(lean_bin), "--emit-tagsh256"],
            input=line,
            capture_output=True,
            text=True,
            timeout=30,
            shell=False,
        )
        if proc.returncode != 0 or proc.stdout.strip() != v["script"]:
            raise AssertionError(f"{path.name} script != Lean --emit-tagsh256")
        sc = bytes.fromhex(v["script"])
        assert len(sc) == SCRIPT_BYTES, f"{path.name}: expected {SCRIPT_BYTES} B, got {len(sc)}"
        audit_script_opcodes(sc, path.name)
        print(
            f"[ok] {path.name} matches Lean --emit-tagsh256 byte-for-byte "
            f"({SCRIPT_BYTES} B / 201 ops, 0 RIPEMD / 0 SHA-1, sched={v['schedule']}, "
            f"D={v['layout_d']}, mu={v['arrangement_count']}/{v['mu_cap']}, txid={v['txid']})"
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
            f"  {cat:38s}: total={stats['total']:5d}  valid={stats['valid']:3d}  "
            f"adv={stats['adversarial']:5d}  disagree={stats['disagreements']}"
        )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--d79-spend", type=Path, default=DEFAULT_D79_SPEND)
    ap.add_argument("--d85-spend", type=Path, default=DEFAULT_D85_SPEND)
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
        for lbl, p in [
            ("tags-79-h256-turbo", args.d79_spend),
            ("tags-85-h256", args.d85_spend),
            ("tags-87-h256", args.d87_spend),
        ]:
            if not p.is_file():
                raise RuntimeError(
                    f"required {lbl} spend fixture not found at {p} "
                    "(pass --allow-missing-fixtures to skip)"
                )

    # 1. Bytecode emitter cross-check across ALL THREE pure-SHA-256 locks
    proc_ks = subprocess.run(
        [str(args.bridge), "emit-keysets-h256"],
        capture_output=True,
        text=True,
        timeout=60,
        shell=False,
    )
    if proc_ks.returncode != 0:
        raise RuntimeError(f"tags80-bridge emit-keysets-h256 failed: {proc_ks.stderr}")
    ks_data = json.loads(proc_ks.stdout)

    for key, label in [
        ("tags_79_h256_turbo", "tags-79-h256-turbo"),
        ("tags_85_h256", "tags-85-h256"),
        ("tags_87_h256", "tags-87-h256"),
    ]:
        n_tot, n_prov = check_emit_tagsh256(args.lean_bin, label, ks_data[key])
        if n_tot < 20 or n_prov < 20:
            raise AssertionError(
                f"{label} keyset coverage too small: n={n_tot}, n_prov={n_prov} (need >= 20)"
            )
        print(
            f"[ok] pqsb-script-check --emit-tagsh256 == lygos_qsb::tags_h256 "
            f"byte-for-byte on all {n_tot} {label} key sets "
            f"(and == proven::tags_h256_script on {n_prov}/{n_prov} certified sets, 0 RIPEMD / 0 SHA-1)"
        )

    d79_opt = args.d79_spend if args.d79_spend.is_file() else None
    d85_opt = args.d85_spend if args.d85_spend.is_file() else None
    d87_opt = args.d87_spend if args.d87_spend.is_file() else None
    check_fixture_scripts(args.lean_bin, d79_opt, d85_opt, d87_opt)

    # 2. 3-way differential spend conformance across ALL THREE locks
    h256_args = [str(args.bridge), "emit-spends-h256"]
    if d79_opt is not None:
        h256_args += ["--d79-spend", str(d79_opt)]
    if d85_opt is not None:
        h256_args += ["--d85-spend", str(d85_opt)]
    if d87_opt is not None:
        h256_args += ["--d87-spend", str(d87_opt)]
    rep = run_differential_suite(
        "tags-79-h256-turbo + tags-85-h256 + tags-87-h256",
        h256_args,
        args.lean_bin,
        args.workers,
    )
    print_report(rep)

    # Enforce per-lock and production fixture coverage invariants
    counts = {}
    for pfx, lbl in [
        ("h256_79_", "tags-79-h256-turbo"),
        ("h256_85_", "tags-85-h256"),
        ("h256_87_", "tags-87-h256"),
    ]:
        v = sum(s["valid"] for k, s in rep["by_category"].items() if k.startswith(pfx))
        a = sum(s["adversarial"] for k, s in rep["by_category"].items() if k.startswith(pfx))
        if v <= 0 or a <= 0:
            raise AssertionError(f"{lbl} coverage missing valid/adv: valid={v}, adv={a}")
        counts[lbl] = (v, a)

    if rep["total"] < 6000:
        raise AssertionError(
            f"combined OP_HASH256 suite too small: total={rep['total']} (need >= 6000)"
        )

    for opt, vcat, acat, lbl in [
        (d79_opt, "h256_79_valid_prod_d79", "h256_79_adv_prod_d79", "tags-79-h256-turbo"),
        (d85_opt, "h256_85_valid_prod_d85", "h256_85_adv_prod_d85", "tags-85-h256"),
        (d87_opt, "h256_87_valid_prod_d87", "h256_87_adv_prod_d87", "tags-87-h256"),
    ]:
        if opt is not None:
            vc = rep["by_category"].get(vcat, {}).get("valid", 0)
            ac = rep["by_category"].get(acat, {}).get("adversarial", 0)
            if vc < 1 or ac < 1:
                raise AssertionError(
                    f"expected >= 1 valid and >= 1 adv for prod {lbl} fixture, "
                    f"got valid={vc}, adv={ac}"
                )

    print("\n=== Combined Summary (tags-79-h256-turbo + tags-85-h256 + tags-87-h256) ===")
    for lbl in ["tags-79-h256-turbo", "tags-85-h256", "tags-87-h256"]:
        v, a = counts[lbl]
        print(f"{lbl:20s}: total={v + a:5d} (valid={v:3d}, adversarial={a:5d})")
    print(
        f"{'Grand total':20s}: {rep['total']:5d} cases "
        f"(valid={rep['valid']}, adversarial={rep['adversarial']}, "
        f"disagreements={len(rep['disagreements'])})"
    )
    if rep["disagreements"]:
        print(f"\nFAIL: {len(rep['disagreements'])} disagreements detected!")
        for d in rep["disagreements"][:20]:
            print(json.dumps(d))
        return 1

    print("\nALL 3 ORACLES AGREED ON 100% OF CASES (0 disagreements)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
