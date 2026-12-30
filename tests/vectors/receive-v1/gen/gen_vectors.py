#!/usr/bin/env python3
"""Independent vectors for Quantum Vault receive derivation v1
(docs/business-logic/quantum-vault-derivation.md, sections 2.1, 6c and 8).

Standalone Python implementation of the spec text alone, sharing no code with
Rust and needing no external packages: BIP-39 (PBKDF2-HMAC-SHA512), SLIP-21,
RIPEMD-160 and HASH160, strict DER openings with fixed r, keyed streams,
tags-80 scalar and key derivation, secp256k1 point multiplication, the tags-80
witness script (AllBlCllllf, joins 422, 113 commitments), P2WSH scriptPubKey,
scriptHash, and BIP-173 Bech32 address encoding.

Run from anywhere in isolated mode:

    python3 -I gen/gen_vectors.py > vectors.json

It writes nothing but stdout. The mnemonics below are public test mnemonics;
no vault ever holds funds under them.
"""

import hashlib
import hmac
import json
import struct
import sys
import unicodedata

# ---------------------------------------------------------------- secp256k1

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and a[1] != b[1]:
        return None
    if a == b:
        lam = (3 * a[0] * a[0] * pow(2 * a[1], P - 2, P)) % P
    else:
        lam = ((b[1] - a[1]) * pow(b[0] - a[0], P - 2, P)) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def point_mul(p, k):
    r = None
    while k > 0:
        if k & 1:
            r = point_add(r, p)
        p = point_add(p, p)
        k >>= 1
    return r


def compressed_pubkey(scalar):
    assert 1 <= scalar < N
    x, y = point_mul(G, scalar)
    return (b"\x02" if y % 2 == 0 else b"\x03") + x.to_bytes(32, "big")


# Fixed r = x(((n + 1) / 2) * G), 21 bytes (spec Notation).
R = 0x3B78CE563F89A0ED9414F5AA28AD0D96D6795F9C63
assert point_mul(G, (N + 1) // 2)[0] == R

# ---------------------------------------------------------------- RIPEMD-160 / HASH160


def _rol(x, n):
    return ((x << n) | (x >> (32 - n))) & 0xFFFFFFFF


_RL = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
    3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
    1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
    4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
]
_RR = [
    5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
    6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
    15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
    8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
    12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
]
_SL = [
    11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
    7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
    11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
    11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
    9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
]
_SR = [
    8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
    9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
    9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
    15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
    8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
]
_KL = [0x00000000, 0x5A827999, 0x6ED9EBA1, 0x8F1BBCDC, 0xA953FD4E]
_KR = [0x50A28BE6, 0x5C4DD124, 0x6D703EF3, 0x7A6D76E9, 0x00000000]


def _f(j, x, y, z):
    if j < 16:
        return x ^ y ^ z
    if j < 32:
        return (x & y) | (~x & z)
    if j < 48:
        return (x | ~y) ^ z
    if j < 64:
        return (x & z) | (y & ~z)
    return x ^ (y | ~z)


def ripemd160(msg):
    h = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]
    m = msg + b"\x80" + b"\x00" * ((55 - len(msg)) % 64) + struct.pack("<Q", 8 * len(msg))
    for at in range(0, len(m), 64):
        x = struct.unpack("<16I", m[at : at + 64])
        al, bl, cl, dl, el = h
        ar, br, cr, dr, er = h
        for j in range(80):
            t = (
                _rol((al + (_f(j, bl, cl, dl) & 0xFFFFFFFF) + x[_RL[j]] + _KL[j // 16]) & 0xFFFFFFFF, _SL[j])
                + el
            )
            al, el, dl, cl, bl = el, dl, _rol(cl, 10), bl, t & 0xFFFFFFFF
            t = (
                _rol((ar + (_f(79 - j, br, cr, dr) & 0xFFFFFFFF) + x[_RR[j]] + _KR[j // 16]) & 0xFFFFFFFF, _SR[j])
                + er
            )
            ar, er, dr, cr, br = er, dr, _rol(cr, 10), br, t & 0xFFFFFFFF
        h = [
            (h[1] + cl + dr) & 0xFFFFFFFF,
            (h[2] + dl + er) & 0xFFFFFFFF,
            (h[3] + el + ar) & 0xFFFFFFFF,
            (h[4] + al + br) & 0xFFFFFFFF,
            (h[0] + bl + cr) & 0xFFFFFFFF,
        ]
    return struct.pack("<5I", *h)


assert ripemd160(b"").hex() == "9c1185a5c5e9fc54612808977ee8f548b2258d31"
assert ripemd160(b"abc").hex() == "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
assert ripemd160(b"a" * 1000).hex() == "aa69deee9a8922e92f8105e007f76110f381e9cf"


def hash160(b):
    return ripemd160(hashlib.sha256(b).digest())


# ---------------------------------------------------------------- BIP-173 Bech32 (P2WSH, v0)

CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
NETWORK_HRP = {
    "mainnet": "bc",
    "testnet4": "tb",
    "signet": "tb",
    "regtest": "bcrt",
}


def _bech32_polymod(values):
    gen = (0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)
    chk = 1
    for v in values:
        top = chk >> 25
        chk = ((chk & 0x1FFFFFF) << 5) ^ v
        for i in range(5):
            if (top >> i) & 1:
                chk ^= gen[i]
    return chk


def _bech32_hrp_expand(hrp):
    return [ord(x) >> 5 for x in hrp] + [0] + [ord(x) & 31 for x in hrp]


def _convertbits(data, frombits, tobits):
    acc = 0
    bits = 0
    out = []
    maxv = (1 << tobits) - 1
    for value in data:
        acc = (acc << frombits) | value
        bits += frombits
        while bits >= tobits:
            bits -= tobits
            out.append((acc >> bits) & maxv)
    if bits:
        out.append((acc << (tobits - bits)) & maxv)
    return out


def encode_p2wsh_address(network, script_sha256):
    assert len(script_sha256) == 32
    hrp = NETWORK_HRP[network]
    data = [0] + _convertbits(script_sha256, 8, 5)
    polymod = _bech32_polymod(_bech32_hrp_expand(hrp) + data + [0] * 6) ^ 1
    checksum = [(polymod >> 5 * (5 - i)) & 31 for i in range(6)]
    return hrp + "1" + "".join(CHARSET[d] for d in data + checksum)


assert (
    encode_p2wsh_address("mainnet", bytes.fromhex("1863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"))
    == "bc1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3qccfmv3"
)
assert (
    encode_p2wsh_address("testnet4", bytes.fromhex("1863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"))
    == "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7"
)

# ---------------------------------------------------------------- derivation spec v1 (sections 1, 2.1, 3, 4, 6, 6c)


def bip39_seed(mnemonic, passphrase):
    words = unicodedata.normalize("NFKD", mnemonic).encode()
    salt = unicodedata.normalize("NFKD", "mnemonic" + passphrase).encode()
    return hashlib.pbkdf2_hmac("sha512", words, salt, 2048)


def slip21(seed, labels):
    node = hmac.new(b"Symmetric key seed", seed, hashlib.sha512).digest()
    for label in labels:
        node = hmac.new(node[:32], b"\x00" + label.encode(), hashlib.sha512).digest()
    return node[32:]


def receive_label(network, index):
    assert network in NETWORK_HRP
    assert 0 <= index < (1 << 31)
    return f"pqsb/{network}/tags/80/v1/receive/{index}"


def bounds(d):
    b = d - 28
    a = 1 << (8 * b - 9)
    l = (1 << (8 * b - 1)) - 1
    return a, l


def der_int(v):
    assert v >= 1
    b = v.to_bytes((v.bit_length() + 7) // 8, "big")
    return b"\x00" + b if b[0] >= 0x80 else b


def opening(s):
    a, b = der_int(R), der_int(s)
    body = b"\x02" + bytes([len(a)]) + a + b"\x02" + bytes([len(b)]) + b
    return b"\x30" + bytes([len(body)]) + body + b"\x01"


class Stream:
    def __init__(self, vault_key, purpose):
        self.key = vault_key
        self.purpose = b"pqsb-v1/" + purpose.encode()
        self.j = 0

    def block(self):
        assert self.j <= 0xFFFFFFFF
        out = hmac.new(self.key, self.purpose + b"\x00" + self.j.to_bytes(4, "big"), hashlib.sha256).digest()
        self.j += 1
        return out

    def below(self, m):
        assert m >= 1
        bits = (m - 1).bit_length()
        if bits == 0:
            return 0
        while True:
            x = int.from_bytes(self.block(), "big") >> (256 - bits)
            if x < m:
                return x

    def shuffle(self, count):
        cells = list(range(count))
        for i in range(count - 1, 0, -1):
            j = self.below(i + 1)
            cells[i], cells[j] = cells[j], cells[i]
        return cells


def derive_tags80_secrets(vk):
    _, l = bounds(59)
    lo = l + 1
    hi = (N - 1) // 2 - l
    count = 113
    width = (hi - lo + 1) // count
    spread = width - 2 * l - 1
    assert spread >= (1 << 200)
    order = Stream(vk, "pins/cells").shuffle(count)
    draws = Stream(vk, "pins/scalars")
    seen = set()
    scalars = []
    for cell in order:
        while True:
            s = lo + cell * width + draws.below(spread)
            c = hash160(opening(s))
            if c not in seen:
                seen.add(c)
                scalars.append(s)
                break
    key = 1 + Stream(vk, "pins/cosig").below(N - 1)
    return scalars, key


# ---------------------------------------------------------------- tags-80 witness script (AllBlCllllf, joins 422)

OP_0 = 0x00
OP_2DROP = 0x6D
OP_2DUP = 0x6E
OP_3DUP = 0x6F
OP_DROP = 0x75
OP_OVER = 0x78
OP_PICK = 0x79
OP_ROLL = 0x7A
OP_SIZE = 0x82
OP_EQUALVERIFY = 0x88
OP_ABS = 0x90
OP_SUB = 0x94
OP_RIPEMD160 = 0xA6
OP_HASH160 = 0xA9
OP_CODESEPARATOR = 0xAB
OP_CHECKSIG = 0xAC
OP_CHECKSIGVERIFY = 0xAD

TAGS80_LIMITS = (56, 59, 59, 59, 59, 59, 59, 59)
TAGS80_SCHEDULE = "AllBlCllllf"
TAGS80_JOINS = "422"


def script_num(v):
    assert v >= 0
    if v == 0:
        return bytes([OP_0])
    if 1 <= v <= 16:
        return bytes([0x50 + v])
    out = bytearray()
    n = v
    while n > 0:
        out.append(n & 0xFF)
        n >>= 8
    if out[-1] & 0x80:
        out.append(0)
    return bytes([len(out)]) + bytes(out)


def script_push(data):
    assert 1 <= len(data) <= 75
    return bytes([len(data)]) + data


def tags80_script(coms, pubkey):
    assert len(coms) == 113
    assert len(pubkey) == 33
    join_meta = {
        "2": (2, bytes([OP_2DUP, OP_SUB, OP_ABS])),
        "3": (3, bytes([OP_3DUP, OP_SUB, 0x93])),
        "4": (3, bytes([OP_3DUP, OP_SUB, OP_SUB])),
    }
    stack = []
    events = []
    copies = [[None] * join_meta[j][0] for j in TAGS80_JOINS]
    pos = 0
    groups = 0
    for ch in TAGS80_SCHEDULE:
        if "A" <= ch <= "D":
            g = ord(ch) - ord("A")
            assert g == groups
            for copy_idx in range(join_meta[TAGS80_JOINS[g]][0]):
                stack.append((g, copy_idx))
            events.append(("tag", g))
            groups += 1
        elif ch == "l":
            g, copy_idx = stack.pop()
            copies[g][copy_idx] = pos
            events.append(("lookup", pos))
            pos += 1
        elif ch == "f":
            events.append(("free", pos))
            pos += 1
        else:
            raise AssertionError(ch)
    assert not stack and pos == len(TAGS80_LIMITS)

    below = [("tag", g) for g in range(groups)]
    for i in range(pos - 1, -1, -1):
        below.extend([("T", i), ("A", i), ("H", i), ("B", i), ("idx", i)])

    pool = len(coms)
    top = 0
    s = bytearray()

    def depth(label):
        at = below.index(label)
        return top + pool + len(below) - 1 - at

    def fixed(label, op):
        s.extend(script_num(depth(label)))
        s.append(op)
        if op == OP_ROLL:
            below.remove(label)

    for c in reversed(coms):
        s.extend(script_push(c))

    for kind, arg in events:
        if kind == "tag":
            g = arg
            for q in copies[g]:
                fixed(("idx", q), OP_ROLL)
                top += 1
            s.extend(join_meta[TAGS80_JOINS[g]][1])
            top += 1
            s.append(OP_ROLL)
            pool -= 1
            fixed(("tag", g), OP_ROLL)
            s.extend([OP_RIPEMD160, OP_EQUALVERIFY])
            top -= 1
        elif kind == "lookup":
            s.append(OP_ROLL)
            pool -= 1
            fixed(("H", arg), OP_PICK)
            s.extend([OP_HASH160, OP_EQUALVERIFY])
            top -= 1
        elif kind == "free":
            fixed(("idx", arg), OP_ROLL)
            top += 1
            s.append(OP_ROLL)
            pool -= 1
            fixed(("H", arg), OP_PICK)
            s.extend([OP_HASH160, OP_EQUALVERIFY])
            top -= 1

    assert top == 0
    s.extend([OP_2DROP] * (pool // 2))
    if pool % 2:
        s.append(OP_DROP)

    for d in TAGS80_LIMITS:
        s.append(OP_OVER)
        s.extend(script_num(3))
        s.extend([OP_PICK, OP_CHECKSIGVERIFY])
        s.extend(script_num(3))
        s.extend([OP_PICK, OP_SIZE])
        s.extend(script_num(d))
        s.extend([OP_EQUALVERIFY, OP_OVER, OP_CHECKSIGVERIFY, OP_CODESEPARATOR, OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY])

    s.extend(script_push(pubkey))
    s.append(OP_CHECKSIG)
    assert len(s) == 2686
    return bytes(s)


# ---------------------------------------------------------------- cases

ABANDON = "abandon " * 11 + "about"
LEGAL = "legal winner thank year wave sausage worth useful legal winner thank yellow"

CASES = [
    (ABANDON, "", "mainnet", 0),
    (ABANDON, "", "mainnet", 1),
    (ABANDON, "TREZOR", "mainnet", 0),
    (ABANDON, "", "testnet4", 1),
    (ABANDON, "", "signet", 7),
    (ABANDON, "", "regtest", 0),
    (LEGAL, "", "testnet4", (1 << 31) - 1),
    (LEGAL, "quantum", "regtest", 7),
]


def build_case(mnemonic, passphrase, network, index):
    seed = bip39_seed(mnemonic, passphrase)
    s21 = slip21(seed, ["Lygos PQSB"])
    label = receive_label(network, index)
    vk = hmac.new(s21, label.encode(), hashlib.sha256).digest()
    scalars, key = derive_tags80_secrets(vk)
    coms = [hash160(opening(s)) for s in scalars]
    pubkey = compressed_pubkey(key)
    script = tags80_script(coms, pubkey)
    script_sha = hashlib.sha256(script).digest()
    spk = b"\x00\x20" + script_sha
    script_hash = hashlib.sha256(spk).hexdigest()
    address = encode_p2wsh_address(network, script_sha)
    return {
        "mnemonic": mnemonic,
        "passphrase": passphrase,
        "seed": seed.hex(),
        "network": network,
        "kind": "tags-80",
        "index": index,
        "slip21Key": s21.hex(),
        "label": label,
        "vaultKey": vk.hex(),
        "scalars": [f"{s:064x}" for s in scalars],
        "key": f"{key:064x}",
        "pubkey": pubkey.hex(),
        "script": script.hex(),
        "scriptPubKey": spk.hex(),
        "scriptHash": script_hash,
        "address": address,
    }


def main():
    doc = {
        "spec": "receive vault v1",
        "derivationVersion": 1,
        "cases": [build_case(*c) for c in CASES],
    }
    json.dump(doc, sys.stdout, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
