`vectors.json` is the output of `gen/gen_vectors.py`, a standalone Python implementation of receive vault derivation
under spec version 1 (`docs/business-logic/quantum-vault-derivation.md`, sections 2.1, 6c and 8):

    python3 -I gen/gen_vectors.py > vectors.json

It shares no code with the Rust crate and uses only the Python standard library (BIP-39, SLIP-21, RIPEMD-160,
HASH160, DER openings, keyed streams, secp256k1 point multiplication, the `tags-80` witness script, P2WSH
scriptPubKey, scriptHash, and BIP-173 Bech32 address encoding).

The eight cases cover all four networks (`mainnet`, `testnet4`, `signet`, `regtest`), the indices 0, 1, 7 and
2^31 - 1, and two public test mnemonics with passphrases. Regenerating must reproduce `vectors.json` byte for byte.
