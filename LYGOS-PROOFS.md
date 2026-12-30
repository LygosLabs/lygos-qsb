# Lygos: the SegWit lock and 2× signing, with their Lean proofs

This repository pairs Lygos's production `lygos-qsb` Rust implementation with machine-checked Lean 4 proofs for the two components the Lygos app uses for every SegWit Quantum Vault:

1. **The lock**: Espresso's N=113 tags lock, `tags-80` in our code. The app calls it "Standard (SegWit)".
2. **The signing search**: "two-level", which we call 2×. It finds a spend about twice as fast per try as the original search.

## The lock (`tags-80`)

A quantum vault is spent by grinding: the phone tries transactions until one hashes into a pattern the lock script accepts. The lock commits to 113 hidden openings. A winning spend reveals a few of them, and the script checks that they line up in an allowed arrangement. Someone who can break ECDSA, with a quantum computer or otherwise, still has to make the lock accept *their* transaction without knowing the hidden openings, which takes about 2^80 work. The honest signer knows the openings, so its search is far shorter.

| | Standard before (`pins-80`) | SegWit now (`tags-80`) |
|---|---|---|
| Committed openings | 79 | 113 |
| What a spend reveals | 9 positions, 4 pins | 8 positions, 3 tags |
| Average tries to spend | 2^31.79 | 2^27.46 (about 20× fewer) |
| Forgery bound | 2^-80.09 | 2^-79.999 |

So it's about 20× less signing work at the same 80-bit security. The app shows both as 80-bit.

**What's proved** (`proofs/pqsb-lean/PQSB/Script/Tag113*.lean`, headline theorems in `Tag113Main.lean`, such as `tags80_forgery_80_script` and `tags80_complete_wire`):

- **Soundness:** any witness the script accepts reveals a real arrangement of the committed openings. That gives the 2^-79.999 forgery bound.
- **Completeness:** an honest spend is accepted.
- **Real bytes:** the script's bytes are pinned by kernel-checked certificates.
- **Real spend:** a real production-size spend (`proofs/pqsb-lean/scripts/tags80_d80_spend.json`) is accepted by Bitcoin Core, by our Rust interpreter and by Lean.

**What the app does with it:**

- **Before funding:** the phone rebuilds each vault's script from the Lean byte layout, independently of our script builder. It refuses to fund if the two differ by a single byte.
- **Before releasing a spend:** a second counter, copied directly from the Lean definition of an arrangement, must find exactly one arrangement. It takes about 89 ms.

## 2× signing (`two-level`)

Each try changes something in the transaction and re-hashes the BIP-143 signature message.

- **Normal:** each try puts a fresh random 32-byte nonce in an `OP_RETURN` output. That changes the outputs hash, so every try redoes the outputs hash and the final message.
- **2×:** the 32-byte salt stays fixed for an epoch of 2^28 tries. Each try changes only the locktime instead, set to `rank XOR mask`, where the mask is a secret derived per epoch from the search seed. The locktime sits at the very end of the message, so the phone saves the hash state for everything before it and redoes only the last block. Each try costs about half as much.
- **Finality:** the input's sequence is final (`0xffffffff`), so the locktime never delays the spend. The mask keeps the locktime from revealing how many tries were made.

**Speed, compared with the old Standard lock signing Normal:**

| Lock + signing | Time to sign |
|---|---|
| Standard (`pins-80`) + Normal | 1× |
| Standard (`pins-80`) + 2× | 0.47× |
| SegWit (`tags-80`) + Normal | 0.054× |
| **SegWit (`tags-80`) + 2× (what the app uses)** | **0.029×, about 35× faster** |

Changing the salt every 2^28 tries instead of 2^32 cost nothing measurable (85.4 vs 85.0 M tries/s on CPU).

**What's proved** (`proofs/introspection-lean/Introspection/Script/TwoLevel/`, headline theorems `unforgeable_twoLevel_tags80_bitcoin_B28` and `unforgeable_twoLevel_pins80_bitcoin_B28`, with `unforgeable_fresh_*_bitcoin` alongside for Normal):

- **Same footing as Normal:** inside the model, 2× has every term Normal has. The one exception is the term for the simulated release, which is multiplied by a factor that depends on the lock and the epoch size:

  | Lock | Epoch 2^28 (what we ship) | Epoch 2^32 |
  |---|---|---|
  | `tags-80` | 4.494 (2.17 bits) | 71.05 |
  | `pins-80` | 1.04 (0.055 bits) | 1.73 |

  This is why we moved to 2^28. The forgery-density term, the 2^-80 part, doesn't change.
- **Real bytes:** the model uses the literal BIP-143 byte layout our signer hashes (`Layer2.lean`), and it is proved to encode payments unambiguously.
- **Hash model:** SHA-256 is one public random oracle, shared by key derivation and every BIP-143 hash, and Bitcoin's double hash is literally that oracle applied twice (`Sha256RO.lean`). The same model covers 2× and Normal. The cost of collisions between the two stages is charged explicitly, at about 2^-174 for the tabled budgets, and leaves the loss figures above unchanged.

## What's still assumed or open

These apply to Normal as much as to 2×, and they are not evidence of an attack:

1. **Model to code.** `ConcreteRefinement.lean` proves, for each lock and both signing modes, that a changed payment Bitcoin's witness check accepts gives a forgery in the model, with the same query budgets. That rests on two named assumptions, which are hypotheses and not proofs:
   - `BitcoinCoreConsensusObligation`: Core's script evaluation, commitments, `OP_HASH160` on gate openings, and `OP_RIPEMD160` on 32-byte tags behave as modelled at the byte level (including mapping the 32-byte tag to the model's 160-bit domain).
   - `RustSignerKeygenObligation`: our Rust key generation and signer reproduce the model exactly, including every byte of the witness they disclose.
   Neither adds a hidden error term, but neither has a numerical bound yet either. Connecting a serialized P2WSH witness to the interpreter's stack is also part of applying the result.
2. **Key generation details.** Rust shuffles bucket assignments, and the witness carries 32-byte tags where Lean models 160 bits. Both are tracked separately, and both fall under the Rust assumption above.

The SHA-256d composition gap listed in the first version of this note is closed (`Sha256RO.lean`).

## Checking it yourself

Lean 4.36.0, with the same mathlib for both projects.

```sh
cd proofs/pqsb-lean && lake exe cache get && LEAN_NUM_THREADS=4 lake build
cd ../introspection-lean && lake exe cache get && LEAN_NUM_THREADS=4 lake build
# Kernel re-check, one module at a time (the aggregate checker can exceed the default stack size):
ulimit -s 65536
lake env leanchecker -v Introspection.Script.TwoLevel.Tags80

# Verify the Rust crate's TAGS80_BODY matches Lean's certificate byte for byte:
cd ../..
PQSB_LEAN_DIR=proofs/pqsb-lean cargo test --test proven -- --ignored
```

There is no `sorry`, `axiom` or `native_decide` anywhere in the `PQSB` or `Introspection` proof libraries, and `#print axioms` on the headline theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

Rust implementation and conformance checks: [`src/tags.rs`](src/tags.rs), [`src/proven.rs`](src/proven.rs), [`src/lean_count.rs`](src/lean_count.rs), and [`tests/proven.rs`](tests/proven.rs).
