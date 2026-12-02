# Fermat's theorem on sums of two squares

**Statement.** An odd prime is a sum of two squares exactly when it is 1 mod 4.

**Source.** Wikipedia, "Fermat's theorem on sums of two squares"; Freek Wiedijk, *Formalizing 100 Theorems*, item 20.

**Status.** verified, Tier 1. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/FermatTwoSquares/A.lean`](Theorems/FermatTwoSquares/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/FermatTwoSquares/B.lean`](Theorems/FermatTwoSquares/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/FermatTwoSquares/Equiv.lean`](Theorems/FermatTwoSquares/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/FermatTwoSquares/Proof.lean`](Theorems/FermatTwoSquares/Proof.lean) | The proof of the theorem |
| [`data/tasks/FermatTwoSquares.json`](data/tasks/FermatTwoSquares.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Did not cite Nat.Prime.sq_add_sq. Only if: squares are 0/1 mod 4, closed by omega. If: -1 is a square mod p, so p | k^2+1 = (k+i)(k-i) in Z[i]; p divides neither factor (imaginary part ±1), so p is not prime, hence not irreducible (Z[i] Euclidean), and the norm argument gives p = a^2+b^2. The ℤ[i] notation is scoped, so the file writes GaussianInt instead.

Mathlib lemmas used: `ZMod.exists_sq_eq_neg_one_iff`, `ZMod.intCast_zmod_eq_zero_iff_dvd`, `GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible`, `Irreducible.prime`, `Zsqrtd.intCast_dvd`, `Int.emod_two_eq_zero_or_one`, `Nat.odd_iff`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
