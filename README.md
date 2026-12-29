> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# oeis-a330076-lean

Standalone zero-import Lean `4.37.1` formalization of unconditional uniform bounds and exact small-term checks for the Erdos-Nicolas divisor-gap harmonic sum **OEIS A330076** (`google-deepmind/formal-conjectures#12860`).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace OeisA330076`)

- `mersenneSum_le_five_thirds`: for every `L >= 0`, `sum_{m=1}^{L} 1 / (2^m - 1) <= 5/3` (std-3).
- `base_pow_H_le_ten_thirds`: for EVERY base `b >= 2` and EVERY exponent `a >= 0`, `sum_{0 <= i < j <= a} 1 / (b^j - b^i) <= 10/3` (std-3).
- `base_pow_H_lt_d`: for EVERY base `b >= 2` and EVERY exponent `a >= 0`, `sum_{0 <= i < j <= a} 1 / (b^j - b^i) < a + 1`. In particular, NO prime power `p^a` satisfies `H(p^a) > d(p^a)` (std-3).
- `exact_small_terms_1_to_30`: exact rational check confirming that among `1 <= k <= 30`, `H(k) > d(k)` holds precisely for `k in {12, 24}` (std-3).

Note on docstring: line 215 of `OEISA330076.lean` says `exact_small_terms_1_to_30` uses `0` axioms, whereas `#print axioms` reports standard `[propext, Classical.choice, Quot.sound]`. The file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `OEISA330076.lean` (`571` lines, `24,918` bytes, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, `-DautoImplicit=false`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA330076.lean
shasum -a 256 -c SHA256SUMS.txt
```

All `12/12` `OeisA330076.*` theorems depend only on subsets of `[propext, Classical.choice, Quot.sound]` (`pow2_add` uses `[propext]`).
The general finiteness conjecture for `OEIS A330076` remains open.
