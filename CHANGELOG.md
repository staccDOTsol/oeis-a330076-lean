# Changelog

## 2026-12-29

- Initial public release of `OEISA330076.lean` (standalone zero-import Lean `4.37.1`, SHA256 `945168bc514f2240645338c05253cbfaa511ab493f7575415e721fff496e2024`).
- Proves uniform `H_geom(b, a) <= 10/3` and `H_geom(b, a) < a + 1` for all `b >= 2`, `a >= 0` (excluding all prime powers), plus exact rational checks for `1 <= k <= 30`.
- Documents minor docstring nit (`L215` says `0` axioms for `exact_small_terms_1_to_30`; actual `#print axioms` is std-3).
- Added `.github/FUNDING.yml` and Line-1 GitHub Sponsors link in `README.md`.
