# Port-check against Lean v4.35 (2026-12-15)

Checked firsthand in `~/workspace/gppverify-toolchain`
(`leanprover/lean4:v4.35.0`) with `lake env lean <file>`:

- `SaturationIndex.lean` — compiles, exit 0. All four headline theorems
  (`gram_det_change_basis`, `gram_det_excess_is_square`,
  `saturated_of_gram_det_eq`, `gram_det_ge_four_mul_of_index_ge_two`)
  depend only on `propext`, `Classical.choice`, `Quot.sound`. No warnings.
- `GramBlindness.lean` — compiles, exit 0. `gram_blindness` standard-three.
  Initial run had deprecation warnings only (`Mathlib.Data.Real.Basic`,
  `if_neg`, `if_pos`); updated to `Mathlib.Basic.Real.Basic`,
  `ite_eq_right`, `ite_eq_left` and rechecked clean, no warnings.
- `os_reconstruction/OSReconstruction.lean` — compiles, exit 0.
  Warnings only: `letI`-vs-`let` style lints and one
  class-def-reducibility warning on `preHilbert_innerProductSpace`.
  No errors, no sorry.

No `sorry`, `native_decide`, or bare `import Mathlib` in any of the three.

Scope: targeted `lake env lean` against the v4.35 toolchain checkout,
not a root `lake build` of GPPVerify main and not a Turbo audit.
Filed 2026-12-15 to the bench for Turbo's audit; not banked.
