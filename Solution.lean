/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.Defs
public import Mathlib.Analysis.Real.Sqrt
import Korenblum68a.BlockSoundness
import Korenblum68a.Sanity

/-!
# Solution: Proof of `211 / 400 ≤ Korenblum68a.korenblumConst ≤ 1 / √2`

Proves the three target theorems of `Challenge.lean` without importing `Challenge.lean`.
-/

@[expose] public section

namespace Korenblum68a

/-- Admissibility of `c = 211 / 400 = 0.5275` for Korenblum's maximum principle on `A²(D)`. -/
theorem korenblum_admissible_5275 : KorenblumAdmissible ((211 : ℝ) / 400) :=
  korenblum_admissible_5275_aux

/-- Main lower bound `211 / 400 = 0.5275 ≤ korenblumConst` on Korenblum's constant `C_68`. -/
theorem korenblum_const_ge_5275 : ((211 : ℝ) / 400) ≤ korenblumConst :=
  korenblum_const_ge_5275_aux

/-- Combined lower and elementary upper bounds `211 / 400 ≤ korenblumConst ≤ 1 / √2`. -/
theorem korenblum_const_bounds_68a :
    ((211 : ℝ) / 400) ≤ korenblumConst ∧ korenblumConst ≤ 1 / Real.sqrt 2 :=
  ⟨korenblum_const_ge_5275_aux, korenblumConst_le_inv_sqrt_two⟩

end Korenblum68a
