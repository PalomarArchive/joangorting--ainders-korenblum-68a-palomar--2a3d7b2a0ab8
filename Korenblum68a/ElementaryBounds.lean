/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.StripDistance
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Elementary Analytic & Bernstein Positivity Bounds

Provides clean, zero-`sorry`, zero-`Float` analytic inequalities for exact rational
certificate verification:
1. Alternating Taylor bounds for `Real.exp (-x)` (degree-5 lower, degree-6 upper) and
   degree-6 lower bound + scaled rational upper bound for `Real.exp x` (`x ≥ 0`).
2. Rational two-sided bounds on `Real.log ((1 + u) / (1 - u))` for `0 ≤ u < 1` via the
   degree-9/11 odd-power series (`2 * ∑ u^{2k+1}/(2k+1)`).
3. Elementary lower bound on `Real.sin x` on `[0, π]`: `s - s^3 / 6 ≤ Real.sin x` where
   `s = min x (π - x)`, plus concavity lower bound on `[0, π/2]`.
4. Division-free Bernstein positivity lemma for univariate polynomials on `[0, 1]`.
5. Generic rational-enclosure lemmas for `betaStrip c t` and `γ_R` on `[R, 1)`.
-/

open scoped BigOperators

@[expose] public section

namespace Korenblum68a

/-! ### 1. Exponential Taylor Bounds (`x ≥ 0`) -/

private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
    (hd : ∀ y ≥ 0, HasDerivAt f (f' y) y) (hf' : ∀ y ≥ 0, 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
  exact hf0.trans (hmono le_rfl hx hx)

private lemma hasDerivAt_exp_neg (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-y)) y := by
  have h := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  simpa [Function.comp_def] using h

/-- Auxiliary chain of alternating Taylor inequalities for `exp (-x)` on `x ≥ 0`. -/
lemma exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

lemma exp_neg_le_taylor2 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
    (fun t => Real.exp (-t) - (1 - t)) (by norm_num) (fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)
      have hsub := h1.sub (hasDerivAt_exp_neg y)
      convert hsub using 1; norm_num; ring)
    (fun y _ => by linarith [exp_neg_ge_one_sub y]) hx
  linarith

lemma exp_neg_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
    (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by norm_num) (fun y _ => by
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6) y :=
        (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)
      have hsub := (hasDerivAt_exp_neg y).sub h2
      convert hsub using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_le_taylor2 hy]) hx
  linarith

lemma exp_neg_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (by norm_num) (fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6 +
            (4 : ℕ) * y ^ (4 - 1) / 24) y :=
        ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24)
      have hsub := h1.sub (hasDerivAt_exp_neg y)
      convert hsub using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_ge_taylor3 hy]) hx
  linarith

/-- Degree-5 alternating Taylor lower bound for `exp (-x)` on `x ≥ 0`. -/
theorem exp_neg_ge_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
    (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t)) (by norm_num) (fun y _ => by
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6 +
            (4 : ℕ) * y ^ (4 - 1) / 24 - (5 : ℕ) * y ^ (5 - 1) / 120) y :=
        (((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 5 y).div_const 120)
      have hsub := (hasDerivAt_exp_neg y).sub h2
      convert hsub using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_le_taylor4 hy]) hx
  linarith

/-- Degree-6 alternating Taylor upper bound for `exp (-x)` on `x ≥ 0`. -/
theorem exp_neg_le_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720) - Real.exp (-t))
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) (by norm_num) (fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6 +
            (4 : ℕ) * y ^ (4 - 1) / 24 - (5 : ℕ) * y ^ (5 - 1) / 120 +
            (6 : ℕ) * y ^ (6 - 1) / 720) y :=
        ((((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 5 y).div_const 120)).add
          ((hasDerivAt_pow 6 y).div_const 720)
      have hsub := h1.sub (hasDerivAt_exp_neg y)
      convert hsub using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_ge_taylor5 hy]) hx
  linarith

/-- Degree-6 Taylor lower bound for `exp x` on `x ≥ 0` (immediate from `Real.sum_le_exp_of_nonneg`). -/
theorem exp_pos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Degree-6 Taylor upper bound for `exp x` on `0 ≤ x < 7` via `exp x = (exp (-x))⁻¹` when `taylor5 > 0`,
or directly via geometric remainder: for `0 ≤ x ≤ 1`, `exp x ≤ ∑_{k=0}^7 x^k/k! + x^8/(8! * (1 - x/9))`.
Even simpler: for `0 ≤ x` with `1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 > 0`,
`exp x ≤ (1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120)⁻¹`! -/
theorem exp_le_inv_taylor5 {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :
    Real.exp x ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)⁻¹ := by
  have h1 := exp_neg_ge_taylor5 hx
  have h2 := inv_anti₀ hpos h1
  rwa [Real.exp_neg, inv_inv] at h2

/-- Power-splitting upper bound for `exp x` (`x ≥ 0`, `m ≥ 1`): `exp x = (exp (x / m)) ^ m`. -/
theorem exp_le_pow_div {x B : ℝ} {m : ℕ} (hm : 0 < m)
    (hB : Real.exp (x / m) ≤ B) : Real.exp x ≤ B ^ m := by
  have heq : Real.exp x = (Real.exp (x / m)) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm0]
  rw [heq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hB m

/-! ### 2. Rational Two-Sided Bounds on `Real.log` via `atanh` Series -/

private lemma hasDerivAt_log_ratio {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu0, hu1]
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
    simpa using (hasDerivAt_id' u).const_add 1
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub 1
  have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - u) ^ 2) u := by
    convert hnum.div hden h1m.ne' using 1; ring
  have hlog := hq.log (div_pos h1p h1m).ne'
  convert hlog using 1
  field_simp [h1p.ne', h1m.ne', h1u2]
  ring

/-- Degree-9 rational lower bound for `log ((1 + u) / (1 - u))` on `0 ≤ u < 1`. -/
theorem log_ratio_ge_deg9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro y hy
      have h1 := (hasDerivAt_log_ratio hy.1 hy.2).continuousAt
      have h2 : ContinuousAt (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)) y := by
        fun_prop
      exact (h1.sub h2).continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1 := (hasDerivAt_log_ratio hy.1.le hy.2).differentiableAt
      have h2 : DifferentiableAt ℝ (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)) y := by
        fun_prop
      exact (h1.sub h2).differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1 := hasDerivAt_log_ratio hy.1.le hy.2
      have h2 : HasDerivAt (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9))
          (2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8)) y := by
        have hp1 := hasDerivAt_id' y
        have hp3 := (hasDerivAt_pow 3 y).div_const 3
        have hp5 := (hasDerivAt_pow 5 y).div_const 5
        have hp7 := (hasDerivAt_pow 7 y).div_const 7
        have hp9 := (hasDerivAt_pow 9 y).div_const 9
        convert ((((hp1.add hp3).add hp5).add hp7).add hp9).const_mul 2 using 1; norm_num
      have hsub : HasDerivAt g (2 / (1 - y ^ 2) - 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8)) y :=
        h1.sub h2
      rw [hsub.deriv]
      have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hdiff : 2 / (1 - y ^ 2) - 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8) =
          2 * y ^ 10 / (1 - y ^ 2) := by
        field_simp [h1y2.ne']; ring
      rw [hdiff]
      positivity
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Degree-9 + geometric-tail rational upper bound for `log ((1 + u) / (1 - u))` on `0 ≤ u < 1`. -/
theorem log_ratio_le_deg9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / (11 * (1 - u ^ 2))) := by
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - t ^ 2))) -
      Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro y hy
      have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h1 := (hasDerivAt_log_ratio hy.1 hy.2).continuousAt
      have h2 : ContinuousAt (fun t : ℝ =>
          2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - t ^ 2)))) y := by
        have hc : ContinuousAt (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2))) y :=
          (continuous_pow 11).continuousAt.div
            ((continuous_const.sub (continuous_pow 2)).const_mul 11).continuousAt
            (mul_ne_zero (by norm_num) h1y2)
        exact ((by fun_prop : ContinuousAt (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) y).add hc).const_mul 2
      exact (h2.sub h1).continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h1 := (hasDerivAt_log_ratio hy.1.le hy.2).differentiableAt
      have hq : DifferentiableAt ℝ (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2))) y :=
        (differentiableAt_pow 11).div
          (((differentiableAt_const 1).sub (differentiableAt_pow 2)).const_mul 11)
          (mul_ne_zero (by norm_num) h1y2)
      have h2 : DifferentiableAt ℝ (fun t : ℝ =>
          2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - t ^ 2)))) y :=
        ((by fun_prop : DifferentiableAt ℝ (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) y).add hq).const_mul 2
      exact (h2.sub h1).differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1 := hasDerivAt_log_ratio hy.1.le hy.2
      have hden : HasDerivAt (fun t : ℝ => 11 * (1 - t ^ 2)) (11 * (-2 * y)) y := by
        convert (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)).const_mul 11) using 1; ring
      have htail : HasDerivAt (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2)))
          ((11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) / (11 * (1 - y ^ 2)) ^ 2) y := by
        convert (hasDerivAt_pow 11 y).div hden (mul_ne_zero (by norm_num) h1y2.ne') using 1
      have h2 : HasDerivAt (fun t : ℝ =>
          2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - t ^ 2))))
          (2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8 +
            (11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) / (11 * (1 - y ^ 2)) ^ 2)) y := by
        have hp1 := hasDerivAt_id' y
        have hp3 := (hasDerivAt_pow 3 y).div_const 3
        have hp5 := (hasDerivAt_pow 5 y).div_const 5
        have hp7 := (hasDerivAt_pow 7 y).div_const 7
        have hp9 := (hasDerivAt_pow 9 y).div_const 9
        convert (((((hp1.add hp3).add hp5).add hp7).add hp9).add htail).const_mul 2 using 1; norm_num
      have hsub : HasDerivAt g
          (2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8 +
            (11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) / (11 * (1 - y ^ 2)) ^ 2) -
          2 / (1 - y ^ 2)) y := h2.sub h1
      rw [hsub.deriv]
      have hdiff : 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8 +
            (11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) / (11 * (1 - y ^ 2)) ^ 2) -
          2 / (1 - y ^ 2) = 4 * y ^ 12 / (11 * (1 - y ^ 2) ^ 2) := by
        field_simp [h1y2.ne']; ring
      rw [hdiff]
      positivity
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-! ### 3. Elementary Sine Lower Bounds -/

/-- For `x ≥ 0`, `x - x ^ 3 / 6 ≤ Real.sin x`. -/
theorem sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ y ≥ 0, 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have h := nonneg_of_hasDerivAt_nonneg
      (fun s => Real.cos s - (1 - s ^ 2 / 2))
      (fun s => s - Real.sin s) (by norm_num) (fun t _ => by
        have h1 := Real.hasDerivAt_cos t
        have h2 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
        convert h1.sub h2 using 1; norm_num; ring)
      (fun t ht => by linarith [Real.sin_le ht]) hy
    linarith
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => Real.sin s - (s - s ^ 3 / 6))
    (fun s => Real.cos s - (1 - s ^ 2 / 2)) (by norm_num) (fun t _ => by
      have h1 := Real.hasDerivAt_sin t
      have h2 := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [hcos t ht]) hx
  linarith

/-- Symmetric lower bound on `Real.sin x` for any `x` with `0 < a ≤ x ≤ b < π`:
`Real.sin x ≥ min (Real.sin a) (Real.sin b) ≥ min (a - a^3/6) ((π - b) - (π - b)^3/6)`. -/
theorem sin_ge_of_bounds {x a b : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hbpi : b ≤ Real.pi) :
    min (a - a ^ 3 / 6) ((Real.pi - b) - (Real.pi - b) ^ 3 / 6) ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · have h1 : Real.sin a ≤ Real.sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx hax
    exact (min_le_left _ _).trans ((sin_ge_sub_cube ha0).trans h1)
  · push Not at hx
    have h1 : Real.sin (Real.pi - b) ≤ Real.sin (Real.pi - x) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_sub x] at h1
    exact (min_le_right _ _).trans ((sin_ge_sub_cube (by linarith)).trans h1)

/-- Concavity lower bound on `[0, α_R]` (`0 < α_R ≤ π/2`):
for `0 ≤ α ≤ α_R`, `(Real.sin α_R / α_R) * α ≤ Real.sin α`. -/
theorem sin_ge_chord_on_Icc {α αR : ℝ} (hα0 : 0 ≤ α) (hαR : α ≤ αR) (hαR_pos : 0 < αR)
    (hαR_hi : αR ≤ Real.pi / 2) :
    (Real.sin αR / αR) * α ≤ Real.sin α := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) Real.sin := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 (Real.pi / 2))
      Real.continuous_sin.continuousOn
      (fun x _ => (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        have hd : deriv Real.sin = Real.cos := funext fun y => (Real.hasDerivAt_sin y).deriv
        rw [hd]; exact (Real.hasDerivAt_cos x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    change deriv (deriv Real.sin) x ≤ 0
    have hd : deriv Real.sin = Real.cos := funext fun y => (Real.hasDerivAt_sin y).deriv
    rw [hd, (Real.hasDerivAt_cos x).deriv]
    have hx' : x ∈ Set.Icc 0 Real.pi :=
      ⟨(interior_subset hx).1, (interior_subset hx).2.trans (by linarith [Real.pi_pos])⟩
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2]
  set t := α / αR
  have ht0 : 0 ≤ t := div_nonneg hα0 hαR_pos.le
  have ht1 : t ≤ 1 := (div_le_one hαR_pos).mpr hαR
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hmemR : αR ∈ Set.Icc 0 (Real.pi / 2) := ⟨hαR_pos.le, hαR_hi⟩
  have h := hconc.2 hmem0 hmemR (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  have hmul : t * αR = α := div_mul_cancel₀ α hαR_pos.ne'
  rw [hmul] at h
  calc (Real.sin αR / αR) * α
      = t * Real.sin αR := by dsimp only [t]; ring
    _ ≤ Real.sin α := h

/-! ### 4. Division-Free Bernstein Positivity on `[0, 1]` -/

/-- Exact division-free conversion from monomial basis `∑_{j=0}^d a_j u^j` to scaled Bernstein basis:
`∑_{j=0}^d a_j u^j = ∑_{k=0}^d (∑_{j=0}^k a_j * (d - j).choose (k - j)) * u^k * (1 - u)^(d - k)`. -/
theorem poly_eq_bernstein_sum (d : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    (∑ j ∈ Finset.range (d + 1), a j * u ^ j) =
      ∑ k ∈ Finset.range (d + 1),
        (∑ j ∈ Finset.range (k + 1), a j * ((d - j).choose (k - j) : ℝ)) *
          u ^ k * (1 - u) ^ (d - k) := by
  -- Expand each `u^j = u^j * (u + (1 - u))^(d - j)` via binomial theorem!
  have hexp : ∀ j ∈ Finset.range (d + 1),
      a j * u ^ j =
        ∑ r ∈ Finset.range (d - j + 1),
          a j * ((d - j).choose r : ℝ) * u ^ (j + r) * (1 - u) ^ (d - (j + r)) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (1 : ℝ) = (u + (1 - u)) ^ (d - j) := by rw [add_sub_cancel, one_pow]
    calc a j * u ^ j
        = a j * u ^ j * (u + (1 - u)) ^ (d - j) := by rw [← h1, mul_one]
      _ = a j * u ^ j * ∑ r ∈ Finset.range (d - j + 1),
            u ^ r * (1 - u) ^ (d - j - r) * ((d - j).choose r : ℝ) := by
          rw [add_pow]
      _ = ∑ r ∈ Finset.range (d - j + 1),
            a j * ((d - j).choose r : ℝ) * u ^ (j + r) * (1 - u) ^ (d - (j + r)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add, Nat.sub_sub]
          ring
  rw [Finset.sum_congr rfl hexp]
  -- Reindex `k = j + r` using `Finset.sum_sigma'` or indicator sum over `(j, k) ∈ range(d+1) × range(d+1)`:
  have hL : (∑ j ∈ Finset.range (d + 1),
        ∑ r ∈ Finset.range (d - j + 1),
          a j * ((d - j).choose r : ℝ) * u ^ (j + r) * (1 - u) ^ (d - (j + r))) =
      ∑ j ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (d + 1),
          if j ≤ k then a j * ((d - j).choose (k - j) : ℝ) * u ^ k * (1 - u) ^ (d - k) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => j + r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro r₁ _ r₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k - j, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro r _
      simp
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (d + 1)).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_mul, Finset.sum_mul]

/-- **Division-free Bernstein positivity**: if every scaled Bernstein coefficient
`∑_{j=0}^k a_j * (d - j).choose (k - j)` is `≥ 0`, then `∑_{j=0}^d a_j u^j ≥ 0` for all `u ∈ [0, 1]`. -/
theorem poly_nonneg_of_bernstein_nonneg {d : ℕ} {a : ℕ → ℝ}
    (hB : ∀ k ∈ Finset.range (d + 1),
      0 ≤ ∑ j ∈ Finset.range (k + 1), a j * ((d - j).choose (k - j) : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ ∑ j ∈ Finset.range (d + 1), a j * u ^ j := by
  rw [poly_eq_bernstein_sum d a u]
  refine Finset.sum_nonneg fun k hk => ?_
  exact mul_nonneg (mul_nonneg (hB k hk) (pow_nonneg hu0 k))
    (pow_nonneg (sub_nonneg.mpr hu1) (d - k))

/-! ### 5. Generic Rational Enclosures for `betaStrip` and `γ_R` -/

/-- If `stripS c √t ≤ S_hi` (with `S_hi ≥ 0`) and `1 - 2 / (1 + √(1 + S_hi²)) ≤ b_hi`,
or equivalently `(1 - b_hi) * (1 + √(1 + S_hi²)) ≤ 2`, wait: even simpler without sqrt!
`betaStrip c t ≤ b_hi` (for `0 < b_hi < 1`) iff `1 / √(1 + S²) ≥ (1 - b_hi) / (1 + b_hi)`,
iff `1 + S² ≤ ((1 + b_hi) / (1 - b_hi))²`, iff `S² ≤ 4 * b_hi / (1 - b_hi)²`!!
NO SQUARE ROOT AT ALL! -/
theorem betaStrip_le_of_S_le {c t S_hi b_hi : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht_gt : c ^ 2 < t) (ht_hi : t < 1) (hb0 : 0 ≤ b_hi)
    (hS : stripS c (Real.sqrt t) ≤ S_hi)
    (hchk : S_hi ^ 2 * (1 - b_hi) ^ 2 ≤ 4 * b_hi) :
    betaStrip c t ≤ b_hi := by
  unfold betaStrip
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt ht_gt))]
  set S := stripS c (Real.sqrt t)
  have ht0 : 0 ≤ t := (sq_nonneg c).trans ht_gt.le
  have hρ_lo : c < Real.sqrt t := by
    rw [← Real.sqrt_sq hc0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) ht_gt
  have hρ_hi : Real.sqrt t < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0 ht_hi
  have hS0 : 0 ≤ S := by
    dsimp only [S]; unfold stripS
    have hℓ : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc0).mpr hc1)
    have hy0 : 0 < Real.log (1 / Real.sqrt t) :=
      Real.log_pos ((one_lt_div (hc0.trans hρ_lo)).mpr hρ_hi)
    have hyℓ : Real.log (1 / Real.sqrt t) < Real.log (1 / c) :=
      Real.log_lt_log (one_div_pos.mpr (hc0.trans hρ_lo)) (one_div_lt_one_div_of_lt hc0 hρ_lo)
    have hα0 : 0 < Real.pi * Real.log (1 / Real.sqrt t) / Real.log (1 / c) := by positivity
    have hαpi : Real.pi * Real.log (1 / Real.sqrt t) / Real.log (1 / c) < Real.pi := by
      rw [div_lt_iff₀ hℓ]; exact mul_lt_mul_of_pos_left hyℓ Real.pi_pos
    exact div_nonneg (sinh_nonneg_of_nonneg (by positivity))
      (Real.sin_pos_of_pos_of_lt_pi hα0 hαpi).le
  set σ := (Real.sqrt (1 + S ^ 2))⁻¹
  have hσ_pos : 0 < σ := by positivity
  -- Goal: `(1 - σ) / (1 + σ) ≤ b_hi`, equivalent to `(1 - b_hi) / (1 + b_hi) ≤ σ`.
  have hσ_ge : (1 - b_hi) / (1 + b_hi) ≤ σ := by
    have h1b : 0 < 1 + b_hi := by linarith
    have hden_pos : 0 < Real.sqrt (1 + S ^ 2) := by positivity
    dsimp only [σ]
    rw [← one_div, div_le_div_iff₀ h1b hden_pos, one_mul]
    have hsq : ((1 - b_hi) * Real.sqrt (1 + S ^ 2)) ^ 2 ≤ (1 + b_hi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hS2 : S ^ 2 ≤ S_hi ^ 2 := pow_le_pow_left₀ hS0 hS 2
      have h1 : (1 - b_hi) ^ 2 * S ^ 2 ≤ (1 - b_hi) ^ 2 * S_hi ^ 2 :=
        mul_le_mul_of_nonneg_left hS2 (sq_nonneg _)
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) hsq
  have h1σ : 0 < 1 + σ := by linarith
  have h1b : 0 < 1 + b_hi := by linarith
  change (1 - σ) / (1 + σ) ≤ b_hi
  rw [div_le_iff₀ h1σ]
  have h2 := (div_le_iff₀ h1b).mp hσ_ge
  nlinarith

/-- Terminal linear lower bound on `[R, 1)` for `betaStrip`:
if `α_R = π * log(1/√R) / log(1/c) ≤ α_hi ≤ π/2`, `sin α_R / α_R ≥ s_lo > 0`,
`sinh(π² / (2 * log(1/c))) ≤ sh_hi`, and `K_lo > 0` satisfies
`K_lo ≤ s_lo * (π / (2 * ℓ_hi)) / √(α_hi² + sh_hi²)` (checked square-free!) and
`γ_lo ≤ 2 * K_lo / (1 + K_lo * (1 - R))`, then `∀ t ∈ [R, 1), γ_lo * (1 - t) ≤ 1 - betaStrip c t`! -/
theorem one_sub_betaStrip_ge_linear {c R ℓ_hi α_hi sh_hi K_lo γ_lo : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hRq : c ^ 2 < R) (hR1 : R < 1)
    (hℓ_hi : Real.log (1 / c) ≤ ℓ_hi) (hℓ_pos : 0 < ℓ_hi)
    (hα_hi : Real.pi * Real.log (1 / Real.sqrt R) / Real.log (1 / c) ≤ α_hi)
    (hα_pi2 : α_hi ≤ Real.pi / 2)
    (hsh_hi : Real.sinh (Real.pi ^ 2 / (2 * Real.log (1 / c))) ≤ sh_hi)
    (hK_pos : 0 < K_lo)
    (hK_chk : K_lo ^ 2 * (α_hi ^ 2 + sh_hi ^ 2) * (2 * ℓ_hi) ^ 2 ≤
      ((1 - α_hi ^ 2 / 6) * Real.pi) ^ 2)
    (hα_small : 0 ≤ 1 - α_hi ^ 2 / 6)
    (hγ_chk : γ_lo * (1 + K_lo * (1 - R)) ≤ 2 * K_lo) :
    ∀ t : ℝ, R ≤ t → t < 1 → γ_lo * (1 - t) ≤ 1 - betaStrip c t := by
  intro t hRt ht1
  have ht_gt : c ^ 2 < t := lt_of_lt_of_le hRq hRt
  have ht0 : 0 < t := lt_of_le_of_lt (sq_nonneg c) ht_gt
  have hR0 : 0 < R := lt_of_le_of_lt (sq_nonneg c) hRq
  unfold betaStrip
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt ht_gt))]
  set ℓ := Real.log (1 / c)
  have hℓ0 : 0 < ℓ := Real.log_pos ((one_lt_div hc0).mpr hc1)
  set y := Real.log (1 / Real.sqrt t)
  set α := Real.pi * y / ℓ
  set yR := Real.log (1 / Real.sqrt R)
  set αR := Real.pi * yR / ℓ
  have hρ_lo : c < Real.sqrt t := by
    rw [← Real.sqrt_sq hc0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) ht_gt
  have hρ_hi : Real.sqrt t < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hρR_lo : c < Real.sqrt R := by
    rw [← Real.sqrt_sq hc0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hRq
  have hρR_hi : Real.sqrt R < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hR0.le hR1
  have hy0 : 0 < y := Real.log_pos ((one_lt_div (hc0.trans hρ_lo)).mpr hρ_hi)
  have hyR0 : 0 < yR := Real.log_pos ((one_lt_div (hc0.trans hρR_lo)).mpr hρR_hi)
  have hy_le : y ≤ yR :=
    Real.log_le_log (one_div_pos.mpr (Real.sqrt_pos.mpr ht0))
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hR0) (Real.sqrt_le_sqrt hRt))
  have hα0 : 0 < α := by positivity
  have hαR0 : 0 < αR := by positivity
  have hα_le_αR : α ≤ αR := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le Real.pi_pos.le) hℓ0.le
  have hαR_le_hi : αR ≤ α_hi := hα_hi
  have hα_le_hi : α ≤ α_hi := hα_le_αR.trans hαR_le_hi
  have hα_pi2' : α ≤ Real.pi / 2 := hα_le_hi.trans hα_pi2
  -- Step 1: `y = (1/2) log (1/t) ≥ (1/2) (1 - t)` because `log (1/t) = -log t ≥ 1 - t` (`Real.log_le_sub_one_of_pos`).
  have hy_ge : (1 - t) / 2 ≤ y := by
    have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    have hyeq : y = -(Real.log t) / 2 := by
      dsimp only [y]
      rw [one_div, Real.log_inv, Real.log_sqrt ht0.le]
      ring
    linarith
  -- Step 2: `α ≥ (π / (2 * ℓ_hi)) * (1 - t)`.
  have hα_ge : Real.pi / (2 * ℓ_hi) * (1 - t) ≤ α := by
    dsimp only [α]
    calc Real.pi / (2 * ℓ_hi) * (1 - t)
        = Real.pi * ((1 - t) / 2) / ℓ_hi := by ring
      _ ≤ Real.pi * y / ℓ_hi :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_ge Real.pi_pos.le) hℓ_pos.le
      _ ≤ Real.pi * y / ℓ :=
          div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le hy0.le) hℓ0 hℓ_hi
  -- Step 3: `sin α ≥ (1 - α_hi² / 6) * α` since `sin α ≥ α - α^3/6 = (1 - α²/6) * α ≥ (1 - α_hi²/6) * α`!
  have hsin_ge : (1 - α_hi ^ 2 / 6) * α ≤ Real.sin α := by
    have h1 := sin_ge_sub_cube hα0.le
    have h2 : α ^ 2 ≤ α_hi ^ 2 := pow_le_pow_left₀ hα0.le hα_le_hi 2
    nlinarith
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (lt_of_le_of_lt hα_pi2' (by linarith [Real.pi_pos]))
  -- Step 4: `σ = sin α / √(sin² α + sinh²(π²/(2ℓ))) ≥ K_lo * (1 - t)`.
  set S := stripS c (Real.sqrt t)
  set σ := (Real.sqrt (1 + S ^ 2))⁻¹
  have hsh0 : 0 ≤ Real.sinh (Real.pi ^ 2 / (2 * ℓ)) := sinh_nonneg_of_nonneg (by positivity)
  have hsin_le_α : Real.sin α ≤ α_hi := (Real.sin_le hα0.le).trans hα_le_hi
  have hden_le : Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2 ≤ α_hi ^ 2 + sh_hi ^ 2 :=
    add_le_add (pow_le_pow_left₀ hsin_pos.le hsin_le_α 2) (pow_le_pow_left₀ hsh0 hsh_hi 2)
  have hσ_eq : σ = Real.sin α / Real.sqrt (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) := by
    dsimp only [σ, S]; unfold stripS
    have h1 : 1 + (Real.sinh (Real.pi ^ 2 / (2 * ℓ)) / Real.sin α) ^ 2 =
        (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) / Real.sin α ^ 2 := by
      field_simp [hsin_pos.ne']
    rw [← one_div, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hsin_pos.le]
    field_simp [hsin_pos.ne']
  have hσ_ge : K_lo * (1 - t) ≤ σ := by
    rw [hσ_eq]
    have hden_pos : 0 < Real.sqrt (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) := by
      positivity
    rw [le_div_iff₀ hden_pos]
    have hprod_le : K_lo * (1 - t) * Real.sqrt (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) ≤
        (1 - α_hi ^ 2 / 6) * (Real.pi / (2 * ℓ_hi) * (1 - t)) := by
      have h1t : 0 ≤ 1 - t := by linarith
      have hLHS_nn : 0 ≤ K_lo * (1 - t) * Real.sqrt (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) := by
        positivity
      have hRHS_nn : 0 ≤ (1 - α_hi ^ 2 / 6) * (Real.pi / (2 * ℓ_hi) * (1 - t)) := by positivity
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hRHS_nn ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h2ℓ : (2 * ℓ_hi) ^ 2 > 0 := by positivity
      have hA : K_lo ^ 2 * (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) ≤
          ((1 - α_hi ^ 2 / 6) * (Real.pi / (2 * ℓ_hi))) ^ 2 := by
        have hstep : K_lo ^ 2 * (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2) ≤
            K_lo ^ 2 * (α_hi ^ 2 + sh_hi ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (sq_nonneg K_lo)
        have hstep2 : K_lo ^ 2 * (α_hi ^ 2 + sh_hi ^ 2) ≤
            ((1 - α_hi ^ 2 / 6) * (Real.pi / (2 * ℓ_hi))) ^ 2 := by
          rw [mul_div_assoc', div_pow]
          exact (le_div_iff₀ h2ℓ).mpr hK_chk
        exact hstep.trans hstep2
      calc K_lo ^ 2 * (1 - t) ^ 2 * (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2)
          = (1 - t) ^ 2 * (K_lo ^ 2 * (Real.sin α ^ 2 + Real.sinh (Real.pi ^ 2 / (2 * ℓ)) ^ 2)) := by ring
        _ ≤ (1 - t) ^ 2 * ((1 - α_hi ^ 2 / 6) * (Real.pi / (2 * ℓ_hi))) ^ 2 :=
            mul_le_mul_of_nonneg_left hA (sq_nonneg _)
        _ = ((1 - α_hi ^ 2 / 6) * (Real.pi / (2 * ℓ_hi) * (1 - t))) ^ 2 := by ring
    exact hprod_le.trans ((mul_le_mul_of_nonneg_left hα_ge hα_small).trans hsin_ge)
  -- Step 5: `1 - (1 - σ)/(1 + σ) = 2 * σ / (1 + σ) ≥ 2 * (K_lo*(1-t)) / (1 + K_lo*(1-t)) ≥ γ_lo * (1 - t)`!
  have hσ_pos : 0 < σ := by positivity
  have h1σ : 0 < 1 + σ := by linarith
  have hfrac : 1 - (1 - σ) / (1 + σ) = 2 * σ / (1 + σ) := by field_simp [h1σ.ne']; ring
  change γ_lo * (1 - t) ≤ 1 - (1 - σ) / (1 + σ)
  rw [hfrac, le_div_iff₀ h1σ]
  have h1t_le : 1 - t ≤ 1 - R := by linarith
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have hγ_t : γ_lo * (1 + K_lo * (1 - t)) ≤ 2 * K_lo := by
    by_cases hγ0 : 0 ≤ γ_lo
    · have : γ_lo * (1 + K_lo * (1 - t)) ≤ γ_lo * (1 + K_lo * (1 - R)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hγ0
      exact this.trans hγ_chk
    · push Not at hγ0
      have : γ_lo * (1 + K_lo * (1 - t)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ0.le (by positivity)
      linarith
  have h2 : γ_lo * (1 - t) * (1 + K_lo * (1 - t)) ≤ 2 * (K_lo * (1 - t)) := by
    calc γ_lo * (1 - t) * (1 + K_lo * (1 - t))
        = (1 - t) * (γ_lo * (1 + K_lo * (1 - t))) := by ring
      _ ≤ (1 - t) * (2 * K_lo) := mul_le_mul_of_nonneg_left hγ_t h1t_nn
      _ = 2 * (K_lo * (1 - t)) := by ring
  -- Since `2 * x / (1 + x)` is increasing on `x ≥ 0`, `γ_lo * (1-t) ≤ 2*K_lo*(1-t)/(1+K_lo*(1-t)) ≤ 2*σ/(1+σ)`:
  have hstep1 : γ_lo * (1 - t) ≤ 2 * (K_lo * (1 - t)) / (1 + K_lo * (1 - t)) :=
    (le_div_iff₀ (by positivity)).mpr h2
  have hstep2 : 2 * (K_lo * (1 - t)) / (1 + K_lo * (1 - t)) ≤ 2 * σ / (1 + σ) := by
    rw [div_le_div_iff₀ (by positivity) h1σ]
    have hdiff : 2 * σ * (1 + K_lo * (1 - t)) - 2 * (K_lo * (1 - t)) * (1 + σ) =
        2 * (σ - K_lo * (1 - t)) := by ring
    linarith [hσ_ge, hdiff]
  exact (le_div_iff₀ h1σ).mp (hstep1.trans hstep2)


/-! ### 6. Degree-11 Sine Lower Bound & `sinh` Monotonicity in `exp` -/

/-- Monotonicity of `sinh x = (exp x - (exp x)⁻¹) / 2` in `exp x`:
if `Real.exp x ≤ E` and `0 < E`, then `Real.sinh x ≤ (E - E⁻¹) / 2`. -/
theorem sinh_le_of_exp_le {x E : ℝ} (hE : Real.exp x ≤ E) :
    Real.sinh x ≤ (E - E⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hinv : E⁻¹ ≤ (Real.exp x)⁻¹ := inv_anti₀ hpos hE
  linarith

/-- Degree-11 alternating Taylor polynomial for `sin x`:
`x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800`. -/
noncomputable def sinTaylor11 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
    (fun s => Real.sin s - (s - s ^ 3 / 6)) (by norm_num) (fun t _ => by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
      have h2 := Real.hasDerivAt_cos t
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_ge_sub_cube ht]) hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
    (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (by norm_num) (fun t _ => by
      have h1 := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
      have h2 := Real.hasDerivAt_sin t
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_le_taylor4 ht]) hx
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (by norm_num) (fun t _ => by
      have h1 := Real.hasDerivAt_cos t
      have h2 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_le_taylor5 ht]) hx
  linarith

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
    (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (by norm_num) (fun t _ => by
      have h1 := Real.hasDerivAt_sin t
      have h2 := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_ge_taylor6 ht]) hx
  linarith

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s)
    (fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (by norm_num) (fun t _ => by
      have h1 := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)
      have h2 := Real.hasDerivAt_cos t
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_ge_taylor7 ht]) hx
  linarith

private lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) - Real.sin s)
    (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s) (by norm_num) (fun t _ => by
      have h1 := ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880)
      have h2 := Real.hasDerivAt_sin t
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_le_taylor8 ht]) hx
  linarith

private lemma cos_ge_taylor10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800))
    (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) - Real.sin s) (by norm_num) (fun t _ => by
      have h1 := Real.hasDerivAt_cos t
      have h2 := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_le_taylor9 ht]) hx
  linarith

/-- Degree-11 alternating Taylor lower bound for `Real.sin x` on `x ≥ 0`. -/
theorem sin_ge_taylor11 {x : ℝ} (hx : 0 ≤ x) : sinTaylor11 x ≤ Real.sin x := by
  unfold sinTaylor11
  have h := nonneg_of_hasDerivAt_nonneg
    (fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880 - s ^ 11 / 39916800))
    (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - s ^ 10 / 3628800))
    (by norm_num) (fun t _ => by
      have h1 := Real.hasDerivAt_sin t
      have h2 := (((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800)
      convert h1.sub h2 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_ge_taylor10 ht]) hx
  linarith

/-- Left-half sine lower bound: `0 ≤ a ≤ x ≤ b ≤ π / 2 → sinTaylor11 a ≤ Real.sin x`. -/
theorem sin_ge_taylor11_left {x a b : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hb : b ≤ Real.pi / 2) : sinTaylor11 a ≤ Real.sin x :=
  (sin_ge_taylor11 ha0).trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hxb.trans hb) hax)

/-- Right-half sine lower bound: `π / 2 ≤ a ≤ x ≤ b ≤ π → sinTaylor11 (π - b) ≤ Real.sin x`. -/
theorem sin_ge_taylor11_right {x a b : ℝ} (ha : Real.pi / 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hb : b ≤ Real.pi) : sinTaylor11 (Real.pi - b) ≤ Real.sin x := by
  have h1 : Real.sin (Real.pi - b) ≤ Real.sin (Real.pi - x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_pi_sub x] at h1
  exact (sin_ge_taylor11 (by linarith)).trans h1

/-- Two-sided sine lower bound on `[0, π]`: `min (sinTaylor11 a) (sinTaylor11 (π - b)) ≤ Real.sin x`. -/
theorem sin_ge_taylor11_both {x a b : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hb : b ≤ Real.pi) : min (sinTaylor11 a) (sinTaylor11 (Real.pi - b)) ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · exact (min_le_left _ _).trans (sin_ge_taylor11_left ha0 hax le_rfl hx)
  · push Not at hx
    exact (min_le_right _ _).trans (sin_ge_taylor11_right hx.le le_rfl hxb hb)

end Korenblum68a
