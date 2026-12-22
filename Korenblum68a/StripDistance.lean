/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.CircleShared
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Deriv

/-!
# Covering-Strip Schwarz–Pick Distance and Chord Bound

Clean-room proof of the cross-multiplied chord inequality on the annulus `A(c, 1)`
by lifting `ω : A(c, 1) → cl(D)` to the upper half-plane via `w ↦ exp (I * (ℓ / π) * log w)`
(where `ℓ = log (1 / c)`) and applying the elementary Schwarz lemma on `unitDisk`,
combined with convexity of `sinh` on `[0, ∞)` and Jordan's inequality `t ≤ sin (π t / 2)`.
-/

open Filter Topology
open scoped Real ComplexConjugate

@[expose] public section

namespace Korenblum68a

/-- Strip hyperbolic chord parameter `S_strip(c, ρ) = sinh(π² / (2 log(1/c))) / sin(π log(1/ρ) / log(1/c))`. -/
noncomputable def stripS (c ρ : ℝ) : ℝ :=
  Real.sinh (Real.pi ^ 2 / (2 * Real.log (1 / c))) /
    Real.sin (Real.pi * Real.log (1 / ρ) / Real.log (1 / c))

/-- Strip circle contraction factor `β_strip(c, t) = (1 - σ) / (1 + σ)` where `σ = (√(1 + S_strip(c, √t)²))⁻¹`. -/
noncomputable def betaStrip (c t : ℝ) : ℝ :=
  if t ≤ c ^ 2 then 1
  else
    let S := stripS c (Real.sqrt t)
    let σ := (Real.sqrt (1 + S ^ 2))⁻¹
    (1 - σ) / (1 + σ)

/-- Algebraic identity for disk automorphisms: `‖1 - conj a * b‖² - ‖a - b‖² = (1 - ‖a‖²)(1 - ‖b‖²)`. -/
lemma norm_sq_one_sub_conj_mul_sub (a b : ℂ) :
    ‖1 - conj a * b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  have h1 := Complex.normSq_sub (1 : ℂ) (conj a * b)
  have h2 := Complex.normSq_sub a b
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_one, one_pow, norm_mul, Complex.norm_conj, mul_pow] at h1
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
  have hre : (1 * conj (conj a * b)).re = (a * conj b).re := by
    simp [map_mul]
  rw [hre] at h1
  linarith

/-- Disk automorphism `φ_a(z) = (z - a) / (1 - conj a * z)` maps `unitDisk` into `unitDisk` when `‖a‖ < 1`. -/
lemma norm_mobius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z - a) / (1 - conj a * z)‖ < 1 := by
  have hden_pos : 0 < ‖1 - conj a * z‖ := by
    have h1 : ‖conj a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg z]
    have h2 : 1 - ‖conj a * z‖ ≤ ‖1 - conj a * z‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (conj a * z)
    linarith
  rw [norm_div, div_lt_one hden_pos]
  have hsq : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
    have hid := norm_sq_one_sub_conj_mul_sub a z
    rw [norm_sub_rev a z] at hid
    have ha' : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hz' : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hden_pos.le hsq

/-- Cross-multiplied Schwarz–Pick inequality on `unitDisk` for holomorphic `f : unitDisk → cl(D)`:
`‖f z₁ - f z₂‖² * (1 - ‖z₁‖²)(1 - ‖z₂‖²) ≤ ‖z₁ - z₂‖² * (1 - ‖f z₁‖²)(1 - ‖f z₂‖²)`. -/
theorem schwarz_pick_cross {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    (hfb : ∀ z ∈ unitDisk, ‖f z‖ ≤ 1) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitDisk) (hz₂ : z₂ ∈ unitDisk) :
    ‖f z₁ - f z₂‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) ≤
      ‖z₁ - z₂‖ ^ 2 * ((1 - ‖f z₁‖ ^ 2) * (1 - ‖f z₂‖ ^ 2)) := by
  -- First prove the strict case `∀ z ∈ unitDisk, ‖f z‖ < 1`, then apply to `r • f` as `r → 1⁻`!
  suffices hstrict : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g unitDisk → (∀ z ∈ unitDisk, ‖g z‖ < 1) →
      ‖g z₁ - g z₂‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) ≤
        ‖z₁ - z₂‖ ^ 2 * ((1 - ‖g z₁‖ ^ 2) * (1 - ‖g z₂‖ ^ 2)) by
    have h_r : ∀ r : ℝ, 0 < r → r < 1 →
        ‖((r : ℂ) * f z₁) - ((r : ℂ) * f z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) ≤
          ‖z₁ - z₂‖ ^ 2 * ((1 - ‖(r : ℂ) * f z₁‖ ^ 2) * (1 - ‖(r : ℂ) * f z₂‖ ^ 2)) := by
      intro r hr0 hr1
      refine hstrict (fun z => (r : ℂ) * f z) ((differentiableOn_const _).mul hf) ?_
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      calc r * ‖f z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hfb z hz) hr0.le
        _ < 1 := by linarith
    have hlimL : Tendsto (fun r : ℝ =>
        ‖((r : ℂ) * f z₁) - ((r : ℂ) * f z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)))
        (𝓝[<] 1) (𝓝 (‖f z₁ - f z₂‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)))) := by
      have hc : Continuous (fun r : ℝ =>
          ‖((r : ℂ) * f z₁) - ((r : ℂ) * f z₂)‖ ^ 2 * ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2))) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hlimR : Tendsto (fun r : ℝ =>
        ‖z₁ - z₂‖ ^ 2 * ((1 - ‖(r : ℂ) * f z₁‖ ^ 2) * (1 - ‖(r : ℂ) * f z₂‖ ^ 2)))
        (𝓝[<] 1) (𝓝 (‖z₁ - z₂‖ ^ 2 * ((1 - ‖f z₁‖ ^ 2) * (1 - ‖f z₂‖ ^ 2)))) := by
      have hc : Continuous (fun r : ℝ =>
          ‖z₁ - z₂‖ ^ 2 * ((1 - ‖(r : ℂ) * f z₁‖ ^ 2) * (1 - ‖(r : ℂ) * f z₂‖ ^ 2))) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    exact le_of_tendsto_of_tendsto hlimL hlimR (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact h_r r hr.1 hr.2)
  intro g hg hgb
  have hz₁' : ‖z₁‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz₁
  have hz₂' : ‖z₂‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz₂
  set w₂ := g z₂
  have hw₂ : ‖w₂‖ < 1 := hgb z₂ hz₂
  -- Define `ψ(u) = (g ((u + z₂) / (1 + conj z₂ * u)) - w₂) / (1 - conj w₂ * g ((u + z₂) / (1 + conj z₂ * u)))`!
  let T : ℂ → ℂ := fun u => (u + z₂) / (1 + conj z₂ * u)
  let S : ℂ → ℂ := fun w => (w - w₂) / (1 - conj w₂ * w)
  have hT_mem : ∀ u ∈ unitDisk, T u ∈ unitDisk := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hu
    have hneg : ‖-z₂‖ < 1 := by simpa using hz₂'
    have h := norm_mobius_lt_one hneg hu'
    simp only [unitDisk, Metric.mem_ball, dist_zero_right]
    convert h using 2
    simp [T, sub_neg_eq_add]
  have hT_diff : DifferentiableOn ℂ T unitDisk := by
    intro u hu
    have hu' : ‖u‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hu
    have hden : 1 + conj z₂ * u ≠ 0 := by
      intro h0
      have h1 : ‖conj z₂ * u‖ = 1 := by
        have : conj z₂ * u = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg z₂, norm_nonneg u]
    exact (((differentiableAt_id.add (differentiableAt_const z₂)).div
      ((differentiableAt_const 1).add ((differentiableAt_const (conj z₂)).mul differentiableAt_id))
      hden)).differentiableWithinAt
  have hS_diff : DifferentiableOn ℂ S unitDisk := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hw
    have hden : 1 - conj w₂ * w ≠ 0 := by
      intro h0
      have h1 : ‖conj w₂ * w‖ = 1 := by
        have : conj w₂ * w = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg w₂, norm_nonneg w]
    exact (((differentiableAt_id.sub (differentiableAt_const w₂)).div
      ((differentiableAt_const 1).sub ((differentiableAt_const (conj w₂)).mul differentiableAt_id))
      hden)).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ (S ∘ g ∘ T) unitDisk :=
    hS_diff.comp (hg.comp hT_diff hT_mem) fun u hu => by
      simpa [unitDisk, Metric.mem_ball] using hgb (T u) (hT_mem u hu)
  have hψ_maps : Set.MapsTo (S ∘ g ∘ T) unitDisk unitDisk := fun u hu => by
    simp only [unitDisk, Metric.mem_ball, dist_zero_right, Function.comp_apply]
    exact norm_mobius_lt_one hw₂ (hgb (T u) (hT_mem u hu))
  have hψ0 : (S ∘ g ∘ T) 0 = 0 := by simp [S, T, w₂]
  -- Apply Mathlib's Schwarz Lemma at `u₁ = (z₁ - z₂) / (1 - conj z₂ * z₁) ∈ unitDisk`!
  let u₁ : ℂ := (z₁ - z₂) / (1 - conj z₂ * z₁)
  have hu₁ : u₁ ∈ unitDisk := by
    simp only [unitDisk, Metric.mem_ball, dist_zero_right]
    exact norm_mobius_lt_one hz₂' hz₁'
  have hTu₁ : T u₁ = z₁ := by
    dsimp only [T, u₁]
    have h1 : 1 - conj z₂ * z₁ ≠ 0 := by
      intro h0
      have : ‖conj z₂ * z₁‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, Complex.norm_conj] at this
      nlinarith [norm_nonneg z₂, norm_nonneg z₁]
    have h2 : 1 - ‖z₂‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z₂]
    have h2C : (1 : ℂ) - conj z₂ * z₂ ≠ 0 := by
      have : (1 : ℂ) - conj z₂ * z₂ = ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [this]; exact_mod_cast h2
    have hnum_eq : (z₁ - z₂) / (1 - conj z₂ * z₁) + z₂ =
        (z₁ * (1 - conj z₂ * z₂)) / (1 - conj z₂ * z₁) := by
      rw [div_add' _ _ _ h1]; congr 1; ring
    have hden_eq : 1 + conj z₂ * ((z₁ - z₂) / (1 - conj z₂ * z₁)) =
        (1 - conj z₂ * z₂) / (1 - conj z₂ * z₁) := by
      field_simp [h1]; ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2C]
  have hschw := Complex.norm_le_norm_of_mapsTo_ball (f := S ∘ g ∘ T) (R := 1)
    hψ_diff (hψ_maps.mono_right Metric.ball_subset_closedBall) hψ0
    (mem_ball_zero_iff.mp hu₁)
  simp only [Function.comp_apply, hTu₁] at hschw
  -- Square both sides and cross-multiply via `norm_sq_one_sub_conj_mul_sub`!
  have hsq : ‖(g z₁ - w₂) / (1 - conj w₂ * g z₁)‖ ^ 2 ≤ ‖(z₁ - z₂) / (1 - conj z₂ * z₁)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hschw 2
  rw [norm_div, norm_div, div_pow, div_pow] at hsq
  have hd1 : 0 < ‖1 - conj w₂ * g z₁‖ ^ 2 := by
    have hid := norm_sq_one_sub_conj_mul_sub w₂ (g z₁)
    have h1 : 0 < 1 - ‖w₂‖ ^ 2 := by nlinarith [norm_nonneg w₂]
    have h2 : 0 < 1 - ‖g z₁‖ ^ 2 := by nlinarith [hgb z₁ hz₁, norm_nonneg (g z₁)]
    nlinarith [sq_nonneg ‖w₂ - g z₁‖]
  have hd2 : 0 < ‖1 - conj z₂ * z₁‖ ^ 2 := by
    have hid := norm_sq_one_sub_conj_mul_sub z₂ z₁
    have h1 : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
    have h2 : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
    nlinarith [sq_nonneg ‖z₂ - z₁‖]
  rw [div_le_div_iff₀ hd1 hd2] at hsq
  have hid1 := norm_sq_one_sub_conj_mul_sub w₂ (g z₁)
  have hid2 := norm_sq_one_sub_conj_mul_sub z₂ z₁
  rw [norm_sub_rev w₂ (g z₁)] at hid1
  rw [norm_sub_rev z₂ z₁] at hid2
  nlinarith

/-- Cross-multiplied Schwarz–Pick inequality on the upper half-plane `ℍ = {w : ℂ | 0 < w.im}`:
for holomorphic `h : ℍ → cl(D)` and `w₁, w₂ ∈ ℍ`,
`‖h w₁ - h w₂‖² * (4 * w₁.im * w₂.im) ≤ ‖w₁ - w₂‖² * (1 - ‖h w₁‖²)(1 - ‖h w₂‖²)`. -/
theorem schwarz_pick_uhp {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hhb : ∀ w : ℂ, 0 < w.im → ‖h w‖ ≤ 1)
    {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) :
    ‖h w₁ - h w₂‖ ^ 2 * (4 * w₁.im * w₂.im) ≤
      ‖w₁ - w₂‖ ^ 2 * ((1 - ‖h w₁‖ ^ 2) * (1 - ‖h w₂‖ ^ 2)) := by
  -- Inverse Cayley map `C⁻¹(z) = I * (1 + z) / (1 - z)` maps `unitDisk → ℍ`!
  let invC : ℂ → ℂ := fun z => Complex.I * (1 + z) / (1 - z)
  let C : ℂ → ℂ := fun w => (w - Complex.I) / (w + Complex.I)
  have h_im_invC : ∀ z ∈ unitDisk, 0 < (invC z).im := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have h1z : 1 - z ≠ 0 := by
      intro h0; have : z = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hz'; linarith
    have him : (invC z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
      dsimp only [invC]
      rw [Complex.div_im, Complex.normSq_eq_norm_sq]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
      ring
    rw [him]
    exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr h1z))
  have hinvC_diff : DifferentiableOn ℂ invC unitDisk := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have h1z : 1 - z ≠ 0 := by
      intro h0; have : z = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hz'; linarith
    exact (((differentiableAt_const Complex.I).mul ((differentiableAt_const 1).add differentiableAt_id)).div
      ((differentiableAt_const 1).sub differentiableAt_id) h1z).differentiableWithinAt
  have hC_mem : ∀ w : ℂ, 0 < w.im → C w ∈ unitDisk := by
    intro w hw
    simp only [unitDisk, Metric.mem_ball, dist_zero_right, C]
    have hden_pos : 0 < ‖w + Complex.I‖ := by
      have : ‖w + Complex.I‖ ≥ (w + Complex.I).im := Complex.im_le_norm _
      simp only [Complex.add_im, Complex.I_im] at this; linarith
    rw [norm_div, div_lt_one hden_pos]
    have hsq : ‖w - Complex.I‖ ^ 2 < ‖w + Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hden_pos.le hsq
  have h_invC_C : ∀ w : ℂ, 0 < w.im → invC (C w) = w := by
    intro w hw
    have hden : w + Complex.I ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp at this; linarith
    have h1C : 1 - C w = 2 * Complex.I / (w + Complex.I) := by
      dsimp only [C]; field_simp [hden]; ring
    have h1C_ne : 1 - C w ≠ 0 := by
      rw [h1C]; exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hden
    dsimp only [invC]
    rw [h1C]
    dsimp only [C]
    field_simp [hden, Complex.I_ne_zero]
    ring
  -- Apply `schwarz_pick_cross` to `h ∘ invC` at `z₁ = C w₁, z₂ = C w₂`!
  have hsp := schwarz_pick_cross (f := h ∘ invC)
    (hh.comp hinvC_diff h_im_invC)
    (fun z hz => hhb (invC z) (h_im_invC z hz))
    (hC_mem w₁ hw₁) (hC_mem w₂ hw₂)
  simp only [Function.comp_apply, h_invC_C w₁ hw₁, h_invC_C w₂ hw₂] at hsp
  -- Substitute `1 - ‖C w‖² = 4 * w.im / ‖w + I‖²` and `‖C w₁ - C w₂‖² = 4 * ‖w₁ - w₂‖² / (‖w₁ + I‖² * ‖w₂ + I‖²)`!
  have h1C_norm : ∀ w : ℂ, 0 < w.im → 1 - ‖C w‖ ^ 2 = 4 * w.im / ‖w + Complex.I‖ ^ 2 := by
    intro w hw
    have hden : ‖w + Complex.I‖ ≠ 0 := by
      intro h0; have := Complex.im_le_norm (w + Complex.I); simp [h0] at this; linarith
    dsimp only [C]
    rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden)]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hC_sub : ‖C w₁ - C w₂‖ ^ 2 = 4 * ‖w₁ - w₂‖ ^ 2 / (‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2) := by
    have hd1 : w₁ + Complex.I ≠ 0 := by intro h0; have := congr_arg Complex.im h0; simp at this; linarith
    have hd2 : w₂ + Complex.I ≠ 0 := by intro h0; have := congr_arg Complex.im h0; simp at this; linarith
    have hdiff : C w₁ - C w₂ = (2 * Complex.I * (w₁ - w₂)) / ((w₁ + Complex.I) * (w₂ + Complex.I)) := by
      dsimp only [C]; field_simp [hd1, hd2]; ring
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      h2n, div_pow, mul_pow, mul_pow]
    norm_num
  rw [h1C_norm w₁ hw₁, h1C_norm w₂ hw₂, hC_sub] at hsp
  have hd1_pos : 0 < ‖w₁ + Complex.I‖ ^ 2 := by
    have : 0 < ‖w₁ + Complex.I‖ := by
      have := Complex.im_le_norm (w₁ + Complex.I); simp at this; linarith
    positivity
  have hd2_pos : 0 < ‖w₂ + Complex.I‖ ^ 2 := by
    have : 0 < ‖w₂ + Complex.I‖ := by
      have := Complex.im_le_norm (w₂ + Complex.I); simp at this; linarith
    positivity
  have hmul_pos : 0 < ‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2 := mul_pos hd1_pos hd2_pos
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  have h1 : ‖h w₁ - h w₂‖ ^ 2 * (4 * w₁.im * w₂.im) / (‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2) * 4 ≤
      ‖w₁ - w₂‖ ^ 2 * ((1 - ‖h w₁‖ ^ 2) * (1 - ‖h w₂‖ ^ 2)) / (‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2) * 4 := by
    have hL : ‖h w₁ - h w₂‖ ^ 2 * (4 * w₁.im / ‖w₁ + Complex.I‖ ^ 2 * (4 * w₂.im / ‖w₂ + Complex.I‖ ^ 2)) =
        ‖h w₁ - h w₂‖ ^ 2 * (4 * w₁.im * w₂.im) / (‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2) * 4 := by ring
    have hR : 4 * ‖w₁ - w₂‖ ^ 2 / (‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2) *
        ((1 - ‖h w₁‖ ^ 2) * (1 - ‖h w₂‖ ^ 2)) =
        ‖w₁ - w₂‖ ^ 2 * ((1 - ‖h w₁‖ ^ 2) * (1 - ‖h w₂‖ ^ 2)) / (‖w₁ + Complex.I‖ ^ 2 * ‖w₂ + Complex.I‖ ^ 2) * 4 := by ring
    linarith
  have h2 := le_of_mul_le_mul_right h1 h4_pos
  exact (div_le_div_iff_of_pos_right hmul_pos).mp h2

/-- Convexity inequality for `sinh`: for `κ ≥ 0` and `0 ≤ t ≤ 1`, `sinh (κ * t) ≤ t * sinh κ`. -/
lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma hasDerivAt_sinh_aux (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h : Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 := funext Real.sinh_eq
  rw [h, Real.cosh_eq]
  have h1 := (Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
  simpa [sub_neg_eq_add] using h1.div_const 2

lemma hasDerivAt_cosh_aux (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h : Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 := funext Real.cosh_eq
  rw [h, Real.sinh_eq]
  have h1 := (Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
  simpa [sub_eq_add_neg] using h1.div_const 2

lemma sinh_mul_le_mul_sinh {κ t : ℝ} (hκ : 0 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sinh (κ * t) ≤ t * Real.sinh κ := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
    have hd1 : deriv Real.sinh = Real.cosh := by
      ext y; exact (hasDerivAt_sinh_aux y).deriv
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) Real.continuous_sinh.continuousOn
      (fun x _ => (hasDerivAt_sinh_aux x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [hd1]; exact (hasDerivAt_cosh_aux x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    change 0 ≤ deriv (deriv Real.sinh) x
    rw [hd1, (hasDerivAt_cosh_aux x).deriv]
    exact sinh_nonneg_of_nonneg (interior_subset hx)
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have h := hconv.2 h0mem hκ (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero, mul_comm t κ] at h
  exact h

/-- Elementary chord inequality for `stripS`: for `0 ≤ δ ≤ π`,
`sinh (π * δ / (2 * ℓ)) ≤ sinh (π² / (2 * ℓ)) * sin (δ / 2)`. -/
lemma strip_chord_scalar {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) :
    Real.sinh (Real.pi * δ / (2 * ℓ)) ≤ Real.sinh (Real.pi ^ 2 / (2 * ℓ)) * Real.sin (δ / 2) := by
  set t := δ / Real.pi
  have ht0 : 0 ≤ t := div_nonneg hδ0 Real.pi_pos.le
  have ht1 : t ≤ 1 := (div_le_one Real.pi_pos).mpr hδpi
  have hκ : 0 ≤ Real.pi ^ 2 / (2 * ℓ) := by positivity
  have h1 : Real.sinh (Real.pi * δ / (2 * ℓ)) ≤ t * Real.sinh (Real.pi ^ 2 / (2 * ℓ)) := by
    have heq : Real.pi * δ / (2 * ℓ) = (Real.pi ^ 2 / (2 * ℓ)) * t := by
      dsimp only [t]; field_simp [Real.pi_pos.ne']
    rw [heq]
    exact sinh_mul_le_mul_sinh hκ ht0 ht1
  have h2 : t ≤ Real.sin (δ / 2) := by
    have hj := Real.mul_le_sin (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ Real.pi / 2)
    have : 2 / Real.pi * (δ / 2) = t := by dsimp only [t]; field_simp [Real.pi_pos.ne']
    linarith
  have hsinh_nn : 0 ≤ Real.sinh (Real.pi ^ 2 / (2 * ℓ)) := sinh_nonneg_of_nonneg hκ
  calc Real.sinh (Real.pi * δ / (2 * ℓ))
      ≤ t * Real.sinh (Real.pi ^ 2 / (2 * ℓ)) := h1
    _ ≤ Real.sin (δ / 2) * Real.sinh (Real.pi ^ 2 / (2 * ℓ)) :=
        mul_le_mul_of_nonneg_right h2 hsinh_nn
    _ = Real.sinh (Real.pi ^ 2 / (2 * ℓ)) * Real.sin (δ / 2) := mul_comm _ _

/-- **Main Strip Chord Theorem:** Every holomorphic `ω : annulus c → cl(D)` satisfies the
cross-multiplied chord inequality on `|z| = ρ ∈ (c, 1)` with `S = stripS c ρ`. -/
theorem strip_chord_bound {c ρ : ℝ} (hc0 : 0 < c) (hρ_lo : c < ρ) (hρ_hi : ρ < 1)
    {ω : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (annulus c))
    (hω_norm : ∀ z ∈ annulus c, ‖ω z‖ ≤ 1) (θ φ : ℝ) :
    ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
      ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 ≤
    stripS c ρ ^ 2 * Real.sin ((θ - φ) / 2) ^ 2 *
      (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
      (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) := by
  have hρ0 : 0 < ρ := hc0.trans hρ_lo
  have hc1 : c < 1 := hρ_lo.trans hρ_hi
  set ℓ : ℝ := Real.log (1 / c)
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div hc0).mpr hc1)
  set y : ℝ := Real.log (1 / ρ)
  have hy0 : 0 < y := Real.log_pos ((one_lt_div hρ0).mpr hρ_hi)
  have hyℓ : y < ℓ := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hc0 hρ_lo)
  set α : ℝ := Real.pi * y / ℓ
  have hα0 : 0 < α := by positivity
  have hαpi : α < Real.pi := by
    dsimp only [α]; rw [div_lt_iff₀ hℓ]; exact mul_lt_mul_of_pos_left hyℓ Real.pi_pos
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  -- Reduce `θ - φ` modulo `2π` to `δ ∈ [-π, π]` via `m = round ((θ - φ) / (2π))`!
  set m : ℤ := round ((θ - φ) / (2 * Real.pi))
  set δ : ℝ := (θ - φ) - (m : ℝ) * (2 * Real.pi)
  have hδ_abs : |δ| ≤ Real.pi := by
    have h1 := abs_sub_round ((θ - φ) / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2 : |δ| = |(θ - φ) / (2 * Real.pi) - (m : ℝ)| * (2 * Real.pi) := by
      have hmul : δ = ((θ - φ) / (2 * Real.pi) - (m : ℝ)) * (2 * Real.pi) := by
        dsimp only [δ]; field_simp [h2pi.ne']
      rw [hmul, abs_mul, abs_of_pos h2pi]
    nlinarith [h1, h2, h2pi]
  have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [← Complex.exp_add]
    have h1 : Complex.I * (θ : ℂ) = Complex.I * (φ : ℂ) + Complex.I * (δ : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [δ]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsin_δ : Real.sin ((θ - φ) / 2) ^ 2 = Real.sin (|δ| / 2) ^ 2 := by
    have h1 : (θ - φ) / 2 = δ / 2 + (m : ℝ) * Real.pi := by dsimp only [δ]; ring
    rw [h1, Real.sin_add_int_mul_pi]
    have hneg1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; norm_num
    rcases le_or_gt 0 δ with h | h
    · rw [abs_of_nonneg h, mul_pow, hneg1, one_mul]
    · rw [abs_of_neg h, neg_div, Real.sin_neg, mul_pow, hneg1, one_mul, neg_sq]
  -- Define rotated lift `h : ℍ → cl(D)` by `h(w) = ω (exp(I * φ) * exp(I * (ℓ/π) * log w))`!
  let rot : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by dsimp only [rot]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  let ψ : ℂ → ℂ := fun w => rot * Complex.exp (Complex.I * ((ℓ / Real.pi : ℝ) : ℂ) * Complex.log w)
  have hψ_mem : ∀ w : ℂ, 0 < w.im → ψ w ∈ annulus c := by
    intro w hw
    have harg0 : 0 < Complex.arg w := by
      have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hw; linarith
      have hsin_pos : 0 < Real.sin (Complex.arg w) := by
        rw [Complex.sin_arg]; exact div_pos hw (norm_pos_iff.mpr hw0)
      by_contra hle
      push Not at hle
      have hneg_pi : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
      have hsin_nn : 0 ≤ Real.sin (-Complex.arg w) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hsin_nn
      linarith
    have harg_pi : Complex.arg w < Real.pi := by
      have hle := Complex.arg_le_pi w
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hre_im := Complex.arg_eq_pi_iff.mp heq
        linarith [hre_im.2]
    have hnorm_ψ : ‖ψ w‖ = Real.exp (-(ℓ / Real.pi) * Complex.arg w) := by
      dsimp only [ψ]
      rw [norm_mul, hrot_norm, one_mul, Complex.norm_exp]
      congr 1
      rw [Complex.mul_re, Complex.mul_re]
      simp [Complex.log_re, Complex.log_im]
    have hlo : c < ‖ψ w‖ := by
      rw [hnorm_ψ]
      have hce : c = Real.exp (-ℓ) := by
        dsimp only [ℓ]; rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hc0.ne']
      rw [hce, Real.exp_lt_exp]
      have : (ℓ / Real.pi) * Complex.arg w < (ℓ / Real.pi) * Real.pi :=
        mul_lt_mul_of_pos_left harg_pi (by positivity)
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsimp : (ℓ / Real.pi) * Real.pi = ℓ := div_mul_cancel₀ ℓ hpi_ne
      linarith
    have hhi : ‖ψ w‖ < 1 := by
      rw [hnorm_ψ, Real.exp_lt_one_iff]
      have : 0 < (ℓ / Real.pi) * Complex.arg w := mul_pos (by positivity) harg0
      linarith
    exact ⟨hlo, hhi⟩
  have hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | 0 < w.im} := by
    intro w hw
    have hmem_slit : w ∈ Complex.slitPlane := Or.inr hw.ne'
    have hlog : DifferentiableAt ℂ Complex.log w := Complex.differentiableAt_log hmem_slit
    exact (((differentiableAt_const _).mul hlog).cexp.const_mul rot).differentiableWithinAt
  -- Evaluate at `w₁ = exp (I * α)` and `w₂ = exp ((π * δ / ℓ : ℝ) + I * α)`:
  let w₁ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  let w₂ : ℂ := Complex.exp (((Real.pi * δ / ℓ : ℝ) : ℂ) + Complex.I * (α : ℂ))
  have hw₁_im : w₁.im = Real.sin α := by
    dsimp only [w₁]; rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hw₂_im : w₂.im = Real.exp (Real.pi * δ / ℓ) * Real.sin α := by
    dsimp only [w₂]
    rw [Complex.exp_add, Complex.mul_im, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    ring
  have hw₁_pos : 0 < w₁.im := by rw [hw₁_im]; exact hsin_α
  have hw₂_pos : 0 < w₂.im := by rw [hw₂_im]; exact mul_pos (Real.exp_pos _) hsin_α
  have hψ_w₁ : ψ w₁ = (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    dsimp only [ψ, w₁, rot]
    have hlog1 : Complex.log (Complex.exp (Complex.I * (α : ℂ))) = Complex.I * (α : ℂ) := by
      apply Complex.log_exp
      · simp; linarith [Real.pi_pos]
      · simp; exact hαpi.le
    rw [hlog1]
    have hexp_y : Complex.exp (Complex.I * ((ℓ / Real.pi : ℝ) : ℂ) * (Complex.I * (α : ℂ))) = (ρ : ℂ) := by
      have harg : Complex.I * ((ℓ / Real.pi : ℝ) : ℂ) * (Complex.I * (α : ℂ)) = ((-y : ℝ) : ℂ) := by
        dsimp only [α]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
        push_cast
        calc Complex.I * (↑ℓ / ↑Real.pi) * (Complex.I * (↑Real.pi * ↑y / ↑ℓ))
            = (Complex.I * Complex.I) * ((↑ℓ / ↑Real.pi) * (↑Real.pi * ↑y / ↑ℓ)) := by ring
          _ = -1 * ↑y := by rw [Complex.I_mul_I]; congr 1; field_simp [hpi, hℓC]
          _ = -↑y := by ring
      rw [harg, ← Complex.ofReal_exp]
      congr 1
      dsimp only [y]; rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hρ0.ne']
    rw [hexp_y, mul_comm]
  have hψ_w₂ : ψ w₂ = (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [ψ, w₂]
    have hlog2 : Complex.log (Complex.exp (((Real.pi * δ / ℓ : ℝ) : ℂ) + Complex.I * (α : ℂ))) =
        ((Real.pi * δ / ℓ : ℝ) : ℂ) + Complex.I * (α : ℂ) := by
      apply Complex.log_exp
      · simp; linarith [Real.pi_pos]
      · simp; exact hαpi.le
    rw [hlog2]
    have harg : Complex.I * ((ℓ / Real.pi : ℝ) : ℂ) * (((Real.pi * δ / ℓ : ℝ) : ℂ) + Complex.I * (α : ℂ)) =
        ((-y : ℝ) : ℂ) + Complex.I * (δ : ℂ) := by
      dsimp only [α]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
      push_cast
      calc Complex.I * (↑ℓ / ↑Real.pi) * (↑Real.pi * ↑δ / ↑ℓ + Complex.I * (↑Real.pi * ↑y / ↑ℓ))
          = Complex.I * ((↑ℓ / ↑Real.pi) * (↑Real.pi * ↑δ / ↑ℓ)) +
            (Complex.I * Complex.I) * ((↑ℓ / ↑Real.pi) * (↑Real.pi * ↑y / ↑ℓ)) := by ring
        _ = Complex.I * ↑δ + (-1) * ↑y := by
            rw [Complex.I_mul_I]; congr 2 <;> field_simp [hpi, hℓC]
        _ = -↑y + Complex.I * ↑δ := by ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
    have hρe : Real.exp (-y) = ρ := by
      dsimp only [y]; rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hρ0.ne']
    rw [hρe, hexp_θ]
    dsimp only [rot]; ring
  -- Apply `schwarz_pick_uhp` to `ω ∘ ψ` at `w₂, w₁`!
  have hsp := schwarz_pick_uhp (h := ω ∘ ψ)
    (hω_diff.comp hψ_diff hψ_mem)
    (fun w hw => hω_norm (ψ w) (hψ_mem w hw))
    hw₂_pos hw₁_pos
  simp only [Function.comp_apply, hψ_w₁, hψ_w₂] at hsp
  -- Compute `‖w₂ - w₁‖² / (4 * w₂.im * w₁.im) = sinh(π * |δ| / (2 * ℓ))² / sin(α)²`!
  have hratio : ‖w₂ - w₁‖ ^ 2 / (4 * w₂.im * w₁.im) =
      (Real.sinh (Real.pi * |δ| / (2 * ℓ)) / Real.sin α) ^ 2 := by
    have hdiff_w : w₂ - w₁ = ((Real.exp (Real.pi * δ / ℓ) - 1 : ℝ) : ℂ) * w₁ := by
      dsimp only [w₁, w₂]
      rw [Complex.exp_add, ← Complex.ofReal_exp]; push_cast; ring
    have hw₁_norm : ‖w₁‖ = 1 := by dsimp only [w₁]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
    rw [hdiff_w, norm_mul, hw₁_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hw₁_im, hw₂_im]
    have hexp_pos : 0 < Real.exp (Real.pi * δ / ℓ) := Real.exp_pos _
    have hsin_ne : Real.sin α ≠ 0 := hsin_α.ne'
    have hsinh_abs : Real.sinh (Real.pi * |δ| / (2 * ℓ)) ^ 2 = Real.sinh (Real.pi * δ / (2 * ℓ)) ^ 2 := by
      rcases le_or_gt 0 δ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, neg_div, Real.sinh_neg, neg_sq]
    rw [div_pow, hsinh_abs, Real.sinh_eq]
    have he1 : Real.exp (Real.pi * δ / ℓ) = Real.exp (Real.pi * δ / (2 * ℓ)) * Real.exp (Real.pi * δ / (2 * ℓ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(Real.pi * δ / (2 * ℓ))) = (Real.exp (Real.pi * δ / (2 * ℓ)))⁻¹ := Real.exp_neg _
    have he_ne : Real.exp (Real.pi * δ / (2 * ℓ)) ≠ 0 := (Real.exp_pos _).ne'
    rw [he1, he2]
    field_simp [hsin_ne, he_ne]
    ring
  have h4im : 0 < 4 * w₂.im * w₁.im := by positivity
  have h1 : ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
      ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 ≤
      (Real.sinh (Real.pi * |δ| / (2 * ℓ)) / Real.sin α) ^ 2 *
        ((1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
         (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)) := by
    rw [← hratio, div_mul_eq_mul_div, le_div_iff₀ h4im]
    exact hsp
  have hchord_sc : Real.sinh (Real.pi * |δ| / (2 * ℓ)) / Real.sin α ≤
      stripS c ρ * Real.sin (|δ| / 2) := by
    unfold stripS
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (strip_chord_scalar hℓ (abs_nonneg δ) hδ_abs) hsin_α.le
  have hchord_sq : (Real.sinh (Real.pi * |δ| / (2 * ℓ)) / Real.sin α) ^ 2 ≤
      stripS c ρ ^ 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
    rw [hsin_δ, ← mul_pow]
    exact pow_le_pow_left₀ (div_nonneg (sinh_nonneg_of_nonneg (by positivity)) hsin_α.le) hchord_sc 2
  have hnn_f : 0 ≤ (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
      (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) := by
    have hθm : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ annulus c := by
      have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [annulus, hn, abs_of_pos hρ0, hρ_lo, hρ_hi]
    have hφm : (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ∈ annulus c := by
      have hn : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
      simp [annulus, hn, abs_of_pos hρ0, hρ_lo, hρ_hi]
    have h1 := hω_norm _ hθm
    have h2 := hω_norm _ hφm
    exact mul_nonneg (by nlinarith [norm_nonneg (ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))])
      (by nlinarith [norm_nonneg (ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))])
  calc ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2
      ≤ (Real.sinh (Real.pi * |δ| / (2 * ℓ)) / Real.sin α) ^ 2 *
          ((1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
           (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)) := h1
    _ ≤ (stripS c ρ ^ 2 * Real.sin ((θ - φ) / 2) ^ 2) *
          ((1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
           (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hchord_sq hnn_f
    _ = stripS c ρ ^ 2 * Real.sin ((θ - φ) / 2) ^ 2 *
          (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
          (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) := by ring

/-- **Complete Strip Circle Inequality** for `c² ≤ t < 1` (including endpoint `t = c²` where `β = 1`!). -/
theorem strip_circle_ineq {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht_lo : c ^ 2 ≤ t) (ht_hi : t < 1)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g unitDisk)
    (hdom : ∀ z ∈ annulus c, ‖f z‖ ≤ ‖g z‖) :
    (∑' k : ℕ, coeffX f g k * t ^ k) ≤ betaStrip c t * (∑' k : ℕ, coeffY f g k * t ^ k) := by
  by_cases hteq : t ≤ c ^ 2
  · -- Endpoint `t = c²`: `betaStrip c t = 1`, follows directly from `‖f‖ ≤ ‖g‖` on `|z| = r → c⁺`!
    have ht_val : t = c ^ 2 := le_antisymm hteq ht_lo
    subst ht_val
    unfold betaStrip
    rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h), one_mul]
    -- Use `annular_hardy_kernel_ineq` as `s → ∞`? Even simpler: `circle_parseval` at `r ∈ (c, 1)` + `r → c⁺`!
    -- Wait: at `r = c`, `‖f(r e^{iθ})‖ ≤ ‖g(r e^{iθ})‖` holds by continuity from `r → c⁺`!
    have hdom_c : ∀ θ : ℝ, ‖f ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        ‖g ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
      intro θ
      have hf_c : ContinuousAt (fun r : ℝ => ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) c := by
        have hz : (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]
        exact ((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)).norm).comp
          (f := fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          ((by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).continuousAt)
      have hg_c : ContinuousAt (fun r : ℝ => ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) c := by
        have hz : (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]
        exact ((hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)).norm).comp
          (f := fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          ((by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).continuousAt)
      refine le_of_tendsto_of_tendsto (hf_c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi c)))
        (hg_c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi c))) ?_
      filter_upwards [Ioo_mem_nhdsGT hc1] with r hr
      refine hdom _ ?_
      have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [annulus, hn, abs_of_pos (hc0.trans hr.1), hr.1, hr.2]
    have hPf := circle_parseval hf hc0.le hc1
    have hPg := circle_parseval hg hc0.le hc1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hle_int : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖g ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcf : Continuous fun θ : ℝ => ‖f ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 :=
        (hf.continuousOn.comp_continuous (by fun_prop) fun θ => by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]).norm.pow 2
      have hcg : Continuous fun θ : ℝ => ‖g ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 :=
        (hg.continuousOn.comp_continuous (by fun_prop) fun θ => by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]).norm.pow 2
      exact intervalIntegral.integral_mono_on h2pi.le (hcf.intervalIntegrable 0 (2 * Real.pi))
        (hcg.intervalIntegrable 0 (2 * Real.pi)) fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hdom_c θ) 2
    rw [← hPf.tsum_eq, ← hPg.tsum_eq] at hle_int
    have hsf : Summable (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 * (c ^ 2) ^ k) :=
      hPf.summable.congr fun k => by rw [pow_mul]
    have hsg : Summable (fun k : ℕ => ‖taylorCoeff g k‖ ^ 2 * (c ^ 2) ^ k) :=
      hPg.summable.congr fun k => by rw [pow_mul]
    have hX_sum : Summable (fun k : ℕ => coeffX f g k * (c ^ 2) ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (pow_nonneg (sq_nonneg c) k))
        (fun k => mul_le_mul_of_nonneg_right (coeffX_le_norm_sq f g k) (pow_nonneg (sq_nonneg c) k)) hsf
    have hY_sum : Summable (fun k : ℕ => coeffY f g k * (c ^ 2) ^ k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (pow_nonneg (sq_nonneg c) k))
        (fun k => mul_le_mul_of_nonneg_right (coeffY_le_norm_sq f g k) (pow_nonneg (sq_nonneg c) k)) hsg
    have hsub : (∑' k : ℕ, coeffX f g k * (c ^ 2) ^ k) - (∑' k : ℕ, coeffY f g k * (c ^ 2) ^ k) =
        (∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 * c ^ (2 * k)) - (∑' k : ℕ, ‖taylorCoeff g k‖ ^ 2 * c ^ (2 * k)) := by
      rw [← hX_sum.tsum_sub hY_sum, ← hPf.summable.tsum_sub hPg.summable]
      congr 1; ext k
      rw [pow_mul]
      have := coeffX_sub_coeffY f g k
      linear_combination (c ^ 2) ^ k * this
    linarith
  · -- Interior `c² < t < 1`: apply `circle_estimate_of_chord_bound` with `ρ = √t` and `strip_chord_bound`!
    have ht_gt : c ^ 2 < t := lt_of_not_ge hteq
    have ht0 : 0 ≤ t := (sq_nonneg c).trans ht_lo
    set ρ := Real.sqrt t
    have hρ_sq : ρ ^ 2 = t := Real.sq_sqrt ht0
    have hρ_lo : c < ρ := by
      rw [← Real.sqrt_sq hc0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) ht_gt
    have hρ_hi : ρ < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0 ht_hi
    have hS_nn : 0 ≤ stripS c ρ := by
      unfold stripS
      have hℓ : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc0).mpr hc1)
      have hy0 : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div (hc0.trans hρ_lo)).mpr hρ_hi)
      have hyℓ : Real.log (1 / ρ) < Real.log (1 / c) :=
        Real.log_lt_log (one_div_pos.mpr (hc0.trans hρ_lo)) (one_div_lt_one_div_of_lt hc0 hρ_lo)
      have hα0 : 0 < Real.pi * Real.log (1 / ρ) / Real.log (1 / c) := by positivity
      have hαpi : Real.pi * Real.log (1 / ρ) / Real.log (1 / c) < Real.pi := by
        rw [div_lt_iff₀ hℓ]; exact mul_lt_mul_of_pos_left hyℓ Real.pi_pos
      exact div_nonneg (sinh_nonneg_of_nonneg (by positivity))
        (Real.sin_pos_of_pos_of_lt_pi hα0 hαpi).le
    have hmain := circle_estimate_of_chord_bound hc0 hρ_lo hρ_hi hS_nn hf hg hdom
      (fun ω hωd hωn θ φ => strip_chord_bound hc0 hρ_lo hρ_hi hωd hωn θ φ)
    unfold betaStrip
    rw [ite_eq_right_iff.mpr (fun h => absurd h hteq)]
    simpa only [hρ_sq] using hmain

end Korenblum68a
