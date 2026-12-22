/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.LowSoundness
public import Korenblum68a.KernelIneq
public import Korenblum68a.Sanity

/-!
# Soundness of Bernstein Blocks, Analytic Tails, and Main Theorem (`c = 211 / 400 = 0.5275`)

Proves:
1. Soundness of `checkCover`, `bernsteinAllNonneg6`, `bernsteinAllNonneg8`.
2. Soundness of `checkBlockA` (degree-6 Bernstein blocks covering `[961, 1661040]`).
3. High-degree kernel bound `((k : ℝ) + 2) * nuHat k / tau k ≤ 1 / certScale` for `k ≥ 961`.
4. Soundness of `checkBlockB` (degree-8 Bernstein blocks covering `[961, 1112223]`).
5. Soundness of analytic tails `checkTailA` (`k ≥ 1661041`) and `checkTailB` (`k ≥ 1112224`).
6. Main theorems:
   - `korenblum_admissible_5275 : KorenblumAdmissible (211 / 400)`
   - `korenblum_const_ge_5275 : (211 / 400 : ℝ) ≤ korenblumConst`
-/

open scoped BigOperators ENNReal
open MeasureTheory

@[expose] public section

namespace Korenblum68a

private lemma list_map_mul_const_sum {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private lemma list_map_div_const_sum {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

/-! ### 1. Block Coverage & Degree-6 / Degree-8 Bernstein Soundness -/

theorem checkCover_sound : ∀ (bs : List (Nat × Nat)) (lo hi : Nat),
    checkCover lo hi bs = true →
    ∀ k, lo ≤ k → k ≤ hi → ∃ ab ∈ bs, ab.1 ≤ k ∧ k ≤ ab.2 := by
  intro bs
  induction bs with
  | nil => intro lo hi h; simp [checkCover] at h
  | cons hd tl ih =>
    intro lo hi h k hk1 hk2
    rcases hd with ⟨a, b⟩
    cases tl with
    | nil =>
      unfold checkCover at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨(a, b), by simp, by omega, by omega⟩
    | cons hd2 tl2 =>
      unfold checkCover at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, hab⟩, hrest⟩ := h
      by_cases hkb : k ≤ b
      · exact ⟨(a, b), by simp, by omega, hkb⟩
      · obtain ⟨ab, hab_mem, h1, h2⟩ := ih (b + 1) hi hrest k (by omega) hk2
        exact ⟨ab, by simp [hab_mem], h1, h2⟩

theorem bernsteinAllNonneg6_sound {p0 p1 p2 p3 p4 p5 p6 : Int}
    (h : bernsteinAllNonneg6 p0 p1 p2 p3 p4 p5 p6 = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (p0 : ℝ) + (p1 : ℝ) * u + (p2 : ℝ) * u ^ 2 + (p3 : ℝ) * u ^ 3 +
        (p4 : ℝ) * u ^ 4 + (p5 : ℝ) * u ^ 5 + (p6 : ℝ) * u ^ 6 := by
  unfold bernsteinAllNonneg6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩ := h
  let a : ℕ → ℝ := fun j => match j with
    | 0 => (p0 : ℝ) | 1 => (p1 : ℝ) | 2 => (p2 : ℝ) | 3 => (p3 : ℝ)
    | 4 => (p4 : ℝ) | 5 => (p5 : ℝ) | 6 => (p6 : ℝ) | _ => 0
  have hB : ∀ k ∈ Finset.range 7,
      0 ≤ ∑ j ∈ Finset.range (k + 1), a j * ((6 - j).choose (k - j) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, a] <;>
      norm_num [Nat.choose]
    · exact_mod_cast hb0
    · have : (0 : ℝ) ≤ (6 * p0 + p1 : Int) := by exact_mod_cast hb1
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (15 * p0 + 5 * p1 + p2 : Int) := by exact_mod_cast hb2
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (20 * p0 + 10 * p1 + 4 * p2 + p3 : Int) := by exact_mod_cast hb3
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (15 * p0 + 10 * p1 + 6 * p2 + 3 * p3 + p4 : Int) := by exact_mod_cast hb4
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (6 * p0 + 5 * p1 + 4 * p2 + 3 * p3 + 2 * p4 + p5 : Int) := by exact_mod_cast hb5
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (p0 + p1 + p2 + p3 + p4 + p5 + p6 : Int) := by exact_mod_cast hb6
      push_cast at this; linarith
  have hpoly := poly_nonneg_of_bernstein_nonneg hB hu0 hu1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, pow_zero, mul_one, pow_one, zero_add] at hpoly
  linarith

theorem bernsteinAllNonneg8_sound {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Int}
    (h : bernsteinAllNonneg8 p0 p1 p2 p3 p4 p5 p6 p7 p8 = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (p0 : ℝ) + (p1 : ℝ) * u + (p2 : ℝ) * u ^ 2 + (p3 : ℝ) * u ^ 3 +
        (p4 : ℝ) * u ^ 4 + (p5 : ℝ) * u ^ 5 + (p6 : ℝ) * u ^ 6 +
        (p7 : ℝ) * u ^ 7 + (p8 : ℝ) * u ^ 8 := by
  unfold bernsteinAllNonneg8 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩ := h
  let a : ℕ → ℝ := fun j => match j with
    | 0 => (p0 : ℝ) | 1 => (p1 : ℝ) | 2 => (p2 : ℝ) | 3 => (p3 : ℝ)
    | 4 => (p4 : ℝ) | 5 => (p5 : ℝ) | 6 => (p6 : ℝ) | 7 => (p7 : ℝ)
    | 8 => (p8 : ℝ) | _ => 0
  have hB : ∀ k ∈ Finset.range 9,
      0 ≤ ∑ j ∈ Finset.range (k + 1), a j * ((8 - j).choose (k - j) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, a] <;>
      norm_num [Nat.choose]
    · exact_mod_cast hb0
    · have : (0 : ℝ) ≤ (8 * p0 + p1 : Int) := by exact_mod_cast hb1
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (28 * p0 + 7 * p1 + p2 : Int) := by exact_mod_cast hb2
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (56 * p0 + 21 * p1 + 6 * p2 + p3 : Int) := by exact_mod_cast hb3
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (70 * p0 + 35 * p1 + 15 * p2 + 5 * p3 + p4 : Int) := by exact_mod_cast hb4
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (56 * p0 + 35 * p1 + 20 * p2 + 10 * p3 + 4 * p4 + p5 : Int) := by exact_mod_cast hb5
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (28 * p0 + 21 * p1 + 15 * p2 + 10 * p3 + 6 * p4 + 3 * p5 + p6 : Int) := by exact_mod_cast hb6
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (8 * p0 + 7 * p1 + 6 * p2 + 5 * p3 + 4 * p4 + 3 * p5 + 2 * p6 + p7 : Int) := by exact_mod_cast hb7
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 : Int) := by exact_mod_cast hb8
      push_cast at this; linarith
  have hpoly := poly_nonneg_of_bernstein_nonneg hB hu0 hu1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, pow_zero, mul_one, pow_one, zero_add] at hpoly
  linarith

/-! ### 2. Auxiliary Scaled Taylor-Term Recurrence Bounds -/

private lemma taylor_step_lo {a x : ℝ} {tPrev m r sc : Nat} (hsc : 0 < sc) (hr : 0 < r)
    (ht : (tPrev : ℝ) / (sc : ℝ) ≤ a) (hm : (m : ℝ) / (sc : ℝ) ≤ x) :
    (((tPrev * m) / (r * sc) : Nat) : ℝ) / (sc : ℝ) ≤ a * x / (r : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have ha0 : (0 : ℝ) ≤ (tPrev : ℝ) / (sc : ℝ) := by positivity
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / (sc : ℝ) := by positivity
  calc (((tPrev * m) / (r * sc) : Nat) : ℝ) / (sc : ℝ)
      ≤ (((tPrev * m : Nat) : ℝ) / ((r * sc : Nat) : ℝ)) / (sc : ℝ) :=
        div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hscR.le
    _ = ((tPrev : ℝ) / (sc : ℝ)) * ((m : ℝ) / (sc : ℝ)) / (r : ℝ) := by push_cast; ring
    _ ≤ a * x / (r : ℝ) := div_le_div_of_nonneg_right (mul_le_mul ht hm hm0 (ha0.trans ht)) hrR.le

private lemma taylor_step_hi {a x : ℝ} {tPrev m r sc : Nat} (hsc : 0 < sc) (hr : 0 < r)
    (ha0 : 0 ≤ a) (hx0 : 0 ≤ x)
    (ht : a ≤ (tPrev : ℝ) / (sc : ℝ)) (hm : x ≤ (m : ℝ) / (sc : ℝ)) :
    a * x / (r : ℝ) ≤ ((divCeil (tPrev * m) (r * sc) : Nat) : ℝ) / (sc : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc a * x / (r : ℝ)
      ≤ ((tPrev : ℝ) / (sc : ℝ)) * ((m : ℝ) / (sc : ℝ)) / (r : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul ht hm hx0 (ha0.trans ht)) hrR.le
    _ = (((tPrev * m : Nat) : ℝ) / ((r * sc : Nat) : ℝ)) / (sc : ℝ) := by push_cast; ring
    _ ≤ ((divCeil (tPrev * m) (r * sc) : Nat) : ℝ) / (sc : ℝ) :=
        div_le_div_of_nonneg_right (real_div_le_divCeil _ (Nat.mul_pos hr hsc)) hscR.le

private lemma ratio_div_bounds {sc : Nat} (hsc : 0 < sc) (r : RadAtom) (hr : r ∈ certRadAtoms) :
    let t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    (((r.tNum * certRDen * sc) / (r.tDen * certRNum) : Nat) : ℝ) / (sc : ℝ) ≤ t / RF.toReal ∧
    t / RF.toReal ≤ ((divCeil (r.tNum * certRDen * sc) (r.tDen * certRNum) : Nat) : ℝ) / (sc : ℝ) := by
  have henc := certRadAtoms_enclosures r hr
  have ht_pos : 0 < (r.tNum : ℝ) / (r.tDen : ℝ) :=
    lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
  have hd_pos : 0 < r.tDen := by
    by_contra h0; have : r.tDen = 0 := by omega
    rw [this] at ht_pos; simp at ht_pos
  have hR_eq : RF.toReal = (certRNum : ℝ) / (certRDen : ℝ) := by
    unfold RF certRNum certRDen QFrac.toReal; norm_num
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have hden_pos : 0 < r.tDen * certRNum := Nat.mul_pos hd_pos (by decide)
  have hrew : ((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal =
      (((r.tNum * certRDen * sc : Nat) : ℝ) / ((r.tDen * certRNum : Nat) : ℝ)) / (sc : ℝ) := by
    rw [hR_eq]; push_cast
    have hdR : (r.tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hRN : (certRNum : ℝ) ≠ 0 := by norm_num [certRNum]
    have hRD : (certRDen : ℝ) ≠ 0 := by norm_num [certRDen]
    field_simp [hdR, hRN, hRD, hscR.ne']
  constructor
  · rw [hrew]; exact div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hscR.le
  · rw [hrew]; exact div_le_div_of_nonneg_right (real_div_le_divCeil _ hden_pos) hscR.le

/-! ### 3. Soundness of Degree-6 Bernstein Blocks for `A_k` -/

theorem checkBlockA_sound {a b : Nat} (ha_lt : a < 2 ^ 22)
    (hchk : checkBlockA (a, b) = true) :
    ∀ k, a ≤ k → k ≤ b →
      cert5275.tau k ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k := by
  unfold checkBlockA at hchk
  dsimp only at hchk
  by_cases hba : b < a
  · simp [hba] at hchk
  simp only [hba, ↓reduceIte] at hchk
  intro k hak hkb
  set L := b - a
  set S := certScale
  have hS_nat : 0 < S := by decide
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_nat
  -- Define `u ∈ [0, 1]` with `(k : ℝ) = (a : ℝ) + (L : ℝ) * u`:
  set u : ℝ := if L = 0 then 0 else ((k - a : Nat) : ℝ) / (L : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; split_ifs <;> positivity
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    split_ifs with hL0
    · exact zero_le_one
    · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
      rw [div_le_one hL_pos]
      exact_mod_cast (show k - a ≤ L by omega)
  have hk_eq : (k : ℝ) = (a : ℝ) + (L : ℝ) * u := by
    dsimp only [u]
    split_ifs with hL0
    · have : k = a := by omega
      subst this; simp
    · have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0
      rw [mul_div_cancel₀ _ hL_ne]
      have : k = a + (k - a) := by omega
      conv_lhs => rw [this]
      push_cast; rfl
  have hLu_eq : ((k - a : Nat) : ℝ) = (L : ℝ) * u := by
    have : (k : ℝ) = (a : ℝ) + ((k - a : Nat) : ℝ) := by
      have h1 : k = a + (k - a) := by omega
      conv_lhs => rw [h1]
      push_cast; rfl
    linarith
  -- Fold soundness over `certRadAtoms`:
  set foldStep : (Int × Int × Int × Int × Int × Int) → RadAtom → (Int × Int × Int × Int × Int × Int) :=
    fun (c0, c1, c2, c3, c4, c5) r =>
      let alL_lo := r.aLo * L
      let alL_hi := r.aHi * L
      if 2 * S < alL_hi then (c0, c1, c2, c3, c4, c5)
      else
        let bLo := (r.tNum * certRDen * S) / (r.tDen * certRNum)
        let bHi := divCeil (r.tNum * certRDen * S) (r.tDen * certRNum)
        let (pLo, pHi) := powBounds S bLo bHi a
        if pLo == 0 then (c0, c1, c2, c3, c4, c5)
        else
          let wLo := (r.W * pLo) / S
          let wHi := divCeil (r.W * pHi) S
          let t0Lo := S; let t0Hi := S
          let t1Lo := (t0Lo * alL_lo) / S;       let t1Hi := divCeil (t0Hi * alL_hi) S
          let t2Lo := (t1Lo * alL_lo) / (2 * S); let t2Hi := divCeil (t1Hi * alL_hi) (2 * S)
          let t3Lo := (t2Lo * alL_lo) / (3 * S); let t3Hi := divCeil (t2Hi * alL_hi) (3 * S)
          let t4Lo := (t3Lo * alL_lo) / (4 * S); let t4Hi := divCeil (t3Hi * alL_hi) (4 * S)
          let t5Hi := divCeil (t4Hi * alL_hi) (5 * S)
          (c0 + ((wLo * t0Lo) / S : Nat),
           c1 - (divCeil (wHi * t1Hi) S : Nat),
           c2 + ((wLo * t2Lo) / S : Nat),
           c3 - (divCeil (wHi * t3Hi) S : Nat),
           c4 + ((wLo * t4Lo) / S : Nat),
           c5 - (divCeil (wHi * t5Hi) S : Nat))
  let eval6 : (Int × Int × Int × Int × Int × Int) → ℝ := fun (c0, c1, c2, c3, c4, c5) =>
    ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * u ^ 2 + (c3 : ℝ) * u ^ 3 +
      (c4 : ℝ) * u ^ 4 + (c5 : ℝ) * u ^ 5) / (S : ℝ)
  have hfold_step : ∀ (acc : Int × Int × Int × Int × Int × Int) (r : RadAtom),
      r ∈ certRadAtoms →
      eval6 (foldStep acc r) - eval6 acc ≤
        ((r.W : ℝ) / (S : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k := by
    intro acc r hr
    rcases acc with ⟨c0, c1, c2, c3, c4, c5⟩
    have henc := certRadAtoms_enclosures r hr
    set t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    have ht_pos : 0 < t := lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
    have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
    have htR_pos : 0 < t / RF.toReal := div_pos ht_pos hR_pos
    have hterm_nn : 0 ≤ ((r.W : ℝ) / (S : ℝ)) * (t / RF.toReal) ^ k := by positivity
    dsimp only [foldStep]
    by_cases hskip1 : 2 * S < r.aHi * L
    · simp only [hskip1, ↓reduceIte, sub_self]; exact hterm_nn
    simp only [hskip1, ↓reduceIte]
    set bLo := (r.tNum * certRDen * S) / (r.tDen * certRNum)
    set bHi := divCeil (r.tNum * certRDen * S) (r.tDen * certRNum)
    set pPair := powBounds S bLo bHi a
    by_cases hskip2 : pPair.1 = 0
    · simp only [beq_iff_eq, hskip2, ↓reduceIte, sub_self]; exact hterm_nn
    simp only [beq_iff_eq, hskip2, ↓reduceIte]
    have hrb := ratio_div_bounds hS_nat r hr
    have hpow := powBounds_sound hS_nat ha_lt htR_pos.le hrb.1 hrb.2
    have hwLo : (((r.W * pPair.1) / S : Nat) : ℝ) / (S : ℝ) ≤ ((r.W : ℝ) / (S : ℝ)) * (t / RF.toReal) ^ a :=
      scale_mul_floor_le hS_nat le_rfl hpow.1
    have hwHi : ((r.W : ℝ) / (S : ℝ)) * (t / RF.toReal) ^ a ≤ ((divCeil (r.W * pPair.2) S : Nat) : ℝ) / (S : ℝ) :=
      scale_mul_le_ceil hS_nat (by positivity) (pow_nonneg htR_pos.le a) le_rfl hpow.2
    set α := Real.log (RF.toReal / t)
    have hα_nn : 0 ≤ α := Real.log_nonneg ((one_le_div ht_pos).mpr henc.2.1)
    have hαL_lo : ((r.aLo * L : Nat) : ℝ) / (S : ℝ) ≤ α * (L : ℝ) := by
      have : ((r.aLo * L : Nat) : ℝ) / (S : ℝ) = ((r.aLo : ℝ) / (S : ℝ)) * (L : ℝ) := by push_cast; ring
      rw [this]; exact mul_le_mul_of_nonneg_right henc.2.2.1.1 (Nat.cast_nonneg L)
    have hαL_hi : α * (L : ℝ) ≤ ((r.aHi * L : Nat) : ℝ) / (S : ℝ) := by
      have : ((r.aHi * L : Nat) : ℝ) / (S : ℝ) = ((r.aHi : ℝ) / (S : ℝ)) * (L : ℝ) := by push_cast; ring
      rw [this]; exact mul_le_mul_of_nonneg_right henc.2.2.1.2 (Nat.cast_nonneg L)
    -- Express `(t / R)^k = (t / R)^a * exp (-(α * L * u))`!
    have hexp_eq : (t / RF.toReal) ^ k = (t / RF.toReal) ^ a * Real.exp (-(α * (L : ℝ) * u)) := by
      have hsplit : k = a + (k - a) := by omega
      conv_lhs => rw [hsplit, pow_add]
      congr 1
      have h1 : Real.exp (-(α * (L : ℝ) * u)) = Real.exp (Real.log (t / RF.toReal) * ((k - a : Nat) : ℝ)) := by
        congr 1
        have hlog_inv : -α = Real.log (t / RF.toReal) := by
          dsimp only [α]; rw [← Real.log_inv, inv_div]
        rw [mul_assoc, ← hLu_eq, ← hlog_inv]; ring
      rw [h1, Real.exp_mul, Real.exp_log htR_pos, Real.rpow_natCast]
    -- Apply `exp_neg_ge_taylor5`:
    have htay := exp_neg_ge_taylor5 (x := α * (L : ℝ) * u) (by positivity)
    -- Bound each Taylor term `t0..t5` via `taylor_step_lo` / `taylor_step_hi`:
    set alL_lo := r.aLo * L; set alL_hi := r.aHi * L
    set t1Lo := (S * alL_lo) / S;        set t1Hi := divCeil (S * alL_hi) S
    set t2Lo := (t1Lo * alL_lo) / (2*S); set t2Hi := divCeil (t1Hi * alL_hi) (2*S)
    set t3Lo := (t2Lo * alL_lo) / (3*S); set t3Hi := divCeil (t2Hi * alL_hi) (3*S)
    set t4Lo := (t3Lo * alL_lo) / (4*S); set t4Hi := divCeil (t3Hi * alL_hi) (4*S)
    set t5Hi := divCeil (t4Hi * alL_hi) (5*S)
    have ht0_eq : (S : ℝ) / (S : ℝ) = 1 := div_self hS_pos.ne'
    have ht1_lo : (t1Lo : ℝ) / (S : ℝ) ≤ α * (L : ℝ) := by
      simpa [t1Lo, one_mul, div_one] using taylor_step_lo hS_nat Nat.zero_lt_one ht0_eq.le hαL_lo
    have ht1_hi : α * (L : ℝ) ≤ (t1Hi : ℝ) / (S : ℝ) := by
      simpa [t1Hi, one_mul, div_one] using taylor_step_hi hS_nat Nat.zero_lt_one zero_le_one (by positivity) ht0_eq.ge hαL_hi
    have ht2_lo : (t2Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 2 / 2 := by
      have h := taylor_step_lo hS_nat (by norm_num : 0 < 2) ht1_lo hαL_lo
      simpa [t2Lo, sq] using h
    have ht2_hi : (α * (L : ℝ)) ^ 2 / 2 ≤ (t2Hi : ℝ) / (S : ℝ) := by
      have h := taylor_step_hi hS_nat (by norm_num : 0 < 2) (by positivity) (by positivity) ht1_hi hαL_hi
      simpa [t2Hi, sq] using h
    have ht3_lo : (t3Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 3 / 6 := by
      have h := taylor_step_lo hS_nat (by norm_num : 0 < 3) ht2_lo hαL_lo
      convert h using 1; ring
    have ht3_hi : (α * (L : ℝ)) ^ 3 / 6 ≤ (t3Hi : ℝ) / (S : ℝ) := by
      have h := taylor_step_hi hS_nat (by norm_num : 0 < 3) (by positivity) (by positivity) ht2_hi hαL_hi
      convert h using 1; ring
    have ht4_lo : (t4Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 4 / 24 := by
      have h := taylor_step_lo hS_nat (by norm_num : 0 < 4) ht3_lo hαL_lo
      convert h using 1; ring
    have ht4_hi : (α * (L : ℝ)) ^ 4 / 24 ≤ (t4Hi : ℝ) / (S : ℝ) := by
      have h := taylor_step_hi hS_nat (by norm_num : 0 < 4) (by positivity) (by positivity) ht3_hi hαL_hi
      convert h using 1; ring
    have ht5_hi : (α * (L : ℝ)) ^ 5 / 120 ≤ (t5Hi : ℝ) / (S : ℝ) := by
      have h := taylor_step_hi hS_nat (by norm_num : 0 < 5) (by positivity) (by positivity) ht4_hi hαL_hi
      convert h using 1; ring
    set wLo := (r.W * pPair.1) / S
    set wHi := divCeil (r.W * pPair.2) S
    set wa : ℝ := ((r.W : ℝ) / (S : ℝ)) * (t / RF.toReal) ^ a
    have hwa_nn : 0 ≤ wa := by positivity
    have h0 := scale_mul_floor_le hS_nat hwLo ht0_eq.le
    have h1 := scale_mul_le_ceil hS_nat hwa_nn (by positivity) hwHi ht1_hi
    have h2 := scale_mul_floor_le hS_nat hwLo ht2_lo
    have h3 := scale_mul_le_ceil hS_nat hwa_nn (by positivity) hwHi ht3_hi
    have h4 := scale_mul_floor_le hS_nat hwLo ht4_lo
    have h5 := scale_mul_le_ceil hS_nat hwa_nn (by positivity) hwHi ht5_hi
    have hdiff : eval6 (c0 + ((wLo * S) / S : Nat), c1 - (divCeil (wHi * t1Hi) S : Nat),
        c2 + ((wLo * t2Lo) / S : Nat), c3 - (divCeil (wHi * t3Hi) S : Nat),
        c4 + ((wLo * t4Lo) / S : Nat), c5 - (divCeil (wHi * t5Hi) S : Nat)) - eval6 (c0, c1, c2, c3, c4, c5) =
        (((wLo * S) / S : Nat) : ℝ) / (S : ℝ) -
        ((divCeil (wHi * t1Hi) S : Nat) : ℝ) / (S : ℝ) * u +
        (((wLo * t2Lo) / S : Nat) : ℝ) / (S : ℝ) * u ^ 2 -
        ((divCeil (wHi * t3Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 3 +
        (((wLo * t4Lo) / S : Nat) : ℝ) / (S : ℝ) * u ^ 4 -
        ((divCeil (wHi * t5Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 5 := by
      dsimp only [eval6]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
      ring
    rw [hdiff, hexp_eq]
    have hwa_tay : wa * (1 - α * (L : ℝ) * u + (α * (L : ℝ) * u) ^ 2 / 2 -
        (α * (L : ℝ) * u) ^ 3 / 6 + (α * (L : ℝ) * u) ^ 4 / 24 - (α * (L : ℝ) * u) ^ 5 / 120) ≤
        wa * Real.exp (-(α * (L : ℝ) * u)) :=
      mul_le_mul_of_nonneg_left htay hwa_nn
    have h0' : (((wLo * S) / S : Nat) : ℝ) / (S : ℝ) ≤ wa * 1 := h0
    have h1' : wa * (α * (L : ℝ)) * u ≤ ((divCeil (wHi * t1Hi) S : Nat) : ℝ) / (S : ℝ) * u :=
      mul_le_mul_of_nonneg_right h1 hu0
    have h2' : (((wLo * t2Lo) / S : Nat) : ℝ) / (S : ℝ) * u ^ 2 ≤ wa * ((α * (L : ℝ)) ^ 2 / 2) * u ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hu0 2)
    have h3' : wa * ((α * (L : ℝ)) ^ 3 / 6) * u ^ 3 ≤ ((divCeil (wHi * t3Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 3 :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg hu0 3)
    have h4' : (((wLo * t4Lo) / S : Nat) : ℝ) / (S : ℝ) * u ^ 4 ≤ wa * ((α * (L : ℝ)) ^ 4 / 24) * u ^ 4 :=
      mul_le_mul_of_nonneg_right h4 (pow_nonneg hu0 4)
    have h5' : wa * ((α * (L : ℝ)) ^ 5 / 120) * u ^ 5 ≤ ((divCeil (wHi * t5Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 5 :=
      mul_le_mul_of_nonneg_right h5 (pow_nonneg hu0 5)
    have hpoly_eq : wa * (1 - α * (L : ℝ) * u + (α * (L : ℝ) * u) ^ 2 / 2 -
        (α * (L : ℝ) * u) ^ 3 / 6 + (α * (L : ℝ) * u) ^ 4 / 24 - (α * (L : ℝ) * u) ^ 5 / 120) =
        wa * 1 - wa * (α * (L : ℝ)) * u + wa * ((α * (L : ℝ)) ^ 2 / 2) * u ^ 2 -
        wa * ((α * (L : ℝ)) ^ 3 / 6) * u ^ 3 + wa * ((α * (L : ℝ)) ^ 4 / 24) * u ^ 4 -
        wa * ((α * (L : ℝ)) ^ 5 / 120) * u ^ 5 := by ring
    rw [← mul_assoc]
    change _ ≤ wa * Real.exp (-(α * (L : ℝ) * u))
    linarith
  -- Induct `foldl` over `certRadAtoms`:
  have hfold_list : ∀ (rs : List RadAtom), (∀ r ∈ rs, r ∈ certRadAtoms) →
      ∀ acc, eval6 (rs.foldl foldStep acc) - eval6 acc ≤
        (rs.map fun r => ((r.W : ℝ) / (S : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum := by
    intro rs
    induction rs with
    | nil => intro _ acc; simp
    | cons hd tl ih =>
      intro hrs acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := hfold_step acc hd (hrs hd (by simp))
      have h2 := ih (fun r hr => hrs r (by simp [hr])) (foldStep acc hd)
      linarith
  set res := certRadAtoms.foldl foldStep (0, 0, 0, 0, 0, 0)
  have hsum_le : eval6 res ≤
      (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum := by
    have h := hfold_list certRadAtoms (fun _ hr => hr) (0, 0, 0, 0, 0, 0)
    have h0 : eval6 (0, 0, 0, 0, 0, 0) = 0 := by dsimp only [eval6]; simp
    linarith
  -- Apply `bernsteinAllNonneg6_sound` to `hchk`:
  have hbern := bernsteinAllNonneg6_sound hchk hu0 hu1
  have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
  have hRDen_pos : (0 : ℝ) < (certRDen : ℝ) := by norm_num [certRDen]
  have hRNum_pos : (0 : ℝ) < (certRNum : ℝ) := by norm_num [certRNum]
  have hR_eq : RF.toReal = (certRNum : ℝ) / (certRDen : ℝ) := by
    unfold RF certRNum certRDen QFrac.toReal; norm_num
  have h1le : 1 ≤ ((k : ℝ) + 1) / RF.toReal * eval6 res := by
    have hden_pos : (0 : ℝ) < (certRNum : ℝ) * (S : ℝ) := mul_pos hRNum_pos hS_pos
    have hdiv := div_le_div_of_nonneg_right hbern hden_pos.le
    rw [zero_div] at hdiv
    have halg : ((((((a + 1) * certRDen : Nat) : Int) * res.1 - ((certRNum * S : Nat) : Int) : Int) : ℝ) +
        ((((a + 1) * certRDen : Nat) : Int) * res.2.1 + ((L * certRDen : Nat) : Int) * res.1 : Int) * u +
        ((((a + 1) * certRDen : Nat) : Int) * res.2.2.1 + ((L * certRDen : Nat) : Int) * res.2.1 : Int) * u ^ 2 +
        ((((a + 1) * certRDen : Nat) : Int) * res.2.2.2.1 + ((L * certRDen : Nat) : Int) * res.2.2.1 : Int) * u ^ 3 +
        ((((a + 1) * certRDen : Nat) : Int) * res.2.2.2.2.1 + ((L * certRDen : Nat) : Int) * res.2.2.2.1 : Int) * u ^ 4 +
        ((((a + 1) * certRDen : Nat) : Int) * res.2.2.2.2.2 + ((L * certRDen : Nat) : Int) * res.2.2.2.2.1 : Int) * u ^ 5 +
        (((L * certRDen : Nat) : Int) * res.2.2.2.2.2 : Int) * u ^ 6) / ((certRNum : ℝ) * (S : ℝ)) =
        ((k : ℝ) + 1) / RF.toReal * eval6 res - 1 := by
      rw [hk_eq, hR_eq]; dsimp only [eval6]; push_cast
      field_simp [hRNum_pos.ne', hRDen_pos.ne', hS_pos.ne']; ring
    linarith
  -- Multiply by `tau k = R^{k+1} / (k + 1)` and add `0 ≤ nuHat k`:
  have hsum_div : (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum =
      (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) / RF.toReal ^ k := by
    rw [cert5275_radSum_eq_list k]
    have hmul : ∀ l : List RadAtom,
        (l.map fun r => ((r.W : ℝ) / (S : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum =
        (l.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k).sum / RF.toReal ^ k := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, add_div, ih]
        congr 1
        rw [div_pow ((hd.tNum : ℝ) / (hd.tDen : ℝ)) RF.toReal, mul_div_assoc]
    exact hmul certRadAtoms
  have h1le2 : 1 ≤ ((k : ℝ) + 1) / RF.toReal *
      ((∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) / RF.toReal ^ k) := by
    rw [← hsum_div]; exact h1le.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have htau_le : cert5275.tau k ≤ ∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k := by
    unfold HybridCert.tau cert5275; dsimp only
    have hRk_pos : 0 < RF.toReal ^ (k + 1) := pow_pos hR_pos (k + 1)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hk1_pos]
    have h2 := mul_le_mul_of_nonneg_right h1le2 hRk_pos.le
    rw [one_mul] at h2
    have hrhs : ((k : ℝ) + 1) / RF.toReal *
        ((∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) / RF.toReal ^ k) * RF.toReal ^ (k + 1) =
        (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) * ((k : ℝ) + 1) := by
      rw [pow_succ]; field_simp [hR_pos.ne', (pow_pos hR_pos k).ne']
    rw [hrhs] at h2
    exact h2
  have hnu_nn : 0 ≤ cert5275.nuHat k := by
    unfold HybridCert.nuHat
    exact Finset.sum_nonneg fun j _ => mul_nonneg (cert5275.hvKern j)
      (kernelWeight_nonneg (sq_nonneg _) (cert5275.hsKern j) k)
  linarith

/-! ### 4. High-Degree `nuHat` Bound (`k ≥ 961`) -/

theorem nuHat_high_bound {k : Nat} (hk : certKd + 1 ≤ k) :
    ((k : ℝ) + 2) * cert5275.nuHat k / cert5275.tau k ≤ 1 / (certScale : ℝ) := by
  set q := cF.toReal ^ 2
  set R := RF.toReal
  set S := certScale
  have hq0 : 0 < q := by dsimp only [q]; unfold cF QFrac.toReal; norm_num
  have hq1 : q < 1 := by dsimp only [q]; unfold cF QFrac.toReal; norm_num
  have hR0 : 0 < R := by dsimp only [R]; unfold RF QFrac.toReal; norm_num
  have hR1 : R < 1 := by dsimp only [R]; unfold RF QFrac.toReal; norm_num
  have h5 : (1 + q) / q ≤ 5 := by dsimp only [q]; unfold cF QFrac.toReal; norm_num
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; norm_num [certScale]
  -- Step 1: Every kernel atom satisfies `kernelWeight q s_j k ≤ 5 * q^{k - certMMax}`.
  have hkw_le : ∀ ka ∈ certKernAtoms,
      kernAtomTerm k ka ≤ ((ka.V : ℝ) / (S : ℝ)) * (5 * q ^ (k - certMMax)) := by
    intro ka hka
    obtain ⟨_, hm_le, _, hq_lt_c, _, hc0⟩ := checkKernAtom_props (certKernAtoms_all_valid ka hka)
    have hq_lt_c' : q < (ka.cNum : ℝ) / (ka.cDen : ℝ) := by
      have : q = qF.toReal := by dsimp only [q]; unfold cF qF QFrac.toReal; norm_num
      rwa [this]
    have hmk : ka.m ≤ k := by unfold certMMax at hm_le; unfold certKd at hk; omega
    have hle_m : k - certMMax ≤ k - ka.m := by omega
    unfold kernAtomTerm kernelWeight
    set c := (ka.cNum : ℝ) / (ka.cDen : ℝ)
    have hqm_pos : 0 < q ^ ka.m := pow_pos hq0 ka.m
    have hsplit : q ^ k = q ^ ka.m * q ^ (k - ka.m) := by rw [← pow_add, Nat.add_sub_of_le hmk]
    have hden : c * q ^ ka.m ≤ q ^ k + c * q ^ ka.m := le_add_of_nonneg_left (pow_nonneg hq0.le k)
    have hnum : 1 + c * q ^ ka.m ≤ 1 + c := by
      have hm1 : c * q ^ ka.m ≤ c := mul_le_of_le_one_right hc0.le (pow_le_one₀ hq0.le hq1.le)
      linarith
    have h1c : (1 + c) / c ≤ 5 := by
      have : (1 + c) / c ≤ (1 + q) / q := by rw [div_le_div_iff₀ hc0 hq0]; linarith
      exact this.trans h5
    have hkw : (1 + c * q ^ ka.m) * q ^ k / (q ^ k + c * q ^ ka.m) ≤ 5 * q ^ (k - certMMax) := by
      calc (1 + c * q ^ ka.m) * q ^ k / (q ^ k + c * q ^ ka.m)
          ≤ (1 + c * q ^ ka.m) * q ^ k / (c * q ^ ka.m) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 hqm_pos) hden
        _ = ((1 + c * q ^ ka.m) / c) * q ^ (k - ka.m) := by rw [hsplit]; field_simp [hc0.ne', hqm_pos.ne']
        _ ≤ ((1 + c) / c) * q ^ (k - certMMax) :=
            mul_le_mul (div_le_div_of_nonneg_right hnum hc0.le)
              (pow_le_pow_of_le_one hq0.le hq1.le hle_m) (pow_nonneg hq0.le _) (by positivity)
        _ ≤ 5 * q ^ (k - certMMax) := mul_le_mul_of_nonneg_right h1c (pow_nonneg hq0.le _)
    exact mul_le_mul_of_nonneg_left hkw (by positivity)
  -- Sum over `certKernAtoms` and match `Vtot = certKernChunks.foldl (fun acc ch => acc + ch.vSum) 0`:
  set Vtot := certKernChunks.foldl (fun acc ch => acc + ch.vSum) 0
  have hVtot_eq : (Vtot : ℝ) = (certKernAtoms.map fun ka => (ka.V : ℝ)).sum := by
    have hfold : ∀ chs : List KernChunk, (∀ ch ∈ chs, checkKernChunk ch = true) →
        ∀ acc : Nat, ((chs.foldl (fun a ch => a + ch.vSum) acc : Nat) : ℝ) =
          (acc : ℝ) + ((chs.flatMap fun ch => ch.atoms).map fun ka => (ka.V : ℝ)).sum := by
      intro chs
      induction chs with
      | nil => intro _ acc; simp
      | cons ch tl ih =>
        intro hchs acc
        have hch := hchs ch (by simp)
        unfold checkKernChunk at hch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
        have hsum_ch : (ch.vSum : ℝ) = (ch.atoms.map fun ka => (ka.V : ℝ)).sum := by
          rw [← hch.1]
          have hfl : ∀ l : List KernAtom, ∀ a : Nat,
              ((l.foldl (fun x ka => x + ka.V) a : Nat) : ℝ) = (a : ℝ) + (l.map fun ka => (ka.V : ℝ)).sum := by
            intro l; induction l with
            | nil => intro a; simp
            | cons h t iht =>
              intro a
              simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              rw [iht (a + h.V)]
              push_cast; ring
          simpa using hfl ch.atoms 0
        simp only [List.foldl_cons, List.flatMap_cons, List.map_append, List.sum_append]
        rw [ih (fun c hc => hchs c (by simp [hc])) (acc + ch.vSum)]
        push_cast; rw [hsum_ch]; ring
    simpa [Vtot, certKernAtoms] using hfold certKernChunks (List.all_eq_true.mp certKernChunks_valid) 0
  have hnu_le : cert5275.nuHat k ≤ 5 * ((Vtot : ℝ) / (S : ℝ)) * q ^ (k - certMMax) := by
    have h1 : cert5275.nuHat k = (certKernAtoms.map (kernAtomTerm k)).sum := by
      unfold HybridCert.nuHat cert5275; dsimp only
      exact fin_sum_eq_list_map_sum certKernAtoms (kernAtomTerm k)
    rw [h1]
    have h2 : (certKernAtoms.map (kernAtomTerm k)).sum ≤
        (certKernAtoms.map fun ka => ((ka.V : ℝ) / (S : ℝ)) * (5 * q ^ (k - certMMax))).sum :=
      List.sum_le_sum fun ka hka => hkw_le ka hka
    have h3 : (certKernAtoms.map fun ka => ((ka.V : ℝ) / (S : ℝ)) * (5 * q ^ (k - certMMax))).sum =
        5 * ((Vtot : ℝ) / (S : ℝ)) * q ^ (k - certMMax) := by
      have hrew : (certKernAtoms.map fun ka => ((ka.V : ℝ) / (S : ℝ)) * (5 * q ^ (k - certMMax))).sum =
          (certKernAtoms.map fun ka => (ka.V : ℝ) * ((5 * q ^ (k - certMMax)) / (S : ℝ))).sum :=
        congrArg List.sum (List.map_congr_left fun ka _ => by ring)
      rw [hrew, list_map_mul_const_sum, ← hVtot_eq]; ring
    linarith
  -- Step 2: `f(m) = (m + 2) * (m + 1) * q^{m - mMax} / R^{m + 1}` is decreasing for `m ≥ certKd + 1`:
  have hmono : ∀ n : Nat,
      let m := certKd + 1 + n
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * q ^ (m - certMMax) / R ^ (m + 1) ≤
      ((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * q ^ (certKd + 1 - certMMax) / R ^ (certKd + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      set m := certKd + 1 + r
      have hstep : (((m + 1 : Nat) : ℝ) + 2) * (((m + 1 : Nat) : ℝ) + 1) * q ^ (m + 1 - certMMax) / R ^ (m + 2) ≤
          ((m : ℝ) + 2) * ((m : ℝ) + 1) * q ^ (m - certMMax) / R ^ (m + 1) := by
        have hsub : m + 1 - certMMax = (m - certMMax) + 1 := by dsimp only [m]; unfold certKd certMMax; omega
        rw [hsub, pow_succ q, pow_succ R (m + 1)]
        have hratio : (((m + 1 : Nat) : ℝ) + 2) * q ≤ ((m : ℝ) + 1) * R := by
          have hm_ge : (961 : ℝ) ≤ (m : ℝ) := by
            dsimp only [m]; unfold certKd; exact_mod_cast (show 961 ≤ 960 + 1 + r by omega)
          have hqR_val : q ≤ (28 / 100 : ℝ) * R := by dsimp only [q, R]; unfold cF RF QFrac.toReal; norm_num
          have hR_nn : 0 ≤ R := hR0.le
          have hm1_nn : (0 : ℝ) ≤ ((m + 1 : Nat) : ℝ) + 2 := by positivity
          have h1 : (((m + 1 : Nat) : ℝ) + 2) * q ≤ (((m + 1 : Nat) : ℝ) + 2) * ((28 / 100 : ℝ) * R) :=
            mul_le_mul_of_nonneg_left hqR_val hm1_nn
          have h2 : (((m + 1 : Nat) : ℝ) + 2) * (28 / 100 : ℝ) ≤ (m : ℝ) + 1 := by
            push_cast; linarith
          calc (((m + 1 : Nat) : ℝ) + 2) * q
              ≤ (((m + 1 : Nat) : ℝ) + 2) * ((28 / 100 : ℝ) * R) := h1
            _ = ((((m + 1 : Nat) : ℝ) + 2) * (28 / 100 : ℝ)) * R := by ring
            _ ≤ ((m : ℝ) + 1) * R := mul_le_mul_of_nonneg_right h2 hR_nn
        have hRm_pos : 0 < R ^ (m + 1) := pow_pos hR0 (m + 1)
        rw [div_le_div_iff₀ (mul_pos hRm_pos hR0) hRm_pos]
        have hfac : (((m + 1 : Nat) : ℝ) + 2) * (((m + 1 : Nat) : ℝ) + 1) * (q ^ (m - certMMax) * q) * R ^ (m + 1) =
            ((((m + 1 : Nat) : ℝ) + 2) * q) * ((((m : ℝ) + 2) * q ^ (m - certMMax)) * R ^ (m + 1)) := by
          push_cast; ring
        have hfac2 : ((m : ℝ) + 2) * ((m : ℝ) + 1) * q ^ (m - certMMax) * (R ^ (m + 1) * R) =
            (((m : ℝ) + 1) * R) * ((((m : ℝ) + 2) * q ^ (m - certMMax)) * R ^ (m + 1)) := by ring
        rw [hfac, hfac2]
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
      dsimp only at ih ⊢
      have heq1 : certKd + 1 + (r + 1) = m + 1 := by dsimp only [m]; omega
      have heq2 : m + 1 + 1 = m + 2 := by omega
      rw [heq1, heq2]; exact hstep.trans ih
  have hk_dec := hmono (k - (certKd + 1))
  have hk_eq : certKd + 1 + (k - (certKd + 1)) = k := Nat.add_sub_of_le hk
  rw [hk_eq] at hk_dec
  -- Step 3: Discharge base case at `certKd + 1` using `certNuHigh_ok`:
  have hchk := certNuHigh_ok
  unfold checkNuHighBound at hchk
  rw [decide_eq_true_eq] at hchk
  set S150 := (2 : Nat) ^ 150
  have hS150_nat : 0 < S150 := by decide
  have hS150_pos : (0 : ℝ) < (S150 : ℝ) := Nat.cast_pos.mpr hS150_nat
  have hS_nat : 0 < S := by decide
  have hqLo : (((certQNum * S150) / certQDen : Nat) : ℝ) / (S150 : ℝ) ≤ q := by
    dsimp only [q]; rw [q_eq_c_sq]
    calc (((certQNum * S150) / certQDen : Nat) : ℝ) / (S150 : ℝ)
        ≤ (((certQNum * S150 : Nat) : ℝ) / (certQDen : ℝ)) / (S150 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS150_pos.le
      _ = (certQNum : ℝ) / (certQDen : ℝ) := by push_cast; field_simp [hS150_pos.ne']
  have hqHi : q ≤ ((divCeil (certQNum * S150) certQDen : Nat) : ℝ) / (S150 : ℝ) := by
    dsimp only [q]; rw [q_eq_c_sq]
    calc (certQNum : ℝ) / (certQDen : ℝ)
        = (((certQNum * S150 : Nat) : ℝ) / (certQDen : ℝ)) / (S150 : ℝ) := by
          push_cast; field_simp [hS150_pos.ne']
      _ ≤ ((divCeil (certQNum * S150) certQDen : Nat) : ℝ) / (S150 : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ (by decide)) hS150_pos.le
  have hq61 := (powBounds_sound hS150_nat (by decide : certKd + 1 - certMMax < 2 ^ 22) hq0.le hqLo hqHi).2
  have hRLo : (((certRNum * S) / certRDen : Nat) : ℝ) / (S : ℝ) ≤ R := by
    have hR_eq : R = (certRNum : ℝ) / (certRDen : ℝ) := by dsimp only [R]; unfold RF certRNum certRDen QFrac.toReal; norm_num
    rw [hR_eq]
    calc (((certRNum * S) / certRDen : Nat) : ℝ) / (S : ℝ)
        ≤ (((certRNum * S : Nat) : ℝ) / (certRDen : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
      _ = (certRNum : ℝ) / (certRDen : ℝ) := by push_cast; field_simp [hS_pos.ne']
  have hRHi : R ≤ ((divCeil (certRNum * S) certRDen : Nat) : ℝ) / (S : ℝ) := by
    have hR_eq : R = (certRNum : ℝ) / (certRDen : ℝ) := by dsimp only [R]; unfold RF certRNum certRDen QFrac.toReal; norm_num
    rw [hR_eq]
    calc (certRNum : ℝ) / (certRDen : ℝ)
        = (((certRNum * S : Nat) : ℝ) / (certRDen : ℝ)) / (S : ℝ) := by push_cast; field_simp [hS_pos.ne']
      _ ≤ ((divCeil (certRNum * S) certRDen : Nat) : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ (by decide)) hS_pos.le
  have hR962 := (powBounds_sound hS_nat (by decide : certKd + 2 < 2 ^ 22) hR0.le hRLo hRHi).1
  set q61Hi := (powBounds S150 ((certQNum * S150) / certQDen) (divCeil (certQNum * S150) certQDen)
    (certKd + 1 - certMMax)).2
  set R962Lo := (powBounds S ((certRNum * S) / certRDen) (divCeil (certRNum * S) certRDen) (certKd + 2)).1
  have hchkR : 5 * (Vtot : ℝ) * ((certKd : ℝ) + 3) * ((certKd : ℝ) + 2) * (q61Hi : ℝ) * (S : ℝ) ≤
      (R962Lo : ℝ) * (S150 : ℝ) := by exact_mod_cast hchk
  have hbase : 5 * ((Vtot : ℝ) / (S : ℝ)) *
      (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * q ^ (certKd + 1 - certMMax) / R ^ (certKd + 2)) ≤
      1 / (S : ℝ) := by
    have hR962_pos : 0 < R ^ (certKd + 2) := pow_pos hR0 _
    have h1 : 5 * ((Vtot : ℝ) / (S : ℝ)) *
        (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * q ^ (certKd + 1 - certMMax)) ≤
        (R962Lo : ℝ) / (S : ℝ) * (1 / (S : ℝ)) := by
      have hmul : 5 * ((Vtot : ℝ) / (S : ℝ)) *
          (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * ((q61Hi : ℝ) / (S150 : ℝ))) ≤
          (R962Lo : ℝ) / (S : ℝ) * (1 / (S : ℝ)) := by
        rw [div_mul_div_comm, mul_one, le_div_iff₀ (mul_pos hS_pos hS_pos)]
        have hstep : 5 * ((Vtot : ℝ) / (S : ℝ)) *
            (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * ((q61Hi : ℝ) / (S150 : ℝ))) *
            ((S : ℝ) * (S : ℝ)) =
            (5 * (Vtot : ℝ) * ((certKd : ℝ) + 3) * ((certKd : ℝ) + 2) * (q61Hi : ℝ) * (S : ℝ)) / (S150 : ℝ) := by
          field_simp [hS_pos.ne', hS150_pos.ne']; ring
        rw [hstep, div_le_iff₀ hS150_pos]
        exact hchkR
      calc 5 * ((Vtot : ℝ) / (S : ℝ)) *
            (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * q ^ (certKd + 1 - certMMax))
          ≤ 5 * ((Vtot : ℝ) / (S : ℝ)) *
            (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * ((q61Hi : ℝ) / (S150 : ℝ))) := by
              gcongr
        _ ≤ (R962Lo : ℝ) / (S : ℝ) * (1 / (S : ℝ)) := hmul
    have h2 : (R962Lo : ℝ) / (S : ℝ) * (1 / (S : ℝ)) ≤ R ^ (certKd + 2) * (1 / (S : ℝ)) :=
      mul_le_mul_of_nonneg_right hR962 (by positivity)
    rw [mul_div_assoc', div_le_iff₀ hR962_pos]
    linarith
  have htau_eq : ((k : ℝ) + 2) * cert5275.nuHat k / cert5275.tau k =
      cert5275.nuHat k * (((k : ℝ) + 2) * ((k : ℝ) + 1) / R ^ (k + 1)) := by
    unfold HybridCert.tau cert5275; dsimp only [R]
    field_simp [(pow_pos hR0 (k + 1)).ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
  rw [htau_eq]
  calc cert5275.nuHat k * (((k : ℝ) + 2) * ((k : ℝ) + 1) / R ^ (k + 1))
      ≤ (5 * ((Vtot : ℝ) / (S : ℝ)) * q ^ (k - certMMax)) *
          (((k : ℝ) + 2) * ((k : ℝ) + 1) / R ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right hnu_le (by positivity)
    _ = 5 * ((Vtot : ℝ) / (S : ℝ)) *
          (((k : ℝ) + 2) * ((k : ℝ) + 1) * q ^ (k - certMMax) / R ^ (k + 1)) := by ring
    _ ≤ 5 * ((Vtot : ℝ) / (S : ℝ)) *
          (((certKd + 1 : ℝ) + 2) * ((certKd + 1 : ℝ) + 1) * q ^ (certKd + 1 - certMMax) / R ^ (certKd + 2)) :=
        mul_le_mul_of_nonneg_left hk_dec (by positivity)
    _ ≤ 1 / (S : ℝ) := hbase

/-! ### 5. Soundness of Degree-8 Bernstein Blocks for `B_k` -/

theorem checkBlockB_sound {a b : Nat} (ha_lo : certKd + 1 ≤ a) (ha_lt : a + 1 < 2 ^ 22)
    (hchk : checkBlockB (a, b) = true) :
    ∀ k, a ≤ k → k ≤ b →
      (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ k) +
        cert5275.nuHat k ≤ cert5275.tau k + cert5275.JLower k := by
  unfold checkBlockB at hchk
  dsimp only at hchk
  by_cases hba : b < a
  · simp [hba] at hchk
  simp only [hba, ↓reduceIte] at hchk
  intro k hak hkb
  set L := b - a
  set S := certScale
  set SP := certPowScale
  have hS_nat : 0 < S := by decide
  have hSP_nat : 0 < SP := by decide
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_nat
  have hSP_pos : (0 : ℝ) < (SP : ℝ) := Nat.cast_pos.mpr hSP_nat
  have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
  have hR_eq : RF.toReal = (certRNum : ℝ) / (certRDen : ℝ) := by
    unfold RF certRNum certRDen QFrac.toReal; norm_num
  set u : ℝ := if L = 0 then 0 else ((k - a : Nat) : ℝ) / (L : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; split_ifs <;> positivity
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    split_ifs with hL0
    · exact zero_le_one
    · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
      rw [div_le_one hL_pos]; exact_mod_cast (show k - a ≤ L by omega)
  have hk_eq : (k : ℝ) = (a : ℝ) + (L : ℝ) * u := by
    dsimp only [u]
    split_ifs with hL0
    · have : k = a := by omega
      subst this; simp
    · have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0
      rw [mul_div_cancel₀ _ hL_ne]
      have : k = a + (k - a) := by omega
      conv_lhs => rw [this]
      push_cast; rfl
  have hLu_eq : ((k - a : Nat) : ℝ) = (L : ℝ) * u := by
    have : (k : ℝ) = (a : ℝ) + ((k - a : Nat) : ℝ) := by
      have h1 : k = a + (k - a) := by omega
      conv_lhs => rw [h1]
      push_cast; rfl
    linarith
  -- Part 1: Lower bound on `R^{-(k+1)}` via `invRa1Lo` and `exp_pos_ge_taylor6`:
  set invRLo := (certRDen * S) / certRNum
  set invRHi := divCeil (certRDen * S) certRNum
  have hinvR_lo : (invRLo : ℝ) / (S : ℝ) ≤ (1 / RF.toReal) := by
    rw [hR_eq, one_div_div]
    calc (invRLo : ℝ) / (S : ℝ)
        ≤ (((certRDen * S : Nat) : ℝ) / (certRNum : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
      _ = (certRDen : ℝ) / (certRNum : ℝ) := by push_cast; field_simp [hS_pos.ne']
  have hinvR_hi : (1 / RF.toReal) ≤ (invRHi : ℝ) / (S : ℝ) := by
    rw [hR_eq, one_div_div]
    calc (certRDen : ℝ) / (certRNum : ℝ)
        = (((certRDen * S : Nat) : ℝ) / (certRNum : ℝ)) / (S : ℝ) := by push_cast; field_simp [hS_pos.ne']
      _ ≤ (invRHi : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ (by decide)) hS_pos.le
  set invRa1Lo := (powBounds S invRLo invRHi (a + 1)).1
  have hinvRa1 : (invRa1Lo : ℝ) / (S : ℝ) ≤ (1 / RF.toReal) ^ (a + 1) :=
    (powBounds_sound hS_nat ha_lt (by positivity) hinvR_lo hinvR_hi).1
  set aRL := certARLo * L
  set aR : ℝ := Real.log (1 / RF.toReal)
  have haR_nn : 0 ≤ aR := Real.log_nonneg ((one_le_div hR_pos).mpr (by unfold RF QFrac.toReal; norm_num))
  have haRL_lo : (aRL : ℝ) / (S : ℝ) ≤ aR * (L : ℝ) := by
    have : (aRL : ℝ) / (S : ℝ) = ((certARLo : ℝ) / (S : ℝ)) * (L : ℝ) := by dsimp only [aRL]; push_cast; ring
    rw [this]; exact mul_le_mul_of_nonneg_right aR_lo_bound (Nat.cast_nonneg L)
  let u0 : Nat := S
  set u1 := (u0 * aRL) / S
  set u2 := (u1 * aRL) / (2 * S)
  set u3 := (u2 * aRL) / (3 * S)
  set u4 := (u3 * aRL) / (4 * S)
  set u5 := (u4 * aRL) / (5 * S)
  set u6 := (u5 * aRL) / (6 * S)
  have hu0_eq : (u0 : ℝ) / (S : ℝ) = 1 := div_self hS_pos.ne'
  have hu1_lo : (u1 : ℝ) / (S : ℝ) ≤ aR * (L : ℝ) := by
    have h := taylor_step_lo hS_nat Nat.zero_lt_one hu0_eq.le haRL_lo
    rw [Nat.one_mul, Nat.cast_one, one_mul, div_one] at h
    exact h
  have hu2_lo : (u2 : ℝ) / (S : ℝ) ≤ (aR * (L : ℝ)) ^ 2 / 2 := by
    simpa [u2, sq] using taylor_step_lo hS_nat (by norm_num : 0 < 2) hu1_lo haRL_lo
  have hu3_lo : (u3 : ℝ) / (S : ℝ) ≤ (aR * (L : ℝ)) ^ 3 / 6 := by
    convert taylor_step_lo hS_nat (by norm_num : 0 < 3) hu2_lo haRL_lo using 1; ring
  have hu4_lo : (u4 : ℝ) / (S : ℝ) ≤ (aR * (L : ℝ)) ^ 4 / 24 := by
    convert taylor_step_lo hS_nat (by norm_num : 0 < 4) hu3_lo haRL_lo using 1; ring
  have hu5_lo : (u5 : ℝ) / (S : ℝ) ≤ (aR * (L : ℝ)) ^ 5 / 120 := by
    convert taylor_step_lo hS_nat (by norm_num : 0 < 5) hu4_lo haRL_lo using 1; ring
  have hu6_lo : (u6 : ℝ) / (S : ℝ) ≤ (aR * (L : ℝ)) ^ 6 / 720 := by
    convert taylor_step_lo hS_nat (by norm_num : 0 < 6) hu5_lo haRL_lo using 1; ring
  have hinvR_k_eq : (RF.toReal ^ (k + 1))⁻¹ = (1 / RF.toReal) ^ (a + 1) * Real.exp (aR * (L : ℝ) * u) := by
    have hsplit : k + 1 = (a + 1) + (k - a) := by omega
    rw [hsplit, pow_add, mul_inv]
    congr 1
    · rw [one_div, inv_pow]
    have h1 : Real.exp (aR * (L : ℝ) * u) = Real.exp (Real.log (1 / RF.toReal) * ((k - a : Nat) : ℝ)) := by
      congr 1; dsimp only [aR]; rw [mul_assoc, ← hLu_eq]
    rw [h1, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast, one_div_pow, one_div]
  have he_sum_le : (((invRa1Lo * u0) / S : Nat) : ℝ) / (S : ℝ) +
      (((invRa1Lo * u1) / S : Nat) : ℝ) / (S : ℝ) * u +
      (((invRa1Lo * u2) / S : Nat) : ℝ) / (S : ℝ) * u ^ 2 +
      (((invRa1Lo * u3) / S : Nat) : ℝ) / (S : ℝ) * u ^ 3 +
      (((invRa1Lo * u4) / S : Nat) : ℝ) / (S : ℝ) * u ^ 4 +
      (((invRa1Lo * u5) / S : Nat) : ℝ) / (S : ℝ) * u ^ 5 +
      (((invRa1Lo * u6) / S : Nat) : ℝ) / (S : ℝ) * u ^ 6 ≤ (RF.toReal ^ (k + 1))⁻¹ := by
    rw [hinvR_k_eq]
    have htay := exp_pos_ge_taylor6 (x := aR * (L : ℝ) * u) (by positivity)
    set M := (1 / RF.toReal) ^ (a + 1)
    have hM_nn : 0 ≤ M := by positivity
    have h0 := scale_mul_floor_le hS_nat hinvRa1 hu0_eq.le
    have h1 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hinvRa1 hu1_lo) hu0
    have h2 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hinvRa1 hu2_lo) (pow_nonneg hu0 2)
    have h3 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hinvRa1 hu3_lo) (pow_nonneg hu0 3)
    have h4 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hinvRa1 hu4_lo) (pow_nonneg hu0 4)
    have h5 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hinvRa1 hu5_lo) (pow_nonneg hu0 5)
    have h6 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hinvRa1 hu6_lo) (pow_nonneg hu0 6)
    have hMtay := mul_le_mul_of_nonneg_left htay hM_nn
    have hpoly : M * (1 + aR * (L : ℝ) * u + (aR * (L : ℝ) * u) ^ 2 / 2 +
        (aR * (L : ℝ) * u) ^ 3 / 6 + (aR * (L : ℝ) * u) ^ 4 / 24 +
        (aR * (L : ℝ) * u) ^ 5 / 120 + (aR * (L : ℝ) * u) ^ 6 / 720) =
        M * 1 + M * (aR * (L : ℝ)) * u + M * ((aR * (L : ℝ)) ^ 2 / 2) * u ^ 2 +
        M * ((aR * (L : ℝ)) ^ 3 / 6) * u ^ 3 + M * ((aR * (L : ℝ)) ^ 4 / 24) * u ^ 4 +
        M * ((aR * (L : ℝ)) ^ 5 / 120) * u ^ 5 + M * ((aR * (L : ℝ)) ^ 6 / 720) * u ^ 6 := by ring
    linarith
  -- Part 2: Upper bound on `∑ w_i b_i (t_i / R)^k` via `certRadAtoms.foldl`:
  set foldStepB : (Int × Int × Int × Int × Int × Int × Int) → RadAtom → (Int × Int × Int × Int × Int × Int × Int) :=
    fun (d0, d1, d2, d3, d4, d5, d6) r =>
      let alL_lo := r.aLo * L
      let alL_hi := r.aHi * L
      let b100Lo := (r.tNum * certRDen * SP) / (r.tDen * certRNum)
      let b100Hi := divCeil (r.tNum * certRDen * SP) (r.tDen * certRNum)
      let (pLo, pHi) := powBounds SP b100Lo b100Hi a
      let wbLo := (r.W * r.bHi) / S
      let wbHi := divCeil (r.W * r.bHi) S
      let wbaLo := (wbLo * pLo) / SP
      let wbaHi := divCeil (wbHi * pHi) SP
      if 2 * S < alL_hi || wbaHi ≤ 1 then
        (d0 + (wbaHi : Int), d1, d2, d3, d4, d5, d6)
      else
        let t0Lo := S; let t0Hi := S
        let t1Lo := (t0Lo * alL_lo) / S;       let t1Hi := divCeil (t0Hi * alL_hi) S
        let t2Lo := (t1Lo * alL_lo) / (2 * S); let t2Hi := divCeil (t1Hi * alL_hi) (2 * S)
        let t3Lo := (t2Lo * alL_lo) / (3 * S); let t3Hi := divCeil (t2Hi * alL_hi) (3 * S)
        let t4Lo := (t3Lo * alL_lo) / (4 * S); let t4Hi := divCeil (t3Hi * alL_hi) (4 * S)
        let t5Lo := (t4Lo * alL_lo) / (5 * S); let t5Hi := divCeil (t4Hi * alL_hi) (5 * S)
        let t6Hi := divCeil (t5Hi * alL_hi) (6 * S)
        (d0 + (divCeil (wbaHi * t0Hi) S : Nat),
         d1 - ((wbaLo * t1Lo) / S : Nat),
         d2 + (divCeil (wbaHi * t2Hi) S : Nat),
         d3 - ((wbaLo * t3Lo) / S : Nat),
         d4 + (divCeil (wbaHi * t4Hi) S : Nat),
         d5 - ((wbaLo * t5Lo) / S : Nat),
         d6 + (divCeil (wbaHi * t6Hi) S : Nat))
  let eval7 : (Int × Int × Int × Int × Int × Int × Int) → ℝ := fun (d0, d1, d2, d3, d4, d5, d6) =>
    ((d0 : ℝ) + (d1 : ℝ) * u + (d2 : ℝ) * u ^ 2 + (d3 : ℝ) * u ^ 3 +
      (d4 : ℝ) * u ^ 4 + (d5 : ℝ) * u ^ 5 + (d6 : ℝ) * u ^ 6) / (S : ℝ)
  have hfoldB_step : ∀ (acc : Int × Int × Int × Int × Int × Int × Int) (r : RadAtom),
      r ∈ certRadAtoms →
      ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
        (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k ≤
        eval7 (foldStepB acc r) - eval7 acc := by
    intro acc r hr
    rcases acc with ⟨d0, d1, d2, d3, d4, d5, d6⟩
    have henc := certRadAtoms_enclosures r hr
    set t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    have ht_pos : 0 < t := lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
    have htR_pos : 0 < t / RF.toReal := div_pos ht_pos hR_pos
    have htR_le1 : t / RF.toReal ≤ 1 := (div_le_one hR_pos).mpr henc.2.1
    have hrb := ratio_div_bounds hSP_nat r hr
    set b100Lo := (r.tNum * certRDen * SP) / (r.tDen * certRNum)
    set b100Hi := divCeil (r.tNum * certRDen * SP) (r.tDen * certRNum)
    set pPair := powBounds SP b100Lo b100Hi a
    have hpow := powBounds_sound (n := a) hSP_nat (by omega) htR_pos.le hrb.1 hrb.2
    set wbLo := (r.W * r.bHi) / S
    set wbHi := divCeil (r.W * r.bHi) S
    have hwbLo : (wbLo : ℝ) / (S : ℝ) ≤ ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) :=
      scale_mul_floor_le hS_nat le_rfl le_rfl
    have hwbHi : ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) ≤ (wbHi : ℝ) / (S : ℝ) :=
      scale_mul_le_ceil hS_nat (by positivity) (by positivity) le_rfl le_rfl
    set wbaLo := (wbLo * pPair.1) / SP
    set wbaHi := divCeil (wbHi * pPair.2) SP
    set wba : ℝ := ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) * (t / RF.toReal) ^ a
    have hwba_nn : 0 ≤ wba := by positivity
    have hwbaLo : (wbaLo : ℝ) / (S : ℝ) ≤ wba := by
      calc (wbaLo : ℝ) / (S : ℝ)
          ≤ (((wbLo * pPair.1 : Nat) : ℝ) / (SP : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
        _ = ((wbLo : ℝ) / (S : ℝ)) * ((pPair.1 : ℝ) / (SP : ℝ)) := by push_cast; ring
        _ ≤ wba := mul_le_mul hwbLo hpow.1 (by positivity) (by positivity)
    have hwbaHi : wba ≤ (wbaHi : ℝ) / (S : ℝ) := by
      calc wba
          ≤ ((wbHi : ℝ) / (S : ℝ)) * ((pPair.2 : ℝ) / (SP : ℝ)) :=
            mul_le_mul hwbHi hpow.2 (by positivity) (by positivity)
        _ = (((wbHi * pPair.2 : Nat) : ℝ) / (SP : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (wbaHi : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil _ hSP_nat) hS_pos.le
    dsimp only [foldStepB]
    split_ifs
    · have hdiff : eval7 (d0 + (wbaHi : Int), d1, d2, d3, d4, d5, d6) - eval7 (d0, d1, d2, d3, d4, d5, d6) =
          (wbaHi : ℝ) / (S : ℝ) := by dsimp only [eval7]; simp only [Int.cast_add, Int.cast_natCast]; ring
      rw [hdiff]
      have hpow_dec : (t / RF.toReal) ^ k ≤ (t / RF.toReal) ^ a :=
        pow_le_pow_of_le_one htR_pos.le htR_le1 hak
      calc ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) * (t / RF.toReal) ^ k
          ≤ wba := mul_le_mul_of_nonneg_left hpow_dec (by positivity)
        _ ≤ (wbaHi : ℝ) / (S : ℝ) := hwbaHi
    · set α := Real.log (RF.toReal / t)
      have hα_nn : 0 ≤ α := Real.log_nonneg ((one_le_div ht_pos).mpr henc.2.1)
      have hαL_lo : ((r.aLo * L : Nat) : ℝ) / (S : ℝ) ≤ α * (L : ℝ) := by
        have : ((r.aLo * L : Nat) : ℝ) / (S : ℝ) = ((r.aLo : ℝ) / (S : ℝ)) * (L : ℝ) := by push_cast; ring
        rw [this]; exact mul_le_mul_of_nonneg_right henc.2.2.1.1 (Nat.cast_nonneg L)
      have hαL_hi : α * (L : ℝ) ≤ ((r.aHi * L : Nat) : ℝ) / (S : ℝ) := by
        have : ((r.aHi * L : Nat) : ℝ) / (S : ℝ) = ((r.aHi : ℝ) / (S : ℝ)) * (L : ℝ) := by push_cast; ring
        rw [this]; exact mul_le_mul_of_nonneg_right henc.2.2.1.2 (Nat.cast_nonneg L)
      have hexp_eq : (t / RF.toReal) ^ k = (t / RF.toReal) ^ a * Real.exp (-(α * (L : ℝ) * u)) := by
        have hsplit : k = a + (k - a) := by omega
        conv_lhs => rw [hsplit, pow_add]
        congr 1
        have h1 : Real.exp (-(α * (L : ℝ) * u)) = Real.exp (Real.log (t / RF.toReal) * ((k - a : Nat) : ℝ)) := by
          congr 1
          have hlog_inv : -α = Real.log (t / RF.toReal) := by
            dsimp only [α]; rw [← Real.log_inv, inv_div]
          rw [mul_assoc, ← hLu_eq, ← hlog_inv]; ring
        rw [h1, Real.exp_mul, Real.exp_log htR_pos, Real.rpow_natCast]
      have htay := exp_neg_le_taylor6 (x := α * (L : ℝ) * u) (by positivity)
      set alL_lo := r.aLo * L; set alL_hi := r.aHi * L
      set t1Lo := (S * alL_lo) / S;        set t1Hi := divCeil (S * alL_hi) S
      set t2Lo := (t1Lo * alL_lo) / (2*S); set t2Hi := divCeil (t1Hi * alL_hi) (2*S)
      set t3Lo := (t2Lo * alL_lo) / (3*S); set t3Hi := divCeil (t2Hi * alL_hi) (3*S)
      set t4Lo := (t3Lo * alL_lo) / (4*S); set t4Hi := divCeil (t3Hi * alL_hi) (4*S)
      set t5Lo := (t4Lo * alL_lo) / (5*S); set t5Hi := divCeil (t4Hi * alL_hi) (5*S)
      set t6Hi := divCeil (t5Hi * alL_hi) (6*S)
      have ht0_eq : (S : ℝ) / (S : ℝ) = 1 := div_self hS_pos.ne'
      have ht1_lo : (t1Lo : ℝ) / (S : ℝ) ≤ α * (L : ℝ) := by
        have h := taylor_step_lo hS_nat Nat.zero_lt_one ht0_eq.le hαL_lo
        rw [Nat.one_mul, Nat.cast_one, one_mul, div_one] at h; exact h
      have ht1_hi : α * (L : ℝ) ≤ (t1Hi : ℝ) / (S : ℝ) := by
        simpa [t1Hi, one_mul, div_one] using taylor_step_hi hS_nat Nat.zero_lt_one zero_le_one (by positivity) ht0_eq.ge hαL_hi
      have ht2_lo : (t2Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 2 / 2 := by
        simpa [t2Lo, sq] using taylor_step_lo hS_nat (by norm_num : 0 < 2) ht1_lo hαL_lo
      have ht2_hi : (α * (L : ℝ)) ^ 2 / 2 ≤ (t2Hi : ℝ) / (S : ℝ) := by
        simpa [t2Hi, sq] using taylor_step_hi hS_nat (by norm_num : 0 < 2) (by positivity) (by positivity) ht1_hi hαL_hi
      have ht3_lo : (t3Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 3 / 6 := by
        convert taylor_step_lo hS_nat (by norm_num : 0 < 3) ht2_lo hαL_lo using 1; ring
      have ht3_hi : (α * (L : ℝ)) ^ 3 / 6 ≤ (t3Hi : ℝ) / (S : ℝ) := by
        convert taylor_step_hi hS_nat (by norm_num : 0 < 3) (by positivity) (by positivity) ht2_hi hαL_hi using 1; ring
      have ht4_lo : (t4Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 4 / 24 := by
        convert taylor_step_lo hS_nat (by norm_num : 0 < 4) ht3_lo hαL_lo using 1; ring
      have ht4_hi : (α * (L : ℝ)) ^ 4 / 24 ≤ (t4Hi : ℝ) / (S : ℝ) := by
        convert taylor_step_hi hS_nat (by norm_num : 0 < 4) (by positivity) (by positivity) ht3_hi hαL_hi using 1; ring
      have ht5_lo : (t5Lo : ℝ) / (S : ℝ) ≤ (α * (L : ℝ)) ^ 5 / 120 := by
        convert taylor_step_lo hS_nat (by norm_num : 0 < 5) ht4_lo hαL_lo using 1; ring
      have ht5_hi : (α * (L : ℝ)) ^ 5 / 120 ≤ (t5Hi : ℝ) / (S : ℝ) := by
        convert taylor_step_hi hS_nat (by norm_num : 0 < 5) (by positivity) (by positivity) ht4_hi hαL_hi using 1; ring
      have ht6_hi : (α * (L : ℝ)) ^ 6 / 720 ≤ (t6Hi : ℝ) / (S : ℝ) := by
        convert taylor_step_hi hS_nat (by norm_num : 0 < 6) (by positivity) (by positivity) ht5_hi hαL_hi using 1; ring
      have h0 := scale_mul_le_ceil hS_nat hwba_nn zero_le_one hwbaHi ht0_eq.ge
      have h1 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hwbaLo ht1_lo) hu0
      have h2 := mul_le_mul_of_nonneg_right (scale_mul_le_ceil hS_nat hwba_nn (by positivity) hwbaHi ht2_hi) (pow_nonneg hu0 2)
      have h3 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hwbaLo ht3_lo) (pow_nonneg hu0 3)
      have h4 := mul_le_mul_of_nonneg_right (scale_mul_le_ceil hS_nat hwba_nn (by positivity) hwbaHi ht4_hi) (pow_nonneg hu0 4)
      have h5 := mul_le_mul_of_nonneg_right (scale_mul_floor_le hS_nat hwbaLo ht5_lo) (pow_nonneg hu0 5)
      have h6 := mul_le_mul_of_nonneg_right (scale_mul_le_ceil hS_nat hwba_nn (by positivity) hwbaHi ht6_hi) (pow_nonneg hu0 6)
      have hdiff : eval7 (d0 + (divCeil (wbaHi * S) S : Nat), d1 - ((wbaLo * t1Lo) / S : Nat),
          d2 + (divCeil (wbaHi * t2Hi) S : Nat), d3 - ((wbaLo * t3Lo) / S : Nat),
          d4 + (divCeil (wbaHi * t4Hi) S : Nat), d5 - ((wbaLo * t5Lo) / S : Nat),
          d6 + (divCeil (wbaHi * t6Hi) S : Nat)) - eval7 (d0, d1, d2, d3, d4, d5, d6) =
          ((divCeil (wbaHi * S) S : Nat) : ℝ) / (S : ℝ) -
          (((wbaLo * t1Lo) / S : Nat) : ℝ) / (S : ℝ) * u +
          ((divCeil (wbaHi * t2Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 2 -
          (((wbaLo * t3Lo) / S : Nat) : ℝ) / (S : ℝ) * u ^ 3 +
          ((divCeil (wbaHi * t4Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 4 -
          (((wbaLo * t5Lo) / S : Nat) : ℝ) / (S : ℝ) * u ^ 5 +
          ((divCeil (wbaHi * t6Hi) S : Nat) : ℝ) / (S : ℝ) * u ^ 6 := by
        dsimp only [eval7]; simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
      rw [hdiff, hexp_eq]
      have hwba_tay := mul_le_mul_of_nonneg_left htay hwba_nn
      have hpoly : wba * (1 - α * (L : ℝ) * u + (α * (L : ℝ) * u) ^ 2 / 2 -
          (α * (L : ℝ) * u) ^ 3 / 6 + (α * (L : ℝ) * u) ^ 4 / 24 -
          (α * (L : ℝ) * u) ^ 5 / 120 + (α * (L : ℝ) * u) ^ 6 / 720) =
          wba * 1 - wba * (α * (L : ℝ)) * u + wba * ((α * (L : ℝ)) ^ 2 / 2) * u ^ 2 -
          wba * ((α * (L : ℝ)) ^ 3 / 6) * u ^ 3 + wba * ((α * (L : ℝ)) ^ 4 / 24) * u ^ 4 -
          wba * ((α * (L : ℝ)) ^ 5 / 120) * u ^ 5 + wba * ((α * (L : ℝ)) ^ 6 / 720) * u ^ 6 := by ring
      have hgoal_eq : ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
          ((t / RF.toReal) ^ a * Real.exp (-(α * (L : ℝ) * u))) = wba * Real.exp (-(α * (L : ℝ) * u)) := by
        dsimp only [wba]; ring
      rw [hgoal_eq]
      linarith
  have hfoldB_list : ∀ (rs : List RadAtom), (∀ r ∈ rs, r ∈ certRadAtoms) →
      ∀ acc, (rs.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
        (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum ≤ eval7 (rs.foldl foldStepB acc) - eval7 acc := by
    intro rs
    induction rs with
    | nil => intro _ acc; simp
    | cons hd tl ih =>
      intro hrs acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := hfoldB_step acc hd (hrs hd (by simp))
      have h2 := ih (fun r hr => hrs r (by simp [hr])) (foldStepB acc hd)
      linarith
  set dRes := certRadAtoms.foldl foldStepB (0, 0, 0, 0, 0, 0, 0)
  have hsumB_le : (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
      (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum ≤ eval7 dRes := by
    have h := hfoldB_list certRadAtoms (fun _ hr => hr) (0, 0, 0, 0, 0, 0, 0)
    have h0 : eval7 (0, 0, 0, 0, 0, 0, 0) = 0 := by dsimp only [eval7]; simp
    linarith
  -- Part 3: Combine via `bernsteinAllNonneg8_sound` + `nuHat_high_bound`:
  have hbern := bernsteinAllNonneg8_sound hchk hu0 hu1
  have hgDen_pos : (0 : ℝ) < (certGammaDen : ℝ) := by norm_num [certGammaDen]
  have hRNum_pos : (0 : ℝ) < (certRNum : ℝ) := by norm_num [certRNum]
  have hRDen_pos : (0 : ℝ) < (certRDen : ℝ) := by norm_num [certRDen]
  have hM_pos : (0 : ℝ) < (certGammaDen : ℝ) * (certRNum : ℝ) * (certRDen : ℝ) * (S : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hbern hM_pos.le
  rw [zero_div] at hdiv
  set eSum : ℝ := (((invRa1Lo * u0) / S : Nat) : ℝ) / (S : ℝ) +
      (((invRa1Lo * u1) / S : Nat) : ℝ) / (S : ℝ) * u +
      (((invRa1Lo * u2) / S : Nat) : ℝ) / (S : ℝ) * u ^ 2 +
      (((invRa1Lo * u3) / S : Nat) : ℝ) / (S : ℝ) * u ^ 3 +
      (((invRa1Lo * u4) / S : Nat) : ℝ) / (S : ℝ) * u ^ 4 +
      (((invRa1Lo * u5) / S : Nat) : ℝ) / (S : ℝ) * u ^ 5 +
      (((invRa1Lo * u6) / S : Nat) : ℝ) / (S : ℝ) * u ^ 6
  have hsub_nat1 : (a + 1) * certRNum ≤ (a + 2) * certRDen :=
    Nat.mul_le_mul (Nat.le_succ _) (by decide : certRNum ≤ certRDen)
  have hsub_nat2 : certRNum ≤ certRDen := by decide
  clear hfoldB_step hfoldB_list
  have halgB : 0 ≤ ((k : ℝ) + 2) + gammaLoF.toReal * (eSum - (((k : ℝ) + 2) - ((k : ℝ) + 1) * RF.toReal)) -
      ((k : ℝ) + 2) * ((k : ℝ) + 1) / RF.toReal * eval7 dRes - 1 / (S : ℝ) := by
    have heq : (((((a + 2 : Nat) : Int) * ((certGammaDen * certRNum * certRDen : Nat) : Int) * (S : Int) +
          ((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u0) / S : Nat) : Int) -
          ((certGammaNum * certRNum * ((a + 2) * certRDen - (a + 1) * certRNum) * S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.1 -
          ((certGammaDen * certRNum * certRDen : Nat) : Int) : Int) : ℝ) +
        (((L : Int) * ((certGammaDen * certRNum * certRDen : Nat) : Int) * (S : Int) +
          ((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u1) / S : Nat) : Int) -
          ((certGammaNum * certRNum * L * (certRDen - certRNum) * S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.1 -
          (((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.1 : Int) : ℝ) * u +
        ((((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u2) / S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.1 -
          (((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.1 -
          ((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.1 : Int) : ℝ) * u ^ 2 +
        ((((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u3) / S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.1 -
          (((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.1 -
          ((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.1 : Int) : ℝ) * u ^ 3 +
        ((((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u4) / S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.1 -
          (((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.1 -
          ((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.1 : Int) : ℝ) * u ^ 4 +
        ((((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u5) / S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.2.1 -
          (((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.1 -
          ((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.1 : Int) : ℝ) * u ^ 5 +
        ((((certGammaNum * certRNum * certRDen : Nat) : Int) * (((invRa1Lo * u6) / S : Nat) : Int) -
          (((a + 2) * (a + 1) : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.2.2 -
          (((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.2.1 -
          ((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.1 : Int) : ℝ) * u ^ 6 +
        ((-((((2 * a + 3) * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int)) * dRes.2.2.2.2.2.2 -
          ((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int) * dRes.2.2.2.2.2.1 : Int) : ℝ) * u ^ 7 +
        ((-(((L * L : Nat) : Int) * ((certGammaDen * certRDen * certRDen : Nat) : Int)) * dRes.2.2.2.2.2.2 : Int) : ℝ) * u ^ 8) /
        ((certGammaDen : ℝ) * (certRNum : ℝ) * (certRDen : ℝ) * (S : ℝ)) =
        ((k : ℝ) + 2) + gammaLoF.toReal * (eSum - (((k : ℝ) + 2) - ((k : ℝ) + 1) * RF.toReal)) -
        ((k : ℝ) + 2) * ((k : ℝ) + 1) / RF.toReal * eval7 dRes - 1 / (S : ℝ) := by
      rw [hk_eq, hR_eq]
      dsimp only [eSum, eval7]
      unfold gammaLoF QFrac.toReal
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      push_cast [Nat.cast_sub hsub_nat1, Nat.cast_sub hsub_nat2]
      field_simp [hgDen_pos.ne', hRNum_pos.ne', hRDen_pos.ne', hS_pos.ne']
      ring
    rw [heq] at hdiv
    exact hdiv
  -- Combine `eSum ≤ (R^{k+1})⁻¹`, `radBetaSum / R^k ≤ eval7 dRes`, `nuHat_high_bound`, and multiply by `tau k / (k + 2)`:
  have hnu_hi := nuHat_high_bound (by omega : certKd + 1 ≤ k)
  have hsumB_div : (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
      (cert5275.tRad i) ^ k) / RF.toReal ^ k ≤ eval7 dRes := by
    have h1 := cert5275_radBetaSum_le_list k
    have h2 : (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
          ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k).sum / RF.toReal ^ k =
        (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
          (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum := by
      rw [← list_map_div_const_sum]
      exact congrArg List.sum (List.map_congr_left fun r _ => by rw [mul_div_assoc, ← div_pow])
    exact (div_le_div_of_nonneg_right h1 (pow_nonneg hR_pos.le k)).trans (h2.le.trans hsumB_le)
  have hg0 : 0 ≤ gammaLoF.toReal := by unfold gammaLoF certGammaNum certGammaDen QFrac.toReal; norm_num
  have hcomb : 0 ≤ ((k : ℝ) + 2) +
      gammaLoF.toReal * ((RF.toReal ^ (k + 1))⁻¹ - (((k : ℝ) + 2) - ((k : ℝ) + 1) * RF.toReal)) -
      ((k : ℝ) + 2) * ((k : ℝ) + 1) / RF.toReal *
        ((∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
          (cert5275.tRad i) ^ k) / RF.toReal ^ k) -
      ((k : ℝ) + 2) * cert5275.nuHat k / cert5275.tau k := by
    have h1 := mul_le_mul_of_nonneg_left he_sum_le hg0
    have h2 := mul_le_mul_of_nonneg_left hsumB_div (by positivity : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) / RF.toReal)
    linarith
  -- Multiply by `tau k / (k + 2) > 0`!
  have htau_pos : 0 < cert5275.tau k := by
    unfold HybridCert.tau cert5275; dsimp only; positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hmul := mul_nonneg hcomb (div_pos htau_pos hk2_pos).le
  have hfinal_eq : (((k : ℝ) + 2) +
      gammaLoF.toReal * ((RF.toReal ^ (k + 1))⁻¹ - (((k : ℝ) + 2) - ((k : ℝ) + 1) * RF.toReal)) -
      ((k : ℝ) + 2) * ((k : ℝ) + 1) / RF.toReal *
        ((∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
          (cert5275.tRad i) ^ k) / RF.toReal ^ k) -
      ((k : ℝ) + 2) * cert5275.nuHat k / cert5275.tau k) * (cert5275.tau k / ((k : ℝ) + 2)) =
      (cert5275.tau k + cert5275.JLower k) -
      ((∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
        (cert5275.tRad i) ^ k) + cert5275.nuHat k) := by
    unfold HybridCert.tau HybridCert.JLower cert5275; dsimp only
    have hRk_ne : RF.toReal ^ k ≠ 0 := (pow_pos hR_pos k).ne'
    have hRk1_ne : RF.toReal ^ (k + 1) ≠ 0 := (pow_pos hR_pos (k + 1)).ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ RF.toReal k] at hRk1_ne ⊢
    field_simp [hR_pos.ne', hRk_ne, hRk1_ne, hk1_ne, hk2_pos.ne']
    ring
  linarith

/-! ### 6. Analytic Tail Soundness (`k ≥ k_A` for `A_k`, `k ≥ k_B` for `B_k`) -/

theorem cert5275_tailA {k : Nat} (hk : certKA ≤ k) :
    cert5275.tau k ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k := by
  have hchk := certTailA_ok
  unfold checkTailA at hchk
  cases hlast : certRadAtoms.getLast? with
  | none => simp [hlast] at hchk
  | some r =>
    simp only [hlast, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨htR_eq, hw_ge⟩ := hchk
    have hr_mem : r ∈ certRadAtoms := List.mem_of_getLast? hlast
    have henc := certRadAtoms_enclosures r hr_mem
    have ht_pos : 0 < (r.tNum : ℝ) / (r.tDen : ℝ) :=
      lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
    have hd_pos : 0 < r.tDen := by
      by_contra h0; have : r.tDen = 0 := by omega
      rw [this] at ht_pos; simp at ht_pos
    have ht_eq_R : (r.tNum : ℝ) / (r.tDen : ℝ) = RF.toReal := by
      unfold RF QFrac.toReal; dsimp only; push_cast
      have h1 : (r.tNum : ℝ) * (certRDen : ℝ) = (certRNum : ℝ) * (r.tDen : ℝ) := by exact_mod_cast htR_eq
      unfold certRNum certRDen at h1; push_cast at h1
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hd_pos.ne') (by norm_num)]
      linarith
    have hS_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
    have hRDen_pos : (0 : ℝ) < (certRDen : ℝ) := by norm_num [certRDen]
    have hR_le : RF.toReal ≤ ((r.W : ℝ) / (certScale : ℝ)) * ((k : ℝ) + 1) := by
      have hwR : (certRNum : ℝ) * (certScale : ℝ) ≤ (r.W : ℝ) * ((certKA : ℝ) + 1) * (certRDen : ℝ) := by
        exact_mod_cast hw_ge
      have hka_le : ((certKA : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have hwR2 : (certRNum : ℝ) * (certScale : ℝ) ≤ (r.W : ℝ) * ((k : ℝ) + 1) * (certRDen : ℝ) :=
        hwR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hka_le (Nat.cast_nonneg _)) hRDen_pos.le)
      have hR_eq : RF.toReal = (certRNum : ℝ) / (certRDen : ℝ) := by
        unfold RF certRNum certRDen QFrac.toReal; norm_num
      rw [hR_eq, div_le_iff₀ hRDen_pos]
      calc (certRNum : ℝ) = (certRNum : ℝ) * (certScale : ℝ) / (certScale : ℝ) := by field_simp [hS_pos.ne']
        _ ≤ (r.W : ℝ) * ((k : ℝ) + 1) * (certRDen : ℝ) / (certScale : ℝ) :=
            div_le_div_of_nonneg_right hwR2 hS_pos.le
        _ = (r.W : ℝ) / (certScale : ℝ) * ((k : ℝ) + 1) * (certRDen : ℝ) := by ring
    -- `r` appears as one term of `certRadAtoms.map ...`:
    have hterm_le_sum : ((r.W : ℝ) / (certScale : ℝ)) * RF.toReal ^ k ≤
        ∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k := by
      rw [cert5275_radSum_eq_list k, ← ht_eq_R]
      exact List.single_le_sum (fun (x : ℝ) hx => by
        rw [List.mem_map] at hx; obtain ⟨r', _, rfl⟩ := hx; positivity) _
        (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
    have htau_le : cert5275.tau k ≤ ((r.W : ℝ) / (certScale : ℝ)) * RF.toReal ^ k := by
      unfold HybridCert.tau cert5275; dsimp only
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
      rw [div_le_iff₀ hk1_pos, pow_succ']
      calc RF.toReal * RF.toReal ^ k
          ≤ (((r.W : ℝ) / (certScale : ℝ)) * ((k : ℝ) + 1)) * RF.toReal ^ k :=
            mul_le_mul_of_nonneg_right hR_le (pow_nonneg hR_pos.le k)
        _ = ((r.W : ℝ) / (certScale : ℝ)) * RF.toReal ^ k * ((k : ℝ) + 1) := by ring
    have hnu_nn : 0 ≤ cert5275.nuHat k := by
      unfold HybridCert.nuHat
      exact Finset.sum_nonneg fun j _ => mul_nonneg (cert5275.hvKern j)
        (kernelWeight_nonneg (sq_nonneg _) (cert5275.hsKern j) k)
    linarith

/-- Elementary subinterval lower bound on `JLower`: for `R ≤ r1 ≤ r2 ≤ 1`,
`γR * (1 - r2) * (r2 - r1) * r1^k ≤ JLower k`. -/
lemma JLower_ge_subinterval (k : Nat) {r1 r2 : ℝ}
    (hRr1 : RF.toReal ≤ r1) (hr12 : r1 ≤ r2) (hr21 : r2 ≤ 1) :
    gammaLoF.toReal * (1 - r2) * (r2 - r1) * r1 ^ k ≤ cert5275.JLower k := by
  have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hR_pos hRr1
  have hg0 : 0 ≤ gammaLoF.toReal := by unfold gammaLoF certGammaNum certGammaDen QFrac.toReal; norm_num
  -- Recall `∫_R^1 (1 - t) * t^k dt = (1 - R^{k+1}((k+2) - (k+1)R)) / ((k+1)(k+2))`:
  have hint_eq : ∫ t in RF.toReal..1, (1 - t) * t ^ k =
      (1 - RF.toReal ^ (k + 1) * (((k : ℝ) + 2) - ((k : ℝ) + 1) * RF.toReal)) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have hsub : (fun t : ℝ => (1 - t) * t ^ k) = fun t => t ^ k - t ^ (k + 1) := by
      ext t; rw [pow_succ]; ring
    rw [hsub, intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => t ^ k).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => t ^ (k + 1)).intervalIntegrable _ _),
      integral_pow, integral_pow]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hk2]
    ring
  have hJ_eq : cert5275.JLower k = gammaLoF.toReal * ∫ t in RF.toReal..1, (1 - t) * t ^ k := by
    unfold HybridCert.JLower cert5275; dsimp only
    rw [hint_eq]; ring
  rw [hJ_eq]
  have h1 : (1 - r2) * (r2 - r1) * r1 ^ k ≤ ∫ t in r1..r2, (1 - t) * t ^ k := by
    have hconst : (1 - r2) * (r2 - r1) * r1 ^ k = ∫ _ in r1..r2, (1 - r2) * r1 ^ k := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hr12 intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => (1 - t) * t ^ k).intervalIntegrable r1 r2) ?_
    intro t ht
    exact mul_le_mul (by linarith [ht.2]) (pow_le_pow_left₀ hr1_pos.le ht.1 k)
      (pow_nonneg hr1_pos.le k) (by linarith [ht.2, hr21])
  have h2 : ∫ t in r1..r2, (1 - t) * t ^ k ≤ ∫ t in RF.toReal..1, (1 - t) * t ^ k := by
    have hci : ∀ a b, IntervalIntegrable (fun t : ℝ => (1 - t) * t ^ k) volume a b := fun a b =>
      (by fun_prop : Continuous fun t : ℝ => (1 - t) * t ^ k).intervalIntegrable a b
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hci RF.toReal r1) (hci r1 1)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hci r1 r2) (hci r2 1)
    have hnn1 : 0 ≤ ∫ t in RF.toReal..r1, (1 - t) * t ^ k :=
      intervalIntegral.integral_nonneg hRr1 fun t ht =>
        mul_nonneg (by linarith [ht.2, hr12, hr21]) (pow_nonneg (hR_pos.le.trans ht.1) k)
    have hnn2 : 0 ≤ ∫ t in r2..1, (1 - t) * t ^ k :=
      intervalIntegral.integral_nonneg hr21 fun t ht =>
        mul_nonneg (by linarith [ht.2]) (pow_nonneg (hr1_pos.le.trans (hr12.trans ht.1)) k)
    linarith [hsp1, hsp2, hnn1, hnn2]
  have hcomb := mul_le_mul_of_nonneg_left (h1.trans h2) hg0
  linarith

theorem cert5275_tailB {k : Nat} (hk : certKB ≤ k) :
    (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ k) +
      cert5275.nuHat k ≤ cert5275.tau k + cert5275.JLower k := by
  set S := certScale
  have hS_nat : 0 < S := by decide
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_nat
  have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
  have hR_le1 : RF.toReal < 1 := by unfold RF QFrac.toReal; norm_num
  set r1 : ℝ := (certR1Num : ℝ) / (certR1Den : ℝ)
  set r2 : ℝ := (certR2Num : ℝ) / (certR2Den : ℝ)
  have hRr1 : RF.toReal ≤ r1 := by dsimp only [r1]; unfold RF certR1Num certR1Den QFrac.toReal; norm_num
  have hr12 : r1 ≤ r2 := by dsimp only [r1, r2]; unfold certR1Num certR1Den certR2Num certR2Den; norm_num
  have hr21 : r2 ≤ 1 := by dsimp only [r2]; unfold certR2Num certR2Den; norm_num
  have hchk := certTailB_ok
  unfold checkTailB at hchk
  rw [decide_eq_true_eq] at hchk
  -- Step 1: Lower bound `r1 / R` power at `certKB`:
  set r1OverRLo := (certR1Num * certRDen * S) / (certR1Den * certRNum)
  set r1OverRHi := divCeil (certR1Num * certRDen * S) (certR1Den * certRNum)
  have hr1R_eq : r1 / RF.toReal =
      (((certR1Num * certRDen * S : Nat) : ℝ) / ((certR1Den * certRNum : Nat) : ℝ)) / (S : ℝ) := by
    dsimp only [r1]; unfold RF certRNum certRDen certR1Num certR1Den QFrac.toReal; push_cast
    field_simp [hS_pos.ne']; ring
  have hr1R_lo : (r1OverRLo : ℝ) / (S : ℝ) ≤ r1 / RF.toReal := by
    rw [hr1R_eq]; exact div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
  have hr1R_hi : r1 / RF.toReal ≤ (r1OverRHi : ℝ) / (S : ℝ) := by
    rw [hr1R_eq]; exact div_le_div_of_nonneg_right (real_div_le_divCeil _ (by decide)) hS_pos.le
  set lhsPowLo := (powBounds S r1OverRLo r1OverRHi certKB).1
  have hlhsPow : (lhsPowLo : ℝ) / (S : ℝ) ≤ (r1 / RF.toReal) ^ certKB :=
    (powBounds_sound hS_nat (by decide : certKB < 2 ^ 22) (by positivity) hr1R_lo hr1R_hi).1
  -- Step 2: Upper bound `∑ w_i b_i (t_i / R)^k ≤ rhsSumS3 / S^3`:
  let stepTailB : Nat → Nat → RadAtom → Nat := fun n acc r =>
    let bLo := (r.tNum * certRDen * S) / (r.tDen * certRNum)
    let bHi := divCeil (r.tNum * certRDen * S) (r.tDen * certRNum)
    let (_, pHi) := powBounds S bLo bHi n
    acc + r.W * r.bHi * pHi
  set rhsSumS3 := certRadAtoms.foldl (stepTailB certKB) 0
  have hrhs_le : (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
      (cert5275.tRad i) ^ k) / RF.toReal ^ k ≤ (rhsSumS3 : ℝ) / (S : ℝ) ^ 3 := by
    have h1 := cert5275_radBetaSum_le_list k
    have h2 : (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
          ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k).sum / RF.toReal ^ k =
        (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
          (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum := by
      rw [← list_map_div_const_sum]
      exact congrArg List.sum (List.map_congr_left fun r _ => by rw [mul_div_assoc, ← div_pow])
    have hfold : ∀ (n : Nat), n < 2 ^ 22 → n ≤ k →
        ∀ (rs : List RadAtom), (∀ r ∈ rs, r ∈ certRadAtoms) → ∀ acc : Nat,
        (rs.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
          (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum ≤
        (((rs.foldl (stepTailB n) acc : Nat) : ℝ) - (acc : ℝ)) / (S : ℝ) ^ 3 := by
      intro n hn hnk rs
      induction rs with
      | nil => intro _ acc; simp
      | cons r tl ih =>
        intro hrs acc
        have hr := hrs r (by simp)
        have henc := certRadAtoms_enclosures r hr
        have ht_pos : 0 < (r.tNum : ℝ) / (r.tDen : ℝ) :=
          lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
        have htR_le1 : ((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal ≤ 1 := (div_le_one hR_pos).mpr henc.2.1
        have hrb := ratio_div_bounds hS_nat r hr
        have hpHi := (powBounds_sound (n := n) hS_nat hn (by positivity) hrb.1 hrb.2).2
        have hpow_k : (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k ≤
            (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ n :=
          pow_le_pow_of_le_one (by positivity) htR_le1 hnk
        let bLo := (r.tNum * certRDen * S) / (r.tDen * certRNum)
        let bHi := divCeil (r.tNum * certRDen * S) (r.tDen * certRNum)
        rcases hp : powBounds S bLo bHi n with ⟨pLo, pHi⟩
        have hpHi' : (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ n ≤ (pHi : ℝ) / (S : ℝ) := by
          simpa [bLo, bHi, hp] using hpHi
        have hhd : ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
            (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k ≤
            ((r.W * r.bHi * pHi : Nat) : ℝ) / (S : ℝ) ^ 3 := by
          have heq : ((r.W * r.bHi * pHi : Nat) : ℝ) / (S : ℝ) ^ 3 =
              ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) * ((pHi : ℝ) / (S : ℝ)) := by push_cast; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hpow_k.trans hpHi') (by positivity)
        have hstep_eq : stepTailB n acc r = acc + r.W * r.bHi * pHi := by
          dsimp only [stepTailB]; rw [hp]
        have htl := ih (fun x hx => hrs x (by simp [hx])) (stepTailB n acc r)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hsp : (((tl.foldl (stepTailB n) (stepTailB n acc r) : Nat) : ℝ) - (acc : ℝ)) / (S : ℝ) ^ 3 =
            ((r.W * r.bHi * pHi : Nat) : ℝ) / (S : ℝ) ^ 3 +
            (((tl.foldl (stepTailB n) (stepTailB n acc r) : Nat) : ℝ) - ((stepTailB n acc r : Nat) : ℝ)) / (S : ℝ) ^ 3 := by
          rw [hstep_eq]; push_cast; ring
        rw [hsp]; exact add_le_add hhd htl
    have h3 := hfold certKB (by decide) hk certRadAtoms (fun _ hr => hr) 0
    simp only [Nat.cast_zero, sub_zero] at h3
    calc (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
            (cert5275.tRad i) ^ k) / RF.toReal ^ k
        ≤ (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
            ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k).sum / RF.toReal ^ k :=
          div_le_div_of_nonneg_right h1 (pow_nonneg hR_pos.le k)
      _ = (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
            (((r.tNum : ℝ) / (r.tDen : ℝ)) / RF.toReal) ^ k).sum := h2
      _ ≤ (rhsSumS3 : ℝ) / (S : ℝ) ^ 3 := h3
  -- Step 3: `nuHat k / R^k ≤ 1 / S` (immediate from `nuHat_high_bound`!):
  have hnu_Rk : cert5275.nuHat k / RF.toReal ^ k ≤ 1 / (S : ℝ) := by
    have hhi := nuHat_high_bound (k := k) (by unfold certKB at hk; unfold certKd; omega)
    have hnu_nn : 0 ≤ cert5275.nuHat k := by
      unfold HybridCert.nuHat
      exact Finset.sum_nonneg fun j _ => mul_nonneg (cert5275.hvKern j)
        (kernelWeight_nonneg (sq_nonneg _) (cert5275.hsKern j) k)
    have hle : cert5275.nuHat k / RF.toReal ^ k ≤ ((k : ℝ) + 2) * cert5275.nuHat k / cert5275.tau k := by
      unfold HybridCert.tau cert5275; dsimp only
      rw [div_div_eq_mul_div, pow_succ RF.toReal k]
      have hRk_pos : 0 < RF.toReal ^ k := pow_pos hR_pos k
      rw [div_le_div_iff₀ hRk_pos (mul_pos hRk_pos hR_pos)]
      have hfac : RF.toReal ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
        have : (1 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) := by nlinarith
        linarith
      calc cert5275.nuHat k * (RF.toReal ^ k * RF.toReal)
          = (cert5275.nuHat k * RF.toReal ^ k) * RF.toReal := by ring
        _ ≤ (cert5275.nuHat k * RF.toReal ^ k) * (((k : ℝ) + 2) * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hfac (mul_nonneg hnu_nn hRk_pos.le)
        _ = ((k : ℝ) + 2) * cert5275.nuHat k * ((k : ℝ) + 1) * RF.toReal ^ k := by ring
    exact hle.trans hhi
  -- Step 4: Decode `hchk` to `(rhsSumS3 / S^3 + 1/S) ≤ gammaLo * (1 - r2) * (r2 - r1) * (lhsPowLo / S)`:
  have hsub1 : certR2Num ≤ certR2Den := by decide
  have hsub2 : certR1Num * certR2Den ≤ certR2Num * certR1Den := by decide
  have hchkR : (rhsSumS3 : ℝ) / (S : ℝ) ^ 3 + 1 / (S : ℝ) ≤
      gammaLoF.toReal * (1 - r2) * (r2 - r1) * ((lhsPowLo : ℝ) / (S : ℝ)) := by
    have h1 : (((certGammaDen * certR2Den * certR2Den * certR1Den * (rhsSumS3 + S * S) : Nat) : ℝ)) ≤
        (((certGammaNum * (certR2Den - certR2Num) * (certR2Num * certR1Den - certR1Num * certR2Den) *
          lhsPowLo * S * S : Nat) : ℝ)) := by exact_mod_cast hchk
    push_cast [Nat.cast_sub hsub1, Nat.cast_sub hsub2] at h1
    have hD_pos : (0 : ℝ) < (certGammaDen : ℝ) * (certR2Den : ℝ) * (certR2Den : ℝ) * (certR1Den : ℝ) * (S : ℝ) ^ 3 := by
      unfold certGammaDen certR2Den certR1Den; positivity
    have hdiv := div_le_div_of_nonneg_right h1 hD_pos.le
    have hL : ((certGammaDen : ℝ) * (certR2Den : ℝ) * (certR2Den : ℝ) * (certR1Den : ℝ) *
        ((rhsSumS3 : ℝ) + (S : ℝ) * (S : ℝ))) /
        ((certGammaDen : ℝ) * (certR2Den : ℝ) * (certR2Den : ℝ) * (certR1Den : ℝ) * (S : ℝ) ^ 3) =
        (rhsSumS3 : ℝ) / (S : ℝ) ^ 3 + 1 / (S : ℝ) := by
      have hgd : (certGammaDen : ℝ) ≠ 0 := by norm_num [certGammaDen]
      have hr2d : (certR2Den : ℝ) ≠ 0 := by norm_num [certR2Den]
      have hr1d : (certR1Den : ℝ) ≠ 0 := by norm_num [certR1Den]
      field_simp [hgd, hr2d, hr1d, hS_pos.ne']
    have hR : ((certGammaNum : ℝ) * ((certR2Den : ℝ) - (certR2Num : ℝ)) *
        ((certR2Num : ℝ) * (certR1Den : ℝ) - (certR1Num : ℝ) * (certR2Den : ℝ)) *
        (lhsPowLo : ℝ) * (S : ℝ) * (S : ℝ)) /
        ((certGammaDen : ℝ) * (certR2Den : ℝ) * (certR2Den : ℝ) * (certR1Den : ℝ) * (S : ℝ) ^ 3) =
        gammaLoF.toReal * (1 - r2) * (r2 - r1) * ((lhsPowLo : ℝ) / (S : ℝ)) := by
      dsimp only [r1, r2]; unfold gammaLoF QFrac.toReal
      have hgd : (certGammaDen : ℝ) ≠ 0 := by norm_num [certGammaDen]
      have hr2d : (certR2Den : ℝ) ≠ 0 := by norm_num [certR2Den]
      have hr1d : (certR1Den : ℝ) ≠ 0 := by norm_num [certR1Den]
      push_cast; field_simp [hgd, hr2d, hr1d, hS_pos.ne']
    linarith
  -- Step 5: `(r1 / R)^{certKB} ≤ (r1 / R)^k`, multiply by `R^k`, and use `JLower_ge_subinterval` + `0 ≤ tau k`!
  have h1_le_r1R : 1 ≤ r1 / RF.toReal := (one_le_div hR_pos).mpr hRr1
  have hpow_inc : (r1 / RF.toReal) ^ certKB ≤ (r1 / RF.toReal) ^ k :=
    pow_le_pow_right₀ h1_le_r1R hk
  have hc_tail_nn : 0 ≤ gammaLoF.toReal * (1 - r2) * (r2 - r1) := by
    have hg0 : 0 ≤ gammaLoF.toReal := by unfold gammaLoF certGammaNum certGammaDen QFrac.toReal; norm_num
    exact mul_nonneg (mul_nonneg hg0 (by linarith)) (by linarith)
  have hdiv_tot : ((∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
      (cert5275.tRad i) ^ k) + cert5275.nuHat k) / RF.toReal ^ k ≤
      gammaLoF.toReal * (1 - r2) * (r2 - r1) * (r1 / RF.toReal) ^ k := by
    rw [add_div]
    calc (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
            (cert5275.tRad i) ^ k) / RF.toReal ^ k + cert5275.nuHat k / RF.toReal ^ k
        ≤ (rhsSumS3 : ℝ) / (S : ℝ) ^ 3 + 1 / (S : ℝ) := add_le_add hrhs_le hnu_Rk
      _ ≤ gammaLoF.toReal * (1 - r2) * (r2 - r1) * ((lhsPowLo : ℝ) / (S : ℝ)) := hchkR
      _ ≤ gammaLoF.toReal * (1 - r2) * (r2 - r1) * (r1 / RF.toReal) ^ k :=
          mul_le_mul_of_nonneg_left (hlhsPow.trans hpow_inc) hc_tail_nn
  have hRk_pos : 0 < RF.toReal ^ k := pow_pos hR_pos k
  have hmul_Rk := (div_le_iff₀ hRk_pos).mp hdiv_tot
  have hJ_bound := JLower_ge_subinterval k hRr1 hr12 hr21
  have htau_nn : 0 ≤ cert5275.tau k := by unfold HybridCert.tau cert5275; dsimp only; positivity
  have hrhs_eq : gammaLoF.toReal * (1 - r2) * (r2 - r1) * (r1 / RF.toReal) ^ k * RF.toReal ^ k =
      gammaLoF.toReal * (1 - r2) * (r2 - r1) * r1 ^ k := by
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ hRk_pos.ne']
  linarith

/-! ### 7. Grand Finale: Global Conditions & Main Theorems (`c = 211 / 400 = 0.5275`) -/

theorem cert5275_condA (k : Nat) :
    cert5275.tau k ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k := by
  by_cases hlow : k ≤ certKd
  · exact (cert5275_low_degrees hlow).1
  · by_cases htail : certKA ≤ k
    · exact cert5275_tailA htail
    · obtain ⟨ab, hab_mem, h1, h2⟩ := checkCover_sound certBlocksA (certKd + 1) (certKA - 1)
        certCoverA_ok k (by omega) (by omega)
      have hab_chk := List.all_eq_true.mp certBlocksA_ok ab hab_mem
      have ha_lt : ab.1 < 2 ^ 22 := by
        have : k < certKA := by omega
        unfold certKA at this; omega
      exact checkBlockA_sound ha_lt hab_chk k h1 h2

theorem cert5275_condB (k : Nat) :
    (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ k) +
      cert5275.nuHat k ≤ cert5275.tau k + cert5275.JLower k := by
  by_cases hlow : k ≤ certKd
  · exact (cert5275_low_degrees hlow).2
  · by_cases htail : certKB ≤ k
    · exact cert5275_tailB htail
    · obtain ⟨ab, hab_mem, h1, h2⟩ := checkCover_sound certBlocksB (certKd + 1) (certKB - 1)
        certCoverB_ok k (by omega) (by omega)
      have hab_chk := List.all_eq_true.mp certBlocksB_ok ab hab_mem
      -- All blocks in `certBlocksB` satisfy `certKd + 1 ≤ ab.1`:
      have hab_lo : certKd + 1 ≤ ab.1 := by
        have hfirst : ∀ (bs : List (Nat × Nat)) (lo hi : Nat),
            checkCover lo hi bs = true → ∀ p ∈ bs, lo ≤ p.1 := by
          intro bs; induction bs with
          | nil => intro _ _ h; simp [checkCover] at h
          | cons hd tl ih =>
            intro lo hi h p hp
            rcases hd with ⟨a, b⟩
            cases tl with
            | nil =>
              unfold checkCover at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              simp only [List.mem_singleton] at hp; rw [hp]; omega
            | cons hd2 tl2 =>
              unfold checkCover at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              rcases List.mem_cons.mp hp with rfl | hp'
              · omega
              · have := ih (b + 1) hi h.2 p hp'; omega
        exact hfirst certBlocksB (certKd + 1) (certKB - 1) certCoverB_ok ab hab_mem
      have ha_lt : ab.1 + 1 < 2 ^ 22 := by
        have : k < certKB := by omega
        unfold certKB at this; omega
      exact checkBlockB_sound hab_lo ha_lt hab_chk k h1 h2

/-- **Main Admissibility Theorem (`c = 211 / 400 = 0.5275`)**:
`211 / 400` is admissible for Korenblum's maximum principle on the Bergman space `A²(D)`. -/
theorem korenblum_admissible_5275_aux : KorenblumAdmissible (211 / 400 : ℝ) := by
  have hc_eq : (211 / 400 : ℝ) = cF.toReal := by unfold cF QFrac.toReal; norm_num
  rw [hc_eq]
  intro f g hf hg hdom
  have hdomA : ∀ z ∈ annulus cF.toReal, ‖f z‖ ≤ ‖g z‖ := fun z hz => hdom z hz.1 hz.2
  have hPf := bergmanNormSq_eq_tsum hf.1
  have hPg := bergmanNormSq_eq_tsum hg.1
  -- Extract real-valued summability of `‖taylorCoeff f k‖^2 / (k + 1)` and `‖taylorCoeff g k‖^2 / (k + 1)`:
  have hsum_real : ∀ {h : ℂ → ℂ}, MemBergman h →
      Summable (fun k : ℕ => ‖taylorCoeff h k‖ ^ 2 / ((k : ℝ) + 1)) ∧
      bergmanNormSq h = ENNReal.ofReal (∑' k : ℕ, ‖taylorCoeff h k‖ ^ 2 / ((k : ℝ) + 1)) := by
    intro h hh
    have hP := bergmanNormSq_eq_tsum hh.1
    have hlt : (∑' k : ℕ, ENNReal.ofReal (‖taylorCoeff h k‖ ^ 2 / ((k : ℝ) + 1))) < ⊤ := by
      rw [← hP]; exact hh.2
    have hsum : Summable (fun k : ℕ => ‖taylorCoeff h k‖ ^ 2 / ((k : ℝ) + 1)) :=
      (ENNReal.summable_toReal hlt.ne).congr fun k =>
        ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (by positivity))
    refine ⟨hsum, ?_⟩
    rw [hP, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
  obtain ⟨hsum_f, hbf_eq⟩ := hsum_real hf
  obtain ⟨hsum_g, hbg_eq⟩ := hsum_real hg
  -- Apply `hybrid_moment_duality` to `x k = coeffX f g k`, `y k = coeffY f g k`:
  have hX_sum : Summable (fun k : ℕ => coeffX f g k / ((k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (coeffX_nonneg f g k) (by positivity))
      (fun k => div_le_div_of_nonneg_right (coeffX_le_norm_sq f g k) (by positivity)) hsum_f
  have hY_sum : Summable (fun k : ℕ => coeffY f g k / ((k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (coeffY_nonneg f g k) (by positivity))
      (fun k => div_le_div_of_nonneg_right (coeffY_le_norm_sq f g k) (by positivity)) hsum_g
  have hcircle : ∀ t : ℝ, cert5275.c ^ 2 ≤ t → t < 1 →
      (∑' k : ℕ, coeffX f g k * t ^ k) ≤ betaStrip cF.toReal t * (∑' k : ℕ, coeffY f g k * t ^ k) :=
    fun t ht1 ht2 => strip_circle_ineq cert5275.hc0 cert5275.hc1 ht1 ht2 hf.1 hg.1 hdomA
  have hkern : ∀ s : ℝ, 0 < s →
      (∑' k : ℕ, coeffX f g k * kernelWeight (cert5275.c ^ 2) s k) ≤
        (∑' k : ℕ, coeffY f g k * kernelWeight (cert5275.c ^ 2) s k) := by
    intro s hs
    have hK := annular_hardy_kernel_ineq cert5275.hc0 cert5275.hc1 hf.1 hg.1 hdomA hs
    -- Convert `∑ (|b_k|^2 - |a_k|^2) h_s(k) ≥ 0` to `∑ x_k h_s(k) ≤ ∑ y_k h_s(k)`:
    have hsum_fq : Summable (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 * (cert5275.c ^ 2) ^ k) := by
      have hP := (circle_parseval hf.1 cert5275.hc0.le cert5275.hc1).summable
      exact hP.congr fun k => by rw [pow_mul]
    have hsum_gq : Summable (fun k : ℕ => ‖taylorCoeff g k‖ ^ 2 * (cert5275.c ^ 2) ^ k) := by
      have hP := (circle_parseval hg.1 cert5275.hc0.le cert5275.hc1).summable
      exact hP.congr fun k => by rw [pow_mul]
    have hsf_k : Summable (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 * kernelWeight (cert5275.c ^ 2) s k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (kernelWeight_nonneg (sq_nonneg _) hs k))
        (fun k => mul_le_mul_of_nonneg_left (kernelWeight_le_one_add_div (sq_nonneg _) hs k) (sq_nonneg _))
        (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_fq.mul_left ((1 + s) / s))
    have hsg_k : Summable (fun k : ℕ => ‖taylorCoeff g k‖ ^ 2 * kernelWeight (cert5275.c ^ 2) s k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (kernelWeight_nonneg (sq_nonneg _) hs k))
        (fun k => mul_le_mul_of_nonneg_left (kernelWeight_le_one_add_div (sq_nonneg _) hs k) (sq_nonneg _))
        (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_gq.mul_left ((1 + s) / s))
    have hsX_k : Summable (fun k : ℕ => coeffX f g k * kernelWeight (cert5275.c ^ 2) s k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (kernelWeight_nonneg (sq_nonneg _) hs k))
        (fun k => mul_le_mul_of_nonneg_right (coeffX_le_norm_sq f g k) (kernelWeight_nonneg (sq_nonneg _) hs k)) hsf_k
    have hsY_k : Summable (fun k : ℕ => coeffY f g k * kernelWeight (cert5275.c ^ 2) s k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (kernelWeight_nonneg (sq_nonneg _) hs k))
        (fun k => mul_le_mul_of_nonneg_right (coeffY_le_norm_sq f g k) (kernelWeight_nonneg (sq_nonneg _) hs k)) hsg_k
    have hdiff : (∑' k : ℕ, coeffX f g k * kernelWeight (cert5275.c ^ 2) s k) -
        (∑' k : ℕ, coeffY f g k * kernelWeight (cert5275.c ^ 2) s k) =
        (∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 * kernelWeight (cert5275.c ^ 2) s k) -
        (∑' k : ℕ, ‖taylorCoeff g k‖ ^ 2 * kernelWeight (cert5275.c ^ 2) s k) := by
      rw [← hsX_k.tsum_sub hsY_k, ← hsf_k.tsum_sub hsg_k]
      congr 1; ext k
      have := coeffX_sub_coeffY f g k
      linear_combination kernelWeight (cert5275.c ^ 2) s k * this
    linarith
  have hbeta_nonneg : ∀ t : ℝ, cert5275.c ^ 2 ≤ t → t < 1 → 0 ≤ betaStrip cF.toReal t := by
    intro t _ _
    unfold betaStrip
    by_cases hteq : t ≤ cF.toReal ^ 2
    · rw [ite_eq_left_iff.mpr fun h => absurd hteq h]; exact zero_le_one
    · rw [ite_eq_right_iff.mpr fun h => absurd h hteq]
      set S := stripS cF.toReal (Real.sqrt t)
      set σ := (Real.sqrt (1 + S ^ 2))⁻¹
      have hσ_pos : 0 < σ := by positivity
      have hσ_le1 : σ ≤ 1 := by
        dsimp only [σ]
        rw [inv_le_one_iff₀]; right
        have : (1 : ℝ) ≤ 1 + S ^ 2 := by linarith [sq_nonneg S]
        simpa using Real.sqrt_le_sqrt this
      exact div_nonneg (by linarith) (by linarith)
  have hX_rad : ∀ t : ℝ, 0 ≤ t → t < 1 → Summable (fun k : ℕ => coeffX f g k * t ^ k) := by
    intro t ht0 ht1
    have hP := (circle_parseval hf.1 (Real.sqrt_nonneg t) (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0 ht1)).summable
    have hPf : Summable (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 * t ^ k) :=
      hP.congr fun k => by rw [pow_mul, Real.sq_sqrt ht0]
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (pow_nonneg ht0 k))
      (fun k => mul_le_mul_of_nonneg_right (coeffX_le_norm_sq f g k) (pow_nonneg ht0 k)) hPf
  have hY_rad : ∀ t : ℝ, 0 ≤ t → t < 1 → Summable (fun k : ℕ => coeffY f g k * t ^ k) := by
    intro t ht0 ht1
    have hP := (circle_parseval hg.1 (Real.sqrt_nonneg t) (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0 ht1)).summable
    have hPg : Summable (fun k : ℕ => ‖taylorCoeff g k‖ ^ 2 * t ^ k) :=
      hP.congr fun k => by rw [pow_mul, Real.sq_sqrt ht0]
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (pow_nonneg ht0 k))
      (fun k => mul_le_mul_of_nonneg_right (coeffY_le_norm_sq f g k) (pow_nonneg ht0 k)) hPg
  have hdual := hybrid_moment_duality cert5275 (betaStrip cF.toReal)
    hbeta_nonneg (fun t h1 h2 => gamma_strip_bound t h1 h2)
    (coeffX f g) (coeffY f g)
    (coeffX_nonneg f g) (coeffY_nonneg f g) hX_sum hY_sum hX_rad hY_rad
    hcircle hkern cert5275_condA
    (fun k => by linarith [cert5275_condB k])
  -- Convert `∑ coeffX / (k + 1) ≤ ∑ coeffY / (k + 1)` back to `bergmanNormSq f ≤ bergmanNormSq g`!
  have hnorm_le : (∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) ≤
      (∑' k : ℕ, ‖taylorCoeff g k‖ ^ 2 / ((k : ℝ) + 1)) := by
    have hdiff : (∑' k : ℕ, coeffX f g k / ((k : ℝ) + 1)) - (∑' k : ℕ, coeffY f g k / ((k : ℝ) + 1)) =
        (∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) - (∑' k : ℕ, ‖taylorCoeff g k‖ ^ 2 / ((k : ℝ) + 1)) := by
      rw [← hX_sum.tsum_sub hY_sum, ← hsum_f.tsum_sub hsum_g]
      congr 1; ext k
      have := coeffX_sub_coeffY f g k
      rw [← sub_div, ← sub_div, this]
    linarith
  rw [hbf_eq, hbg_eq]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- **Main Korenblum Constant Lower Bound (`211 / 400 = 0.5275 ≤ C_68`)**:
improves the standing unstarred bound (`0.4263`) by `+0.1012` in pure Lean 4.36.0. -/
theorem korenblum_const_ge_5275_aux : (211 / 400 : ℝ) ≤ korenblumConst :=
  le_korenblumConst_of_admissible (by norm_num) (by norm_num) korenblum_admissible_5275_aux

end Korenblum68a
