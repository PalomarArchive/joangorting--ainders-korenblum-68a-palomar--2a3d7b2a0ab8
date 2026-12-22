/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.BlockCheckers
public import Korenblum68a.StripEnclosures
public import Korenblum68a.HybridCriterion

/-!
# Soundness of Pure-`Nat` Arithmetic, `cert5275 : HybridCert`, and Low-Degree Verification (`0 ≤ k ≤ 960`)

Proves:
1. Exact soundness of `divCeil`, `powBoundsFuel`, `powBounds`, and `qPowTable`.
2. Construction of `cert5275 : HybridCert` from `certRadAtoms` and `certKernAtoms`.
3. Soundness of `evalKernAtomBounds` and `evalNuBounds` against `cert5275.nuHat`.
4. Soundness of `checkLowSlice`, establishing `A_k ≥ 0` and `B_k ≥ 0` for all `0 ≤ k ≤ 960`.
-/

open scoped BigOperators

@[expose] public section

namespace Korenblum68a

/-! ### 1. Exact `Nat` Floor / Ceil / Power Soundness -/

lemma nat_div_le_real_div (a b : Nat) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_le_divCeil (a : Nat) {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : Nat) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_pos]
  unfold divCeil
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

lemma scale_mul_floor_le {sc a b : Nat} {x y : ℝ} (hsc : 0 < sc)
    (hx : (a : ℝ) / (sc : ℝ) ≤ x) (hy : (b : ℝ) / (sc : ℝ) ≤ y) :
    (((a * b) / sc : Nat) : ℝ) / (sc : ℝ) ≤ x * y := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (sc : ℝ) := by positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) / (sc : ℝ) := by positivity
  calc (((a * b) / sc : Nat) : ℝ) / (sc : ℝ)
      ≤ (((a * b : Nat) : ℝ) / (sc : ℝ)) / (sc : ℝ) :=
        div_le_div_of_nonneg_right (nat_div_le_real_div (a * b) sc) hscR.le
    _ = ((a : ℝ) / (sc : ℝ)) * ((b : ℝ) / (sc : ℝ)) := by push_cast; ring
    _ ≤ x * y := mul_le_mul hx hy hb0 (ha0.trans hx)

lemma scale_mul_le_ceil {sc a b : Nat} {x y : ℝ} (hsc : 0 < sc)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (sc : ℝ)) (hy : y ≤ (b : ℝ) / (sc : ℝ)) :
    x * y ≤ ((divCeil (a * b) sc : Nat) : ℝ) / (sc : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  calc x * y
      ≤ ((a : ℝ) / (sc : ℝ)) * ((b : ℝ) / (sc : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = (((a * b : Nat) : ℝ) / (sc : ℝ)) / (sc : ℝ) := by push_cast; ring
    _ ≤ ((divCeil (a * b) sc : Nat) : ℝ) / (sc : ℝ) :=
        div_le_div_of_nonneg_right (real_div_le_divCeil (a * b) hsc) hscR.le

theorem powBoundsFuel_sound (fuel : Nat) :
    ∀ {sc bLo bHi n rLo rHi : Nat} {x acc : ℝ},
      0 < sc → n < 2 ^ fuel → 0 ≤ x → 0 ≤ acc →
      (bLo : ℝ) / (sc : ℝ) ≤ x → x ≤ (bHi : ℝ) / (sc : ℝ) →
      (rLo : ℝ) / (sc : ℝ) ≤ acc → acc ≤ (rHi : ℝ) / (sc : ℝ) →
      ((powBoundsFuel fuel sc bLo bHi n rLo rHi).1 : ℝ) / (sc : ℝ) ≤ acc * x ^ n ∧
      acc * x ^ n ≤ ((powBoundsFuel fuel sc bLo bHi n rLo rHi).2 : ℝ) / (sc : ℝ) := by
  induction fuel with
  | zero =>
    intro sc bLo bHi n rLo rHi x acc _ hn _ _ _ _ hrLo hrHi
    have hn0 : n = 0 := by omega
    subst hn0
    simpa [powBoundsFuel] using And.intro hrLo hrHi
  | succ f ih =>
    intro sc bLo bHi n rLo rHi x acc hsc hn hx0 hacc0 hbLo hbHi hrLo hrHi
    unfold powBoundsFuel
    by_cases hn0 : n = 0
    · subst hn0; simpa using And.intro hrLo hrHi
    simp only [beq_iff_eq, hn0, ↓reduceIte]
    set rLo' := if n % 2 = 1 then (rLo * bLo) / sc else rLo
    set rHi' := if n % 2 = 1 then divCeil (rHi * bHi) sc else rHi
    set acc' := if n % 2 = 1 then acc * x else acc
    have hacc'0 : 0 ≤ acc' := by
      dsimp only [acc']; split_ifs <;> positivity
    have hrLo' : (rLo' : ℝ) / (sc : ℝ) ≤ acc' := by
      dsimp only [rLo', acc']
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]; exact scale_mul_floor_le hsc hrLo hbLo
      · simp only [hodd, ↓reduceIte]; exact hrLo
    have hrHi' : acc' ≤ (rHi' : ℝ) / (sc : ℝ) := by
      dsimp only [rHi', acc']
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]; exact scale_mul_le_ceil hsc hacc0 hx0 hrHi hbHi
      · simp only [hodd, ↓reduceIte]; exact hrHi
    have hpow_eq : acc * x ^ n = acc' * (x * x) ^ (n / 2) := by
      dsimp only [acc']
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        conv_lhs => rw [hdiv, hodd, pow_add, pow_one, pow_mul]
        rw [sq]; ring
      · have hev : n % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        conv_lhs => rw [hdiv, hev, add_zero, pow_mul]
        rw [sq]
    by_cases hn'0 : n / 2 = 0
    · simp only [hn'0, ↓reduceIte]
      rw [hpow_eq, hn'0, pow_zero, mul_one]
      exact ⟨hrLo', hrHi'⟩
    · simp only [hn'0, ↓reduceIte]
      rw [hpow_eq]
      have hn'_lt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ']
        omega
      exact ih hsc hn'_lt (mul_nonneg hx0 hx0) hacc'0
        (scale_mul_floor_le hsc hbLo hbLo)
        (scale_mul_le_ceil hsc hx0 hx0 hbHi hbHi)
        hrLo' hrHi'

theorem powBounds_sound {sc bLo bHi n : Nat} {x : ℝ}
    (hsc : 0 < sc) (hn : n < 2 ^ 22) (hx0 : 0 ≤ x)
    (hbLo : (bLo : ℝ) / (sc : ℝ) ≤ x) (hbHi : x ≤ (bHi : ℝ) / (sc : ℝ)) :
    ((powBounds sc bLo bHi n).1 : ℝ) / (sc : ℝ) ≤ x ^ n ∧
    x ^ n ≤ ((powBounds sc bLo bHi n).2 : ℝ) / (sc : ℝ) := by
  have hsc0 : (sc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsc.ne'
  have h := powBoundsFuel_sound 22 hsc hn hx0 zero_le_one hbLo hbHi
    (by rw [div_self hsc0]) (by rw [div_self hsc0])
  simpa [powBounds] using h

/-! ### 2. `cert5275 : HybridCert` & List/Finset Bridges -/

lemma certRadAtoms_get_enclosures (i : Fin certRadAtoms.length) :
    let r := certRadAtoms[i]
    let t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    cF.toReal ^ 2 ≤ t ∧ t ≤ RF.toReal ∧
    ((r.aLo : ℝ) / (certScale : ℝ) ≤ Real.log (RF.toReal / t) ∧
      Real.log (RF.toReal / t) ≤ (r.aHi : ℝ) / (certScale : ℝ)) ∧
    betaStrip cF.toReal t ≤ (r.bHi : ℝ) / (certScale : ℝ) :=
  certRadAtoms_enclosures certRadAtoms[i] (List.getElem_mem i.isLt)

lemma certKernAtoms_all_valid : ∀ ka ∈ certKernAtoms, checkKernAtom ka = true := by
  intro ka hka
  unfold certKernAtoms at hka
  rw [List.mem_flatMap] at hka
  obtain ⟨ch, hch, hka_ch⟩ := hka
  have hchk := List.all_eq_true.mp certKernChunks_valid ch hch
  unfold checkKernChunk at hchk
  simp only [Bool.and_eq_true] at hchk
  have hka_all := List.all_eq_true.mp hchk.2 ka hka_ch
  simp only [Bool.and_eq_true] at hka_all
  exact hka_all.1.1

lemma checkKernAtom_props {ka : KernAtom} (h : checkKernAtom ka = true) :
    0 < ka.cDen ∧ ka.m ≤ certMMax ∧ ka.cNum ≤ ka.cDen ∧
    qF.toReal < (ka.cNum : ℝ) / (ka.cDen : ℝ) ∧
    (ka.cNum : ℝ) / (ka.cDen : ℝ) ≤ 1 ∧
    0 < (ka.cNum : ℝ) / (ka.cDen : ℝ) := by
  unfold checkKernAtom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd_pos, hm_le⟩, hcn_le⟩, hq_lt⟩ := h
  have hdR : (0 : ℝ) < (ka.cDen : ℝ) := Nat.cast_pos.mpr hd_pos
  have hqR : qF.toReal < (ka.cNum : ℝ) / (ka.cDen : ℝ) := by
    unfold qF QFrac.toReal; dsimp only; push_cast
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 160000) hdR]
    have hq_lt' : (certQNum : ℝ) * (ka.cDen : ℝ) < (ka.cNum : ℝ) * (certQDen : ℝ) := by
      exact_mod_cast hq_lt
    unfold certQNum certQDen at hq_lt'; push_cast at hq_lt'
    linarith
  have hle1 : (ka.cNum : ℝ) / (ka.cDen : ℝ) ≤ 1 :=
    (div_le_one hdR).mpr (Nat.cast_le.mpr hcn_le)
  have hpos : 0 < (ka.cNum : ℝ) / (ka.cDen : ℝ) :=
    lt_trans (by unfold qF QFrac.toReal; norm_num) hqR
  exact ⟨hd_pos, hm_le, hcn_le, hqR, hle1, hpos⟩

/-- The certified Strip S1 `HybridCert` for `c = 211 / 400 = 0.5275`, `R = 49999 / 50000`. -/
noncomputable def cert5275 : HybridCert where
  c := cF.toReal
  hc0 := by unfold cF QFrac.toReal; norm_num
  hc1 := by unfold cF QFrac.toReal; norm_num
  R := RF.toReal
  hRq := by unfold cF RF QFrac.toReal; norm_num
  hR1 := by unfold RF QFrac.toReal; norm_num
  nRad := certRadAtoms.length
  tRad := fun i => ((certRadAtoms[i]).tNum : ℝ) / ((certRadAtoms[i]).tDen : ℝ)
  wRad := fun i => ((certRadAtoms[i]).W : ℝ) / (certScale : ℝ)
  htRad := fun i => ⟨(certRadAtoms_get_enclosures i).1, (certRadAtoms_get_enclosures i).2.1⟩
  hwRad := fun _ => by positivity
  nKern := certKernAtoms.length
  sKern := fun j =>
    (((certKernAtoms[j]).cNum : ℝ) / ((certKernAtoms[j]).cDen : ℝ)) *
      (cF.toReal ^ 2) ^ (certKernAtoms[j]).m
  vKern := fun j => ((certKernAtoms[j]).V : ℝ) / (certScale : ℝ)
  hsKern := fun j => by
    have hp := checkKernAtom_props (certKernAtoms_all_valid _ (List.getElem_mem j.isLt))
    have hq_pos : (0 : ℝ) < cF.toReal ^ 2 := by unfold cF QFrac.toReal; norm_num
    exact mul_pos hp.2.2.2.2.2 (pow_pos hq_pos _)
  hvKern := fun _ => by positivity
  γR := gammaLoF.toReal
  hγR := by unfold gammaLoF certGammaNum certGammaDen QFrac.toReal; norm_num

/-- Real value of a single kernel atom's contribution `v_ka * kernelWeight q s_ka k`. -/
noncomputable def kernAtomTerm (k : Nat) (ka : KernAtom) : ℝ :=
  ((ka.V : ℝ) / (certScale : ℝ)) *
    kernelWeight (cF.toReal ^ 2) (((ka.cNum : ℝ) / (ka.cDen : ℝ)) * (cF.toReal ^ 2) ^ ka.m) k

lemma fin_sum_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => f (hd :: tl)[i])

lemma cert5275_nuHat_eq_chunks (k : Nat) :
    cert5275.nuHat k = (certKernChunks.map fun ch => (ch.atoms.map (kernAtomTerm k)).sum).sum := by
  unfold HybridCert.nuHat cert5275
  dsimp only
  change (∑ j : Fin certKernAtoms.length, kernAtomTerm k certKernAtoms[j]) = _
  rw [fin_sum_eq_list_map_sum certKernAtoms (kernAtomTerm k)]
  unfold certKernAtoms
  induction certKernChunks with
  | nil => simp
  | cons ch tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih]

lemma cert5275_radSum_eq_list (k : Nat) :
    (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) =
      (certRadAtoms.map fun r =>
        ((r.W : ℝ) / (certScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k)).sum := by
  unfold cert5275; dsimp only
  exact fin_sum_eq_list_map_sum certRadAtoms
    (fun r => ((r.W : ℝ) / (certScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k))

lemma cert5275_radBetaSum_le_list (k : Nat) :
    (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ k) ≤
      (certRadAtoms.map fun r =>
        ((r.W : ℝ) / (certScale : ℝ)) * ((r.bHi : ℝ) / (certScale : ℝ)) *
          (((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k)).sum := by
  rw [← fin_sum_eq_list_map_sum certRadAtoms]
  refine Finset.sum_le_sum fun i _ => ?_
  have henc := certRadAtoms_get_enclosures i
  have ht0 : 0 ≤ ((certRadAtoms[i]).tNum : ℝ) / ((certRadAtoms[i]).tDen : ℝ) := by positivity
  have hw0 : 0 ≤ ((certRadAtoms[i]).W : ℝ) / (certScale : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henc.2.2.2 hw0) (pow_nonneg ht0 k)

/-! ### 3. `qPowTable`, `evalKernAtomBounds`, and `evalNuBounds` Soundness -/

lemma q_eq_c_sq : cF.toReal ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) := by
  unfold cF certQNum certQDen QFrac.toReal; norm_num

private lemma buildQTableAux_sound (n : Nat) :
    ∀ {lo hi : Nat} {base : ℝ}, 0 ≤ base →
      (lo : ℝ) / (certScale : ℝ) ≤ base → base ≤ (hi : ℝ) / (certScale : ℝ) →
      ∀ d ≤ n,
        ((listGetPair (buildQTableAux n lo hi) d).1 : ℝ) / (certScale : ℝ) ≤
          base * ((certQNum : ℝ) / (certQDen : ℝ)) ^ d ∧
        base * ((certQNum : ℝ) / (certQDen : ℝ)) ^ d ≤
          ((listGetPair (buildQTableAux n lo hi) d).2 : ℝ) / (certScale : ℝ) := by
  induction n with
  | zero =>
    intro lo hi base _ hlo hhi d hd
    have hd0 : d = 0 := by omega
    subst hd0
    simpa [buildQTableAux, listGetPair] using And.intro hlo hhi
  | succ m ih =>
    intro lo hi base hb0 hlo hhi d hd
    cases d with
    | zero => simpa [buildQTableAux, listGetPair] using And.intro hlo hhi
    | succ d' =>
      have hS_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
      have hqDen_pos : 0 < certQDen := by decide
      have hqDenR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr hqDen_pos
      have hlo' : (((lo * certQNum) / certQDen : Nat) : ℝ) / (certScale : ℝ) ≤
          base * ((certQNum : ℝ) / (certQDen : ℝ)) := by
        calc (((lo * certQNum) / certQDen : Nat) : ℝ) / (certScale : ℝ)
            ≤ (((lo * certQNum : Nat) : ℝ) / (certQDen : ℝ)) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
          _ = ((lo : ℝ) / (certScale : ℝ)) * ((certQNum : ℝ) / (certQDen : ℝ)) := by push_cast; ring
          _ ≤ base * ((certQNum : ℝ) / (certQDen : ℝ)) :=
              mul_le_mul_of_nonneg_right hlo (by positivity)
      have hhi' : base * ((certQNum : ℝ) / (certQDen : ℝ)) ≤
          ((divCeil (hi * certQNum) certQDen : Nat) : ℝ) / (certScale : ℝ) := by
        calc base * ((certQNum : ℝ) / (certQDen : ℝ))
            ≤ ((hi : ℝ) / (certScale : ℝ)) * ((certQNum : ℝ) / (certQDen : ℝ)) :=
              mul_le_mul_of_nonneg_right hhi (by positivity)
          _ = (((hi * certQNum : Nat) : ℝ) / (certQDen : ℝ)) / (certScale : ℝ) := by push_cast; ring
          _ ≤ ((divCeil (hi * certQNum) certQDen : Nat) : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (real_div_le_divCeil _ hqDen_pos) hS_pos.le
      have hstep := ih (mul_nonneg hb0 (by positivity)) hlo' hhi' d' (by omega)
      have hpow : base * ((certQNum : ℝ) / (certQDen : ℝ)) ^ (d' + 1) =
          (base * ((certQNum : ℝ) / (certQDen : ℝ))) * ((certQNum : ℝ) / (certQDen : ℝ)) ^ d' := by
        rw [pow_succ']; ring
      rw [hpow]
      simpa [buildQTableAux, listGetPair] using hstep

lemma qPowTable_sound {d : Nat} (hd : d ≤ certWBand) :
    ((listGetPair qPowTable d).1 : ℝ) / (certScale : ℝ) ≤ (cF.toReal ^ 2) ^ d ∧
    (cF.toReal ^ 2) ^ d ≤ ((listGetPair qPowTable d).2 : ℝ) / (certScale : ℝ) := by
  have hS0 : (certScale : ℝ) ≠ 0 := by norm_num [certScale]
  have h := buildQTableAux_sound certWBand (lo := certScale) (hi := certScale) (base := 1)
    zero_le_one (by rw [div_self hS0]) (by rw [div_self hS0]) d hd
  rw [one_mul, ← q_eq_c_sq] at h
  exact h

lemma qWHi_sound : (cF.toReal ^ 2) ^ certWBand ≤ ((listGetPair qPowTable certWBand).2 : ℝ) / (certScale : ℝ) :=
  (qPowTable_sound le_rfl).2

lemma qWHi_lt_scale : (listGetPair qPowTable certWBand).2 ≤ certScale := by
  decide

lemma kernelWeight_tail_right {q c : ℝ} {m k : Nat}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) (hkm : k + certWBand ≤ m) :
    1 - q ^ certWBand ≤ kernelWeight q (c * q ^ m) k ∧
    kernelWeight q (c * q ^ m) k ≤ 1 + q ^ certWBand := by
  unfold kernelWeight
  have hqk_pos : 0 < q ^ k := pow_pos hq0 k
  have hqm_pos : 0 < q ^ m := pow_pos hq0 m
  have hqm_le : q ^ m ≤ q ^ certWBand := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hqmk_le : q ^ (m - k) ≤ q ^ certWBand := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hsplit : q ^ m = q ^ k * q ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hrew : (1 + c * q ^ m) * q ^ k / (q ^ k + c * q ^ m) =
      (1 + c * q ^ m) / (1 + c * q ^ (m - k)) := by
    rw [hsplit]
    have hden1 : q ^ k + c * (q ^ k * q ^ (m - k)) = q ^ k * (1 + c * q ^ (m - k)) := by ring
    rw [hden1, mul_comm (1 + c * (q ^ k * q ^ (m - k))) (q ^ k),
      mul_div_mul_left _ _ hqk_pos.ne']
  rw [hrew]
  have hden_pos : 0 < 1 + c * q ^ (m - k) := by positivity
  constructor
  · rw [le_div_iff₀ hden_pos]
    have h1 : c * q ^ (m - k) ≤ q ^ certWBand := (mul_le_of_le_one_left (pow_nonneg hq0.le _) hc1).trans hqmk_le
    nlinarith [mul_nonneg hc0.le hqm_pos.le, sq_nonneg (q ^ certWBand)]
  · rw [div_le_iff₀ hden_pos]
    have h1 : c * q ^ m ≤ q ^ certWBand := (mul_le_of_le_one_left hqm_pos.le hc1).trans hqm_le
    nlinarith [mul_nonneg hc0.le (pow_nonneg hq0.le (m - k)), pow_nonneg hq0.le certWBand]

lemma kernelWeight_tail_left {q c : ℝ} {m k : Nat}
    (hq0 : 0 < q) (hq1 : q < 1) (hc_gt : q < c) (h5 : (1 + q) / q ≤ 5) (hmk : m + certWBand ≤ k) :
    0 ≤ kernelWeight q (c * q ^ m) k ∧
    kernelWeight q (c * q ^ m) k ≤ 5 * q ^ certWBand := by
  have hc0 : 0 < c := hq0.trans hc_gt
  constructor
  · exact kernelWeight_nonneg hq0.le (mul_pos hc0 (pow_pos hq0 m)) k
  · unfold kernelWeight
    have hqm_pos : 0 < q ^ m := pow_pos hq0 m
    have hsplit : q ^ k = q ^ m * q ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hden_ge : c * q ^ m ≤ q ^ k + c * q ^ m := le_add_of_nonneg_left (pow_nonneg hq0.le k)
    have hqkm_le : q ^ (k - m) ≤ q ^ certWBand := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hnum_le : 1 + c * q ^ m ≤ 1 + c := by
      have : q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
      nlinarith
    have h1c_le : (1 + c) / c ≤ (1 + q) / q := by
      rw [div_le_div_iff₀ hc0 hq0]; linarith
    calc (1 + c * q ^ m) * q ^ k / (q ^ k + c * q ^ m)
        ≤ (1 + c * q ^ m) * q ^ k / (c * q ^ m) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 hqm_pos) hden_ge
      _ = ((1 + c * q ^ m) / c) * q ^ (k - m) := by rw [hsplit]; field_simp [hc0.ne', hqm_pos.ne']
      _ ≤ ((1 + c) / c) * q ^ certWBand :=
          mul_le_mul (div_le_div_of_nonneg_right hnum_le hc0.le) hqkm_le (pow_nonneg hq0.le _) (by positivity)
      _ ≤ 5 * q ^ certWBand := mul_le_mul_of_nonneg_right (h1c_le.trans h5) (pow_nonneg hq0.le _)

lemma evalKernAtomBounds_sound (k : Nat) {ka : KernAtom} (hka : checkKernAtom ka = true) :
    let qW := (listGetPair qPowTable certWBand).2
    let p := evalKernAtomBounds qPowTable qW k ka
    (p.1 : ℝ) / (certScale : ℝ) ≤
      kernelWeight (cF.toReal ^ 2) (((ka.cNum : ℝ) / (ka.cDen : ℝ)) * (cF.toReal ^ 2) ^ ka.m) k ∧
    kernelWeight (cF.toReal ^ 2) (((ka.cNum : ℝ) / (ka.cDen : ℝ)) * (cF.toReal ^ 2) ^ ka.m) k ≤
      (p.2 : ℝ) / (certScale : ℝ) := by
  set q := cF.toReal ^ 2
  set c := (ka.cNum : ℝ) / (ka.cDen : ℝ)
  set qW := (listGetPair qPowTable certWBand).2
  have hq0 : 0 < q := by dsimp only [q]; unfold cF QFrac.toReal; norm_num
  have hq1 : q < 1 := by dsimp only [q]; unfold cF QFrac.toReal; norm_num
  have h5 : (1 + q) / q ≤ 5 := by dsimp only [q]; unfold cF QFrac.toReal; norm_num
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
  have hqW_ge : q ^ certWBand ≤ (qW : ℝ) / (certScale : ℝ) := qWHi_sound
  have hqW_leS : qW ≤ certScale := qWHi_lt_scale
  obtain ⟨hd_pos, _, _, hq_lt_c, hc_le1, hc_pos⟩ := checkKernAtom_props hka
  have hq_lt_c' : q < c := by
    have : q = qF.toReal := by dsimp only [q]; unfold cF qF QFrac.toReal; norm_num
    rwa [this]
  have hdR_pos : (0 : ℝ) < (ka.cDen : ℝ) := Nat.cast_pos.mpr hd_pos
  unfold evalKernAtomBounds
  dsimp only
  by_cases hright : k + certWBand ≤ ka.m
  · simp only [hright, ↓reduceIte]
    obtain ⟨hlo, hhi⟩ := kernelWeight_tail_right hq0 hq1 hc_pos hc_le1 hright
    constructor
    · have hsub : ((certScale - qW : Nat) : ℝ) / (certScale : ℝ) = 1 - (qW : ℝ) / (certScale : ℝ) := by
        rw [Nat.cast_sub hqW_leS, sub_div, div_self hS_pos.ne']
      rw [hsub]; linarith
    · have hadd : ((certScale + qW : Nat) : ℝ) / (certScale : ℝ) = 1 + (qW : ℝ) / (certScale : ℝ) := by
        rw [Nat.cast_add, add_div, div_self hS_pos.ne']
      rw [hadd]; linarith
  · simp only [hright, ↓reduceIte]
    by_cases hleft : ka.m + certWBand ≤ k
    · simp only [hleft, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := kernelWeight_tail_left hq0 hq1 hq_lt_c' h5 hleft
      refine ⟨by simpa using hlo, ?_⟩
      have hmul : ((5 * qW : Nat) : ℝ) / (certScale : ℝ) = 5 * ((qW : ℝ) / (certScale : ℝ)) := by
        push_cast; ring
      rw [hmul]; linarith
    · simp only [hleft, ↓reduceIte]
      set qmPair := if ka.m < certWBand then listGetPair qPowTable ka.m else (0, qW)
      have hqm_bounds : (qmPair.1 : ℝ) / (certScale : ℝ) ≤ q ^ ka.m ∧
          q ^ ka.m ≤ (qmPair.2 : ℝ) / (certScale : ℝ) := by
        dsimp only [qmPair]
        by_cases hm_lt : ka.m < certWBand
        · simp only [hm_lt, ↓reduceIte]; exact qPowTable_sound hm_lt.le
        · simp only [hm_lt, ↓reduceIte]
          refine ⟨by simp [pow_nonneg hq0.le], ?_⟩
          exact (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans hqW_ge
      set numLo := ka.cDen * certScale + ka.cNum * qmPair.1
      set numHi := ka.cDen * certScale + ka.cNum * qmPair.2
      have hnum_lo : (numLo : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ)) ≤ 1 + c * q ^ ka.m := by
        dsimp only [numLo, c]
        have heq : (((ka.cDen * certScale + ka.cNum * qmPair.1 : Nat) : ℝ)) / ((ka.cDen : ℝ) * (certScale : ℝ)) =
            1 + ((ka.cNum : ℝ) / (ka.cDen : ℝ)) * ((qmPair.1 : ℝ) / (certScale : ℝ)) := by
          push_cast; field_simp [hdR_pos.ne', hS_pos.ne']
        rw [heq]; linarith [mul_le_mul_of_nonneg_left hqm_bounds.1 hc_pos.le]
      have hnum_hi : 1 + c * q ^ ka.m ≤ (numHi : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ)) := by
        dsimp only [numHi, c]
        have heq : (((ka.cDen * certScale + ka.cNum * qmPair.2 : Nat) : ℝ)) / ((ka.cDen : ℝ) * (certScale : ℝ)) =
            1 + ((ka.cNum : ℝ) / (ka.cDen : ℝ)) * ((qmPair.2 : ℝ) / (certScale : ℝ)) := by
          push_cast; field_simp [hdR_pos.ne', hS_pos.ne']
        rw [heq]; linarith [mul_le_mul_of_nonneg_left hqm_bounds.2 hc_pos.le]
      by_cases hkm : k ≤ ka.m
      · simp only [hkm, ↓reduceIte]
        have hd_le : ka.m - k ≤ certWBand := by omega
        have hqd := qPowTable_sound hd_le
        set d := ka.m - k
        set qdPair := listGetPair qPowTable d
        set denLo := ka.cDen * certScale + ka.cNum * qdPair.1
        set denHi := ka.cDen * certScale + ka.cNum * qdPair.2
        have hdenLo_pos : 0 < denLo := Nat.add_pos_left (Nat.mul_pos hd_pos (by decide)) _
        have hdenHi_pos : 0 < denHi := Nat.add_pos_left (Nat.mul_pos hd_pos (by decide)) _
        have hden_lo : (denLo : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ)) ≤ 1 + c * q ^ d := by
          dsimp only [denLo, c]
          have heq : (((ka.cDen * certScale + ka.cNum * qdPair.1 : Nat) : ℝ)) / ((ka.cDen : ℝ) * (certScale : ℝ)) =
              1 + ((ka.cNum : ℝ) / (ka.cDen : ℝ)) * ((qdPair.1 : ℝ) / (certScale : ℝ)) := by
            push_cast; field_simp [hdR_pos.ne', hS_pos.ne']
          rw [heq]; linarith [mul_le_mul_of_nonneg_left hqd.1 hc_pos.le]
        have hden_hi : 1 + c * q ^ d ≤ (denHi : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ)) := by
          dsimp only [denHi, c]
          have heq : (((ka.cDen * certScale + ka.cNum * qdPair.2 : Nat) : ℝ)) / ((ka.cDen : ℝ) * (certScale : ℝ)) =
              1 + ((ka.cNum : ℝ) / (ka.cDen : ℝ)) * ((qdPair.2 : ℝ) / (certScale : ℝ)) := by
            push_cast; field_simp [hdR_pos.ne', hS_pos.ne']
          rw [heq]; linarith [mul_le_mul_of_nonneg_left hqd.2 hc_pos.le]
        have hsplit : q ^ ka.m = q ^ k * q ^ d := by rw [← pow_add, Nat.add_sub_of_le hkm]
        have hkw_eq : kernelWeight q (c * q ^ ka.m) k = (1 + c * q ^ ka.m) / (1 + c * q ^ d) := by
          unfold kernelWeight; rw [hsplit]
          have hqk_pos : 0 < q ^ k := pow_pos hq0 k
          have : q ^ k + c * (q ^ k * q ^ d) = q ^ k * (1 + c * q ^ d) := by ring
          rw [this, mul_comm (1 + c * (q ^ k * q ^ d)) (q ^ k), mul_div_mul_left _ _ hqk_pos.ne']
        rw [hkw_eq]
        have h1d_pos : 0 < 1 + c * q ^ d := by positivity
        constructor
        · calc (((numLo * certScale) / denHi : Nat) : ℝ) / (certScale : ℝ)
              ≤ (((numLo * certScale : Nat) : ℝ) / (denHi : ℝ)) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
            _ = ((numLo : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ))) /
                  ((denHi : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ))) := by
                push_cast; field_simp [hS_pos.ne', hdR_pos.ne', (Nat.cast_pos.mpr hdenHi_pos).ne']
            _ ≤ (1 + c * q ^ ka.m) / (1 + c * q ^ d) :=
                div_le_div₀ (by positivity) hnum_lo h1d_pos hden_hi
        · calc (1 + c * q ^ ka.m) / (1 + c * q ^ d)
              ≤ ((numHi : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ))) /
                  ((denLo : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ))) :=
                div_le_div₀ (by positivity) hnum_hi (by positivity) hden_lo
            _ = (((numHi * certScale : Nat) : ℝ) / (denLo : ℝ)) / (certScale : ℝ) := by
                push_cast; field_simp [hS_pos.ne', hdR_pos.ne', (Nat.cast_pos.mpr hdenLo_pos).ne']
            _ ≤ ((divCeil (numHi * certScale) denLo : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (real_div_le_divCeil _ hdenLo_pos) hS_pos.le
      · simp only [hkm, ↓reduceIte] -- `ka.m < k`, `d = k - ka.m < certWBand`
        have hd_le : k - ka.m ≤ certWBand := by omega
        have hqd := qPowTable_sound hd_le
        set d := k - ka.m
        set qdPair := listGetPair qPowTable d
        have hsplit : q ^ k = q ^ ka.m * q ^ d := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hkw_eq : kernelWeight q (c * q ^ ka.m) k = (1 + c * q ^ ka.m) * (q ^ d / (q ^ d + c)) := by
          unfold kernelWeight; rw [hsplit]
          have hqm_pos : 0 < q ^ ka.m := pow_pos hq0 ka.m
          have : q ^ ka.m * q ^ d + c * q ^ ka.m = q ^ ka.m * (q ^ d + c) := by ring
          rw [this]; field_simp [hqm_pos.ne', (show q ^ d + c ≠ 0 by positivity)]
        rw [hkw_eq]
        have hcn_pos : 0 < ka.cNum := by
          by_contra h0; have : ka.cNum = 0 := by omega
          rw [this] at hc_pos; simp at hc_pos
        have hrDenLo_pos : 0 < ka.cDen * qdPair.1 + ka.cNum * certScale :=
          Nat.add_pos_right _ (Nat.mul_pos hcn_pos (by decide))
        have hrDenHi_pos : 0 < ka.cDen * qdPair.2 + ka.cNum * certScale :=
          Nat.add_pos_right _ (Nat.mul_pos hcn_pos (by decide))
        have hrLo_le : (((ka.cDen * qdPair.1 * certScale) / (ka.cDen * qdPair.1 + ka.cNum * certScale) : Nat) : ℝ) /
            (certScale : ℝ) ≤ q ^ d / (q ^ d + c) := by
          have h1 : (((ka.cDen * qdPair.1 * certScale) / (ka.cDen * qdPair.1 + ka.cNum * certScale) : Nat) : ℝ) /
              (certScale : ℝ) ≤ ((qdPair.1 : ℝ) / (certScale : ℝ)) / ((qdPair.1 : ℝ) / (certScale : ℝ) + c) := by
            calc (((ka.cDen * qdPair.1 * certScale) / (ka.cDen * qdPair.1 + ka.cNum * certScale) : Nat) : ℝ) / (certScale : ℝ)
                ≤ (((ka.cDen * qdPair.1 * certScale : Nat) : ℝ) / ((ka.cDen * qdPair.1 + ka.cNum * certScale : Nat) : ℝ)) /
                    (certScale : ℝ) :=
                  div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
              _ = ((qdPair.1 : ℝ) / (certScale : ℝ)) / ((qdPair.1 : ℝ) / (certScale : ℝ) + c) := by
                  dsimp only [c]; push_cast
                  have hne : (qdPair.1 : ℝ) / (certScale : ℝ) + (ka.cNum : ℝ) / (ka.cDen : ℝ) ≠ 0 := by positivity
                  field_simp [hS_pos.ne', hdR_pos.ne', (Nat.cast_pos.mpr hrDenLo_pos).ne', hne]
          have hmono : ((qdPair.1 : ℝ) / (certScale : ℝ)) / ((qdPair.1 : ℝ) / (certScale : ℝ) + c) ≤
              q ^ d / (q ^ d + c) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hqd.1, hc_pos]
          exact h1.trans hmono
        have hrHi_ge : q ^ d / (q ^ d + c) ≤
            ((divCeil (ka.cDen * qdPair.2 * certScale) (ka.cDen * qdPair.2 + ka.cNum * certScale) : Nat) : ℝ) /
            (certScale : ℝ) := by
          have hmono : q ^ d / (q ^ d + c) ≤
              ((qdPair.2 : ℝ) / (certScale : ℝ)) / ((qdPair.2 : ℝ) / (certScale : ℝ) + c) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hqd.2, hc_pos]
          have h2 : ((qdPair.2 : ℝ) / (certScale : ℝ)) / ((qdPair.2 : ℝ) / (certScale : ℝ) + c) ≤
              ((divCeil (ka.cDen * qdPair.2 * certScale) (ka.cDen * qdPair.2 + ka.cNum * certScale) : Nat) : ℝ) /
              (certScale : ℝ) := by
            calc ((qdPair.2 : ℝ) / (certScale : ℝ)) / ((qdPair.2 : ℝ) / (certScale : ℝ) + c)
                = (((ka.cDen * qdPair.2 * certScale : Nat) : ℝ) / ((ka.cDen * qdPair.2 + ka.cNum * certScale : Nat) : ℝ)) /
                    (certScale : ℝ) := by
                  dsimp only [c]; push_cast
                  have hne : (qdPair.2 : ℝ) / (certScale : ℝ) + (ka.cNum : ℝ) / (ka.cDen : ℝ) ≠ 0 := by positivity
                  field_simp [hS_pos.ne', hdR_pos.ne', (Nat.cast_pos.mpr hrDenHi_pos).ne', hne]
              _ ≤ ((divCeil (ka.cDen * qdPair.2 * certScale) (ka.cDen * qdPair.2 + ka.cNum * certScale) : Nat) : ℝ) /
                    (certScale : ℝ) :=
                  div_le_div_of_nonneg_right (real_div_le_divCeil _ hrDenHi_pos) hS_pos.le
          exact hmono.trans h2
        set rLo := (ka.cDen * qdPair.1 * certScale) / (ka.cDen * qdPair.1 + ka.cNum * certScale)
        set rHi := divCeil (ka.cDen * qdPair.2 * certScale) (ka.cDen * qdPair.2 + ka.cNum * certScale)
        have hcdS_pos : 0 < ka.cDen * certScale := Nat.mul_pos hd_pos (by decide)
        constructor
        · calc (((numLo * rLo) / (ka.cDen * certScale) : Nat) : ℝ) / (certScale : ℝ)
              ≤ (((numLo * rLo : Nat) : ℝ) / ((ka.cDen * certScale : Nat) : ℝ)) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
            _ = ((numLo : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ))) * ((rLo : ℝ) / (certScale : ℝ)) := by
                push_cast; ring
            _ ≤ (1 + c * q ^ ka.m) * (q ^ d / (q ^ d + c)) :=
                mul_le_mul hnum_lo hrLo_le (by positivity) (by positivity)
        · calc (1 + c * q ^ ka.m) * (q ^ d / (q ^ d + c))
              ≤ ((numHi : ℝ) / ((ka.cDen : ℝ) * (certScale : ℝ))) * ((rHi : ℝ) / (certScale : ℝ)) :=
                mul_le_mul hnum_hi hrHi_ge (by positivity) (by positivity)
            _ = (((numHi * rHi : Nat) : ℝ) / ((ka.cDen * certScale : Nat) : ℝ)) / (certScale : ℝ) := by
                push_cast; ring
            _ ≤ ((divCeil (numHi * rHi) (ka.cDen * certScale) : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (real_div_le_divCeil _ hcdS_pos) hS_pos.le
private lemma foldl_vSum_eq (atoms : List KernAtom) (acc : Nat) :
    atoms.foldl (fun a ka => a + ka.V) acc = acc + (atoms.map fun ka => ka.V).sum := by
  induction atoms generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; omega

private lemma evalNuBounds_chunk_sound (k : Nat) (ch : KernChunk) (hch : checkKernChunk ch = true)
    (accLo accHi : Nat) :
    let qW := (listGetPair qPowTable certWBand).2
    let S := certScale
    let res :=
      if k + certWBand ≤ ch.mMin then
        (accLo + ch.vSum * (S - qW), accHi + ch.vSum * (S + qW))
      else if ch.mMax + certWBand ≤ k then
        (accLo, accHi + ch.vSum * (5 * qW))
      else
        ch.atoms.foldl (fun (aLo, aHi) ka =>
          let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
          (aLo + ka.V * hLo, aHi + ka.V * hHi)) (accLo, accHi)
    ((res.1 : ℝ) - (accLo : ℝ)) / ((S : ℝ) ^ 2) ≤ (ch.atoms.map (kernAtomTerm k)).sum ∧
    (ch.atoms.map (kernAtomTerm k)).sum ≤ ((res.2 : ℝ) - (accHi : ℝ)) / ((S : ℝ) ^ 2) := by
  unfold checkKernChunk at hch
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
  obtain ⟨hvSum, hall⟩ := hch
  rw [foldl_vSum_eq, zero_add] at hvSum
  set qW := (listGetPair qPowTable certWBand).2
  set S := certScale
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; norm_num [certScale]
  have hq0 : (0 : ℝ) < cF.toReal ^ 2 := by unfold cF QFrac.toReal; norm_num
  have hq1 : cF.toReal ^ 2 < 1 := by unfold cF QFrac.toReal; norm_num
  have h5 : (1 + cF.toReal ^ 2) / cF.toReal ^ 2 ≤ 5 := by unfold cF QFrac.toReal; norm_num
  have hqW_ge : (cF.toReal ^ 2) ^ certWBand ≤ (qW : ℝ) / (S : ℝ) := qWHi_sound
  have hqW_leS : qW ≤ S := qWHi_lt_scale
  dsimp only
  split_ifs with hright hleft
  · -- Entire chunk in right tail: `k + certWBand ≤ ch.mMin ≤ ka.m`
    have hlo_each : ∀ ka ∈ ch.atoms,
        ((ka.V : ℝ) / (S : ℝ)) * (((S - qW : Nat) : ℝ) / (S : ℝ)) ≤ kernAtomTerm k ka := by
      intro ka hka
      have h1 := List.all_eq_true.mp hall ka hka
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨_, _, _, _, hc1, hc0⟩ := checkKernAtom_props h1.1.1
      have hkr := (kernelWeight_tail_right hq0 hq1 hc0 hc1 (m := ka.m) (k := k) (by omega)).1
      have hsub : ((S - qW : Nat) : ℝ) / (S : ℝ) = 1 - (qW : ℝ) / (S : ℝ) := by
        rw [Nat.cast_sub hqW_leS, sub_div, div_self hS_pos.ne']
      unfold kernAtomTerm
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hhi_each : ∀ ka ∈ ch.atoms,
        kernAtomTerm k ka ≤ ((ka.V : ℝ) / (S : ℝ)) * (((S + qW : Nat) : ℝ) / (S : ℝ)) := by
      intro ka hka
      have h1 := List.all_eq_true.mp hall ka hka
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨_, _, _, _, hc1, hc0⟩ := checkKernAtom_props h1.1.1
      have hkr := (kernelWeight_tail_right hq0 hq1 hc0 hc1 (m := ka.m) (k := k) (by omega)).2
      have hadd : ((S + qW : Nat) : ℝ) / (S : ℝ) = 1 + (qW : ℝ) / (S : ℝ) := by
        rw [Nat.cast_add, add_div, div_self hS_pos.ne']
      unfold kernAtomTerm
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsumV : ((ch.vSum : ℝ)) = (ch.atoms.map fun ka => (ka.V : ℝ)).sum := by
      rw [← hvSum]; induction ch.atoms with
      | nil => simp
      | cons hd tl ih => simp [ih]
    have hLo_eq : ((((accLo + ch.vSum * (S - qW) : Nat) : ℝ) - (accLo : ℝ)) / (S : ℝ) ^ 2) =
        (ch.atoms.map fun ka => ((ka.V : ℝ) / (S : ℝ)) * (((S - qW : Nat) : ℝ) / (S : ℝ))).sum := by
      have h1 : (((accLo + ch.vSum * (S - qW) : Nat) : ℝ) - (accLo : ℝ)) / (S : ℝ) ^ 2 =
          (ch.vSum : ℝ) * (((S - qW : Nat) : ℝ) / (S : ℝ) ^ 2) := by push_cast; ring
      rw [h1, hsumV]
      induction ch.atoms with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; rw [add_mul, ih]; ring
    have hHi_eq : ((((accHi + ch.vSum * (S + qW) : Nat) : ℝ) - (accHi : ℝ)) / (S : ℝ) ^ 2) =
        (ch.atoms.map fun ka => ((ka.V : ℝ) / (S : ℝ)) * (((S + qW : Nat) : ℝ) / (S : ℝ))).sum := by
      have h1 : (((accHi + ch.vSum * (S + qW) : Nat) : ℝ) - (accHi : ℝ)) / (S : ℝ) ^ 2 =
          (ch.vSum : ℝ) * (((S + qW : Nat) : ℝ) / (S : ℝ) ^ 2) := by push_cast; ring
      rw [h1, hsumV]
      induction ch.atoms with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; rw [add_mul, ih]; ring
    rw [hLo_eq, hHi_eq]
    constructor
    · exact List.sum_le_sum fun ka hka => hlo_each ka hka
    · exact List.sum_le_sum fun ka hka => hhi_each ka hka
  · -- Entire chunk in left tail: `ka.m + certWBand ≤ ch.mMax + certWBand ≤ k`
    have hlo_each : ∀ ka ∈ ch.atoms, (0 : ℝ) ≤ kernAtomTerm k ka := by
      intro ka hka
      have h1 := List.all_eq_true.mp hall ka hka
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨_, _, _, _, _, hc0⟩ := checkKernAtom_props h1.1.1
      unfold kernAtomTerm
      exact mul_nonneg (by positivity) (kernelWeight_nonneg hq0.le (mul_pos hc0 (pow_pos hq0 _)) k)
    have hhi_each : ∀ ka ∈ ch.atoms,
        kernAtomTerm k ka ≤ ((ka.V : ℝ) / (S : ℝ)) * (((5 * qW : Nat) : ℝ) / (S : ℝ)) := by
      intro ka hka
      have h1 := List.all_eq_true.mp hall ka hka
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨_, _, _, hq_lt_c, hc1, _⟩ := checkKernAtom_props h1.1.1
      have hq_lt_c' : cF.toReal ^ 2 < (ka.cNum : ℝ) / (ka.cDen : ℝ) := by
        have : cF.toReal ^ 2 = qF.toReal := by unfold cF qF QFrac.toReal; norm_num
        rwa [this]
      have hkl := (kernelWeight_tail_left hq0 hq1 hq_lt_c' h5 (m := ka.m) (k := k) (by omega)).2
      have hmul : ((5 * qW : Nat) : ℝ) / (S : ℝ) = 5 * ((qW : ℝ) / (S : ℝ)) := by push_cast; ring
      unfold kernAtomTerm
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsumV : ((ch.vSum : ℝ)) = (ch.atoms.map fun ka => (ka.V : ℝ)).sum := by
      rw [← hvSum]; induction ch.atoms with
      | nil => simp
      | cons hd tl ih => simp [ih]
    have hHi_eq : ((((accHi + ch.vSum * (5 * qW) : Nat) : ℝ) - (accHi : ℝ)) / (S : ℝ) ^ 2) =
        (ch.atoms.map fun ka => ((ka.V : ℝ) / (S : ℝ)) * (((5 * qW : Nat) : ℝ) / (S : ℝ))).sum := by
      have h1 : (((accHi + ch.vSum * (5 * qW) : Nat) : ℝ) - (accHi : ℝ)) / (S : ℝ) ^ 2 =
          (ch.vSum : ℝ) * (((5 * qW : Nat) : ℝ) / (S : ℝ) ^ 2) := by push_cast; ring
      rw [h1, hsumV]
      induction ch.atoms with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; rw [add_mul, ih]; ring
    constructor
    · simp only [sub_self, zero_div]
      exact List.sum_nonneg fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨ka, hka, rfl⟩ := hx; exact hlo_each ka hka
    · rw [hHi_eq]
      exact List.sum_le_sum fun ka hka => hhi_each ka hka
  · -- Active chunk: fold atom-by-atom via `evalKernAtomBounds_sound`!
    suffices hgen : ∀ (atoms : List KernAtom),
        (∀ ka ∈ atoms, checkKernAtom ka = true) →
        ∀ aLo aHi : Nat,
          let res := atoms.foldl (fun (x, y) ka =>
            let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
            (x + ka.V * hLo, y + ka.V * hHi)) (aLo, aHi)
          ((res.1 : ℝ) - (aLo : ℝ)) / (S : ℝ) ^ 2 ≤ (atoms.map (kernAtomTerm k)).sum ∧
          (atoms.map (kernAtomTerm k)).sum ≤ ((res.2 : ℝ) - (aHi : ℝ)) / (S : ℝ) ^ 2 by
      exact hgen ch.atoms (fun ka hka => by
        have h1 := List.all_eq_true.mp hall ka hka
        simp only [Bool.and_eq_true] at h1; exact h1.1.1) accLo accHi
    intro atoms hatoms
    induction atoms with
    | nil => intro aLo aHi; simp
    | cons hd tl ih =>
      intro aLo aHi
      have hhd := evalKernAtomBounds_sound k (hatoms hd (by simp))
      set p := evalKernAtomBounds qPowTable qW k hd
      have htl := ih (fun ka hka => hatoms ka (by simp [hka])) (aLo + hd.V * p.1) (aHi + hd.V * p.2)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hhd_lo : ((hd.V * p.1 : Nat) : ℝ) / (S : ℝ) ^ 2 ≤ kernAtomTerm k hd := by
        unfold kernAtomTerm
        have : ((hd.V * p.1 : Nat) : ℝ) / (S : ℝ) ^ 2 = ((hd.V : ℝ) / (S : ℝ)) * ((p.1 : ℝ) / (S : ℝ)) := by
          push_cast; ring
        rw [this]; exact mul_le_mul_of_nonneg_left hhd.1 (by positivity)
      have hhd_hi : kernAtomTerm k hd ≤ ((hd.V * p.2 : Nat) : ℝ) / (S : ℝ) ^ 2 := by
        unfold kernAtomTerm
        have : ((hd.V * p.2 : Nat) : ℝ) / (S : ℝ) ^ 2 = ((hd.V : ℝ) / (S : ℝ)) * ((p.2 : ℝ) / (S : ℝ)) := by
          push_cast; ring
        rw [this]; exact mul_le_mul_of_nonneg_left hhd.2 (by positivity)
      constructor
      · have hsplit : ((tl.foldl (fun (x, y) ka =>
            let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
            (x + ka.V * hLo, y + ka.V * hHi)) (aLo + hd.V * p.1, aHi + hd.V * p.2)).1 - (aLo : ℝ)) / (S : ℝ) ^ 2 =
            ((hd.V * p.1 : Nat) : ℝ) / (S : ℝ) ^ 2 +
            ((tl.foldl (fun (x, y) ka =>
              let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
              (x + ka.V * hLo, y + ka.V * hHi)) (aLo + hd.V * p.1, aHi + hd.V * p.2)).1 -
              ((aLo + hd.V * p.1 : Nat) : ℝ)) / (S : ℝ) ^ 2 := by push_cast; ring
        rw [hsplit]; exact add_le_add hhd_lo htl.1
      · have hsplit : ((tl.foldl (fun (x, y) ka =>
            let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
            (x + ka.V * hLo, y + ka.V * hHi)) (aLo + hd.V * p.1, aHi + hd.V * p.2)).2 - (aHi : ℝ)) / (S : ℝ) ^ 2 =
            ((hd.V * p.2 : Nat) : ℝ) / (S : ℝ) ^ 2 +
            ((tl.foldl (fun (x, y) ka =>
              let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
              (x + ka.V * hLo, y + ka.V * hHi)) (aLo + hd.V * p.1, aHi + hd.V * p.2)).2 -
              ((aHi + hd.V * p.2 : Nat) : ℝ)) / (S : ℝ) ^ 2 := by push_cast; ring
        rw [hsplit]; exact add_le_add hhd_hi htl.2

theorem evalNuBounds_sound (k : Nat) :
    let qW := (listGetPair qPowTable certWBand).2
    let p := evalNuBounds qPowTable qW k
    (p.1 : ℝ) / ((certScale : ℝ) ^ 2) ≤ cert5275.nuHat k ∧
    cert5275.nuHat k ≤ (p.2 : ℝ) / ((certScale : ℝ) ^ 2) := by
  rw [cert5275_nuHat_eq_chunks k]
  set qW := (listGetPair qPowTable certWBand).2
  set S := certScale
  suffices hgen : ∀ (chs : List KernChunk),
      (∀ ch ∈ chs, checkKernChunk ch = true) →
      ∀ accLo accHi : Nat,
        let res := chs.foldl (fun (aLo, aHi) ch =>
          if k + certWBand ≤ ch.mMin then
            (aLo + ch.vSum * (S - qW), aHi + ch.vSum * (S + qW))
          else if ch.mMax + certWBand ≤ k then
            (aLo, aHi + ch.vSum * (5 * qW))
          else
            ch.atoms.foldl (fun (x, y) ka =>
              let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
              (x + ka.V * hLo, y + ka.V * hHi)) (aLo, aHi)) (accLo, accHi)
        ((res.1 : ℝ) - (accLo : ℝ)) / (S : ℝ) ^ 2 ≤
          (chs.map fun ch => (ch.atoms.map (kernAtomTerm k)).sum).sum ∧
        (chs.map fun ch => (ch.atoms.map (kernAtomTerm k)).sum).sum ≤
          ((res.2 : ℝ) - (accHi : ℝ)) / (S : ℝ) ^ 2 by
    have h := hgen certKernChunks (List.all_eq_true.mp certKernChunks_valid) 0 0
    simpa [evalNuBounds, S, qW] using h
  intro chs hchs
  induction chs with
  | nil => intro aLo aHi; simp
  | cons ch tl ih =>
    intro aLo aHi
    have hch := evalNuBounds_chunk_sound k ch (hchs ch (by simp)) aLo aHi
    set step := if k + certWBand ≤ ch.mMin then
        (aLo + ch.vSum * (S - qW), aHi + ch.vSum * (S + qW))
      else if ch.mMax + certWBand ≤ k then
        (aLo, aHi + ch.vSum * (5 * qW))
      else
        ch.atoms.foldl (fun (x, y) ka =>
          let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
          (x + ka.V * hLo, y + ka.V * hHi)) (aLo, aHi)
    have htl := ih (fun c hc => hchs c (by simp [hc])) step.1 step.2
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    set res := tl.foldl (fun (aLo, aHi) ch =>
      if k + certWBand ≤ ch.mMin then
        (aLo + ch.vSum * (S - qW), aHi + ch.vSum * (S + qW))
      else if ch.mMax + certWBand ≤ k then
        (aLo, aHi + ch.vSum * (5 * qW))
      else
        ch.atoms.foldl (fun (x, y) ka =>
          let (hLo, hHi) := evalKernAtomBounds qPowTable qW k ka
          (x + ka.V * hLo, y + ka.V * hHi)) (aLo, aHi)) step
    constructor
    · have hsp : ((res.1 : ℝ) - (aLo : ℝ)) / (S : ℝ) ^ 2 =
          ((step.1 : ℝ) - (aLo : ℝ)) / (S : ℝ) ^ 2 + ((res.1 : ℝ) - (step.1 : ℝ)) / (S : ℝ) ^ 2 := by ring
      rw [hsp]; exact add_le_add hch.1 htl.1
    · have hsp : ((res.2 : ℝ) - (aHi : ℝ)) / (S : ℝ) ^ 2 =
          ((step.2 : ℝ) - (aHi : ℝ)) / (S : ℝ) ^ 2 + ((res.2 : ℝ) - (step.2 : ℝ)) / (S : ℝ) ^ 2 := by ring
      rw [hsp]; exact add_le_add hch.2 htl.2

/-! ### 4. Low-Degree Checker Soundness (`0 ≤ k ≤ 960`) -/

/-- State invariant for radial power bounds at degree `k`. -/
def RadStateValid (k : Nat) (st : List (RadAtom × Nat × Nat)) : Prop :=
  st.map Prod.fst = certRadAtoms ∧
  ∀ x ∈ st,
    let r := x.1
    let t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    (x.2.1 : ℝ) / (certScale : ℝ) ≤ t ^ k ∧ t ^ k ≤ (x.2.2 : ℝ) / (certScale : ℝ)

lemma radStep_valid {k : Nat} {st : List (RadAtom × Nat × Nat)} (h : RadStateValid k st) :
    RadStateValid (k + 1) (radStep st) := by
  obtain ⟨hmap, hinv⟩ := h
  constructor
  · unfold radStep; rw [List.map_map]; exact hmap
  · intro x hx
    unfold radStep at hx
    rw [List.mem_map] at hx
    obtain ⟨⟨r, lo, hi⟩, hmem, rfl⟩ := hx
    have hprev := hinv (r, lo, hi) hmem
    have hr_in : r ∈ certRadAtoms := by
      rw [← hmap]; exact List.mem_map.mpr ⟨(r, lo, hi), hmem, rfl⟩
    have henc := certRadAtoms_enclosures r hr_in
    have ht_pos : 0 < (r.tNum : ℝ) / (r.tDen : ℝ) :=
      lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
    have hd_pos : 0 < r.tDen := by
      by_contra hd0; have : r.tDen = 0 := by omega
      rw [this] at ht_pos; simp at ht_pos
    have hS_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
    dsimp only
    rw [pow_succ]
    constructor
    · calc (((lo * r.tNum) / r.tDen : Nat) : ℝ) / (certScale : ℝ)
          ≤ (((lo * r.tNum : Nat) : ℝ) / (r.tDen : ℝ)) / (certScale : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
        _ = ((lo : ℝ) / (certScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) := by push_cast; ring
        _ ≤ ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k * ((r.tNum : ℝ) / (r.tDen : ℝ)) :=
            mul_le_mul_of_nonneg_right hprev.1 ht_pos.le
    · calc ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k * ((r.tNum : ℝ) / (r.tDen : ℝ))
          ≤ ((hi : ℝ) / (certScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) :=
            mul_le_mul_of_nonneg_right hprev.2 ht_pos.le
        _ = (((hi * r.tNum : Nat) : ℝ) / (r.tDen : ℝ)) / (certScale : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (hi * r.tNum) r.tDen : Nat) : ℝ) / (certScale : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil _ hd_pos) hS_pos.le

private lemma radFold_bounds (k : Nat) (st : List (RadAtom × Nat × Nat))
    (hinv : ∀ x ∈ st, (x.2.1 : ℝ) / (certScale : ℝ) ≤ ((x.1.tNum : ℝ) / (x.1.tDen : ℝ)) ^ k ∧
      ((x.1.tNum : ℝ) / (x.1.tDen : ℝ)) ^ k ≤ (x.2.2 : ℝ) / (certScale : ℝ))
    (a0 b0 : Nat) :
    let res := st.foldl (fun (aLo, bHi) (r, lo, hi) => (aLo + r.W * lo, bHi + r.W * r.bHi * hi)) (a0, b0)
    ((res.1 : ℝ) - (a0 : ℝ)) / (certScale : ℝ) ^ 2 ≤
      (st.map fun x => ((x.1.W : ℝ) / (certScale : ℝ)) * ((x.1.tNum : ℝ) / (x.1.tDen : ℝ)) ^ k).sum ∧
    (st.map fun x => ((x.1.W : ℝ) / (certScale : ℝ)) * ((x.1.bHi : ℝ) / (certScale : ℝ)) *
      ((x.1.tNum : ℝ) / (x.1.tDen : ℝ)) ^ k).sum ≤ ((res.2 : ℝ) - (b0 : ℝ)) / (certScale : ℝ) ^ 3 := by
  induction st generalizing a0 b0 with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨r, lo, hi⟩
    have hhd := hinv (r, lo, hi) (by simp)
    have htl := ih (fun x hx => hinv x (by simp [hx])) (a0 + r.W * lo) (b0 + r.W * r.bHi * hi)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    set res := tl.foldl (fun (aLo, bHi) (r, lo, hi) => (aLo + r.W * lo, bHi + r.W * r.bHi * hi))
      (a0 + r.W * lo, b0 + r.W * r.bHi * hi)
    constructor
    · have h1 : ((r.W * lo : Nat) : ℝ) / (certScale : ℝ) ^ 2 ≤
          ((r.W : ℝ) / (certScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k := by
        have heq : ((r.W * lo : Nat) : ℝ) / (certScale : ℝ) ^ 2 =
            ((r.W : ℝ) / (certScale : ℝ)) * ((lo : ℝ) / (certScale : ℝ)) := by push_cast; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hhd.1 (by positivity)
      have hsp : ((res.1 : ℝ) - (a0 : ℝ)) / (certScale : ℝ) ^ 2 =
          ((r.W * lo : Nat) : ℝ) / (certScale : ℝ) ^ 2 +
          ((res.1 : ℝ) - ((a0 + r.W * lo : Nat) : ℝ)) / (certScale : ℝ) ^ 2 := by push_cast; ring
      rw [hsp]; exact add_le_add h1 htl.1
    · have h2 : ((r.W : ℝ) / (certScale : ℝ)) * ((r.bHi : ℝ) / (certScale : ℝ)) *
          ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k ≤ ((r.W * r.bHi * hi : Nat) : ℝ) / (certScale : ℝ) ^ 3 := by
        have heq : ((r.W * r.bHi * hi : Nat) : ℝ) / (certScale : ℝ) ^ 3 =
            ((r.W : ℝ) / (certScale : ℝ)) * ((r.bHi : ℝ) / (certScale : ℝ)) * ((hi : ℝ) / (certScale : ℝ)) := by
          push_cast; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hhd.2 (by positivity)
      have hsp : ((res.2 : ℝ) - (b0 : ℝ)) / (certScale : ℝ) ^ 3 =
          ((r.W * r.bHi * hi : Nat) : ℝ) / (certScale : ℝ) ^ 3 +
          ((res.2 : ℝ) - ((b0 + r.W * r.bHi * hi : Nat) : ℝ)) / (certScale : ℝ) ^ 3 := by push_cast; ring
      rw [hsp]; exact add_le_add h2 htl.2

lemma checkLowStep_sound {k RLo RHi : Nat} {st : List (RadAtom × Nat × Nat)}
    (hst : RadStateValid k st)
    (hRLo : (RLo : ℝ) / (certScale : ℝ) ≤ RF.toReal ^ (k + 1))
    (hRHi : RF.toReal ^ (k + 1) ≤ (RHi : ℝ) / (certScale : ℝ))
    (hchk : checkLowStep qPowTable (listGetPair qPowTable certWBand).2 k st RLo RHi = true) :
    cert5275.tau k ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k ∧
    (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ k) +
      cert5275.nuHat k ≤ cert5275.tau k + cert5275.JLower k := by
  unfold checkLowStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hA_nat, hB_nat⟩ := hchk
  set qW := (listGetPair qPowTable certWBand).2
  set S := certScale
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; norm_num [certScale]
  have hnu := evalNuBounds_sound k
  have hrad := radFold_bounds k st hst.2 0 0
  have hmap_radA : (st.map fun x => ((x.1.W : ℝ) / (S : ℝ)) * ((x.1.tNum : ℝ) / (x.1.tDen : ℝ)) ^ k) =
      (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k) := by
    rw [← hst.1, List.map_map]; rfl
  have hmap_radB : (st.map fun x => ((x.1.W : ℝ) / (S : ℝ)) * ((x.1.bHi : ℝ) / (S : ℝ)) *
        ((x.1.tNum : ℝ) / (x.1.tDen : ℝ)) ^ k) =
      (certRadAtoms.map fun r => ((r.W : ℝ) / (S : ℝ)) * ((r.bHi : ℝ) / (S : ℝ)) *
        ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k) := by
    rw [← hst.1, List.map_map]; rfl
  set radRes := st.foldl (fun (aLo, bHi) (r, lo, hi) => (aLo + r.W * lo, bHi + r.W * r.bHi * hi)) (0, 0)
  set nuRes := evalNuBounds qPowTable qW k
  have hradA_le : (radRes.1 : ℝ) / (S : ℝ) ^ 2 ≤
      ∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k := by
    rw [cert5275_radSum_eq_list k, ← hmap_radA]
    simpa [radRes] using hrad.1
  have hradB_ge : (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
      (cert5275.tRad i) ^ k) ≤ (radRes.2 : ℝ) / (S : ℝ) ^ 3 := by
    have h1 := cert5275_radBetaSum_le_list k
    rw [← hmap_radB] at h1
    exact h1.trans (by simpa [radRes] using hrad.2)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  constructor
  · -- Condition A: `R^{k+1} / (k + 1) ≤ radA + nuHat`
    unfold HybridCert.tau cert5275; dsimp only
    rw [div_le_iff₀ hk1_pos]
    have hA_R : (RHi : ℝ) * (S : ℝ) ≤ ((k : ℝ) + 1) * ((radRes.1 : ℝ) + (nuRes.1 : ℝ)) := by
      exact_mod_cast hA_nat
    have hdiv : (RHi : ℝ) / (S : ℝ) ≤
        ((k : ℝ) + 1) * ((radRes.1 : ℝ) / (S : ℝ) ^ 2 + (nuRes.1 : ℝ) / (S : ℝ) ^ 2) := by
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
      have := div_le_div_of_nonneg_right hA_R hS2.le
      calc (RHi : ℝ) / (S : ℝ) = ((RHi : ℝ) * (S : ℝ)) / (S : ℝ) ^ 2 := by field_simp [hS_pos.ne']
        _ ≤ (((k : ℝ) + 1) * ((radRes.1 : ℝ) + (nuRes.1 : ℝ))) / (S : ℝ) ^ 2 := this
        _ = ((k : ℝ) + 1) * ((radRes.1 : ℝ) / (S : ℝ) ^ 2 + (nuRes.1 : ℝ) / (S : ℝ) ^ 2) := by ring
    have hcomb : (radRes.1 : ℝ) / (S : ℝ) ^ 2 + (nuRes.1 : ℝ) / (S : ℝ) ^ 2 ≤
        (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k :=
      add_le_add hradA_le hnu.1
    calc RF.toReal ^ (k + 1)
        ≤ (RHi : ℝ) / (S : ℝ) := hRHi
      _ ≤ ((k : ℝ) + 1) * ((radRes.1 : ℝ) / (S : ℝ) ^ 2 + (nuRes.1 : ℝ) / (S : ℝ) ^ 2) := hdiv
      _ ≤ ((k : ℝ) + 1) * ((∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k) :=
          mul_le_mul_of_nonneg_left hcomb hk1_pos.le
      _ = ((∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k) * ((k : ℝ) + 1) := by
          ring
  · -- Condition B (zero-cancellation identity!):
    -- Multiply by `(k+1)*(k+2)`:
    -- `(k+1)*(k+2)*(tau + JLower) = gamma + R^{k+1} * ((k+2)*(1 - gamma) + gamma*(k+1)*R)`
    have hg_le : certGammaNum ≤ certGammaDen := by decide
    have hgDen_pos : (0 : ℝ) < (certGammaDen : ℝ) := by norm_num [certGammaDen]
    have hRDen_pos : (0 : ℝ) < (certRDen : ℝ) := by norm_num [certRDen]
    have hB_R : (certGammaDen : ℝ) * (certRDen : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ((radRes.2 : ℝ) + (nuRes.2 : ℝ) * (S : ℝ)) ≤
        (certGammaNum : ℝ) * (certRDen : ℝ) * (S : ℝ) ^ 3 +
          (RLo : ℝ) * (S : ℝ) ^ 2 *
            (((k : ℝ) + 2) * ((certGammaDen : ℝ) - (certGammaNum : ℝ)) * (certRDen : ℝ) +
              (certGammaNum : ℝ) * ((k : ℝ) + 1) * (certRNum : ℝ)) := by
      have h1 : (((certGammaDen * certRDen * (k + 1) * (k + 2) * (radRes.2 + nuRes.2 * S) : Nat) : ℝ)) ≤
          (((certGammaNum * certRDen * (S * S * S) +
            RLo * (S * S) * ((k + 2) * (certGammaDen - certGammaNum) * certRDen +
              certGammaNum * (k + 1) * certRNum) : Nat) : ℝ)) := by exact_mod_cast hB_nat
      push_cast [Nat.cast_sub hg_le] at h1
      linarith
    have hD_pos : (0 : ℝ) < (certGammaDen : ℝ) * (certRDen : ℝ) * (S : ℝ) ^ 3 := by positivity
    have hdivB := div_le_div_of_nonneg_right hB_R hD_pos.le
    have hLHS_eq : ((certGammaDen : ℝ) * (certRDen : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ((radRes.2 : ℝ) + (nuRes.2 : ℝ) * (S : ℝ))) /
          ((certGammaDen : ℝ) * (certRDen : ℝ) * (S : ℝ) ^ 3) =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((radRes.2 : ℝ) / (S : ℝ) ^ 3 + (nuRes.2 : ℝ) / (S : ℝ) ^ 2) := by
      field_simp [hgDen_pos.ne', hRDen_pos.ne', hS_pos.ne']
    have hRHS_eq : ((certGammaNum : ℝ) * (certRDen : ℝ) * (S : ℝ) ^ 3 +
          (RLo : ℝ) * (S : ℝ) ^ 2 *
            (((k : ℝ) + 2) * ((certGammaDen : ℝ) - (certGammaNum : ℝ)) * (certRDen : ℝ) +
              (certGammaNum : ℝ) * ((k : ℝ) + 1) * (certRNum : ℝ))) /
          ((certGammaDen : ℝ) * (certRDen : ℝ) * (S : ℝ) ^ 3) =
        gammaLoF.toReal + ((RLo : ℝ) / (S : ℝ)) *
          (((k : ℝ) + 2) * (1 - gammaLoF.toReal) + gammaLoF.toReal * ((k : ℝ) + 1) * RF.toReal) := by
      unfold gammaLoF RF certRNum certRDen QFrac.toReal
      push_cast
      field_simp [hgDen_pos.ne', hS_pos.ne']
    rw [hLHS_eq, hRHS_eq] at hdivB
    have hcoef_nn : 0 ≤ ((k : ℝ) + 2) * (1 - gammaLoF.toReal) + gammaLoF.toReal * ((k : ℝ) + 1) * RF.toReal := by
      have hg1 : 0 ≤ 1 - gammaLoF.toReal := by unfold gammaLoF certGammaNum certGammaDen QFrac.toReal; norm_num
      have hg0 : 0 ≤ gammaLoF.toReal := by unfold gammaLoF certGammaNum certGammaDen QFrac.toReal; norm_num
      have hR0 : 0 ≤ RF.toReal := by unfold RF QFrac.toReal; norm_num
      positivity
    have hRHS_le : gammaLoF.toReal + ((RLo : ℝ) / (S : ℝ)) *
          (((k : ℝ) + 2) * (1 - gammaLoF.toReal) + gammaLoF.toReal * ((k : ℝ) + 1) * RF.toReal) ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (cert5275.tau k + cert5275.JLower k) := by
      have hid : ((k : ℝ) + 1) * ((k : ℝ) + 2) * (cert5275.tau k + cert5275.JLower k) =
          gammaLoF.toReal + RF.toReal ^ (k + 1) *
            (((k : ℝ) + 2) * (1 - gammaLoF.toReal) + gammaLoF.toReal * ((k : ℝ) + 1) * RF.toReal) := by
        unfold HybridCert.tau HybridCert.JLower cert5275; dsimp only
        field_simp [hk1_pos.ne', hk2_pos.ne']; ring
      rw [hid]
      linarith [mul_le_mul_of_nonneg_right hRLo hcoef_nn]
    have hcombB : (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
          (cert5275.tRad i) ^ k) + cert5275.nuHat k ≤
        (radRes.2 : ℝ) / (S : ℝ) ^ 3 + (nuRes.2 : ℝ) / (S : ℝ) ^ 2 :=
      add_le_add hradB_ge hnu.2
    have hfin : ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ((∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) *
            (cert5275.tRad i) ^ k) + cert5275.nuHat k) ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (cert5275.tau k + cert5275.JLower k) :=
      (mul_le_mul_of_nonneg_left hcombB (mul_pos hk1_pos hk2_pos).le).trans (hdivB.trans hRHS_le)
    exact le_of_mul_le_mul_left hfin (mul_pos hk1_pos hk2_pos)

private lemma checkLowInner_sound (steps : Nat) :
    ∀ {k RLo RHi : Nat} {st : List (RadAtom × Nat × Nat)},
      RadStateValid k st →
      (RLo : ℝ) / (certScale : ℝ) ≤ RF.toReal ^ (k + 1) →
      RF.toReal ^ (k + 1) ≤ (RHi : ℝ) / (certScale : ℝ) →
      (checkLowInner qPowTable (listGetPair qPowTable certWBand).2 steps k st RLo RHi).1 = true →
      (checkLowInner qPowTable (listGetPair qPowTable certWBand).2 steps k st RLo RHi).2.1 = k + steps ∧
      RadStateValid (k + steps) (checkLowInner qPowTable (listGetPair qPowTable certWBand).2 steps k st RLo RHi).2.2.1 ∧
      ((checkLowInner qPowTable (listGetPair qPowTable certWBand).2 steps k st RLo RHi).2.2.2.1 : ℝ) / (certScale : ℝ) ≤ RF.toReal ^ (k + steps + 1) ∧
      RF.toReal ^ (k + steps + 1) ≤ ((checkLowInner qPowTable (listGetPair qPowTable certWBand).2 steps k st RLo RHi).2.2.2.2 : ℝ) / (certScale : ℝ) ∧
      ∀ j, k ≤ j → j < k + steps →
        cert5275.tau j ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ j) + cert5275.nuHat j ∧
        (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ j) +
          cert5275.nuHat j ≤ cert5275.tau j + cert5275.JLower j := by
  induction steps with
  | zero =>
    intro k RLo RHi st hst hRLo hRHi _
    simp only [checkLowInner]
    refine ⟨by omega, hst, hRLo, hRHi, fun j hj1 hj2 => by omega⟩
  | succ s ih =>
    intro k RLo RHi st hst hRLo hRHi hok
    unfold checkLowInner at hok ⊢
    by_cases hstep : checkLowStep qPowTable (listGetPair qPowTable certWBand).2 k st RLo RHi = true
    · simp only [hstep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hR_pos : 0 < RF.toReal := by unfold RF QFrac.toReal; norm_num
      have hRDen_pos : 0 < certRDen := by decide
      have hS_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
      have hR_eq : RF.toReal = (certRNum : ℝ) / (certRDen : ℝ) := by
        unfold RF certRNum certRDen QFrac.toReal; norm_num
      have hRLo' : (((RLo * certRNum) / certRDen : Nat) : ℝ) / (certScale : ℝ) ≤ RF.toReal ^ (k + 1 + 1) := by
        rw [pow_succ]
        calc (((RLo * certRNum) / certRDen : Nat) : ℝ) / (certScale : ℝ)
            ≤ (((RLo * certRNum : Nat) : ℝ) / (certRDen : ℝ)) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
          _ = ((RLo : ℝ) / (certScale : ℝ)) * RF.toReal := by rw [hR_eq]; push_cast; ring
          _ ≤ RF.toReal ^ (k + 1) * RF.toReal := mul_le_mul_of_nonneg_right hRLo hR_pos.le
      have hRHi' : RF.toReal ^ (k + 1 + 1) ≤ ((divCeil (RHi * certRNum) certRDen : Nat) : ℝ) / (certScale : ℝ) := by
        rw [pow_succ]
        calc RF.toReal ^ (k + 1) * RF.toReal
            ≤ ((RHi : ℝ) / (certScale : ℝ)) * RF.toReal := mul_le_mul_of_nonneg_right hRHi hR_pos.le
          _ = (((RHi * certRNum : Nat) : ℝ) / (certRDen : ℝ)) / (certScale : ℝ) := by rw [hR_eq]; push_cast; ring
          _ ≤ ((divCeil (RHi * certRNum) certRDen : Nat) : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (real_div_le_divCeil _ hRDen_pos) hS_pos.le
      have hrec := ih (radStep_valid hst) hRLo' hRHi' hok
      have hcur := checkLowStep_sound hst hRLo hRHi hstep
      have hadd : k + 1 + s = k + (s + 1) := by omega
      rw [hadd] at hrec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun j hj1 hj2 => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact hcur
      · exact hrec.2.2.2.2 j (by omega) hj2
    · have hstepF := Bool.eq_false_iff.mpr hstep
      simp only [hstepF, Bool.not_false, ↓reduceIte] at hok
      cases hok

private lemma checkLowOuter_sound (outer inner : Nat) :
    ∀ {k RLo RHi : Nat} {st : List (RadAtom × Nat × Nat)},
      RadStateValid k st →
      (RLo : ℝ) / (certScale : ℝ) ≤ RF.toReal ^ (k + 1) →
      RF.toReal ^ (k + 1) ≤ (RHi : ℝ) / (certScale : ℝ) →
      checkLowOuter qPowTable (listGetPair qPowTable certWBand).2 outer inner k st RLo RHi = true →
      ∀ j, k ≤ j → j < k + outer * inner →
        cert5275.tau j ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ j) + cert5275.nuHat j ∧
        (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ j) +
          cert5275.nuHat j ≤ cert5275.tau j + cert5275.JLower j := by
  induction outer with
  | zero => intro k RLo RHi st _ _ _ _ j hj1 hj2; omega
  | succ o ih =>
    intro k RLo RHi st hst hRLo hRHi hok j hj1 hj2
    unfold checkLowOuter at hok
    set res := checkLowInner qPowTable (listGetPair qPowTable certWBand).2 inner k st RLo RHi
    by_cases h1 : res.1 = true
    · change (if !res.1 then false else checkLowOuter qPowTable (listGetPair qPowTable certWBand).2 o inner res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2) = true at hok
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hin := checkLowInner_sound inner hst hRLo hRHi h1
      by_cases hj_lt : j < k + inner
      · exact hin.2.2.2.2 j hj1 hj_lt
      · have hres_k : res.2.1 = k + inner := hin.1
        rw [← hres_k] at hin
        have hrec := ih hin.2.1 hin.2.2.1 hin.2.2.2.1 hok j (by omega) (by rw [hres_k]; nlinarith)
        exact hrec
    · have h1F := Bool.eq_false_iff.mpr h1
      change (if !res.1 then false else checkLowOuter qPowTable (listGetPair qPowTable certWBand).2 o inner res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2) = true at hok
      simp only [h1F, Bool.not_false, ↓reduceIte] at hok
      cases hok

theorem checkLowSlice_sound {k0 outer inner : Nat} (hk0 : k0 + 1 < 2 ^ 22)
    (h : checkLowSlice k0 outer inner = true) :
    ∀ j, k0 ≤ j → j < k0 + outer * inner →
      cert5275.tau j ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ j) + cert5275.nuHat j ∧
      (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ j) +
        cert5275.nuHat j ≤ cert5275.tau j + cert5275.JLower j := by
  unfold checkLowSlice at h
  have hS_pos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
  have hS_nat : 0 < certScale := by decide
  have hRDen_pos : 0 < certRDen := by decide
  have hR_eq : RF.toReal = (certRNum : ℝ) / (certRDen : ℝ) := by
    unfold RF certRNum certRDen QFrac.toReal; norm_num
  have hR1Lo : (((certScale * certRNum) / certRDen : Nat) : ℝ) / (certScale : ℝ) ≤ RF.toReal := by
    calc (((certScale * certRNum) / certRDen : Nat) : ℝ) / (certScale : ℝ)
        ≤ (((certScale * certRNum : Nat) : ℝ) / (certRDen : ℝ)) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
      _ = RF.toReal := by rw [hR_eq]; push_cast; field_simp [hS_pos.ne']
  have hR1Hi : RF.toReal ≤ ((divCeil (certScale * certRNum) certRDen : Nat) : ℝ) / (certScale : ℝ) := by
    calc RF.toReal
        = (((certScale * certRNum : Nat) : ℝ) / (certRDen : ℝ)) / (certScale : ℝ) := by
          rw [hR_eq]; push_cast; field_simp [hS_pos.ne']
      _ ≤ ((divCeil (certScale * certRNum) certRDen : Nat) : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ hRDen_pos) hS_pos.le
  have hRpow := powBounds_sound hS_nat hk0 (by unfold RF QFrac.toReal; norm_num) hR1Lo hR1Hi
  have hst : RadStateValid k0 (initRadStateAt k0) := by
    constructor
    · unfold initRadStateAt; rw [List.map_map]; simp [Function.comp_def]
    · intro x hx
      unfold initRadStateAt at hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have henc := certRadAtoms_enclosures r hr
      have ht_pos : 0 < (r.tNum : ℝ) / (r.tDen : ℝ) :=
        lt_of_lt_of_le (by unfold cF QFrac.toReal; norm_num) henc.1
      have hd_pos : 0 < r.tDen := by
        by_contra hd0; have : r.tDen = 0 := by omega
        rw [this] at ht_pos; simp at ht_pos
      have hbLo : (((r.tNum * certScale) / r.tDen : Nat) : ℝ) / (certScale : ℝ) ≤ (r.tNum : ℝ) / (r.tDen : ℝ) := by
        calc (((r.tNum * certScale) / r.tDen : Nat) : ℝ) / (certScale : ℝ)
            ≤ (((r.tNum * certScale : Nat) : ℝ) / (r.tDen : ℝ)) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS_pos.le
          _ = (r.tNum : ℝ) / (r.tDen : ℝ) := by push_cast; field_simp [hS_pos.ne']
      have hbHi : (r.tNum : ℝ) / (r.tDen : ℝ) ≤ ((divCeil (r.tNum * certScale) r.tDen : Nat) : ℝ) / (certScale : ℝ) := by
        calc (r.tNum : ℝ) / (r.tDen : ℝ)
            = (((r.tNum * certScale : Nat) : ℝ) / (r.tDen : ℝ)) / (certScale : ℝ) := by
              push_cast; field_simp [hS_pos.ne']
          _ ≤ ((divCeil (r.tNum * certScale) r.tDen : Nat) : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (real_div_le_divCeil _ hd_pos) hS_pos.le
      exact powBounds_sound hS_nat (by omega) ht_pos.le hbLo hbHi
  exact checkLowOuter_sound outer inner hst hRpow.1 hRpow.2 h

/-- Combined low-degree soundness: both `A_k ≥ 0` and `B_k ≥ 0` hold for all `0 ≤ k ≤ 960`. -/
theorem cert5275_low_degrees {k : Nat} (hk : k ≤ certKd) :
    cert5275.tau k ≤ (∑ i : Fin cert5275.nRad, cert5275.wRad i * (cert5275.tRad i) ^ k) + cert5275.nuHat k ∧
    (∑ i : Fin cert5275.nRad, cert5275.wRad i * betaStrip cF.toReal (cert5275.tRad i) * (cert5275.tRad i) ^ k) +
      cert5275.nuHat k ≤ cert5275.tau k + cert5275.JLower k := by
  by_cases h0 : k < 240
  · exact checkLowSlice_sound (by decide) certLow_0 k (Nat.zero_le k) h0
  · by_cases h1 : k < 480
    · exact checkLowSlice_sound (by decide) certLow_1 k (by omega) h1
    · by_cases h2 : k < 720
      · exact checkLowSlice_sound (by decide) certLow_2 k (by omega) h2
      · exact checkLowSlice_sound (by decide) certLow_3 k (by omega) (by unfold certKd at hk; omega)

end Korenblum68a
