/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.ElementaryBounds
public import Korenblum68a.CertData

/-!
# Certified Rational Enclosures for `c = 211 / 400`, `R = 49999 / 50000` (Strip S1)

Uses a tiny exposed exact-fraction type `QFrac` (built solely on primitive `Int`/`Nat`/`Nat.gcd`)
so every rational check reduces cleanly in Lean 4.36's module kernel (`by decide`, zero `Float`,
zero `native_decide`, zero opaque `Rat` reductions).
-/

@[expose] public section

namespace Korenblum68a

/-! ### 1. Exposed Exact Fraction Arithmetic (`QFrac`) -/

/-- Exact rational `num / den` with positive denominator `den`, fully exposed for kernel `decide`. -/
structure QFrac where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

abbrev QFrac.valid (a : QFrac) : Prop := 0 < a.den

noncomputable def QFrac.toReal (a : QFrac) : ℝ := (a.num : ℝ) / (a.den : ℝ)

def QFrac.norm (a : QFrac) : QFrac :=
  let g := Nat.gcd a.num.natAbs a.den
  if g ≤ 1 then a else ⟨a.num / (g : Int), a.den / g⟩

def QFrac.ofInt (z : Int) : QFrac := ⟨z, 1⟩
def QFrac.ofNat (n : Nat) : QFrac := ⟨n, 1⟩
def QFrac.mkNat (p d : Nat) : QFrac := (⟨(p : Int), d⟩ : QFrac).norm

def QFrac.add (a b : QFrac) : QFrac :=
  (⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩ : QFrac).norm

def QFrac.sub (a b : QFrac) : QFrac :=
  (⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩ : QFrac).norm

def QFrac.mul (a b : QFrac) : QFrac :=
  (⟨a.num * b.num, a.den * b.den⟩ : QFrac).norm

def QFrac.div (a b : QFrac) : QFrac :=
  if b.num ≥ 0 then
    (⟨a.num * (b.den : Int), a.den * b.num.natAbs⟩ : QFrac).norm
  else
    (⟨-a.num * (b.den : Int), a.den * b.num.natAbs⟩ : QFrac).norm

def QFrac.pow (a : QFrac) : Nat → QFrac
  | 0 => QFrac.ofNat 1
  | n + 1 => (a.pow n).mul a

def QFrac.leB (a b : QFrac) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def QFrac.ltB (a b : QFrac) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def QFrac.eqB (a b : QFrac) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

lemma QFrac.norm_valid {a : QFrac} (ha : a.valid) : a.norm.valid := by
  unfold QFrac.norm; dsimp only
  split_ifs with h
  · exact ha
  · have hg_le : Nat.gcd a.num.natAbs a.den ≤ a.den := Nat.gcd_le_right _ ha
    have hg_pos : 0 < Nat.gcd a.num.natAbs a.den := by omega
    exact Nat.div_pos hg_le hg_pos

lemma QFrac.norm_toReal {a : QFrac} (ha : a.valid) : a.norm.toReal = a.toReal := by
  unfold QFrac.norm QFrac.toReal; dsimp only
  split_ifs with h
  · rfl
  · set g := Nat.gcd a.num.natAbs a.den
    have hg_pos : 0 < g := by omega
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdiv_d : g ∣ a.den := Nat.gcd_dvd_right _ _
    have hdiv_n : (g : Int) ∣ a.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd_eq : ((a.den / g : Nat) : ℝ) * (g : ℝ) = (a.den : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv_d
    have hn_eq : ((a.num / (g : Int) : Int) : ℝ) * (g : ℝ) = (a.num : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hdiv_n
    have hd_ne : ((a.den / g : Nat) : ℝ) ≠ 0 := by
      have : 0 < a.den / g := Nat.div_pos (Nat.gcd_le_right _ ha) hg_pos
      exact Nat.cast_ne_zero.mpr this.ne'
    have had_ne : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    dsimp only
    rw [div_eq_div_iff hd_ne had_ne, ← hd_eq, ← hn_eq]
    ring

lemma QFrac.add_valid {a b : QFrac} (ha : a.valid) (hb : b.valid) : (a.add b).valid :=
  QFrac.norm_valid (Nat.mul_pos ha hb)

lemma QFrac.add_toReal {a b : QFrac} (ha : a.valid) (hb : b.valid) :
    (a.add b).toReal = a.toReal + b.toReal := by
  unfold QFrac.add
  rw [QFrac.norm_toReal (Nat.mul_pos ha hb)]
  unfold QFrac.toReal; dsimp only
  have ha0 : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp [ha0, hb0]

lemma QFrac.sub_valid {a b : QFrac} (ha : a.valid) (hb : b.valid) : (a.sub b).valid :=
  QFrac.norm_valid (Nat.mul_pos ha hb)

lemma QFrac.sub_toReal {a b : QFrac} (ha : a.valid) (hb : b.valid) :
    (a.sub b).toReal = a.toReal - b.toReal := by
  unfold QFrac.sub
  rw [QFrac.norm_toReal (Nat.mul_pos ha hb)]
  unfold QFrac.toReal; dsimp only
  have ha0 : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp [ha0, hb0]

lemma QFrac.mul_valid {a b : QFrac} (ha : a.valid) (hb : b.valid) : (a.mul b).valid :=
  QFrac.norm_valid (Nat.mul_pos ha hb)

lemma QFrac.mul_toReal {a b : QFrac} (ha : a.valid) (hb : b.valid) :
    (a.mul b).toReal = a.toReal * b.toReal := by
  unfold QFrac.mul
  rw [QFrac.norm_toReal (Nat.mul_pos ha hb)]
  unfold QFrac.toReal; dsimp only
  push_cast; ring

lemma QFrac.div_valid {a b : QFrac} (ha : a.valid) (hb_ne : b.num ≠ 0) : (a.div b).valid := by
  unfold QFrac.div
  have hpos : 0 < b.num.natAbs := Int.natAbs_pos.mpr hb_ne
  split_ifs <;> exact QFrac.norm_valid (Nat.mul_pos ha hpos)

lemma QFrac.div_toReal {a b : QFrac} (ha : a.valid) (hb : b.valid) (hb_ne : b.num ≠ 0) :
    (a.div b).toReal = a.toReal / b.toReal := by
  unfold QFrac.div
  have hpos : 0 < b.num.natAbs := Int.natAbs_pos.mpr hb_ne
  have ha0 : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbn0 : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
  split_ifs with hge
  · rw [QFrac.norm_toReal (Nat.mul_pos ha hpos)]
    unfold QFrac.toReal; dsimp only
    have hnat : ((b.num.natAbs : Nat) : ℝ) = (b.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hge]
    push_cast; rw [hnat]; field_simp [ha0, hb0, hbn0]
  · rw [QFrac.norm_toReal (Nat.mul_pos ha hpos)]
    unfold QFrac.toReal; dsimp only
    have hneg : b.num < 0 := by omega
    have hnat : ((b.num.natAbs : Nat) : ℝ) = -(b.num : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le]; push_cast; rfl
    push_cast; rw [hnat]; field_simp [ha0, hb0, hbn0]

lemma QFrac.pow_valid {a : QFrac} (ha : a.valid) (n : Nat) : (a.pow n).valid := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact QFrac.mul_valid ih ha

lemma QFrac.pow_toReal {a : QFrac} (ha : a.valid) (n : Nat) : (a.pow n).toReal = a.toReal ^ n := by
  induction n with
  | zero => unfold QFrac.pow QFrac.ofNat QFrac.toReal; simp
  | succ k ih => rw [QFrac.pow, QFrac.mul_toReal (QFrac.pow_valid ha k) ha, ih, pow_succ]

lemma QFrac.leB_sound {a b : QFrac} (ha : a.valid) (hb : b.valid) (h : a.leB b = true) :
    a.toReal ≤ b.toReal := by
  unfold QFrac.leB at h
  rw [decide_eq_true_eq] at h
  have ha0 : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr hb
  unfold QFrac.toReal
  rw [div_le_div_iff₀ ha0 hb0]
  exact_mod_cast h

lemma QFrac.ltB_sound {a b : QFrac} (ha : a.valid) (hb : b.valid) (h : a.ltB b = true) :
    a.toReal < b.toReal := by
  unfold QFrac.ltB at h
  rw [decide_eq_true_eq] at h
  have ha0 : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr hb
  unfold QFrac.toReal
  rw [div_lt_div_iff₀ ha0 hb0]
  exact_mod_cast h

lemma QFrac.eqB_sound {a b : QFrac} (ha : a.valid) (hb : b.valid) (h : a.eqB b = true) :
    a.toReal = b.toReal := by
  unfold QFrac.eqB at h
  rw [decide_eq_true_eq] at h
  have ha0 : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  unfold QFrac.toReal
  rw [div_eq_div_iff ha0 hb0]
  exact_mod_cast h

/-! ### 2. Exact `QFrac` Constants & `log` / `sin` Evaluators -/

def cF : QFrac := ⟨211, 400⟩
def qF : QFrac := ⟨44521, 160000⟩
def RF : QFrac := ⟨49999, 50000⟩
def piLoF : QFrac := ⟨314159265358979323846, 100000000000000000000⟩
def piHiF : QFrac := ⟨314159265358979323847, 100000000000000000000⟩
def ellLoF : QFrac := ⟨159901603361, 250000000000⟩
def ellHiF : QFrac := ⟨639606413633, 1000000000000⟩
def shHiF : QFrac := ⟨560639991667, 500000000⟩
def alphaRHiF : QFrac := ⟨49118083, 1000000000000⟩
def KLoF : QFrac := ⟨4380493, 2000000000⟩
def gammaLoF : QFrac := ⟨certGammaNum, certGammaDen⟩

lemma pi_gt_piLoF : piLoF.toReal < Real.pi := by
  have h := Real.pi_gt_d20
  have heq : piLoF.toReal = (3.14159265358979323846 : ℝ) := by unfold piLoF QFrac.toReal; norm_num
  linarith

lemma pi_lt_piHiF : Real.pi < piHiF.toReal := by
  have h := Real.pi_lt_d20
  have heq : piHiF.toReal = (3.14159265358979323847 : ℝ) := by unfold piHiF QFrac.toReal; norm_num
  linarith

/-- Degree-9 `atanh` lower bound for `log((1+u)/(1-u))` in `QFrac`. -/
def logRatioLoF (u : QFrac) : QFrac :=
  let u2 := u.mul u
  let u3 := u.mul u2
  let u5 := u3.mul u2
  let u7 := u5.mul u2
  let u9 := u7.mul u2
  let s := (((u.add (u3.div (QFrac.ofNat 3))).add (u5.div (QFrac.ofNat 5))).add
    (u7.div (QFrac.ofNat 7))).add (u9.div (QFrac.ofNat 9))
  (QFrac.ofNat 2).mul s

/-- Degree-9 + tail upper bound for `log((1+u)/(1-u))` in `QFrac` (requires `0 ≤ u < 1`). -/
def logRatioHiF (u : QFrac) : QFrac :=
  let u2 := u.mul u
  let u3 := u.mul u2
  let u5 := u3.mul u2
  let u7 := u5.mul u2
  let u9 := u7.mul u2
  let u11 := u9.mul u2
  let s := ((((u.add (u3.div (QFrac.ofNat 3))).add (u5.div (QFrac.ofNat 5))).add
    (u7.div (QFrac.ofNat 7))).add (u9.div (QFrac.ofNat 9))).add
    (u11.div ((QFrac.ofNat 11).mul ((QFrac.ofNat 1).sub u2)))
  (QFrac.ofNat 2).mul s

def facF (p d : Nat) : QFrac := QFrac.mkNat p d
def facUF (p d : Nat) : QFrac := (⟨(p : Int) - (d : Int), p + d⟩ : QFrac).norm

private lemma facUF_valid {p d : Nat} (hd : 0 < d) : (facUF p d).valid :=
  QFrac.norm_valid (a := ⟨(p : Int) - (d : Int), p + d⟩) (Nat.add_pos_right p hd)

private lemma facUF_toReal {p d : Nat} (hd : 0 < d) :
    (facUF p d).toReal = ((p : ℝ) - (d : ℝ)) / ((p : ℝ) + (d : ℝ)) := by
  unfold facUF
  rw [QFrac.norm_toReal (a := ⟨(p : Int) - (d : Int), p + d⟩) (Nat.add_pos_right p hd)]
  unfold QFrac.toReal; dsimp only; push_cast; rfl

private lemma logRatioLoF_sound {u : QFrac} (hu : u.valid) :
    (logRatioLoF u).valid ∧
    (logRatioLoF u).toReal = 2 * (u.toReal + u.toReal ^ 3 / 3 + u.toReal ^ 5 / 5 +
      u.toReal ^ 7 / 7 + u.toReal ^ 9 / 9) := by
  unfold logRatioLoF
  have hv2 : (u.mul u).valid := QFrac.mul_valid hu hu
  have hv3 : (u.mul (u.mul u)).valid := QFrac.mul_valid hu hv2
  have hv5 : ((u.mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv3 hv2
  have hv7 : (((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv5 hv2
  have hv9 : ((((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv7 hv2
  have hd3 : ((u.mul (u.mul u)).div (QFrac.ofNat 3)).valid := QFrac.div_valid hv3 (by decide)
  have hd5 : (((u.mul (u.mul u)).mul (u.mul u)).div (QFrac.ofNat 5)).valid := QFrac.div_valid hv5 (by decide)
  have hd7 : ((((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).div (QFrac.ofNat 7)).valid := QFrac.div_valid hv7 (by decide)
  have hd9 : (((((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).div (QFrac.ofNat 9)).valid := QFrac.div_valid hv9 (by decide)
  have hs1 := QFrac.add_valid hu hd3
  have hs2 := QFrac.add_valid hs1 hd5
  have hs3 := QFrac.add_valid hs2 hd7
  have hs4 := QFrac.add_valid hs3 hd9
  refine ⟨QFrac.mul_valid (by decide) hs4, ?_⟩
  dsimp only
  rw [QFrac.mul_toReal (by decide) hs4, QFrac.add_toReal hs3 hd9, QFrac.add_toReal hs2 hd7,
    QFrac.add_toReal hs1 hd5, QFrac.add_toReal hu hd3,
    QFrac.div_toReal hv3 (by decide) (by decide),
    QFrac.div_toReal hv5 (by decide) (by decide),
    QFrac.div_toReal hv7 (by decide) (by decide),
    QFrac.div_toReal hv9 (by decide) (by decide),
    QFrac.mul_toReal hv7 hv2, QFrac.mul_toReal hv5 hv2, QFrac.mul_toReal hv3 hv2,
    QFrac.mul_toReal hu hv2, QFrac.mul_toReal hu hu]
  have h2 : (QFrac.ofNat 2).toReal = 2 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h3 : (QFrac.ofNat 3).toReal = 3 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h5 : (QFrac.ofNat 5).toReal = 5 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h7 : (QFrac.ofNat 7).toReal = 7 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h9 : (QFrac.ofNat 9).toReal = 9 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  rw [h2, h3, h5, h7, h9]; ring

private lemma logRatioHiF_sound {u : QFrac} (hu : u.valid) (hu0 : 0 ≤ u.toReal) (hu1 : u.toReal < 1) :
    (logRatioHiF u).valid ∧
    (logRatioHiF u).toReal = 2 * (u.toReal + u.toReal ^ 3 / 3 + u.toReal ^ 5 / 5 +
      u.toReal ^ 7 / 7 + u.toReal ^ 9 / 9 + u.toReal ^ 11 / (11 * (1 - u.toReal ^ 2))) := by
  unfold logRatioHiF
  have hv2 : (u.mul u).valid := QFrac.mul_valid hu hu
  have hv3 : (u.mul (u.mul u)).valid := QFrac.mul_valid hu hv2
  have hv5 : ((u.mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv3 hv2
  have hv7 : (((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv5 hv2
  have hv9 : ((((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv7 hv2
  have hv11 : (((((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).valid := QFrac.mul_valid hv9 hv2
  have h1u2_v : ((QFrac.ofNat 1).sub (u.mul u)).valid := QFrac.sub_valid (by decide) hv2
  have hden_v : ((QFrac.ofNat 11).mul ((QFrac.ofNat 1).sub (u.mul u))).valid := QFrac.mul_valid (by decide) h1u2_v
  have hden_toReal : ((QFrac.ofNat 11).mul ((QFrac.ofNat 1).sub (u.mul u))).toReal = 11 * (1 - u.toReal ^ 2) := by
    rw [QFrac.mul_toReal (by decide) h1u2_v, QFrac.sub_toReal (by decide) hv2, QFrac.mul_toReal hu hu]
    unfold QFrac.ofNat QFrac.toReal; norm_num; ring
  have hden_ne : ((QFrac.ofNat 11).mul ((QFrac.ofNat 1).sub (u.mul u))).num ≠ 0 := by
    intro h0
    have hr0 : ((QFrac.ofNat 11).mul ((QFrac.ofNat 1).sub (u.mul u))).toReal = 0 := by
      unfold QFrac.toReal; rw [h0]; simp
    rw [hden_toReal] at hr0
    nlinarith
  have hd3 := QFrac.div_valid hv3 (by decide : (QFrac.ofNat 3).num ≠ 0)
  have hd5 := QFrac.div_valid hv5 (by decide : (QFrac.ofNat 5).num ≠ 0)
  have hd7 := QFrac.div_valid hv7 (by decide : (QFrac.ofNat 7).num ≠ 0)
  have hd9 := QFrac.div_valid hv9 (by decide : (QFrac.ofNat 9).num ≠ 0)
  have hd11 := QFrac.div_valid hv11 hden_ne
  have hs1 := QFrac.add_valid hu hd3
  have hs2 := QFrac.add_valid hs1 hd5
  have hs3 := QFrac.add_valid hs2 hd7
  have hs4 := QFrac.add_valid hs3 hd9
  have hs5 := QFrac.add_valid hs4 hd11
  refine ⟨QFrac.mul_valid (by decide) hs5, ?_⟩
  rw [QFrac.mul_toReal (by decide) hs5, QFrac.add_toReal hs4 hd11, QFrac.div_toReal hv11 hden_v hden_ne,
    hden_toReal]
  have hlo := (logRatioLoF_sound hu).2
  unfold logRatioLoF at hlo
  rw [QFrac.mul_toReal (by decide) hs4] at hlo
  have h2_eq : (QFrac.ofNat 2).toReal = 2 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  rw [h2_eq] at hlo ⊢
  have hv11_eq : (((((u.mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).mul (u.mul u)).toReal =
      u.toReal ^ 11 := by
    simp only [QFrac.mul_toReal, hu, hv2, hv3, hv5, hv7, hv9]; ring
  rw [hv11_eq]
  linarith

private lemma log_facF_bounds {p d : Nat} (hd : 0 < d) (hdp : d ≤ p) :
    (logRatioLoF (facUF p d)).valid ∧ (logRatioHiF (facUF p d)).valid ∧
    (logRatioLoF (facUF p d)).toReal ≤ Real.log ((facF p d).toReal) ∧
    Real.log ((facF p d).toReal) ≤ (logRatioHiF (facUF p d)).toReal := by
  have hu_v : (facUF p d).valid := facUF_valid hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpR : (d : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hdp
  have hpd : (0 : ℝ) < (p : ℝ) + (d : ℝ) := by linarith
  have huR := facUF_toReal hd (p := p)
  have hu0 : 0 ≤ (facUF p d).toReal := by rw [huR]; exact div_nonneg (by linarith) hpd.le
  have hu1 : (facUF p d).toReal < 1 := by rw [huR, div_lt_one hpd]; linarith
  have hfac_eq : (facF p d).toReal = (p : ℝ) / (d : ℝ) := by
    unfold facF QFrac.mkNat; rw [QFrac.norm_toReal hd]; unfold QFrac.toReal; push_cast; rfl
  have hrat : (1 + (facUF p d).toReal) / (1 - (facUF p d).toReal) = (facF p d).toReal := by
    rw [huR, hfac_eq]; field_simp [hpd.ne', hdR.ne']; ring
  obtain ⟨hlo_v, hlo_eq⟩ := logRatioLoF_sound hu_v
  obtain ⟨hhi_v, hhi_eq⟩ := logRatioHiF_sound hu_v hu0 hu1
  have h1 := log_ratio_ge_deg9 hu0 hu1
  have h2 := log_ratio_le_deg9 hu0 hu1
  rw [hrat] at h1 h2
  exact ⟨hlo_v, hhi_v, by rw [hlo_eq]; exact h1, by rw [hhi_eq]; exact h2⟩

def prodFacsF : List (Nat × Nat) → QFrac
  | [] => QFrac.ofNat 1
  | (p, d) :: tl => (facF p d).mul (prodFacsF tl)

def sumLogLoF : List (Nat × Nat) → QFrac
  | [] => QFrac.ofNat 0
  | (p, d) :: tl => (logRatioLoF (facUF p d)).add (sumLogLoF tl)

def sumLogHiF : List (Nat × Nat) → QFrac
  | [] => QFrac.ofNat 0
  | (p, d) :: tl => (logRatioHiF (facUF p d)).add (sumLogHiF tl)

def checkLogFacsF (fs : List (Nat × Nat)) (target lo hi : QFrac) : Bool :=
  let valid := fs.all fun (p, d) => decide (0 < d) && decide (d ≤ p)
  valid && (prodFacsF fs).eqB target && lo.leB (sumLogLoF fs) && (sumLogHiF fs).leB hi

private lemma log_listF_bounds (fs : List (Nat × Nat))
    (hvalid : fs.all (fun (p, d) => decide (0 < d) && decide (d ≤ p)) = true) :
    (prodFacsF fs).valid ∧ (sumLogLoF fs).valid ∧ (sumLogHiF fs).valid ∧
    0 < (prodFacsF fs).toReal ∧
    (sumLogLoF fs).toReal ≤ Real.log ((prodFacsF fs).toReal) ∧
    Real.log ((prodFacsF fs).toReal) ≤ (sumLogHiF fs).toReal := by
  induction fs with
  | nil =>
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
      simp [prodFacsF, sumLogLoF, sumLogHiF, QFrac.ofNat, QFrac.toReal]
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨hd0, hdp⟩, htl⟩ := hvalid
    obtain ⟨hp_v, hlo_v, hhi_v, hp_pos, hlo_le, hhi_le⟩ := ih htl
    have hfac_v : (facF p d).valid := QFrac.norm_valid hd0
    have hfac_pos : 0 < (facF p d).toReal := by
      unfold facF QFrac.mkNat; rw [QFrac.norm_toReal hd0]; unfold QFrac.toReal
      have h1 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
      have h2 : (d : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hdp
      exact div_pos (lt_of_lt_of_le h1 h2) h1
    obtain ⟨hfl_v, hfh_v, hfl_le, hfh_le⟩ := log_facF_bounds hd0 hdp
    simp only [prodFacsF, sumLogLoF, sumLogHiF]
    refine ⟨QFrac.mul_valid hfac_v hp_v, QFrac.add_valid hfl_v hlo_v, QFrac.add_valid hfh_v hhi_v, ?_, ?_, ?_⟩
    · rw [QFrac.mul_toReal hfac_v hp_v]; exact mul_pos hfac_pos hp_pos
    · rw [QFrac.mul_toReal hfac_v hp_v, QFrac.add_toReal hfl_v hlo_v,
        Real.log_mul hfac_pos.ne' hp_pos.ne']
      exact add_le_add hfl_le hlo_le
    · rw [QFrac.mul_toReal hfac_v hp_v, QFrac.add_toReal hfh_v hhi_v,
        Real.log_mul hfac_pos.ne' hp_pos.ne']
      exact add_le_add hfh_le hhi_le

theorem checkLogFacsF_sound {fs : List (Nat × Nat)} {target lo hi : QFrac}
    (ht : target.valid) (hlo_v : lo.valid) (hhi_v : hi.valid)
    (h : checkLogFacsF fs target lo hi = true) :
    lo.toReal ≤ Real.log target.toReal ∧ Real.log target.toReal ≤ hi.toReal := by
  unfold checkLogFacsF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hvalid, hprod⟩, hlo⟩, hhi⟩ := h
  obtain ⟨hp_v, hslo_v, hshi_v, _, hbLo, hbHi⟩ := log_listF_bounds fs hvalid
  have hpeq := QFrac.eqB_sound hp_v ht hprod
  rw [hpeq] at hbLo hbHi
  exact ⟨(QFrac.leB_sound hlo_v hslo_v hlo).trans hbLo,
    hbHi.trans (QFrac.leB_sound hshi_v hhi_v hhi)⟩

/-- Degree-11 `sin` Taylor lower bound in `QFrac`. -/
def sinTaylor11F (x : QFrac) : QFrac :=
  let x2 := x.mul x
  let x3 := x.mul x2
  let x5 := x3.mul x2
  let x7 := x5.mul x2
  let x9 := x7.mul x2
  let x11 := x9.mul x2
  ((((x.sub (x3.div (QFrac.ofNat 6))).add (x5.div (QFrac.ofNat 120))).sub
    (x7.div (QFrac.ofNat 5040))).add (x9.div (QFrac.ofNat 362880))).sub
    (x11.div (QFrac.ofNat 39916800))

private lemma sinTaylor11F_sound {x : QFrac} (hx : x.valid) :
    (sinTaylor11F x).valid ∧ (sinTaylor11F x).toReal = sinTaylor11 x.toReal := by
  unfold sinTaylor11F sinTaylor11
  have hv2 := QFrac.mul_valid hx hx
  have hv3 := QFrac.mul_valid hx hv2
  have hv5 := QFrac.mul_valid hv3 hv2
  have hv7 := QFrac.mul_valid hv5 hv2
  have hv9 := QFrac.mul_valid hv7 hv2
  have hv11 := QFrac.mul_valid hv9 hv2
  have hd3 := QFrac.div_valid hv3 (by decide : (QFrac.ofNat 6).num ≠ 0)
  have hd5 := QFrac.div_valid hv5 (by decide : (QFrac.ofNat 120).num ≠ 0)
  have hd7 := QFrac.div_valid hv7 (by decide : (QFrac.ofNat 5040).num ≠ 0)
  have hd9 := QFrac.div_valid hv9 (by decide : (QFrac.ofNat 362880).num ≠ 0)
  have hd11 := QFrac.div_valid hv11 (by decide : (QFrac.ofNat 39916800).num ≠ 0)
  have hs1 := QFrac.sub_valid hx hd3
  have hs2 := QFrac.add_valid hs1 hd5
  have hs3 := QFrac.sub_valid hs2 hd7
  have hs4 := QFrac.add_valid hs3 hd9
  have hs5 := QFrac.sub_valid hs4 hd11
  refine ⟨hs5, ?_⟩
  dsimp only
  rw [QFrac.sub_toReal hs4 hd11, QFrac.add_toReal hs3 hd9, QFrac.sub_toReal hs2 hd7,
    QFrac.add_toReal hs1 hd5, QFrac.sub_toReal hx hd3,
    QFrac.div_toReal hv3 (by decide) (by decide),
    QFrac.div_toReal hv5 (by decide) (by decide),
    QFrac.div_toReal hv7 (by decide) (by decide),
    QFrac.div_toReal hv9 (by decide) (by decide),
    QFrac.div_toReal hv11 (by decide) (by decide),
    QFrac.mul_toReal hv9 hv2, QFrac.mul_toReal hv7 hv2, QFrac.mul_toReal hv5 hv2,
    QFrac.mul_toReal hv3 hv2, QFrac.mul_toReal hx hv2, QFrac.mul_toReal hx hx]
  have h6 : (QFrac.ofNat 6).toReal = 6 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h120 : (QFrac.ofNat 120).toReal = 120 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h5040 : (QFrac.ofNat 5040).toReal = 5040 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h362880 : (QFrac.ofNat 362880).toReal = 362880 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  have h39916800 : (QFrac.ofNat 39916800).toReal = 39916800 := by unfold QFrac.ofNat QFrac.toReal; norm_num
  rw [h6, h120, h5040, h362880, h39916800]; ring

/-! ### 3. Global Strip Enclosures (`c = 211/400`, `R = 49999/50000`) -/

theorem ell_bounds :
    ellLoF.toReal ≤ Real.log (1 / cF.toReal) ∧ Real.log (1 / cF.toReal) ≤ ellHiF.toReal := by
  have hchk : checkLogFacsF [(4, 3), (4, 3), (225, 211)] ⟨400, 211⟩ ellLoF ellHiF = true := by
    decide
  have h := checkLogFacsF_sound (by decide) (by decide) (by decide) hchk
  have heq : (⟨400, 211⟩ : QFrac).toReal = 1 / cF.toReal := by
    unfold cF QFrac.toReal; norm_num
  rwa [heq] at h

theorem log_invR_bounds :
    ((certARLo : ℝ) / (certScale : ℝ)) ≤ Real.log (1 / RF.toReal) ∧
    Real.log (1 / RF.toReal) ≤ (alphaRHiF.toReal * 2 * ellLoF.toReal / piHiF.toReal) := by
  set hiF : QFrac := ((alphaRHiF.mul (QFrac.ofNat 2)).mul ellLoF).div piHiF
  have hhi_v : hiF.valid := QFrac.div_valid (QFrac.mul_valid (QFrac.mul_valid (by decide) (by decide)) (by decide)) (by decide)
  have hchk : checkLogFacsF [(50000, 49999)] ⟨50000, 49999⟩ ⟨certARLo, certScale⟩ hiF = true := by
    decide
  have h := checkLogFacsF_sound (by decide) (by decide) hhi_v hchk
  have heqR : (⟨50000, 49999⟩ : QFrac).toReal = 1 / RF.toReal := by
    unfold RF QFrac.toReal; norm_num
  have heqLo : (⟨certARLo, certScale⟩ : QFrac).toReal = (certARLo : ℝ) / (certScale : ℝ) := by
    unfold QFrac.toReal; push_cast; rfl
  have heqHi : hiF.toReal = alphaRHiF.toReal * 2 * ellLoF.toReal / piHiF.toReal := by
    dsimp only [hiF]
    rw [QFrac.div_toReal (QFrac.mul_valid (QFrac.mul_valid (by decide) (by decide)) (by decide)) (by decide) (by decide),
      QFrac.mul_toReal (QFrac.mul_valid (by decide) (by decide)) (by decide),
      QFrac.mul_toReal (by decide) (by decide)]
    unfold QFrac.ofNat QFrac.toReal; norm_num
  rw [heqR, heqLo, heqHi] at h
  exact h

theorem aR_lo_bound : ((certARLo : ℝ) / (certScale : ℝ)) ≤ Real.log (1 / RF.toReal) :=
  log_invR_bounds.1

theorem sinh_strip_bound :
    Real.sinh (Real.pi ^ 2 / (2 * Real.log (1 / cF.toReal))) ≤ shHiF.toReal := by
  have hell_lo := ell_bounds.1
  have hell_pos : (0 : ℝ) < ellLoF.toReal := by unfold ellLoF QFrac.toReal; norm_num
  set Xhi : ℝ := piHiF.toReal ^ 2 / (2 * ellLoF.toReal)
  have hX_le : Real.pi ^ 2 / (2 * Real.log (1 / cF.toReal)) ≤ Xhi := by
    have hpi2 : Real.pi ^ 2 ≤ piHiF.toReal ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le pi_lt_piHiF.le 2
    exact div_le_div₀ (by positivity) hpi2 (by positivity) (by linarith)
  let e0 : ℝ := 1128120204261 / 1000000000000
  let e1 : ℝ := 127265519526189 / 100000000000000
  let e2 : ℝ := 40491281150677 / 25000000000000
  let e3 : ℝ := 65581753968927 / 25000000000000
  let e4 : ℝ := 34407731629127 / 5000000000000
  let e5 : ℝ := 4735567983448107 / 100000000000000
  let e6 : ℝ := 224256041258587707 / 100000000000000
  set xs : ℝ := Xhi / 64
  have hxs_nn : 0 ≤ xs := by dsimp only [xs, Xhi]; unfold piHiF ellLoF QFrac.toReal; norm_num
  have ht5_pos : 0 < 1 - xs + xs ^ 2 / 2 - xs ^ 3 / 6 + xs ^ 4 / 24 - xs ^ 5 / 120 := by
    dsimp only [xs, Xhi]; unfold piHiF ellLoF QFrac.toReal; norm_num
  have he0_step : Real.exp (Xhi / (64 : ℕ)) ≤ e0 := by
    have h1 := exp_le_inv_taylor5 hxs_nn ht5_pos
    have h2 : (1 - xs + xs ^ 2 / 2 - xs ^ 3 / 6 + xs ^ 4 / 24 - xs ^ 5 / 120)⁻¹ ≤ e0 := by
      dsimp only [xs, Xhi, e0]; unfold piHiF ellLoF QFrac.toReal; norm_num
    have hxeq : Xhi / (64 : ℕ) = xs := by dsimp only [xs]; norm_num
    rw [hxeq]; exact h1.trans h2
  have hexp64 : Real.exp Xhi ≤ e0 ^ 64 := exp_le_pow_div (by norm_num : 0 < 64) he0_step
  have hsq_chain : e0 ^ 64 ≤ e6 := by
    have h01 : e0 ^ 2 ≤ e1 := by dsimp only [e0, e1]; norm_num
    have h12 : e1 ^ 2 ≤ e2 := by dsimp only [e1, e2]; norm_num
    have h23 : e2 ^ 2 ≤ e3 := by dsimp only [e2, e3]; norm_num
    have h34 : e3 ^ 2 ≤ e4 := by dsimp only [e3, e4]; norm_num
    have h45 : e4 ^ 2 ≤ e5 := by dsimp only [e4, e5]; norm_num
    have h56 : e5 ^ 2 ≤ e6 := by dsimp only [e5, e6]; norm_num
    have hp4 : e0 ^ 4 ≤ e2 := by
      calc e0 ^ 4 = (e0 ^ 2) ^ 2 := by ring
        _ ≤ e1 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h01 2
        _ ≤ e2 := h12
    have hp8 : e0 ^ 8 ≤ e3 := by
      calc e0 ^ 8 = (e0 ^ 4) ^ 2 := by ring
        _ ≤ e2 ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
        _ ≤ e3 := h23
    have hp16 : e0 ^ 16 ≤ e4 := by
      calc e0 ^ 16 = (e0 ^ 8) ^ 2 := by ring
        _ ≤ e3 ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
        _ ≤ e4 := h34
    have hp32 : e0 ^ 32 ≤ e5 := by
      calc e0 ^ 32 = (e0 ^ 16) ^ 2 := by ring
        _ ≤ e4 ^ 2 := pow_le_pow_left₀ (by positivity) hp16 2
        _ ≤ e5 := h45
    calc e0 ^ 64 = (e0 ^ 32) ^ 2 := by ring
      _ ≤ e5 ^ 2 := pow_le_pow_left₀ (by positivity) hp32 2
      _ ≤ e6 := h56
  have hexp_le : Real.exp (Real.pi ^ 2 / (2 * Real.log (1 / cF.toReal))) ≤ e6 :=
    (Real.exp_le_exp.mpr hX_le).trans (hexp64.trans hsq_chain)
  have hsh := sinh_le_of_exp_le hexp_le
  have hsh_fin : (e6 - e6⁻¹) / 2 ≤ shHiF.toReal := by
    dsimp only [e6]; unfold shHiF QFrac.toReal; norm_num
  exact hsh.trans hsh_fin

theorem gamma_strip_bound :
    ∀ t : ℝ, RF.toReal ≤ t → t < 1 → gammaLoF.toReal * (1 - t) ≤ 1 - betaStrip cF.toReal t := by
  have hc0 : (0 : ℝ) < cF.toReal := by unfold cF QFrac.toReal; norm_num
  have hc1 : cF.toReal < 1 := by unfold cF QFrac.toReal; norm_num
  have hRq : cF.toReal ^ 2 < RF.toReal := by unfold cF RF QFrac.toReal; norm_num
  have hR1 : RF.toReal < 1 := by unfold RF QFrac.toReal; norm_num
  have hℓ_hi := ell_bounds.2
  have hℓ_pos : (0 : ℝ) < ellHiF.toReal := by unfold ellHiF QFrac.toReal; norm_num
  have hα_hi : Real.pi * Real.log (1 / Real.sqrt RF.toReal) / Real.log (1 / cF.toReal) ≤ alphaRHiF.toReal := by
    have hR0 : (0 : ℝ) < RF.toReal := by unfold RF QFrac.toReal; norm_num
    have hsq_log : Real.log (1 / Real.sqrt RF.toReal) = Real.log (1 / RF.toReal) / 2 := by
      rw [one_div, Real.log_inv, Real.log_sqrt hR0.le, one_div, Real.log_inv]; ring
    rw [hsq_log]
    have hlog_hi := log_invR_bounds.2
    have hell_lo := ell_bounds.1
    have hell_pos : (0 : ℝ) < ellLoF.toReal := by unfold ellLoF QFrac.toReal; norm_num
    have hpiHi_pos : (0 : ℝ) < piHiF.toReal := by unfold piHiF QFrac.toReal; norm_num
    have hlog_nn : 0 ≤ Real.log (1 / RF.toReal) := Real.log_nonneg ((one_le_div hR0).mpr hR1.le)
    calc Real.pi * (Real.log (1 / RF.toReal) / 2) / Real.log (1 / cF.toReal)
        ≤ piHiF.toReal * ((alphaRHiF.toReal * 2 * ellLoF.toReal / piHiF.toReal) / 2) / ellLoF.toReal := by
          have hnum : Real.pi * (Real.log (1 / RF.toReal) / 2) ≤
              piHiF.toReal * ((alphaRHiF.toReal * 2 * ellLoF.toReal / piHiF.toReal) / 2) :=
            mul_le_mul pi_lt_piHiF.le (div_le_div_of_nonneg_right hlog_hi (by norm_num))
              (div_nonneg hlog_nn (by norm_num)) hpiHi_pos.le
          have hrhs_nn : 0 ≤ piHiF.toReal * ((alphaRHiF.toReal * 2 * ellLoF.toReal / piHiF.toReal) / 2) := by
            unfold piHiF alphaRHiF ellLoF QFrac.toReal; norm_num
          exact div_le_div₀ hrhs_nn hnum hell_pos hell_lo
      _ = alphaRHiF.toReal := by field_simp [hpiHi_pos.ne', hell_pos.ne']
  have hα_pi2 : alphaRHiF.toReal ≤ Real.pi / 2 := by
    have h1 : alphaRHiF.toReal ≤ piLoF.toReal / 2 := by unfold alphaRHiF piLoF QFrac.toReal; norm_num
    linarith [pi_gt_piLoF]
  have hK_pos : (0 : ℝ) < KLoF.toReal := by unfold KLoF QFrac.toReal; norm_num
  have hα_sm : 0 ≤ 1 - alphaRHiF.toReal ^ 2 / 6 := by unfold alphaRHiF QFrac.toReal; norm_num
  have hK_chk : KLoF.toReal ^ 2 * (alphaRHiF.toReal ^ 2 + shHiF.toReal ^ 2) * (2 * ellHiF.toReal) ^ 2 ≤
      ((1 - alphaRHiF.toReal ^ 2 / 6) * Real.pi) ^ 2 := by
    have h1 : KLoF.toReal ^ 2 * (alphaRHiF.toReal ^ 2 + shHiF.toReal ^ 2) * (2 * ellHiF.toReal) ^ 2 ≤
        ((1 - alphaRHiF.toReal ^ 2 / 6) * piLoF.toReal) ^ 2 := by
      unfold KLoF alphaRHiF shHiF ellHiF piLoF QFrac.toReal; norm_num
    have hpiLo_nn : 0 ≤ piLoF.toReal := by unfold piLoF QFrac.toReal; norm_num
    have h2 : ((1 - alphaRHiF.toReal ^ 2 / 6) * piLoF.toReal) ^ 2 ≤
        ((1 - alphaRHiF.toReal ^ 2 / 6) * Real.pi) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hα_sm hpiLo_nn) (mul_le_mul_of_nonneg_left pi_gt_piLoF.le hα_sm) 2
    exact h1.trans h2
  have hγ_chk : gammaLoF.toReal * (1 + KLoF.toReal * (1 - RF.toReal)) ≤ 2 * KLoF.toReal := by
    unfold gammaLoF KLoF RF certGammaNum certGammaDen QFrac.toReal; norm_num
  exact one_sub_betaStrip_ge_linear hc0 hc1 hRq hR1 hℓ_hi hℓ_pos hα_hi hα_pi2
    sinh_strip_bound hK_pos hK_chk hα_sm hγ_chk

/-! ### 4. Unified Kernel-Decidable Verification of All 28 Radial Enclosures -/

def checkRadAtomF (r : RadAtom) : Bool :=
  if r.tDen == 0 || r.tNum == 0 then false else
  let tF : QFrac := QFrac.mkNat r.tNum r.tDen
  let aLoF : QFrac := ⟨r.aLo, certScale⟩
  let aHiF : QFrac := ⟨r.aHi, certScale⟩
  let bHiF : QFrac := ⟨r.bHi, certScale⟩
  let okRange := qF.leB tF && tF.leB RF
  let okAlpha := checkLogFacsF r.aFacs (RF.div tF) aLoF aHiF
  let okBeta :=
    if r.sinSide == 0 then
      tF.eqB qF && decide (r.bHi = certScale)
    else
      if r.sinLoDen == 0 || r.sinLoNum == 0 then false else
      let ltValid := r.ltFacs.all fun (p, d) => decide (0 < d) && decide (d ≤ p)
      let ltProd := prodFacsF r.ltFacs
      let ltLo := sumLogLoF r.ltFacs
      let ltHi := sumLogHiF r.ltFacs
      let alLo := (piLoF.mul (ltLo.div (QFrac.ofNat 2))).div ellHiF
      let alHi := (piHiF.mul (ltHi.div (QFrac.ofNat 2))).div ellLoF
      let sinLoF : QFrac := QFrac.mkNat r.sinLoNum r.sinLoDen
      let okSin :=
        (QFrac.ofNat 0).ltB alLo && alHi.ltB piLoF &&
        if r.sinSide == 1 then
          alHi.leB (piLoF.div (QFrac.ofNat 2)) && sinLoF.leB (sinTaylor11F alLo)
        else if r.sinSide == 2 then
          (piHiF.div (QFrac.ofNat 2)).leB alLo && sinLoF.leB (sinTaylor11F (piLoF.sub alHi))
        else
          sinLoF.leB (sinTaylor11F alLo) && sinLoF.leB (sinTaylor11F (piLoF.sub alHi))
      let ShiF := shHiF.div sinLoF
      let oneSubB := (QFrac.ofNat 1).sub bHiF
      let lhs := (ShiF.mul ShiF).mul (oneSubB.mul oneSubB)
      let rhs := (QFrac.ofNat 4).mul bHiF
      ltValid && qF.ltB tF && ltProd.eqB ((QFrac.ofNat 1).div tF) && okSin && lhs.leB rhs
  okRange && okAlpha && okBeta

theorem checkRadAtomF_sound (r : RadAtom) (h : checkRadAtomF r = true) :
    let t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    cF.toReal ^ 2 ≤ t ∧ t ≤ RF.toReal ∧
    ((r.aLo : ℝ) / (certScale : ℝ) ≤ Real.log (RF.toReal / t) ∧
      Real.log (RF.toReal / t) ≤ (r.aHi : ℝ) / (certScale : ℝ)) ∧
    betaStrip cF.toReal t ≤ (r.bHi : ℝ) / (certScale : ℝ) := by
  unfold checkRadAtomF at h
  by_cases htd : r.tDen = 0 ∨ r.tNum = 0
  · rcases htd with h0 | h0 <;> simp [h0] at h
  push Not at htd
  obtain ⟨hd_ne, hn_ne⟩ := htd
  have hd_pos : 0 < r.tDen := Nat.pos_of_ne_zero hd_ne
  have hn_pos : 0 < r.tNum := Nat.pos_of_ne_zero hn_ne
  simp only [Bool.or_eq_true, beq_iff_eq, hd_ne, hn_ne, or_self, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hq_le, ht_le⟩, hAlpha⟩, hBeta⟩ := h
  set tF : QFrac := QFrac.mkNat r.tNum r.tDen
  have htF_v : tF.valid := QFrac.norm_valid hd_pos
  have htF_toReal : tF.toReal = (r.tNum : ℝ) / (r.tDen : ℝ) := by
    dsimp only [tF]; unfold QFrac.mkNat; rw [QFrac.norm_toReal hd_pos]; unfold QFrac.toReal; push_cast; rfl
  have htF_num_ne : tF.num ≠ 0 := by
    intro h0
    have hr0 : tF.toReal = 0 := by unfold QFrac.toReal; rw [h0]; simp
    rw [htF_toReal] at hr0
    have : 0 < (r.tNum : ℝ) / (r.tDen : ℝ) := div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hd_pos)
    linarith
  have hcq_eq : cF.toReal ^ 2 = qF.toReal := by unfold cF qF QFrac.toReal; norm_num
  have ht_loR : cF.toReal ^ 2 ≤ tF.toReal := by
    rw [hcq_eq]; exact QFrac.leB_sound (by decide) htF_v hq_le
  have ht_hiR : tF.toReal ≤ RF.toReal := QFrac.leB_sound htF_v (by decide) ht_le
  have hAlpha_res : (r.aLo : ℝ) / (certScale : ℝ) ≤ Real.log (RF.toReal / tF.toReal) ∧
      Real.log (RF.toReal / tF.toReal) ≤ (r.aHi : ℝ) / (certScale : ℝ) := by
    have hdiv_v : (RF.div tF).valid := QFrac.div_valid (by decide) htF_num_ne
    have hsc_v : (⟨r.aLo, certScale⟩ : QFrac).valid := by show 0 < certScale; decide
    have hsc_v2 : (⟨r.aHi, certScale⟩ : QFrac).valid := by show 0 < certScale; decide
    have hs := checkLogFacsF_sound hdiv_v hsc_v hsc_v2 hAlpha
    rw [QFrac.div_toReal (by decide) htF_v htF_num_ne] at hs
    simpa [QFrac.toReal] using hs
  have hBeta_res : betaStrip cF.toReal tF.toReal ≤ (r.bHi : ℝ) / (certScale : ℝ) := by
    by_cases hside0 : r.sinSide = 0
    · simp only [hside0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hBeta
      obtain ⟨htq, hbS⟩ := hBeta
      have ht_eq : tF.toReal = cF.toReal ^ 2 := by
        rw [hcq_eq]; exact QFrac.eqB_sound htF_v (by decide) htq
      rw [ht_eq, hbS]
      unfold betaStrip
      rw [ite_eq_left_iff.mpr (fun h' => absurd le_rfl h')]
      have hSpos : (certScale : ℝ) ≠ 0 := by norm_num [certScale]
      rw [div_self hSpos]
    · simp only [hside0, ↓reduceIte] at hBeta
      by_cases hsd : r.sinLoDen = 0 ∨ r.sinLoNum = 0
      · rcases hsd with h0 | h0 <;> simp [h0] at hBeta
      push Not at hsd
      obtain ⟨hsd_ne, hsn_ne⟩ := hsd
      have hsd_pos : 0 < r.sinLoDen := Nat.pos_of_ne_zero hsd_ne
      have hsn_pos : 0 < r.sinLoNum := Nat.pos_of_ne_zero hsn_ne
      simp only [hsd_ne, hsn_ne, or_self, ↓reduceIte, Bool.and_eq_true] at hBeta
      obtain ⟨⟨⟨⟨hltValid, hq_lt⟩, hltProd⟩, hokSin⟩, hS_chk⟩ := hBeta
      have hc0 : (0 : ℝ) < cF.toReal := by unfold cF QFrac.toReal; norm_num
      have hc1 : cF.toReal < 1 := by unfold cF QFrac.toReal; norm_num
      have ht_gt : cF.toReal ^ 2 < tF.toReal := by
        rw [hcq_eq]; exact QFrac.ltB_sound (by decide) htF_v hq_lt
      have ht_lt1 : tF.toReal < 1 := lt_of_le_of_lt ht_hiR (by unfold RF QFrac.toReal; norm_num)
      have ht0 : 0 < tF.toReal := lt_of_le_of_lt (sq_nonneg _) ht_gt
      have hb0R : (0 : ℝ) ≤ (r.bHi : ℝ) / (certScale : ℝ) := by positivity
      obtain ⟨hltp_v, hltLo_v, hltHi_v, _, hltLo_le, hltHi_ge⟩ := log_listF_bounds r.ltFacs hltValid
      have h1t_v : ((QFrac.ofNat 1).div tF).valid := QFrac.div_valid (by decide) htF_num_ne
      have hltProd_eq : (prodFacsF r.ltFacs).toReal = 1 / tF.toReal := by
        rw [QFrac.eqB_sound hltp_v h1t_v hltProd, QFrac.div_toReal (by decide) htF_v htF_num_ne]
        unfold QFrac.ofNat QFrac.toReal; norm_num
      rw [hltProd_eq] at hltLo_le hltHi_ge
      set ltLo := sumLogLoF r.ltFacs
      set ltHi := sumLogHiF r.ltFacs
      set alLo := (piLoF.mul (ltLo.div (QFrac.ofNat 2))).div ellHiF
      set alHi := (piHiF.mul (ltHi.div (QFrac.ofNat 2))).div ellLoF
      set sinLoF : QFrac := QFrac.mkNat r.sinLoNum r.sinLoDen
      have halLo_v : alLo.valid :=
        QFrac.div_valid (QFrac.mul_valid (by decide) (QFrac.div_valid hltLo_v (by decide))) (by decide)
      have halHi_v : alHi.valid :=
        QFrac.div_valid (QFrac.mul_valid (by decide) (QFrac.div_valid hltHi_v (by decide))) (by decide)
      have hsinLo_v : sinLoF.valid := QFrac.norm_valid hsd_pos
      have hsinLo_toReal : sinLoF.toReal = (r.sinLoNum : ℝ) / (r.sinLoDen : ℝ) := by
        dsimp only [sinLoF]; unfold QFrac.mkNat; rw [QFrac.norm_toReal hsd_pos]; unfold QFrac.toReal; push_cast; rfl
      have hsinLo_pos : 0 < sinLoF.toReal := by
        rw [hsinLo_toReal]; exact div_pos (Nat.cast_pos.mpr hsn_pos) (Nat.cast_pos.mpr hsd_pos)
      have hsinLo_num_ne : sinLoF.num ≠ 0 := by
        intro h0; have : sinLoF.toReal = 0 := by unfold QFrac.toReal; rw [h0]; simp
        linarith
      have halLo_eq : alLo.toReal = piLoF.toReal * (ltLo.toReal / 2) / ellHiF.toReal := by
        dsimp only [alLo]
        rw [QFrac.div_toReal (QFrac.mul_valid (by decide) (QFrac.div_valid hltLo_v (by decide))) (by decide) (by decide),
          QFrac.mul_toReal (by decide) (QFrac.div_valid hltLo_v (by decide)),
          QFrac.div_toReal hltLo_v (by decide) (by decide)]
        have h2 : (QFrac.ofNat 2).toReal = 2 := by unfold QFrac.ofNat QFrac.toReal; norm_num
        rw [h2]
      have halHi_eq : alHi.toReal = piHiF.toReal * (ltHi.toReal / 2) / ellLoF.toReal := by
        dsimp only [alHi]
        rw [QFrac.div_toReal (QFrac.mul_valid (by decide) (QFrac.div_valid hltHi_v (by decide))) (by decide) (by decide),
          QFrac.mul_toReal (by decide) (QFrac.div_valid hltHi_v (by decide)),
          QFrac.div_toReal hltHi_v (by decide) (by decide)]
        have h2 : (QFrac.ofNat 2).toReal = 2 := by unfold QFrac.ofNat QFrac.toReal; norm_num
        rw [h2]
      obtain ⟨⟨halLo_posB, halHi_ltB⟩, hside⟩ := hokSin
      have halLo_pos : 0 < alLo.toReal := by
        have h0 := QFrac.ltB_sound (by decide) halLo_v halLo_posB
        simpa [QFrac.ofNat, QFrac.toReal] using h0
      have halHi_lt : alHi.toReal < piLoF.toReal := QFrac.ltB_sound halHi_v (by decide) halHi_ltB
      have hsq_log : Real.log (1 / Real.sqrt tF.toReal) = Real.log (1 / tF.toReal) / 2 := by
        rw [one_div, Real.log_inv, Real.log_sqrt ht0.le, one_div, Real.log_inv]; ring
      have hlogt_nn : 0 ≤ Real.log (1 / tF.toReal) := Real.log_nonneg ((one_le_div ht0).mpr ht_lt1.le)
      have hell_lo := ell_bounds.1
      have hell_hi := ell_bounds.2
      have hellLo_pos : 0 < ellLoF.toReal := by unfold ellLoF QFrac.toReal; norm_num
      have hellHi_pos : 0 < ellHiF.toReal := by unfold ellHiF QFrac.toReal; norm_num
      have hellR_pos : 0 < Real.log (1 / cF.toReal) := lt_of_lt_of_le hellLo_pos hell_lo
      have hpiLo_pos : 0 < piLoF.toReal := by unfold piLoF QFrac.toReal; norm_num
      have hpiHi_pos : 0 < piHiF.toReal := by unfold piHiF QFrac.toReal; norm_num
      have hltLo_nn : 0 ≤ ltLo.toReal := by
        rw [halLo_eq] at halLo_pos
        have h1 : 0 < piLoF.toReal * (ltLo.toReal / 2) := (div_pos_iff_of_pos_right hellHi_pos).mp halLo_pos
        have h2 : 0 < ltLo.toReal / 2 := (mul_pos_iff_of_pos_left hpiLo_pos).mp h1
        linarith
      have hα_lo : alLo.toReal ≤ Real.pi * Real.log (1 / Real.sqrt tF.toReal) / Real.log (1 / cF.toReal) := by
        rw [halLo_eq, hsq_log]
        have hnum : piLoF.toReal * (ltLo.toReal / 2) ≤ Real.pi * (Real.log (1 / tF.toReal) / 2) :=
          mul_le_mul pi_gt_piLoF.le (div_le_div_of_nonneg_right hltLo_le (by norm_num))
            (by linarith) Real.pi_pos.le
        exact div_le_div₀ (by positivity) hnum hellR_pos hell_hi
      have hα_hi : Real.pi * Real.log (1 / Real.sqrt tF.toReal) / Real.log (1 / cF.toReal) ≤ alHi.toReal := by
        rw [halHi_eq, hsq_log]
        have hnum : Real.pi * (Real.log (1 / tF.toReal) / 2) ≤ piHiF.toReal * (ltHi.toReal / 2) :=
          mul_le_mul pi_lt_piHiF.le (div_le_div_of_nonneg_right hltHi_ge (by norm_num))
            (div_nonneg hlogt_nn (by norm_num)) hpiHi_pos.le
        have hltHi_nn : 0 ≤ ltHi.toReal := hltLo_nn.trans (hltLo_le.trans hltHi_ge)
        exact div_le_div₀ (by positivity) hnum hellLo_pos hell_lo
      have hsin_ge : sinLoF.toReal ≤
          Real.sin (Real.pi * Real.log (1 / Real.sqrt tF.toReal) / Real.log (1 / cF.toReal)) := by
        by_cases h1 : r.sinSide = 1
        · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hside
          have hpi2_v : (piLoF.div (QFrac.ofNat 2)).valid := QFrac.div_valid (by decide) (by decide)
          have hle_pi2 : alHi.toReal ≤ Real.pi / 2 := by
            have hle := QFrac.leB_sound halHi_v hpi2_v hside.1
            rw [QFrac.div_toReal (a := piLoF) (b := QFrac.ofNat 2) (by decide) (by decide) (by decide)] at hle
            have h2 : (QFrac.ofNat 2).toReal = 2 := by unfold QFrac.ofNat QFrac.toReal; norm_num
            rw [h2] at hle; linarith [pi_gt_piLoF]
          obtain ⟨hst_v, hst_eq⟩ := sinTaylor11F_sound halLo_v
          have hst := QFrac.leB_sound hsinLo_v hst_v hside.2
          rw [hst_eq] at hst
          exact hst.trans (sin_ge_taylor11_left halLo_pos.le hα_lo hα_hi hle_pi2)
        · by_cases h2 : r.sinSide = 2
          · simp only [h1, ↓reduceIte] at hside
            simp only [h2, ↓reduceIte, Bool.and_eq_true] at hside
            have hpi2_v : (piHiF.div (QFrac.ofNat 2)).valid := QFrac.div_valid (by decide) (by decide)
            have hge_pi2 : Real.pi / 2 ≤ alLo.toReal := by
              have hge := QFrac.leB_sound hpi2_v halLo_v hside.1
              rw [QFrac.div_toReal (a := piHiF) (b := QFrac.ofNat 2) (by decide) (by decide) (by decide)] at hge
              have h2' : (QFrac.ofNat 2).toReal = 2 := by unfold QFrac.ofNat QFrac.toReal; norm_num
              rw [h2'] at hge; linarith [pi_lt_piHiF]
            have hsub_v : (piLoF.sub alHi).valid := QFrac.sub_valid (by decide) halHi_v
            obtain ⟨hst_v, hst_eq⟩ := sinTaylor11F_sound hsub_v
            have hst := QFrac.leB_sound hsinLo_v hst_v hside.2
            rw [hst_eq, QFrac.sub_toReal (by decide) halHi_v] at hst
            have hsub_nn : 0 ≤ piLoF.toReal - alHi.toReal := sub_nonneg.mpr halHi_lt.le
            have hsin_mono : Real.sin (piLoF.toReal - alHi.toReal) ≤
                Real.sin (Real.pi - Real.pi * Real.log (1 / Real.sqrt tF.toReal) / Real.log (1 / cF.toReal)) :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
                (by linarith [hα_lo, hge_pi2]) (by linarith [pi_gt_piLoF, hα_hi])
            rw [Real.sin_pi_sub] at hsin_mono
            exact hst.trans ((sin_ge_taylor11 hsub_nn).trans hsin_mono)
          · simp only [h1, h2, ↓reduceIte, Bool.and_eq_true] at hside
            obtain ⟨hst1_v, hst1_eq⟩ := sinTaylor11F_sound halLo_v
            have hsub_v : (piLoF.sub alHi).valid := QFrac.sub_valid (by decide) halHi_v
            obtain ⟨hst2_v, hst2_eq⟩ := sinTaylor11F_sound hsub_v
            have hst1 := QFrac.leB_sound hsinLo_v hst1_v hside.1
            have hst2 := QFrac.leB_sound hsinLo_v hst2_v hside.2
            rw [hst1_eq] at hst1
            rw [hst2_eq, QFrac.sub_toReal (by decide) halHi_v] at hst2
            have hsub_nn : 0 ≤ piLoF.toReal - alHi.toReal := sub_nonneg.mpr halHi_lt.le
            by_cases hα_half : Real.pi * Real.log (1 / Real.sqrt tF.toReal) / Real.log (1 / cF.toReal) ≤ Real.pi / 2
            · exact hst1.trans (sin_ge_taylor11_left halLo_pos.le hα_lo le_rfl hα_half)
            · push Not at hα_half
              have hsin_mono : Real.sin (piLoF.toReal - alHi.toReal) ≤
                  Real.sin (Real.pi - Real.pi * Real.log (1 / Real.sqrt tF.toReal) / Real.log (1 / cF.toReal)) :=
                Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
                  (by linarith [pi_gt_piLoF, hα_hi])
              rw [Real.sin_pi_sub] at hsin_mono
              exact hst2.trans ((sin_ge_taylor11 hsub_nn).trans hsin_mono)
      have hS_le : stripS cF.toReal (Real.sqrt tF.toReal) ≤ (shHiF.div sinLoF).toReal := by
        rw [QFrac.div_toReal (by decide) hsinLo_v hsinLo_num_ne]
        unfold stripS
        exact div_le_div₀ (by unfold shHiF QFrac.toReal; norm_num) sinh_strip_bound hsinLo_pos hsin_ge
      set ShiF := shHiF.div sinLoF
      set bHiF : QFrac := ⟨r.bHi, certScale⟩
      set oneSubB := (QFrac.ofNat 1).sub bHiF
      have hShi_v : ShiF.valid := QFrac.div_valid (by decide) hsinLo_num_ne
      have hbHi_v : bHiF.valid := by show 0 < certScale; decide
      have h1b_v : oneSubB.valid := QFrac.sub_valid (by decide) hbHi_v
      have hlhs_v : ((ShiF.mul ShiF).mul (oneSubB.mul oneSubB)).valid :=
        QFrac.mul_valid (QFrac.mul_valid hShi_v hShi_v) (QFrac.mul_valid h1b_v h1b_v)
      have hrhs_v : ((QFrac.ofNat 4).mul bHiF).valid := QFrac.mul_valid (by decide) hbHi_v
      have hchk := QFrac.leB_sound hlhs_v hrhs_v hS_chk
      rw [QFrac.mul_toReal (QFrac.mul_valid hShi_v hShi_v) (QFrac.mul_valid h1b_v h1b_v),
        QFrac.mul_toReal hShi_v hShi_v, QFrac.mul_toReal h1b_v h1b_v,
        QFrac.mul_toReal (by decide) hbHi_v,
        QFrac.sub_toReal (by decide) hbHi_v] at hchk
      have h1eq : (QFrac.ofNat 1).toReal = 1 := by unfold QFrac.ofNat QFrac.toReal; norm_num
      have h4eq : (QFrac.ofNat 4).toReal = 4 := by unfold QFrac.ofNat QFrac.toReal; norm_num
      have hb_eq : bHiF.toReal = (r.bHi : ℝ) / (certScale : ℝ) := by
        dsimp only [bHiF]; unfold QFrac.toReal; push_cast; rfl
      rw [h1eq, h4eq, hb_eq] at hchk
      have hchk2 : ShiF.toReal ^ 2 * (1 - (r.bHi : ℝ) / (certScale : ℝ)) ^ 2 ≤
          4 * ((r.bHi : ℝ) / (certScale : ℝ)) := by
        nlinarith [hchk]
      exact betaStrip_le_of_S_le hc0 hc1 ht_gt ht_lt1 hb0R hS_le hchk2
  dsimp only
  rw [← htF_toReal]
  exact ⟨ht_loR, ht_hiR, hAlpha_res, hBeta_res⟩

/-- Pure kernel verification of all 28 radial enclosures in `certRadAtoms` (`by decide`). -/
theorem certRadAtoms_all_ok : certRadAtoms.all checkRadAtomF = true := by
  decide

theorem certRadAtoms_enclosures :
    ∀ r ∈ certRadAtoms,
      let t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
      cF.toReal ^ 2 ≤ t ∧ t ≤ RF.toReal ∧
      ((r.aLo : ℝ) / (certScale : ℝ) ≤ Real.log (RF.toReal / t) ∧
        Real.log (RF.toReal / t) ≤ (r.aHi : ℝ) / (certScale : ℝ)) ∧
      betaStrip cF.toReal t ≤ (r.bHi : ℝ) / (certScale : ℝ) := by
  intro r hr
  exact checkRadAtomF_sound r (List.all_eq_true.mp certRadAtoms_all_ok r hr)

end Korenblum68a
