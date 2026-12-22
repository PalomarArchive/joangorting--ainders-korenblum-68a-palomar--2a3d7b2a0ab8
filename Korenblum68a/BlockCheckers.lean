/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Korenblum68a.CertData

/-!
# Pure-`Nat` / `Int` Executable Certificate Checkers (`c = 211 / 400 = 0.5275`)

Every checker is built strictly on primitive `Nat`, `Int`, and `List` with shallow
structural recursion (ZERO `set_option maxRecDepth`, ZERO `set_option maxHeartbeats`,
ZERO `Float`, ZERO `native_decide`), verified directly by Lean 4 kernel reduction (`by decide`).
-/

@[expose] public section

namespace Korenblum68a

/-- Ceiling division for `Nat` (`b > 0`). -/
def divCeil (a b : Nat) : Nat := (a + b - 1) / b

/-- Structural-recursion binary exponentiation producing certified `[lo, hi]` bounds
at scale `sc` for `x ^ n` given `bLo / sc ≤ x ≤ bHi / sc` and `n < 2 ^ fuel`. -/
def powBoundsFuel : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, _, rLo, rHi => (rLo, rHi)
  | fuel + 1, sc, bLo, bHi, n, rLo, rHi =>
    if n == 0 then (rLo, rHi)
    else
      let rLo' := if n % 2 == 1 then (rLo * bLo) / sc else rLo
      let rHi' := if n % 2 == 1 then divCeil (rHi * bHi) sc else rHi
      let n' := n / 2
      if n' == 0 then (rLo', rHi')
      else
        powBoundsFuel fuel sc ((bLo * bLo) / sc) (divCeil (bHi * bHi) sc) n' rLo' rHi'

def powBounds (sc bLo bHi n : Nat) : Nat × Nat :=
  powBoundsFuel 22 sc bLo bHi n sc sc

/-! ### 1. Kernel Chunk Validation & Precomputed `q^d` Table (`0 ≤ d ≤ 32`) -/

def checkKernAtom (ka : KernAtom) : Bool :=
  decide (0 < ka.cDen) && decide (ka.m ≤ certMMax) &&
  decide (ka.cNum ≤ ka.cDen) &&
  decide (certQNum * ka.cDen < ka.cNum * certQDen)

def checkKernChunk (ch : KernChunk) : Bool :=
  let vSumCalc := ch.atoms.foldl (fun acc ka => acc + ka.V) 0
  decide (vSumCalc = ch.vSum) &&
  ch.atoms.all fun ka => checkKernAtom ka && decide (ch.mMin ≤ ka.m) && decide (ka.m ≤ ch.mMax)

theorem certKernChunks_valid : certKernChunks.all checkKernChunk = true := by
  decide

/-- Build `[(qLo[0], qHi[0]), ..., (qLo[n], qHi[n])]` at scale `certScale`. -/
def buildQTableAux : Nat → Nat → Nat → List (Nat × Nat)
  | 0, lo, hi => [(lo, hi)]
  | n + 1, lo, hi =>
    (lo, hi) :: buildQTableAux n ((lo * certQNum) / certQDen) (divCeil (hi * certQNum) certQDen)

def qPowTable : List (Nat × Nat) :=
  buildQTableAux certWBand certScale certScale

def listGetPair (qt : List (Nat × Nat)) (d : Nat) : Nat × Nat :=
  (qt.drop d).headD (0, certScale)

/-- Evaluate one kernel atom's `[hLo, hHi]` bounds at scale `certScale` using precomputed `qt`. -/
def evalKernAtomBounds (qt : List (Nat × Nat)) (qW : Nat) (k : Nat) (ka : KernAtom) : Nat × Nat :=
  let S := certScale
  if k + certWBand ≤ ka.m then
    (S - qW, S + qW)
  else if ka.m + certWBand ≤ k then
    (0, 5 * qW)
  else
    let (qmLo, qmHi) := if ka.m < certWBand then listGetPair qt ka.m else (0, qW)
    let numLo := ka.cDen * S + ka.cNum * qmLo
    let numHi := ka.cDen * S + ka.cNum * qmHi
    if k ≤ ka.m then
      let d := ka.m - k
      let (qdLo, qdHi) := listGetPair qt d
      let denLo := ka.cDen * S + ka.cNum * qdLo
      let denHi := ka.cDen * S + ka.cNum * qdHi
      ((numLo * S) / denHi, divCeil (numHi * S) denLo)
    else
      let d := k - ka.m
      let (qdLo, qdHi) := listGetPair qt d
      let rLo := (ka.cDen * qdLo * S) / (ka.cDen * qdLo + ka.cNum * S)
      let rHi := divCeil (ka.cDen * qdHi * S) (ka.cDen * qdHi + ka.cNum * S)
      ((numLo * rLo) / (ka.cDen * S), divCeil (numHi * rHi) (ka.cDen * S))

/-- Chunk-accelerated exact pure-`Nat` bounds on `certScale ^ 2 * nuHat k`. -/
def evalNuBounds (qt : List (Nat × Nat)) (qW : Nat) (k : Nat) : Nat × Nat :=
  let S := certScale
  let qLeft := 5 * qW
  certKernChunks.foldl (fun (accLo, accHi) ch =>
    if k + certWBand ≤ ch.mMin then
      (accLo + ch.vSum * (S - qW), accHi + ch.vSum * (S + qW))
    else if ch.mMax + certWBand ≤ k then
      (accLo, accHi + ch.vSum * qLeft)
    else
      ch.atoms.foldl (fun (aLo, aHi) ka =>
        let (hLo, hHi) := evalKernAtomBounds qt qW k ka
        (aLo + ka.V * hLo, aHi + ka.V * hHi)) (accLo, accHi)
  ) (0, 0)

/-! ### 2. Shallow 2-Level Sliced Low-Degree Checker (`0 ≤ k ≤ 960`) -/

def radStep (st : List (RadAtom × Nat × Nat)) : List (RadAtom × Nat × Nat) :=
  st.map fun (r, lo, hi) => (r, (lo * r.tNum) / r.tDen, divCeil (hi * r.tNum) r.tDen)

def checkLowStep (qt : List (Nat × Nat)) (qW : Nat) (k : Nat)
    (st : List (RadAtom × Nat × Nat)) (RLo RHi : Nat) : Bool :=
  let S := certScale
  let S2 := S * S
  let S3 := S2 * S
  let (nuLo, nuHi) := evalNuBounds qt qW k
  let (radALo, radBHiS3) := st.foldl (fun (aLo, bHi) (r, lo, hi) =>
    (aLo + r.W * lo, bHi + r.W * r.bHi * hi)) (0, 0)
  let okA := decide (RHi * S ≤ (k + 1) * (radALo + nuLo))
  let lhsB := certGammaNum * certRDen * S3 +
    RLo * S2 * ((k + 2) * (certGammaDen - certGammaNum) * certRDen +
      certGammaNum * (k + 1) * certRNum)
  let rhsB := certGammaDen * certRDen * (k + 1) * (k + 2) * (radBHiS3 + nuHi * S)
  let okB := decide (rhsB ≤ lhsB)
  okA && okB

def checkLowInner (qt : List (Nat × Nat)) (qW : Nat) :
    Nat → Nat → List (RadAtom × Nat × Nat) → Nat → Nat →
    Bool × Nat × List (RadAtom × Nat × Nat) × Nat × Nat
  | 0, k, st, RLo, RHi => (true, k, st, RLo, RHi)
  | steps + 1, k, st, RLo, RHi =>
    if !checkLowStep qt qW k st RLo RHi then (false, k, st, RLo, RHi)
    else
      checkLowInner qt qW steps (k + 1) (radStep st)
        ((RLo * certRNum) / certRDen) (divCeil (RHi * certRNum) certRDen)

def checkLowOuter (qt : List (Nat × Nat)) (qW : Nat) :
    Nat → Nat → Nat → List (RadAtom × Nat × Nat) → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | outer + 1, inner, k, st, RLo, RHi =>
    let (ok, k', st', RLo', RHi') := checkLowInner qt qW inner k st RLo RHi
    if !ok then false else checkLowOuter qt qW outer inner k' st' RLo' RHi'

def initRadStateAt (k0 : Nat) : List (RadAtom × Nat × Nat) :=
  certRadAtoms.map fun r =>
    let bLo := (r.tNum * certScale) / r.tDen
    let bHi := divCeil (r.tNum * certScale) r.tDen
    let (lo, hi) := powBounds certScale bLo bHi k0
    (r, lo, hi)

def checkLowSlice (k0 outer inner : Nat) : Bool :=
  let qt := qPowTable
  let qW := (listGetPair qt certWBand).2
  let R1Lo := (certScale * certRNum) / certRDen
  let R1Hi := divCeil (certScale * certRNum) certRDen
  let (RLo, RHi) := powBounds certScale R1Lo R1Hi (k0 + 1)
  checkLowOuter qt qW outer inner k0 (initRadStateAt k0) RLo RHi

/-! ### 3. Block Coverage & Pure-`Int` Division-Free Bernstein Checkers -/

def checkCover : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => false
  | lo, hi, [(a, b)] => decide (a = lo) && decide (a ≤ b) && decide (b = hi)
  | lo, hi, (a, b) :: tl =>
    decide (a = lo) && decide (a ≤ b) && checkCover (b + 1) hi tl

def bernsteinAllNonneg6 (p0 p1 p2 p3 p4 p5 p6 : Int) : Bool :=
  let b0 := p0
  let b1 := 6 * p0 + p1
  let b2 := 15 * p0 + 5 * p1 + p2
  let b3 := 20 * p0 + 10 * p1 + 4 * p2 + p3
  let b4 := 15 * p0 + 10 * p1 + 6 * p2 + 3 * p3 + p4
  let b5 := 6 * p0 + 5 * p1 + 4 * p2 + 3 * p3 + 2 * p4 + p5
  let b6 := p0 + p1 + p2 + p3 + p4 + p5 + p6
  decide (0 ≤ b0) && decide (0 ≤ b1) && decide (0 ≤ b2) && decide (0 ≤ b3) &&
  decide (0 ≤ b4) && decide (0 ≤ b5) && decide (0 ≤ b6)

def bernsteinAllNonneg8 (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Int) : Bool :=
  let b0 := p0
  let b1 := 8 * p0 + p1
  let b2 := 28 * p0 + 7 * p1 + p2
  let b3 := 56 * p0 + 21 * p1 + 6 * p2 + p3
  let b4 := 70 * p0 + 35 * p1 + 15 * p2 + 5 * p3 + p4
  let b5 := 56 * p0 + 35 * p1 + 20 * p2 + 10 * p3 + 4 * p4 + p5
  let b6 := 28 * p0 + 21 * p1 + 15 * p2 + 10 * p3 + 6 * p4 + 3 * p5 + p6
  let b7 := 8 * p0 + 7 * p1 + 6 * p2 + 5 * p3 + 4 * p4 + 3 * p5 + 2 * p6 + p7
  let b8 := p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8
  decide (0 ≤ b0) && decide (0 ≤ b1) && decide (0 ≤ b2) && decide (0 ≤ b3) &&
  decide (0 ≤ b4) && decide (0 ≤ b5) && decide (0 ≤ b6) && decide (0 ≤ b7) &&
  decide (0 ≤ b8)

def checkBlockA (ab : Nat × Nat) : Bool :=
  let a := ab.1
  let b := ab.2
  if b < a then false else
  let L := b - a
  let S := certScale
  let (c0, c1, c2, c3, c4, c5) := certRadAtoms.foldl
    (fun (c0, c1, c2, c3, c4, c5) r =>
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
           c5 - (divCeil (wHi * t5Hi) S : Nat)))
    ((0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int))
  let k0 : Int := ((a + 1) * certRDen : Nat)
  let k1 : Int := (L * certRDen : Nat)
  let p0 : Int := k0 * c0 - ((certRNum * S : Nat) : Int)
  let p1 : Int := k0 * c1 + k1 * c0
  let p2 : Int := k0 * c2 + k1 * c1
  let p3 : Int := k0 * c3 + k1 * c2
  let p4 : Int := k0 * c4 + k1 * c3
  let p5 : Int := k0 * c5 + k1 * c4
  let p6 : Int := k1 * c5
  bernsteinAllNonneg6 p0 p1 p2 p3 p4 p5 p6

def checkBlockB (ab : Nat × Nat) : Bool :=
  let a := ab.1
  let b := ab.2
  if b < a then false else
  let L := b - a
  let S := certScale
  let SP := certPowScale
  let invRLo := (certRDen * S) / certRNum
  let invRHi := divCeil (certRDen * S) certRNum
  let (invRa1Lo, _) := powBounds S invRLo invRHi (a + 1)
  let aRL := certARLo * L
  let u0 := S
  let u1 := (u0 * aRL) / S
  let u2 := (u1 * aRL) / (2 * S)
  let u3 := (u2 * aRL) / (3 * S)
  let u4 := (u3 * aRL) / (4 * S)
  let u5 := (u4 * aRL) / (5 * S)
  let u6 := (u5 * aRL) / (6 * S)
  let e0 : Int := ((invRa1Lo * u0) / S : Nat)
  let e1 : Int := ((invRa1Lo * u1) / S : Nat)
  let e2 : Int := ((invRa1Lo * u2) / S : Nat)
  let e3 : Int := ((invRa1Lo * u3) / S : Nat)
  let e4 : Int := ((invRa1Lo * u4) / S : Nat)
  let e5 : Int := ((invRa1Lo * u5) / S : Nat)
  let e6 : Int := ((invRa1Lo * u6) / S : Nat)
  let (d0, d1, d2, d3, d4, d5, d6) := certRadAtoms.foldl
    (fun (d0, d1, d2, d3, d4, d5, d6) r =>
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
         d6 + (divCeil (wbaHi * t6Hi) S : Nat)))
    ((0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int))
  let gRR : Int := (certGammaNum * certRNum * certRDen : Nat)
  let gDRR : Int := (certGammaDen * certRNum * certRDen : Nat)
  let qBase : Int := (certGammaDen * certRDen * certRDen : Nat)
  let q0 : Int := ((a + 2) * (a + 1) : Nat) * qBase
  let q1 : Int := ((2 * a + 3) * L : Nat) * qBase
  let q2 : Int := (L * L : Nat) * qBase
  let sub0 : Int := (certGammaNum * certRNum * ((a + 2) * certRDen - (a + 1) * certRNum) * S : Nat)
  let sub1 : Int := (certGammaNum * certRNum * L * (certRDen - certRNum) * S : Nat)
  let p0 : Int := ((a + 2 : Nat) : Int) * gDRR * (S : Int) + gRR * e0 - sub0 - q0 * d0 - gDRR
  let p1 : Int := (L : Int) * gDRR * (S : Int) + gRR * e1 - sub1 - q0 * d1 - q1 * d0
  let p2 : Int := gRR * e2 - q0 * d2 - q1 * d1 - q2 * d0
  let p3 : Int := gRR * e3 - q0 * d3 - q1 * d2 - q2 * d1
  let p4 : Int := gRR * e4 - q0 * d4 - q1 * d3 - q2 * d2
  let p5 : Int := gRR * e5 - q0 * d5 - q1 * d4 - q2 * d3
  let p6 : Int := gRR * e6 - q0 * d6 - q1 * d5 - q2 * d4
  let p7 : Int := -q1 * d6 - q2 * d5
  let p8 : Int := -q2 * d6
  bernsteinAllNonneg8 p0 p1 p2 p3 p4 p5 p6 p7 p8

/-! ### 4. Tail Checkers (`k ≥ k_A`, `k ≥ k_B`, and `nuHat` High-Degree Bound) -/

def checkTailA : Bool :=
  match certRadAtoms.getLast? with
  | none => false
  | some r =>
    decide (r.tNum * certRDen = certRNum * r.tDen) &&
    decide (certRNum * certScale ≤ r.W * (certKA + 1) * certRDen)

def checkNuHighBound : Bool :=
  let Vtot := certKernChunks.foldl (fun acc ch => acc + ch.vSum) 0
  let S150 := 2 ^ 150
  let (_, q61Hi) := powBounds S150 ((certQNum * S150) / certQDen) (divCeil (certQNum * S150) certQDen)
    (certKd + 1 - certMMax)
  let (R962Lo, _) := powBounds certScale ((certRNum * certScale) / certRDen)
    (divCeil (certRNum * certScale) certRDen) (certKd + 2)
  decide (5 * Vtot * (certKd + 3) * (certKd + 2) * q61Hi * certScale ≤ R962Lo * S150)

def checkTailB : Bool :=
  let S := certScale
  let r1OverRLo := (certR1Num * certRDen * S) / (certR1Den * certRNum)
  let r1OverRHi := divCeil (certR1Num * certRDen * S) (certR1Den * certRNum)
  let (lhsPowLo, _) := powBounds S r1OverRLo r1OverRHi certKB
  let rhsSumS3 := certRadAtoms.foldl (fun acc r =>
    let bLo := (r.tNum * certRDen * S) / (r.tDen * certRNum)
    let bHi := divCeil (r.tNum * certRDen * S) (r.tDen * certRNum)
    let (_, pHi) := powBounds S bLo bHi certKB
    acc + r.W * r.bHi * pHi) 0
  let lhs := certGammaNum * (certR2Den - certR2Num) * (certR2Num * certR1Den - certR1Num * certR2Den) *
    lhsPowLo * S * S
  let rhs := certGammaDen * certR2Den * certR2Den * certR1Den * (rhsSumS3 + S * S)
  decide (rhs ≤ lhs)

/-! ### 5. Pure Kernel Reduction Proofs (`by decide`, ZERO `native_decide`, ZERO `set_option`) -/

theorem certLow_0 : checkLowSlice 0   16 15 = true := by decide
theorem certLow_1 : checkLowSlice 240 16 15 = true := by decide
theorem certLow_2 : checkLowSlice 480 16 15 = true := by decide
theorem certLow_3 : checkLowSlice 720 16 16 = true := by decide
theorem certCoverA_ok : checkCover (certKd + 1) (certKA - 1) certBlocksA = true := by decide
theorem certBlocksA_ok : certBlocksA.all checkBlockA = true := by decide
theorem certCoverB_ok : checkCover (certKd + 1) (certKB - 1) certBlocksB = true := by decide
theorem certBlocksB_ok : certBlocksB.all checkBlockB = true := by decide
theorem certTailA_ok : checkTailA = true := by decide
theorem certNuHigh_ok : checkNuHighBound = true := by decide
theorem certTailB_ok : checkTailB = true := by decide

end Korenblum68a
