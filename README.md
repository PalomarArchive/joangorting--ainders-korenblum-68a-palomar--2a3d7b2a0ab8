# Korenblum's Constant `68a`: `211 / 400 ≤ C_68 ≤ 1 / √2`

Self-contained, clean-room Lean `v4.36.0` (`module`-compliant) + Mathlib `v4.36.0` proof of

$$\frac{211}{400} = 0.5275 \le C_{68} \le \frac{1}{\sqrt{2}}$$

for Korenblum's constant $C_{68}$ on the Bergman space $A^2(\mathbb{D})$ (constant `68a` in
Terence Tao's `optimizationproblems` database).

On `constants/68a.md`, an asterisk (`*`) marks a self-archived, unrefereed
computer-assisted claim that has not yet been independently replayed by a third party (some
independently replayed entries also retain `*` pending maintainer review). Stronger
unrefereed computer-assisted claims exist up to `0.52755*` (`[Wik2026b]`) and `0.527551*`
(`[Tir2026-68a-v2]`), while the strongest unstarred lower bound is Wikström's `0.4263`
(`[Wik2026]`, itself an unrefereed arXiv preprint). Our bound
`211 / 400 = 0.5275` is slightly below those starred claims; its contribution is a
complete, end-to-end, machine-checked Lean 4.36.0 proof from first principles—improving the
standing unstarred lower bound (`0.4263`) by `+0.1012` (`99.943%` of the gap between
`0.4263` and the hybrid criterion's external obstruction `0.527558` proved in `[Wik2026b]`)
with zero `sorry` in `Solution`, zero `native_decide`, zero `Float`, zero
`set_option maxHeartbeats/maxRecDepth`, and strictly the three standard axioms
`[propext, Classical.choice, Quot.sound]`. The elementary upper bound `1 / √2 ≈ 0.7071`
is strictly weaker than Wang's published `0.6778994` (`[Wang2008]`) and is included as an
in-repo non-vacuity and sanity upper bound.

## Main Theorems (`Challenge.lean` / `Solution.lean`)

All five canonical definitions (`unitDisk`, `bergmanNormSq`, `MemBergman`,
`KorenblumAdmissible`, `korenblumConst`) appear verbatim in both `Challenge.lean` and
`Korenblum68a/Defs.lean`:

- `Korenblum68a.korenblum_admissible_5275 : KorenblumAdmissible ((211 : ℝ) / 400)`
- `Korenblum68a.korenblum_const_ge_5275 : ((211 : ℝ) / 400) ≤ korenblumConst`
- `Korenblum68a.korenblum_const_bounds_68a : ((211 : ℝ) / 400) ≤ korenblumConst ∧ korenblumConst ≤ 1 / Real.sqrt 2`

## Proof Architecture (`16` Lean `v4.36.0` files: `Challenge.lean`, `Solution.lean`, umbrella `Korenblum68a.lean`, and `13` submodules)

1. **Canonical Bergman Space & Parseval (`Defs.lean`, `Parseval.lean`, `Sanity.lean`):**
   Defines `A^2(D)` directly via the 2D Lebesgue integral `(1/π) ∫_D |f(z)|^2 dA(z)` in
   `ℝ≥0∞`, proves the Bergman Parseval identity `bergmanNormSq f = ∑' k, ‖a_k‖^2 / (k + 1)`,
   computes exact monomial norms (`z ↦ 1`, `z ↦ a * z`), and establishes non-vacuity
   (`¬ KorenblumAdmissible 1`, `korenblumConst ≤ 1 / √2`).
2. **Annular Hardy Kernel, Circle Sharing & Strip Schwarz–Pick (`KernelIneq.lean`,
   `CircleShared.lean`, `StripDistance.lean`, `HybridCriterion.lean`):**
   Formalizes Wikström's annular Hardy-space kernel inequality (`annular_hardy_kernel_ineq`),
   a conditional chord-based circle-sharing estimate (`circle_estimate_of_chord_bound`)
   instantiated with an elementary covering-strip Schwarz–Pick bound (`strip_circle_ineq`
   for `betaStrip`), and the finite-atomic-plus-Lebesgue-tail hybrid moment-duality
   criterion (`hybrid_moment_duality`).
3. **Exact-Integer Certificate & Pure-Kernel Verification (`ElementaryBounds.lean`,
   `CertData.lean`, `StripEnclosures.lean`, `BlockCheckers.lean`, `LowSoundness.lean`,
   `BlockSoundness.lean`):**
   Uses a clean-room exact-integer certificate at `c = 211/400 = 0.5275`, `R = 49999/50000`
   (`28` radial atoms, `423` banded kernel atoms in `15` chunks, `81` degree-6 Bernstein
   blocks covering `k ∈ [961, 1661040]`, `60` degree-8 Bernstein blocks covering
   `k ∈ [961, 1112223]`, and analytic tails for `k ≥ 1661041` / `k ≥ 1112224`). All Boolean
   certificate checks (`BlockCheckers.lean`) and rational `QFrac` enclosures
   (`StripEnclosures.lean`) are verified inside Lean's kernel via `by decide` under default
   heartbeat and recursion-depth limits, while elementary transcendental step bounds
   (`sinh` and `gammaLo` in `StripEnclosures.lean`) combine `by decide` with `norm_num`.

## License & Attribution

Released under the MIT License (`LICENSE`). See `ATTRIBUTION.md` for full mathematical
provenance and resolvable citations.
