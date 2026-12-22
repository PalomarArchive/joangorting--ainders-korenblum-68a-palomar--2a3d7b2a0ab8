# Attribution and Mathematical Provenance

This repository (`korenblum_68a_palomar`) is a clean-room Lean 4.36.0 + Mathlib v4.36.0
formalization released under the MIT License (`LICENSE`). No source code or certificate
data were copied from any external repository.

The mathematical framework formalized and adapted here builds on the following literature:

1. **Boris Korenblum (1991)**, *A maximum principle for the Bergman space*, Publ. Mat. 35
   (1991), 479–486, DOI `10.5565/PUBLMAT_35291_12` — introduced the Korenblum maximum
   principle on the Bergman space $A^2(\mathbb{D})$ and the associated constant $C_{68}$.
2. **Chunjie Wang (2008, 2011, 2025)**, *Domination in the Bergman space and Korenblum's
   constant*, Integral Equations Operator Theory 61 (2008), 423–432,
   DOI `10.1007/s00020-008-1587-4`; *Some results on Korenblum's maximum principle*,
   J. Math. Anal. Appl. 373 (2011), 393–398, DOI `10.1016/j.jmaa.2010.07.052`; *A lower
   bound on Korenblum's constant*, Proc. Amer. Math. Soc. 153 (2025), 1209–1214,
   DOI `10.1090/proc/17112` — established published upper (`0.6778994`) and lower
   (`0.28185`, `0.3554`) bounds and circle-level coefficient estimates.
3. **Frank Wikström (2026)**, *Moment duality and an improved lower bound for Korenblum's
   constant*, [arXiv:2607.17748](https://arxiv.org/abs/2607.17748) (`[Wik2026]`) —
   introduced the moment-duality framework yielding the standing unstarred lower bound
   `0.4263`.
4. **Ricardo Pinho (2026)**, *A covering-strip and moment certificate for Korenblum's
   constant* (`[Pin2026]`, MIT,
   `https://github.com/rpinho/korenblum-c68-certificate/tree/9d48de64987911f5a07a397323345be8b97770a8`)
   — introduced the elementary covering-strip Schwarz–Pick strategy on the annulus
   without elliptic/theta functions. `Korenblum68a/StripDistance.lean` adapts this
   covering-strip Schwarz–Pick strategy (lifting contractions on $A(c, 1)$ to the upper
   half-plane via the exponential covering map to obtain the cross-multiplied chord
   inequality and `betaStrip` contraction factor used in `Korenblum68a/CircleShared.lean`),
   implemented clean-room in Lean 4.36.0 with no code or certificate data copied.
5. **Intermediate unrefereed moment-duality improvements (background):**
   - `[Pat2026]` V. Patankar (`0.446*`):
     `https://github.com/vidigoat/optimization-records/tree/1a76f9dd053d51cce531b57b2ad5a68e3205ca75/tao/certificates/c68`
   - `[Pin2026b]` R. Pinho (`0.447*`):
     `https://github.com/rpinho/math-certificates/tree/09c84234137d3fadee1620dbc1c2ca58d2756ce2/c68/contact-row`
   - `[Kir2026]` W. Kirschenman (`901/2000 = 0.4505*`):
     `https://github.com/willk30/optimization-certificates/tree/b3346b5b39db17316d0fc4bc799b99a8bc1ef86b/c68-korenblum-lower`
   - `[Pin2026c]` R. Pinho (`4519/10000 = 0.4519*`):
     `https://github.com/rpinho/math-certificates/tree/6106921da9389aaa8f11d5f547ba181afa7f3a4b/c68/round4`
6. **Frank Wikström (2026b)**, *Contractive multipliers on annular Hardy spaces and
   Korenblum's constant*, [arXiv:2611.39110](https://arxiv.org/abs/2611.39110)
   (`[Wik2026b]`, 28 November 2026; Zenodo
   `https://doi.org/10.5281/zenodo.24636468`) — introduced the annular Hardy-space kernel
   inequality (Theorem 1.2), sharp circle-sharing estimate (Proposition 4.6), and hybrid
   moment-duality criterion (Theorem 5.1), achieving `0.52755*`. We formalize Theorem 1.2
   and adapt the hybrid moment-duality architecture in Lean 4.36.0 using a conditional
   chord-based circle estimate instantiated with an elementary covering-strip Schwarz–Pick
   bound and our own clean-room LP-synthesized exact-integer certificate (`c = 211/400 =
   0.5275`, `28` radial atoms, `423` kernel atoms).
7. **Other unrefereed numerical/rational certificates (background prior art only):**
   - `[Kaw2026-68a]` R. R. Kawane (clean-room replay of `[Wik2026b]`):
     `https://github.com/mrsoarer-rgb/optimization-constants-replays/tree/da9c8655c9e0adb2adaf2265ec11233c936d6d44/c68a-wik2026b`
   - `[Tir2026-68a]` N. Tiruviluamala (`0.527550005*`):
     `https://github.com/theslyprofessor/korenblum-c68a/tree/841d6aa44344bee923a85f5813e4d4988ef68dd0`
   - `[NW2026-68a]` D. Wright (`0.5275503*`):
     `https://github.com/d3lefts/d3lefts/tree/80b7e53512d28f46d536c2565ca1b516752b4fa1/research/optimization-constants/2026-12-17/68a`
   - `[Tir2026-68a-v2]` N. Tiruviluamala (`0.527551*`):
     `https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_68a_v2`
   No code, proof files, or certificate data from any of these works were used or copied.
8. **Terence Tao**, `teorth/optimizationproblems` constant `68a`
   (`https://github.com/teorth/optimizationproblems/blob/main/constants/68a.md`) — canonical
   problem statement and benchmark table.
