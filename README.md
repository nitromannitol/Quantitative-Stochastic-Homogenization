# Quantitative stochastic homogenization and large-scale regularity

[![CI](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization/actions/workflows/build.yml)

A Lean 4 formalization, in progress, of the book

> Scott Armstrong, Tuomo Kuusi and Jean-Christophe Mourrat,
> *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
> Grundlehren der mathematischen Wissenschaften 352, Springer, 2019
> ([arXiv:1705.05300](https://arxiv.org/abs/1705.05300),
> [doi:10.1007/978-3-030-15545-2](https://doi.org/10.1007/978-3-030-15545-2)).

On large scales, solutions of elliptic equations with random coefficients approach solutions of constant-coefficient equations.
The book quantifies this approximation and uses it to prove regularity and estimates on the correctors.
The Lean formalization is in progress. It has proved results in Chapters 1–6, 8, 10 and 11 and in Appendices A–E. The [roadmap](ROADMAP.md) records each result by its number in the Springer edition.

## The book

The book studies the elliptic equation `−∇·(a(x)∇u) = 0` in `ℝᵈ` with a random coefficient field
`a`. The field takes values in the symmetric matrices with `I ≤ a(x) ≤ ΛI`. Its law is invariant
under translations by `ℤᵈ` and has a unit range of dependence: the restrictions of `a` to two sets
at distance at least one are independent. These are the standing assumptions (0.6), (0.10) and
(0.11) of the book.

On large scales the solutions behave like those of an equation `−∇·(ā∇u) = 0` with a constant,
deterministic matrix `ā`, the *homogenized matrix*. The book makes this quantitative. It proves an
algebraic rate of convergence for subadditive energy quantities (Chapter 2). It proves a regularity
theory that holds above a random scale with a stretched exponential moment (Chapter 3). It derives
optimal bounds on the first-order correctors `φ_e` (Chapter 4) and their scaling limit, a Gaussian
free field (Chapter 5). Later chapters treat two-scale expansions, Calderón–Zygmund estimates,
parabolic equations, nonsymmetric coefficients and nonlinear equations.

## The main theorems in Lean

| Book | Lean declaration |
| --- | --- |
| Definition 1.2, the homogenized matrix | `QSH.exists_homogenizedMatrix` |
| Proposition 1.12, multiscale Poincaré inequality | `QSH.proposition_1_12` |
| Theorem 2.4 | `QSH.theorem_2_4` |
| Theorem 2.17 | `QSH.theorem_2_17` |
| Proposition 3.2, harmonic approximation | `QSH.proposition_3_2` |
| Theorem 3.3, quenched `C^{0,1}`-type estimate | `QSH.theorem_3_3` |
| Theorem 3.8 (i)–(iii), every `k` | `QSH.theorem_3_8` |
| Lemma 3.16, existence of the correctors | `QSH.homogenizationDataExists` |
| Proposition 3.21 | `QSH.uniformGaussianCorrectorRate` |
| Theorem 4.1, (4.2) with `s = 1` | `QSH.averagedCorrectorGradient_holds` |
| Theorem 4.6 (i) | `QSH.uniformAdditivityJ1_holds` |
| Theorem 4.6 (iii) | `QSH.uniformFluctuationJ1_holds` |
| Theorem 4.24, (4.126) with `p = 2` | `QSH.negativeSobolevCorrector_holds` |
| Lemma 5.24 | `QSH.coarsenedCoefficientEstimates_holds` |
| Lemma 5.29 (i) | `QSH.blockCLT_holds` |
| Lemma 8.1, parabolic Caccioppoli inequality | `QSH.lemma_8_1` |
| Proposition 10.3 | `QSH.GeneralCoefficientField.proposition_10_3` |
| Theorem C.1, interior Meyers estimate | `QSH.theorem_C_1` |

How to read the statements: a coefficient field is `QSH.CoefficientField d Λ`, and the standing
assumptions on its law `P` are `QSH.LawHypotheses P`. The book writes `X ≤ O_s(θ)` for
`E[exp((X/θ)ˢ)] ≤ 2` (Appendix A); in Lean this is `QSH.OsBound P X s θ`. Most statements fix
`d ≥ 2` and `Λ > 1`, choose the constants, and then hold for every law that satisfies
`LawHypotheses`, as the constants of the book depend only on `d`, `Λ` and the exponents. Every other
numbered result is named in [`ROADMAP.md`](ROADMAP.md), with its module.

Seven statements are pinned for the formalization of the Einstein relation in
[einstein-relation-lean](https://github.com/nitromannitol/einstein-relation-lean). Each is a
proposition in [`Frozen/`](QuantitativeStochasticHomogenization/Frozen/), fixed by its hash in
[`FROZEN.md`](FROZEN.md). All seven are proved with no hypothesis in
[`Ch05/Sec04/FrozenProved.lean`](QuantitativeStochasticHomogenization/Ch05/Sec04/FrozenProved.lean),
a separate module because the modules the proofs use import the pinned files.

| id | Book | Pinned statement | Proof |
| --- | --- | --- | --- |
| E1 | Theorem 4.1, (4.2) | `QSH.Frozen.averagedCorrectorGradient` | `QSH.averagedCorrectorGradient_holds` |
| E2 | Lemma 5.29 (ii), (5.91)–(5.92) | `QSH.Frozen.blockBoundary` | `QSH.blockBoundary_holds` |
| E3 | Lemma 5.29 (iii) | `QSH.Frozen.blockChange` | `QSH.blockChange_holds` |
| E4 | Lemma 5.29 (i), (5.90) | `QSH.Frozen.blockCLT` | `QSH.blockCLT_holds` |
| E5 | Lemma 5.24, (5.63)–(5.64) | `QSH.Frozen.coarsenedCoefficientEstimates` | `QSH.coarsenedCoefficientEstimates_holds` |
| E6 | (5.85), Theorem 4.6 (iv) | `QSH.Frozen.localizedEnergy` | `QSH.localizedEnergy_holds` |
| E7 | Theorem 4.24, (4.126) | `QSH.Frozen.negativeSobolevCorrector` | `QSH.negativeSobolevCorrector_holds` |

## All numbered results

[`ROADMAP.md`](ROADMAP.md) gives the status of each of the 226 numbered results, with its Lean
declaration and module. By chapter:

| Chapter | Title | Numbered results | Proved or defined | In progress |
| --- | --- | --- | --- | --- |
| 1 | Introduction and Qualitative Theory | 12 | 12 | 0 |
| 2 | Convergence of the Subadditive Quantities | 12 | 12 | 0 |
| 3 | Regularity on Large Scales | 23 | 9 | 2 |
| 4 | Quantitative Description of First-Order Correctors | 25 | 18 | 5 |
| 5 | Scaling Limits of First-Order Correctors | 19 | 11 | 1 |
| 6 | Quantitative Two-Scale Expansions | 13 | 10 | 3 |
| 7 | Calderón–Zygmund Gradient `Lᵖ` Estimates | 10 | 4 | 6 |
| 8 | Estimates for Parabolic Problems | 19 | 3 | 5 |
| 9 | Decay of the Parabolic Semigroup | 18 | 0 | 0 |
| 10 | Linear Equations with Nonsymmetric Coefficients | 16 | 16 | 0 |
| 11 | Nonlinear Equations | 12 | 12 | 0 |
| A | The `O_s` Notation | 10 | 10 | 0 |
| B | Function Spaces and Elliptic Equations on Lipschitz Domains | 16 | 1 | 10 |
| C | The Meyers `L^{2+δ}` Estimate | 9 | 9 | 0 |
| D | Sobolev Norms and Heat Flow | 5 | 2 | 3 |
| E | Parabolic Green Functions | 7 | 1 | 0 |
| | **Total** | **226** | **130** | **35** |

**Proved.**

- **Chapter 1.** The homogenized matrix (Definition 1.2), Lemma 1.1, Propositions 1.7, 1.8, 1.10 and
  1.12 (the multiscale Poincaré inequality), Lemma 1.13, Corollary 1.14 and Proposition 1.15
  with the corrected bound (1.53).
- **Chapter 2.** The rate of convergence of the subadditive quantities (Theorem 2.4 and
  Proposition 2.11), the weak convergence with a rate of the gradients and fluxes of the maximizers
  (Theorem 2.17), and Lemmas 2.1, 2.2, 2.7, 2.12, 2.13, 2.15 and 2.16, with Definition 2.14.
- **Chapter 3.** Harmonic approximation (Proposition 3.2), the large-scale `C^{0,1}`-type estimate
  (Theorem 3.3), Lemmas 3.4 and 3.6, Definitions 3.14 and 3.15, the existence of correctors
  (Lemma 3.16), Proposition 3.21 and Lemma 3.23. Statements (i)–(iii) of Theorem 3.8, the higher
  regularity theory, hold for every `k`, with a random scale that depends on `k`.
- **Chapter 4.** Theorem 4.1 in the form (4.2) with `s = 1`, Proposition 4.3, Lemma 4.4, Definitions
  4.2 and 4.7 to 4.9, Propositions 4.10 to 4.12, Lemmas 4.13, 4.19, 4.21 and 4.23. Parts (i) and (iii) of
  Theorem 4.6, its part (iv) in the form (5.85), and the estimate (4.126) of Theorem 4.24 with
  `p = 2` and `s = 1` are proved.
- **Chapter 5.** Scalar white noise on `L²` (Definition 5.1), the Cramér–Wold lemma (Lemma 5.2),
  vector white noise and its existence (Definition 5.5), the gradient Gaussian free field
  (Definition 5.8), Lemma 5.10, Definition 5.23, Lemma 5.24 and
  Lemmas 5.27 to 5.30.
- **Chapter 6.** Lemma 6.1, the quantitative two-scale expansions without boundaries (Theorem 6.4,
  with the factor `1 + X_{ε,p}`) and for the Dirichlet and Neumann problems (Theorems 6.11 and 6.15, in deterministic form), Lemma 6.7 (the weak gradient of the two-scale expansion, the
  identity (6.27) and the bound (6.29)), Lemma 6.8, Lemma 6.9, Lemma 6.13 (the boundary layer test function) and
  Lemma 6.14 (the `L^q` bound on the boundary layer, with the case of the trace theorem B.15 that it uses), and
  Proposition 6.18 (the Dirichlet boundary layer estimate, in deterministic form).
- **Chapter 7.** Theorem 7.1 (the interior Calderón–Zygmund gradient estimates (7.4)-(7.5) for `a(·/ε)` above the minimal scale
  `εX(·/ε)` of Remark 3.13, in the stochastic form of the print with the random factor `O_{s/2}` on both terms of (7.5) and
  `p > 2`, and in the deterministic forms; see CORRESPONDENCE.md), Proposition 7.3 (the interior
  `W^{1,p}` estimate for coefficients close to a constant matrix), Lemma 7.6 (the coarsened maximal function of `|∇u|²`
  above the minimal scale) and Lemma 7.8 (the global Calderón–Zygmund lemma on a domain with the doubling condition (7.30)).
- **Chapters 8 and 10.** The parabolic Caccioppoli inequality (Lemma 8.1), Lemmas 8.2 and 8.9,
  Definition 10.2, Proposition 10.3, Theorem 10.11, Lemmas 10.5, 10.7, 10.8 (on triadic cubes), 10.9, 10.10,
  10.12, 10.13, 10.14, 10.16 and 10.17, Definition 10.15, Proposition 10.19 and Theorem 10.20.
- **Chapter 11.** The Caccioppoli inequality for differences of solutions of the nonlinear
  equation (Lemma 11.1), the basic properties of `μ` and `μ*` (Lemma 11.2, on bounded open
  convex sets), the convergence of the subadditive quantities (Theorem 11.4, Lemmas 11.5
  to 11.7 and Proposition 11.8), the weak convergence with a rate of the gradients and fluxes of
  the minimizers of `μ` (Lemma 11.11), the regularity of the minimizers of the effective
  Lagrangian (Lemma 11.12) and the quantitative homogenization of the Dirichlet problem
  (Theorem 11.10), the harmonic approximation for the nonlinear equation (Proposition 11.14)
  and the quenched `C^{0,1}`-type estimate (Theorem 11.13).
- **Appendices.** All of Appendix A, the one-sided Lipschitz-domain charts (Definition B.1),
  the interior Meyers results (Theorem C.1, Lemma C.2, Corollary C.3 and Lemmas C.4 to C.6),
  the global Caccioppoli estimate (Lemma C.8), the global Meyers estimate on bounded Lipschitz
  domains (Theorem C.7), its reverse Hölder form (Corollary C.9), and Lemmas D.3, D.4 and E.6.

**Not proved.**

- **Chapter 3.** The dimension formula (3.42) of Theorem 3.8, and a single random scale for all `k`.
  Lemma 3.9, Corollary 3.10, Lemma 3.22 and all of Sections 3.5 (boundary regularity) and 3.6.
  For Lemma 3.17, the oscillation part of (3.85) and the gradient bound (3.86) hold with a common
  scale for all unit slopes of the linearized correctors. For `d ≥ 2` and `Λ > 1`, each
  admissible law admits a corrector family satisfying the common unit-ball gradient bound
  (3.87). In the same dimension and ellipticity range, the four-term affine Dirichlet
  estimate (3.89) holds on physical balls above a common scale for solutions with
  the stated affine data and weak equation. The quantitative half-ball comparison (3.90)
  holds above one random scale on one event for every unit slope of the linearized
  family. Affine Dirichlet solutions exist at each eligible radius and slope. The half-ball
  bounds in (3.91) hold for the corrector gradient, flux and `W^{-2,1}` energy error. Each
  estimate uses one scale for all unit slopes. The sum in (3.85) and the gradient bound
  (3.86) hold jointly above one measurable scale. The corrector rate's decay coefficient
  and prefactor are chosen before `s`, and the same family satisfies (3.87) on that event.
  The first-order approximation of Theorem 3.8(i)₁ holds above the same scale with
  prefactor one and a decay exponent that may depend on `s`. A scale shared with all
  orders of Theorem 3.8 remains open.
- **Chapter 4.** Theorem 4.6 is in progress: parts (i)–(iii) are proved with constants chosen
  before the law, and part (iv) except for `s ≤ 1` with `γ ≥ d`. Theorem 4.1 is in progress:
  (4.2) and (4.3) are proved for every `s < 2`, (4.4) for `s < 1`, (4.5) for `d ≥ 3`, (4.6), and
  (4.7) with `log` in place of `log^{1/2}`; (4.4) for `s ≥ 1` and (4.7) with `log^{1/2}` are open.
  Theorem 4.24 is in progress: (4.126) with `p = 2` is proved for every integer order, at every
  `s < 2` above `d/2`, with `O_{2+δ}` below `d/2`, and with `|log ε|^{1/2}` at `d/2`. Lemma 4.22 is in
  progress: it is proved when the construction exponent lies below the exponent of the fluctuation
  estimate. Lemma 4.25 is in progress: it is proved for `α ≤ d/2`, with (4.138) for `s < 1`, and in
  a variational form at `α = d`; for `α > d/2` the book's proof has a wrong step, (4.140), and the
  statement is expected to fail. Lemma 4.20 and Proposition 4.27 are not started; the book's
  proof of Proposition 4.27 uses the wrong step (4.140).
- **Chapter 5.** Proposition 5.14 is in progress. Scalar white noise is constructed as a random
  distribution on compact smooth tests. The dyadic projections have variance (5.29) at each
  scale. The Haar family in (5.31) is orthonormal and spans the level-`n` dyadic
  indicators. The finite unit-cube heat-Haar increments share one Gaussian space and satisfy
  the pointwise sub-Gaussian estimate in (5.38) for `t ≥ 2^(-2n)`. Every spatial value is bounded
  by a dyadic mesh value plus the exponent-2 error in (5.41)–(5.43) for `2^(-2n) ≤ t ≤ 1`.
  A measurable majorant on the same Gaussian space bounds the spatial essential supremum in
  (5.40) at each fixed time in this range. The finite weighted sum over the dyadic heat times
  also has a centered exponent-2 bound with geometric decay in the level for `α > d/2`.
  The time integral, convergence across levels, local Sobolev regularity and (5.20) remain open. The
  central limit theorem for `J₁` (Proposition 5.25, Theorem 5.26) and the
  convergence of the correctors to a Gaussian free field (Theorem 5.32).
- **Chapters 6 to 11.** For `d ≥ 2` and `Λ > 1`, the normalized unit-ball gradient
  bound (6.8) holds with one majorant per law. The Gaussian decay (6.9) holds for each
  given heat-selected flux corrector at each center and radius `r ≥ 1`, for `0 < s < 2`.
  Both vector Hessian estimates (6.11) hold for the actual smoothed centered flux
  at every prescribed center and time `t ≥ 1`.
  The row divergence (6.6) with the supplied homogenized matrix and the corrected weak
  identity (6.10) hold for every fixed slope. The pointwise skew representative
  preserves the heat-selected gradient. The simultaneous unit-slope bound (6.13) holds for the
  selected family on an event where the common scale satisfies `X ≥ 1`. Each entry
  gradient of a given heat-selected flux corrector is a stationary potential field.
  For `d ≥ 3` and `Λ > 1`, the supplied unit-slope flux corrector has a stationary
  representative with zero expected unit-cell mean and a tail exponent above two
  for the unsquared `L²` norm of each entry on that cell, and it is the unique
  lattice-stationary flux corrector with zero expected unit-cell mean.
  For `d = 2`, the corrected (6.15) holds for every `Λ ≥ 1`: the unsquared
  normalized `L²(B_r)` norm of the flux corrector minus its Gaussian average
  at scale `r ≥ 1` is `O_s(C sqrt(log(1+r)))` for `0 < s < 2`.
  For `d ≥ 2` at unit ellipticity, the supplied correctors satisfy (6.6), (6.8),
  (6.9) and the corrected (6.10). The flux-Hessian vector in (6.11) vanishes
  at unit ellipticity.
  Lemma 6.1 is proved for every `Λ ≥ 1`. Proposition 6.2 and Lemma 7.2 remain in progress.
  Chapter 9 has no proved result.
  Chapter 8 has proved Lemmas 8.1, 8.2 and 8.9, and Lemma 8.11 for `k = 1`; Lemma 8.2 holds
  for almost every time slice, through backward mollification in time.
  For the identity coefficient, the weak caloric function on the unit cylinder has a continuous
  heat-kernel representation on the inner cylinder, with spatial equality at the terminal time.
  The representative is `C¹` and its first derivative is controlled by the unit-cylinder
  `L¹` norm of the datum. On every cylinder `Q_r`, one affine function approximates it on
  each `Q_s`, `s ≤ r/2`, with error `C (s/r)²` times the normalized `L²(Q_r)` norm.
  For a constant symmetric matrix `1 ≤ A ≤ Λ` the same holds on `Q_s`, `s ≤ r/(2√Λ)`, by the
  change of variables `A = M Mᵀ`. The affine improvement step on cylinders and the iteration
  of Lemma 3.4 then give Lemma 8.11 for `k = 1` and Lemma 8.9.
  Chapter 10 has all its results; Lemma 10.8 follows the book's periodic route; (10.42)–(10.43) of Lemma 10.10 hold as printed only
  for `X* = 0`, resp. `X = 0`, and are proved in that form and in general.
  Chapter 11 has all its sections.
- **Lipschitz domains.** Lemma 1.16 and Theorems 1.17 and 2.18 are proved on bounded Lipschitz
  domains; the remaining results of Appendices B and C are in progress.

## Corrections

The Lean statements follow the Springer edition. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records
every place where a Lean statement or proof departs from the book. The corrections include the
following five statements.

- **Proposition 1.11.** The proof bounds `Σ_{n ≤ m} 3^{n−m} 3^{−dn/4}` by `C 3^{−(d/4 ∧ 1)m}`, which
  fails for `d = 4`, where the sum is `(m + 1) 3^{−m}`. So (1.41) is proved as printed for `d ≠ 4`,
  and for `d = 4` with `C (m + 1) 3^{−m}` in place of `C 3^{−m}`; the limit `E[E(m)] → 0` is proved
  in every dimension.
- **Proposition 1.15, (1.53).** The proved right side is `C (3^{-2m} + E(m))^{1/2}`.
  A layered coefficient field under an admissible law gives a lower bound of order `3^{-3m/2}`
  for the left side when the printed right side is of order `3^{-2m}`. See the construction
  in [the correspondence](CORRESPONDENCE.md#section-14-lemma-116-and-proposition-115-ch01sec04-appbnegativesobolevtwolean).
- **Lemma 4.4, (4.15).** The left inequality holds with the factor `½`:
  `½ ‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q)`. For `a = 1` the printed form fails when `p ≠ q`.
- **Proposition 5.14, (5.20).** The constant is `C(d, α)`. As `α` decreases to `d/2`, disjoint smooth
  tests of bounded Sobolev norm give a growing maximum of independent Gaussian evaluations.
  The construction and the dependence in (5.33) are recorded in [the correspondence](CORRESPONDENCE.md#section-52-proposition-514-ch05sec02existencelean).
- **Lemma 7.2.** The book assumes (7.6) and (7.7) only for balls centred in `B_{1/2}`, but its proof
  uses them at balls whose centres need not lie there. `QSH.lemma_7_2` proves the conclusion on
  `B_{1/4}` under the printed hypotheses, and `QSH.lemma_7_2_ball` assumes them on every ball, the
  form that the proof of Proposition 7.3 supplies.

## Scope

- **`Λ > 1`.** Most results assume `Λ > 1`; when `Λ = 1` the field is the identity.
- **Different proofs.** The correctors and several estimates of Chapters 2 to 6 are obtained from
  the homogenization theorem at a polynomial scale in high contrast of Armstrong, Kuusi and Loher
  ([HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization)),
  not by the proofs of the book. For instance Theorem 2.4 is proved from the correctors, and
  Proposition 2.11 from Theorem 2.4, the reverse of the book's order.
- **Lemma 4.20** is replaced, in the proof of Lemma 4.21, by an estimate with compact tests
  (`QSH.compactTestFiniteBall`) proved from the first-order and flux correctors.
- **Random scales.** Random scales are real valued, and statements hold for almost every coefficient
  field.
- [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records every departure from the book: a different proof,
  a hypothesis made explicit, or a measurability fact that the book takes for granted.

## Checking the proofs

- **No `sorry`.** [`scripts/check_frozen.py`](scripts/check_frozen.py) rejects `sorry`, `axiom`,
  `admit`, `sorryAx`, `native_decide`, `unsafe` and similar tokens in the library. It also rejects
  any change to a pinned statement or to a definition it uses.
- **Standard axioms only.**
  [`Meta/AxiomsAudit.lean`](QuantitativeStochasticHomogenization/Meta/AxiomsAudit.lean) fails to
  compile when a declaration of the library depends on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
- **Continuous integration.** The **CI** workflow builds the library, rejects any warning, and runs
  the checker of the pinned statements and the axiom audit. There is no comparator pair.

`QuantitativeStochasticHomogenization/` contains 601 Lean files with about 141,000 lines.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches the dependencies.

```bash
lake exe cache get   # prebuilt mathlib
lake build
```

The dependencies are public repositories, pinned to exact revisions in
[`lakefile.lean`](lakefile.lean) and [`lake-manifest.json`](lake-manifest.json):

- Lean and mathlib `v4.35.0-rc2`.
- [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), the homogenization library
  of Armstrong and Kuusi, at `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`.
- [HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization) at
  `7a13dbcd8d6609264a713373f5c69ceeac870472`.
- [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) at
  `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`.
- [subdiffusive-process](https://github.com/nitromannitol/subdiffusive-process) at
  `4c6b8fa60357a07fd5713e5104a6cc70f8e432dc`, which brings
  [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) at
  `666cda029098a1106914fc9fa7abd1727573284a`.

## Repository layout

```text
QuantitativeStochasticHomogenization.lean   the root module, importing every module below
QuantitativeStochasticHomogenization/       namespace QSH
  Front/                 the chapters "Assumptions and Examples" and "Notation"
  Ch01/ ... Ch11/        one directory per chapter, one module per section (Sec01..., Sec02..., ...)
  Ch04/Opening.lean      the text of Chapter 4 before Section 4.1 (it states Theorem 4.1)
  AppA/ ... AppE/        one module per appendix
  Frozen/                the seven statements pinned for the formalization of the Einstein relation
  Meta/AxiomsAudit.lean  the axiom audit, compiled by `lake build`, not imported by the root
scripts/                 the checker of the pinned statements and the warning checker
ROADMAP.md               every numbered result of the book, with its status
FROZEN.md                the pinned statements, with their hashes
CORRESPONDENCE.md        where the Lean proofs depart from the book
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI
(GPT), under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean formalization is by **Ahmed Bou-Rabee**. To cite it, use [`CITATION.cff`](CITATION.cff).

## Licence

No licence has been chosen for this repository yet.
