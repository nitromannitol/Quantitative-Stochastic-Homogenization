# Correspondence with the book

This file records where the Lean development departs from the book (Armstrong, Kuusi and Mourrat,
*Quantitative Stochastic Homogenization and Large-Scale Regularity*, Springer, 2019): a result
proved by a route different from the proof in the book, a hypothesis that the book leaves implicit
and the statement makes explicit, a measurability, integrability or summability fact that the
book takes for granted, and any other difference between a statement of the book and its Lean
form. Each entry names the numbered result of the book and the Lean declaration. Page numbers
refer to the Springer edition.

The material of Appendix A, of the opening of Chapter 4 and of Section 4.2 listed below comes
from [einstein-relation-lean](https://github.com/nitromannitol/einstein-relation-lean); the header
of each module names the source files.

### The ellipticity constant

Proposition 4.3 uses the Gaussian corrector rate to bound the fluctuation above a random
scale. Enlarging this scale by a deterministic constant ensures nondegeneracy of the
maximization problem. The construction in `MinimalScaleEndpoint.lean` includes unit
ellipticity. For Lemma 4.25, at equality the affine solutions give the variational values
directly and the gradient and flux errors vanish.

The standing assumptions on p. xvii use `Λ > 1`. We include `Λ ≥ 1` as printed on p. xxxv.
The entries below that cite a strict inequality describe the proofs for `Λ > 1`. The declarations
with suffix `_of_one_le` in the corresponding ROADMAP rows also cover equality. All corrections
to the other hypotheses still apply. The seven frozen statements and their strict proofs remain
available.

* In Chapters 2 and 3, `coefficientFieldWiden` changes the upper bound without changing
  the entries of the matrix field. The preimages of local events are local, so pushing the
  law forward preserves independence as well as stationarity. The variational formula gives
  `homogenizedMatrix_map_widen`. Pulling the estimates back preserves their simultaneous
  quantifiers and stochastic bounds. In particular Theorem 3.26 still uses a bounded domain,
  whereas Lemma 3.31 only uses the local boundary data and the upper bound on `εR`
  (E-3.31-bc and E3-31-large). Proposition 2.11 also follows from the original iteration.
* At `Λ = 1` the only coefficient field is the identity. In Lemma 3.16 one may take
  `unitHomogenizationData` with zero correctors. For prescribed data, a first-order corrector
  has zero gradient almost surely and its potential is spatially constant almost everywhere.
  Both heat averages in Proposition 4.27 are integrable and give that same constant. This
  proves the unit case without extending the strict auxiliary inequalities in Step 6.
* The unit energy agrees with its homogenized value. In Theorems 4.1 and 4.6 and Propositions
  4.10 and 4.11 this removes the random fluctuations. The localization estimate still uses
  `0 < s < 2` and `0 < α < d/s` (E-4.11-range). In Lemmas 4.21 and 4.22, transporting the
  chosen basis to the image law preserves the maximization problem and the localized fields.
  The selected minimizers in (5.85) are retained in `localizedEnergy_of_one_le`.
* For Lemma 5.24 the coarsened coefficient is zero, giving `coarsenedCoefficientEstimates_of_one_le`.
  In Proposition 5.25 the joint Gaussian law is the point mass at zero. In Theorem 5.26 any
  admissible limit has zero covariance, so the white-noise evaluations vanish almost surely.
  The thresholds chosen before the ellipticity bound work also at equality. In Lemma 5.29
  centering kills each block on the singleton coefficient space. The uniform versions
  `blockCLT_of_one_le`, `blockBoundary_of_one_le` and `blockChange_of_one_le` keep the
  original window and localization conditions. In Lemma 5.36 the affine solution gives
  the required cancellation for the given test and slope.

## Appendix A: The O_s Notation (`AppA/OsNotation.lean`)

- **(A.1), `OsBound P X s θ`.** The measurability of `X` and the positivity of `s` and `θ` are part
  of the definition, `X₊ = max X 0`, and the expectation is the lower Lebesgue integral of
  `exp((θ⁻¹ X₊)^s)`, so that no integrability condition is needed.
- **The notation `X = O_s(θ)` (after (A.2)).** Several statements (Definitions 4.7–4.9, Lemma A.9)
  bound `|X| ≤ O_s(θ)` instead of the pair `X ≤ O_s(θ)`, `-X ≤ O_s(θ)`. The two are equivalent up
  to the factor `2^{1/s}`: `OsBound.of_abs` and `OsBound.abs_of_neg`.
- **Lemma A.1.** `OsBound.measureReal_ge_le` and `osBound_of_measureReal_ge_le`, as in the book,
  for a probability measure and a measurable `X`; both are proved through the corresponding
  statements of subdiffusive-process (`osBound_iff_ogammaLE` identifies the two notions).
- **Remark A.2.** In place of (A.3), `osBound_of_tail` assumes `P[X ≥ t A] ≤ exp(-t^q)` for
  `t ≥ 1` and some `q ≥ s`, and concludes `X ≤ O_s(8^{1/s} A)`.
- **Lemma A.3.** (i) `OsBound.of_mem_Icc` and (ii) `OsBound.mul`, as in the book. A rule that is
  not in the book, `OsBound.mono_exponent`, passes to a smaller exponent on a probability space:
  `X ≤ O_s(θ)` and `0 < s' ≤ s` give `X ≤ O_{s'}((2e - 1)^{1/s'} θ)`.
- **Lemma A.4.** The case `s ≥ 1` with `C_s = 1` is `osBound_integral`, for an s-finite measure
  `μ`, a positive measurable and integrable scale `θ` with `∫ θ dμ > 0`, and a jointly measurable
  family; it also states that `x ↦ X(x)` is almost surely `μ`-integrable, so that `∫ X dμ` is a
  Bochner integral. The proof is Jensen's inequality for the probability measure
  `θ dμ / ∫ θ dμ`, as in the book. For finite sums there is also `osBound_finset_sum`. The case
  `s ∈ (0, 1)` is `osBound_integral_of_lt_one`, on a probability space, with the explicit constant
  `C_s = (1 + (1 - s)/(s log 2))^{1/s}`; the proof is the one of the book (the convex function
  `y ↦ exp((y + t_s)^s)` is `convexOn_exp_add_rpow`), and the final choice of `σ` is made by
  Hölder's inequality.
  In `AppA/ZeroScaleEstimates.lean`, `osBound_integral_of_nonneg_scale`
  and `osBound_integral_of_lt_one_nonneg_scale` allow an arbitrary measure
  for which `θ` is integrable. The sets where `θ ≥ 1/(n+1)` have finite
  measure and cover the space by positivity of `θ`. Thus `μ` is σ-finite.
  If the integral of `θ` vanishes, positivity forces `μ = 0`. Every sample
  is then integrable with integral zero. This gives the exact conclusion
  when the scale vanishes, since `OsBound` requires a positive scale.
- **(A.12), `CenteredOsBound P X s θ`.** The condition `log E[exp(λ θ⁻¹ X)] ≤ λ² ∨ |λ|^{s/(s-1)}` is
  stated as `E[exp(λ θ⁻¹ X)] ≤ exp(λ² ∨ |λ|^{s/(s-1)})` together with the integrability of
  `exp(λ θ⁻¹ X)` for every real `λ`; the measurability of `X`, `s ∈ (1, 2]` and `θ > 0` are part
  of the definition.
- **Lemma A.9.** First implication: `CenteredOsBound.osBound_abs` (`|X| ≤ O_s(4 · 8^{1/s} θ)`) and
  `CenteredOsBound.osBound_and_neg` (the form of the book, `C = 4 · 8^{1/s}`); the proof is the
  Chernoff bound and `osBound_of_tail`, not Lemma A.5. Second implication:
  `exists_centeredOsBound_of_osBound` (the form of the book) and
  `exists_centeredOsBound_of_osBound_abs` (from `|X| ≤ O_s(θ)`); the proof uses the one-variable
  bounds of the moment generating function of the library CoarseGraining (quadratic for small
  parameters and mean zero, and the large-parameter regime) in place of Lemmas A.5 and A.8. The
  constant is chosen before the probability space, which ranges over a fixed universe.
- **Lemma A.10.** `centeredOsBound_integral_of_scale`, with `C = 1`, for an s-finite measure `μ`,
  a positive measurable and integrable scale `θ` with `∫ θ dμ > 0`, and a jointly measurable
  family; it also states that `x ↦ X(x)` is almost surely `μ`-integrable. The proof is Jensen's
  inequality for `exp` and the probability measure `θ dμ / ∫ θ dμ`, not Lemmas A.4 and A.9.
  `centeredOsBound_integral` is the case of a constant scale on a finite measure, and
  `exists_centeredOsBound_integral_sub` combines it with Lemma A.9 for the centered average of a
  bounded family with `|V(x)| ≤ O_s(θ)`.
  The result `centeredOsBound_integral_of_nonneg_scale` uses the same
  argument on the measure as Lemma A.4. In particular, it gives the
  zero integral for every sample when the total scale vanishes.
- **Lemma A.11.** `centeredOsBound_sum`, with `C = √2`, and `centeredOsBound_sum_of_eq_scale`, with
  `C = 1` for equal scales, for a family indexed by a finite type and independent in the sense of
  `iIndepFun`. The versions `centeredOsBound_sum_nonnegative_scales` and
  `centeredOsBound_sum_equal_nonnegative_scale` in `AppA/CenteredSumZero.lean`
  allow nonnegative scales. At scale zero the measurable random variable vanishes
  almost surely. Restrict independence to the positive scales and restore the zero terms
  by almost sure equality. The all-zero case needs no division by the scale.
- **Lemma A.12.** `centeredOsBound_sum_of_localSigma_cube` (coefficient fields under (P1)–(P2)) and
  `centeredOsBound_sum_of_measurable_cube` (an abstract monotone family `F` of σ-algebras with a
  unit range of dependence, `HasUnitRange`): the set `Z ⊆ R ℤ^d` is `R I` for a finite nonempty
  set `I` of lattice indices, `□_{2R}(R k)` is the open cube `cube (R • k) (2R)`, and
  `C = (2 · 4^d)^{1/2}` depends on `d` (as the proof of the book does, through its `3^d`
  classes). The partition is by the residues of `k` modulo `4` instead of the translates of
  `(3R ℤ)^d`. The general forms are `centeredOsBound_lattice_sum` (measurable sets inside the
  cubes) and `centeredOsBound_sum_of_colouring` (any colouring with separated classes, with
  `C = (2N)^{1/2}` for `N` colours).
  The versions `centeredOsBound_sum_of_measurable_cube_allow_empty`
  and `centeredOsBound_sum_of_localSigma_cube_allow_empty` also cover the
  empty set, for which the scale and the sum are both exactly zero.
  For a nonempty (possibly infinite) set `I`: `exists_l2Sum_centeredOsBound_lattice` (`AppA/OsNotationCountable.lean`),
  with `Σθ² < ∞`; the sum over `Z` is the `L²(P)` limit of the finite partial sums (stated in the conclusion), same
  constant. The passage from finite subsets of a class to the class (`L²` Cauchy, a.s. subsequence, Fatou) is a filled gap of
  the printed proof, which applies Lemma A.11 to possibly infinite classes.
  For the pointwise sum `ω ↦ ∑' k, X k ω` (as in (9.47), where each summand is an integral over one cube of a
  partition and the series converges absolutely): `centeredOsBound_tsum_lattice` (`AppA/OsNotationCountableTsum.lean`),
  under the extra hypothesis that the series converges almost surely, with the same constant `(2 · 4^d)^{1/2}`. The partial
  sums converge to it almost surely, in `L²(P)` and in `L¹(P)`. The `L²` sum is identified with the pointwise sum by
  `ae_eq_tsum_of_tendsto_eLpNorm` (a subsequence converges a.s.). The general form for any countable family whose finite
  partial sums are `𝒪_s(C (Σθ²)^{1/2})` is `centeredOsBound_tsum_of_finset` (a filled gap of Lemma 9.10 Step 2).
- **Lemma A.5.** (A.4) is `exists_log_integral_exp_le_of_osBound`, with the integrability of
  `exp(λ X)` stated, and is proved from the large-parameter bound of the moment generating
  function of the library CoarseGraining applied to `X₊`, not by the computation of the book.
  (A.5) is `osBound_of_log_integral_exp_le`, with `C = 2 · 8^{1/s}`; it assumes the integrability
  of `exp(λ X)` for `λ ≥ 1` and follows the book (the Chernoff bound at `λ = (x/2)^{s-1}`), with
  `osBound_of_tail` in place of Lemma A.1 and Remark A.2.
- **Lemma A.8.** `exists_abs_log_integral_exp_sub_le`: the bound is
  `|log E[exp(λ X)] - E[X²] λ²/2| ≤ C |λ|³` (the book writes `C λ³`), with the integrability of
  `exp(2|X|)`, `X²` and `exp(λ X)` stated. The proof is the second-order Taylor bound of `exp`
  (`abs_exp_sub_quadratic_le`), `E[exp(λ X)] ≥ 1`, and `u - u² ≤ log(1 + u) ≤ u` for `u ≥ 0`,
  instead of the derivatives of `λ ↦ log E[exp(λ X)]`.
- **Lemma A.7.** `osBound_triadicCube_sub_two_integral`: the random map `ρ` is a function of
  sets, and the hypotheses are assumed for the open cubes only: (A.6) for an abstract monotone
  family `F` of sub-σ-algebras with a unit range of dependence (`HasUnitRange`), (A.7) as
  `0 ≤ ρ ≤ K` with `K > 0`, the stationarity as the identical distribution of `ρ(U)` and
  `ρ(z + U)` for `z ∈ ℤ^d`, and (A.8) only for the subdivision of a cube of side `3^{N+k}` into
  its `3^{kd}` subcubes of side `3^N` (`triadicOffset`), which is the case of (A.8) used in the
  proof. The conclusion (A.9) holds with `C = 1`: the last step uses
  `exp(y₊) ≤ exp(y) + 1` instead of the Chebyshev inequality and Lemma A.1. The subcubes are
  grouped by the residues of their indices modulo `3`, as in the book.
  The theorem `osBound_triadicCube_sub_two_integral_of_nonneg` also
  covers `K = 0` as in (A.7). The two pointwise bounds force `ρ` to
  vanish on each cube. Both terms of the residual in (A.9) are then zero.

## Chapter 4, opening (`Ch04/Opening.lean`)

- The semigroup property of the heat kernel, used without a number in the book:
  `integral_euclideanHeatKernel_mul` (`Φ(t) ∗ Φ(s) = Φ(t + s)`) and
  `integral_heatKernel_mul_heatKernel` (`∫ Φ_{z,ρ}(y) Φ_{y,r}(w) dy = Φ_{z,√(ρ² + r²)}(w)`), for
  `t, s, ρ, r > 0`.

## Section 4.2 (`Ch04/Sec02AdditiveStructureOfJ1.lean`)

- **Definitions 4.7–4.9.** `AddEstimate`, `FlucEstimate` and `LocEstimate` are stated for an
  arbitrary random field `J(a, z, r, p, q)` and an arbitrary family `F` of local σ-algebras; for
  `J₁(Φ_{z,r}, p, q)` and the σ-algebras `F(U)` of (0.9) they are `AddJ1`, `FlucJ1` and `LocJ1`.
  The equalities `X = Y + O_s(C r^{-α})` are stated as `|X - Y| ≤ O_s(C r^{-α})` (see Appendix A),
  `B₁` is the open unit ball, and the constant `C > 0` is existential. Definition 4.7 is stated
  for `1 ≤ r < R` (the book writes `1 ≤ r ≤ R`; the mask `Φ_{z,0}` is not defined), with the
  almost sure integrability of `x ↦ Φ_{z,√(R²-r²)}(x) J(x, r, p, q)`; Definition 4.8 includes the
  integrability of `J(z, r, p, q)`.
- **Propositions 4.10–4.12** are proved, in the forms stated in ROADMAP.md. Their conclusions are the definitions
  `ImprovementOfAdditivity`, `LocalizationEstimates` and `FluctuationEstimates` (and
  `LocalizationEstimatesFor`, `FluctuationEstimatesFor` for any localization statement monotone in
  its exponent).
- **Theorem 4.6 (i), (iii), (iv).** `additiveStructure_J1` (and `additiveStructure_of_bootstrap`,
  `additiveStructure_of_bootstrapFor` for an abstract field) assume `d ≥ 1`, a probability
  measure, the conclusions of Propositions 4.10–4.12, and, for each `s ∈ (1, 2)`, an exponent
  `α₀ > 0` with `Fluc(s, α₀)` (supplied in the book by Proposition 4.3). The proof follows the
  book with two changes: Proposition 4.12 is stated for `s ∈ (1, 2]`, so Steps 1 and 2 are run for
  `s ∈ (1, 2)` and the exponents `s ≤ 1` are reached by `OsBound.mono_exponent`; in Step 3 the
  auxiliary exponent is `α = d/2 - δ/(2(1+δ))`, for which `α(1+δ) + δ = d/2 (1+δ) + δ/2 >
  d/2 (1+δ)`. Part (ii) and (5.58) are proved with constants chosen before the law
  (`uniformExpectationJ1_holds`, `J1Heat_sub_homogenizedJ1`; at `s = 1`, `uniformEnergyEstimate_holds`);
  the conditional form `theorem46_expectation_and_558` is listed in the entry for Proposition 4.3,
  Proposition 4.10 and Theorem 4.6 (ii) below. Part (i) with its constant `C(s, d, Λ)` chosen
  before the law is the statement `QSH.UniformAdditivityJ1` (`Ch04/Sec02/UniformAdditivity.lean`),
  proved with no hypothesis (`QSH.uniformAdditivityJ1_holds`, `Ch05/Sec04/FrozenProved.lean`); it is
  the hypothesis of the Section 5.4 block estimates for the localized energy. Parts (i) and (iii)
  with constants chosen before the law (`QSH.uniformAdditivityJ1_holds`,
  `QSH.uniformFluctuationJ1_holds`) use Proposition 4.11 by the printed route
  (`pilotLocalizationEstimates_of_flucApproximation`, `uniformLocalizationEstimates_holds`).
- **`LocFieldEstimate`.** The proof of Proposition 4.12 integrates the localized variables
  `x ↦ J₁^{(δ)}(x, r, p, q)` over boxes and uses the independence of integrals over boxes at
  distance larger than one, which needs a family that is jointly measurable in the coefficients
  and the center. `LocFieldEstimate` states localization by such a family and implies
  `LocEstimate` (`LocFieldEstimate.locEstimate`).


## Theorem 4.6 with constants chosen before the law (`Ch04/Sec02/UniformBootstrap.lean`, `Ch04/Sec02/Theorem46Uniform.lean`, `Ch04/Sec02/Theorem46UniformBase.lean`, `Ch04/Sec03/Proposition410Uniform.lean`, `Ch04/Sec04/LocalizationUniform.lean`, `Ch04/Sec06/UniformCorrectorEstimates.lean`, `Ch04/Sec06/UniformCommutatorLinear.lean`, `Ch05/Sec03/UniformEnergyEstimate.lean`, `Ch04/Sec04/PilotLocalization.lean`, `Ch05/Sec04/FrozenFromInputs.lean`, `Ch05/Sec04/FrozenFromSlope.lean`, `Ch05/Sec04/FrozenFromCompactTests.lean`, `Ch04/Sec02/Theorem46Corner2.lean`)

- **The quantifier order.** The book's constants depend only on `(s, d, Λ)`. In the bootstrap this
  is the statement that each of Propositions 4.3, 4.10, 4.11 and 4.12 turns a constant of its
  input into a constant of its output that does not depend on the law. The statements
  `FlucEstimateAt`, `AddEstimateAt`, `LocFieldEstimateAt` are Definitions 4.7–4.9 with the constant
  as an argument, and `uniform_flucEstimate_half_dim` runs the induction for a family of laws with
  these implications; composing the per-law statements of Section 4.2 would not give this.
  Proposition 4.12 with its constant chosen before the law is `exists_flucEstimateAt_of_add_local`;
  Lemma 4.13 for the corrected coordinates, the linear estimate and the energy bound below the scale are
  `exists_uniform_commutatorEstimateAt_of_lemma_4_13`, `exists_uniform_linear_of_heat` and
  `gaussianEnergyBound_of_rate_at`; Proposition 4.3 is `flucEstimateAt_of_gaussianCorrectorRate`.
- **The exponents.** Theorem 4.6 (iii)/(i) with constants chosen before the law follow the printed Steps 1-3 at the
  stochastic exponent `u` (`uniform_flucEstimate_step`, `uniform_flucEstimate_lt_half_dim`, `uniform_flucEstimate_half_dim`);
  departure from the printed proof, erratum E-4.6-S1 (`u = s` for `s ∈ (1,2)`, `u = 3/2` for `s ≤ 1`, lowered by `O_u ⊂ O_s`); departure from the printed proof,
  erratum E-4.6-S3 (Step 3 with `α = d/2 − δ/(2(1+δ))`, `δ = η/(d+1) ∧ (2−s)/(2s) ∧ ½`, loss `δ/4` in Proposition 4.11).
- **Versions of `J₁`.** `a ↦ J₁(Φ_{z,r}, p, q)` is identified with (4.12) only almost surely and is
  not known to be measurable, so the bootstrap is run for a bounded jointly measurable version
  (`IsBoundedJointVersion`: equal to `J₁` at all parameters almost surely, bounded by `|Λ| + 1`,
  from `HasJointHeatVersion`), and the results for `J₁` are stated with `AEOsBound`. In Lemma 4.13
  the polarization vectors are formed with the version (`polarizationVectorOf`); the book does not
  discuss this measurability.
- **Proposition 4.10 and (4.70)** with constants chosen before the law follow from the Gaussian
  inputs (`Ch04/Sec03/Proposition410Uniform.lean`): the trial gap, the improved additivity and the
  expectation of `J₁` are proved for the versions with explicit constants
  (`exists_trialGapEstimateAt_of_linearAverages`, `exists_addEstimateAt_improved_of_trialGap`,
  `addEstimateAt_of_trialGapEstimateAt`, `abs_integral_J1Heat_sub_le_of_trialGap`), with the trial
  gap formed with the version (`trialGapOf`). The expectations (1) have a constant chosen before
  the law (`expectedAveragesEstimateAt_of_energy_and_rate`: the moment `E[X(0)^d]` of the scale of
  the energy bound is bounded by `momentConstant (τ/d) C_N^d`). The homogenized matrix does not
  depend on the homogenization data (`HomogenizationData.homogenized_eq`).
- **Proposition 4.11** is used only at the stochastic exponents `s ∈ (1, 2)` and the spatial
  exponents `α ∈ (0, d/2]` of the bootstrap, with the localized energies of one localized family of
  Section 4.4 as the localized fields (`uniformLocalizationEstimates_of_pilot`,
  `Ch04/Sec04/LocalizationUniform.lean`); the family is chosen independently of the law.
  `uniformLocalizationEstimates_holds` (`Ch05/Sec04/FrozenProved.lean`) follows the printed route
  (pp. 155–163): `Fluc(s, α)` (4.85) feeds Lemma 4.21 directly, the
  localized families `V_r^δ` are built at the same `α`, and Lemmas 4.21-4.22 on the classes `FlucLaw`
  come from (4.91) (`flucApproximationEstimates_holds`, from `lemma_4_21_printed` through
  `lemma_4_22_origin`); the proof is `uniformLocalizationEstimates_of_flucApproximation`.
  Status: proved, printed route.
  In the range of its proof (4.84), `s ∈ (0, 2)`, `α ∈ (0, d/2]` (erratum E-4.11-range: the print
  states `s ∈ (0, ∞)`, `α ∈ (0, d/s)`), Proposition 4.11 is `uniformLocalizationEstimates_proofRange`
  (`Ch04/Sec04/Proposition411.lean`): `pilotLocalizationEstimatesAll_of_flucApproximation`
  with `flucApproximationEstimates_holds`, and one localized family as the localized field
  (`locFieldEstimateAt_of_localizedFamily`). For `s ∈ (0, 2)`, `α ∈ (0, d/s)` (as corrected by E-4.11-range: only
  `s ⩾ 2` is excluded) it is `uniformLocalizationEstimates_sLtTwo`: the chain of Lemmas 4.13-4.17 and
  4.21-4.22 generalized to `α < d/s` (`flucApproximationEstimatesExt_holds`,
  `localizationEstimates_of_flucApproximationExt`), with the statements for `α ≤ d/2` as the case
  `α ≤ d/2`. The printed steps are re-run at `α ∈ (d/2, d/s)`; the departures: Lemma 4.13, (4.43) at the rate
  `r^{-max(d, α)}` (F-4.13-S4); Lemma 4.16, the normalization of (4.58) (note there); Lemma 4.17 (Filled gap,
  note there); Lemma 4.21, the `m` of (4.86) (Filled gap for `α > d`, departure from the printed proof RD-4.21-m).
- **Lemmas 4.21–4.22 for a class of laws.** The reduction of (5.85) to the single-slope estimate of
  Lemma 4.21 uses the law only through that estimate, so it is stated for every class `L` of laws
  (`LocalizationSlopeEstimateOn L`, `localizationEstimateOn_of_slopeOn`). Proposition 4.11 at the
  exponents of the bootstrap follows from the single-slope estimate on the classes `LinearLaw s β C`
  of the laws with the linear estimate at `(s, β)`, for localized families of a construction exponent
  `α < β` with `γ < α(1+δ) + δ` (`LinearSlopeEstimates`, `exists_construction_exponent`): under the
  Gaussian inputs, `Fluc(s, β)` gives this linear estimate with a constant chosen before the law
  (`pilotLocalizationEstimates_of_gaussianInputs_slopeOn`); for `γ ≤ 0` the localization error is
  bounded. The book proves Proposition 4.11 at every `α` with `Fluc(s, α)` as the input and the
  construction at the same exponent; here the input is the linear estimate it implies, and the
  construction exponent is taken below it, which the slack `η` allows. The single-slope estimate on
  `LinearLaw` departs from the book's proof of Lemma 4.21, which uses `Fluc(s, α)` beyond the linear
  estimate: Step 2 goes through Lemma 4.17 and the fluctuation bound (4.63). It follows from the
  book's argument with the corrected coordinate `ℓ_j + φ_{e_j}` as the competitor in place of `v_j`;
  Steps 3–6 use only (3.86), (3.101), (4.25), Theorem 3.8 and Lemma 4.20.
- Theorem 4.6 (i), (iii), (5.58), (5.85), (4.126), Theorem 4.1 and Lemma 5.29 are
  deduced from Proposition 3.21 with constants chosen before the law, the heat identity (H) with a
  kernel of mass `C_k/u`, and the single-slope estimate on the classes `LinearLaw`
  (`LinearSlopeEstimates`) (`bootstrapInputs_of_rate_heat_pilot`,
  `pilotLocalizationEstimates_of_rate_heat_slope`, `localizedEnergy_of_rate_heat_slope`). With the
  heat identity `exists_heatPathwiseKernel` and the homogenization data `homogenizationDataExists`,
  the frozen statements E1–E7 follow from `UniformGaussianCorrectorRate` (Proposition 3.21) and
  `UniformLinearSlopeEstimates` (`Ch05/Sec04/FrozenFromInputs.lean`, E5 through (5.58)).
  Proposition 3.21 is proved (`uniformGaussianCorrectorRate`), so Propositions 4.3 and 4.10, (4.70)
  and Lemma 4.13 with constants chosen before the law hold for the bounded jointly measurable
  versions of `J₁` (`uniformBaseFluctuation_holds`, `uniformImprovementOfAdditivity_holds`,
  `uniformExpectationEstimates_holds`, `exists_uniform_commutator_linear_of_fluctuations`), and
  E1–E7 follow from `UniformLinearSlopeEstimates` alone (`Ch05/Sec04/FrozenFromSlope.lean`). With
  the single-slope estimate from the finite-ball observation (next section), E1–E7 follow from the
  estimate with compact tests `CompactTestFiniteBall d Λ k`, `k > 0` (a deterministic finite-ball
  estimate above a random radius, with tests chosen for each law), alone (`Ch05/Sec04/FrozenFromCompactTests.lean`); for (5.85) the linear estimate at `d/2` with one
  constant for all laws comes from the same chain (`uniformLinearAverageEstimate_of_compactTests`).
  The estimate with compact tests is proved for every `d ≥ 2`, `Λ > 1` and `k > 0`
  (`compactTestFiniteBall`, Section 4.4 below), so E1–E7 hold with no hypothesis
  (`Ch05/Sec04/FrozenProved.lean`).
- **Theorem 4.6 (ii)** with the constant chosen before the law (`QSH.UniformExpectationJ1`,
  `QSH.uniformExpectationJ1_holds`, `Ch05/Sec04/UniformExpectationJ1.lean`): `Fluc(1, d/2)` with one constant
  for every law (`exists_uniform_flucEstimateAt_half_dim`) and (4.70) at the exponent `α = d/2`
  (`uniformExpectationEstimates_holds`) give `|E J₁(Φ_{z,r}, p, q) − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ C r^{-d}`
  for `r ≥ 1` and `p, q` in the open unit ball, as in the book. The integrability of `J₁(Φ_{z,r}, p, q)` is part
  of the statement (as for `UniformFluctuationJ1`), and `ā` is the homogenized matrix of any homogenization datum.
- **Theorem 4.6 (iv)** (`QSH.UniformLocalizationJ1`, `Ch05/Sec04/Theorem46Localization.lean`;
  `QSH.uniformLocalizationJ1_holds`, `Ch04/Sec02/Theorem46Corner2.lean`): for `s ∈ (0, 2)`, `δ, ε > 0` and
  `γ = (d/s ∧ (d/2 (1+δ) + δ)) − ε`, one function `J₁^{(δ)}` of the coefficient field, the same for every law,
  `F(B_{r^{1+δ}}(z))`-measurable, with `|J₁(Φ_{z,r}, p, q) − J₁^{(δ)}(z, r, p, q)| ≤ O_s(C r^{-γ})` for `r ≥ 1` and
  `p, q` in the open unit ball, `C` chosen before the law. `ε` is subtracted from the whole minimum, as in the open
  range of (4.84); the other reading would claim `γ = d/s` exactly,
  which the proof does not give. The corner `s ≤ 1`, `γ ≥ d` (possible only when `δ > d/(d+2)`) is excluded by
  a hypothesis. Proof: `uniformLocalizationJ1Full_holds` (next row), the hypothesis unused.
- **Theorem 4.6 (iv) in the book's ranges** (`QSH.UniformLocalizationJ1Full`, `QSH.PilotLocalizationEstimatesAll`,
  `QSH.uniformLocalizationJ1Full_of_loc_pilotAll`, `Ch04/Sec02/Theorem46Corner2.lean`; frozen
  statements): `UniformLocalizationJ1Full` is `UniformLocalizationJ1` without the hypothesis
  `¬ (s ≤ 1 ∧ d ≤ γ)` (the book has no such exclusion, p. 132), and `PilotLocalizationEstimatesAll` is
  `PilotLocalizationEstimates` (Proposition 4.11 for the localized energies) for `s ∈ (0, 2)` instead of `1 < s`, the
  range of the proof of Proposition 4.11 ((4.84), p. 155). `uniformLocalizationJ1Full_of_loc_pilotAll` is Step 4 of
  the proof of Theorem 4.6 as printed (p. 134): Proposition 4.11 at the exponent `s` of the statement and
  `α = d/2`, with `Fluc(s, d/2)` for every `s < 2` (`exists_uniform_flucEstimateAt_half_dim`) and `η = ε`; no
  intermediate exponent, so the corner `s ≤ 1`, `γ ≥ d` is covered. Filled gaps: for `r ∈ [1, 2)` and for `γ ≤ 0` the
  localization is `0` and `J₁` is bounded on the unit ball (`aeOsBound_abs_J1Heat_sub_zero`). Its hypotheses come
  from Lemmas 4.21-4.22 on the classes `FlucLaw` (`uniformLocalizationJ1Full_of_flucApproximation`), and these from
  (4.91) (`flucApproximationEstimates_holds`): `uniformLocalizationJ1Full_holds`.
  Status: proved, printed route.
  Filled gap (E-4.27-S6 item 9), an internal strengthening (the frozen
  statement does not include it): the same construction (`familyJ1` of a localized family) gives a localized energy that is
  moreover jointly measurable, `(a, x) ↦ 1_U(x) J₁^{(δ)}(a, x, r, p, q)` `F(V) ⊗ Borel`-measurable when
  `B_{r^{1+δ}}(x) ⊆ V` for `x ∈ U` (`uniformLocalizationJ1Full_of_loc_pilotAll_measurable`,
  `uniformLocalizationJ1Full_holds_measurable`, from `measurable_indicator_familyJ1`);
  `uniformLocalizationJ1Full_of_loc_pilotAll` is its first clause.
- **Lemma 4.22** (`QSH.lemma_4_22`, `Ch05/Sec04/Lemma422.lean`; frozen statement `lemma_4_22_statement_l270`):
  under `Fluc(s, α)` with a bounded jointly measurable version of `J₁`, `s ∈ (0, 2)`, `α ∈ (0, d/2]`, `δ > 0`,
  `0 < γ < α(1+δ) + δ`, `sγ < d` and `r ≥ 2`, `|J₁(Φ_{z,r}, p, q) − J₁^{(δ)}(z, r, p, q)| ≤ O_s(C r^{-γ})` for every
  localized family with the chosen constants, constants chosen before the law. Proof as printed (pp. 162–163):
  Lemma 4.21 ((4.91), `flucApproximationEstimates_holds`, row "Lemma 4.22 from (4.91), at every centre") and the
  perturbation of the supremum over `V_r^δ` (`lemma_4_22_of_flucApproximation`). Status: proved.

## Section 4.4: the localization of pp. 155-156

- **Existence of the coordinate minimizers and of the minimizer of smallest `L²` norm** (p. 155-156,
  "the existence of a minimizer follows"; "select the one with the smallest `L²(B_T)`-norm").
  `QSH.exists_isLeastNormCoordinateMinimizer`. The book uses weak continuity of `I` on `K` in
  `H¹(B_T)`. The Lean proof works in the Hilbert space of pairs (potential, gradient) in
  `L²(B_T)`, where `K` is closed and convex, and replaces weak compactness by the fact that a
  decreasing sequence of nonempty closed convex sets with bounded norms has a nonempty
  intersection (`QSH.nonempty_iInter_of_isQuadraticGauge`); this gives the minimizer and the
  minimizer of least norm in one step (`QSH.exists_lexicographic_minimizer`). Boundedness of the
  sublevel sets uses the Poincaré inequality on balls of the elliptic regularity library and a
  lower bound for the Gaussian observation of constants.
- **Uniqueness.** The book does not need uniqueness of the minimizer. The minimizer of least norm
  is unique up to null sets, with its gradient (`QSH.IsLeastNormCoordinateMinimizer.toPair_eq`),
  so `J₁^{(δ)}` does not depend on the selected basis (`QSH.localizedJ1_eq_of_basis`).
- **Measurability of `J₁^{(δ)}(z, r, p, q)` for `F(B_T(z))`** (p. 156, "It is clear that each of the
  functions `wᵢ` is `F(B_T)`-measurable"). `QSH.measurable_localizedJ1_of_basis`. The Lean proof:
  (i) a representative of the coefficients on `B_T(z)` jointly measurable for
  `Borel ⊗ F(B_T(z))`, from smooth averages (`QSH.localRepresentative`), so that integrals of the
  coefficients against integrable functions are `F(B_T(z))`-measurable; (ii) the `a`-harmonic
  extension of a gradient pair, through the energy projection onto the closed span of mean-zero
  test pairs, which is measurable in `a` because it is the unique minimizer of an energy that is
  measurable in `a` along a fixed dense sequence (`QSH.measurable_energyProj`); (iii) a measurable
  dense sequence in `K` made of rescaled harmonic extensions
  (`QSH.exists_measurable_dense_admissible`); (iv) measurable selection of the minimizer of least
  norm from such a sequence (`QSH.measurable_lexicographic_minimizer_param`); (v) `J₁^{(δ)}` as a
  supremum over a countable dense set of coefficient vectors of a polynomial whose coefficients
  are weighted pairings, measurable in `a` and continuous in the gradients.
- **Joint measurability in the coefficients and the center** (used in the proof of Proposition
  4.12, Section 4.5, where `x ↦ J₁^{(δ)}(x, r, p, q)` is integrated over boxes; the book does not
  discuss it). `QSH.measurable_indicator_localizedJ1`, from the translation covariance of the
  construction (`QSH.localizedJ1_eq_translate`) and the measurability of the translation of the
  coefficients for the local σ-algebra of a neighbourhood of the centers.
- **Lemma 4.22** is formalized in deterministic form (`QSH.abs_J1Heat_sub_localizedJ1_le`): the
  hypotheses are the approximation property of Lemma 4.21, stated for the gradients rescaled by
  `Φ_{z,r}^{1/2}` on `B_{r^{1+δ}}(z)` and restricted to gradients of bounded weighted norm, and the
  bound (4.104) on the energies outside the ball; the conclusion is a bound on
  `|J₁(Φ_{z,r}, p, q) - J₁^{(δ)}(z, r, p, q)|`. The book's proof uses maximizers; the Lean proof
  uses near maximizers, whose weighted norm is bounded by the concavity of the energy
  (`QSH.IsConcaveEnergy.abs_sSup_sub_sSup_le`), so it needs neither the existence of maximizers nor
  the finite dimension of `A₁`.
- **(4.104), the energies outside the ball** (p. 162). `QSH.outer_le_of_gaussianGram`: outside
  `B_T(z)` the mask of scale `r` is at most `2^{d/2} exp(-T²/(8r²))` times the mask of scale
  `√2 r`, so the outer energy of a combination of spanning fields `W_i` is at most that factor
  times `d E / m` times its inner energy, where `E` bounds the Gaussian energies of the `W_i` at
  scale `√2 r` and `m` is a lower bound for their Gaussian Gram matrix inside the ball. The lower
  bound (`QSH.heatGram_lower_bound`, constant `QSH.heatGramConstant d`) comes from the Poincaré
  inequality applied to `∑ ξ_i u_i`, where the `u_i` are functions with weak gradients `W_i` that
  are close to the coordinates in `L²(B_r(z))` (the corrected coordinates above the minimal
  scale): a linear function `ξ·(x - z)` oscillates by `|ξ| r/2` on one of two balls of radius
  `r/4` (`QSH.integral_dot_sub_sq_ge`).
- **(4.91) from matched columns.** `QSH.localizationDistances_of_matched`: if the rescaled
  gradients of `A₁` on `B_T(z)` are exactly the combinations of tuples `G_i` with
  `μ ∑ |c_i| ≤ ‖∑ c_i G_i‖`, and the `i`-th localized coordinate is within `ρ ≤ μ/2` of `G_i`, then
  both directed distances at norm `L` are at most `2 L ρ / μ`.
- **(5.85)** is reduced to the stochastic estimate for the localized families
  (`QSH.localizedEnergy_of_localizationEstimate`, `QSH.localizedEnergy_of_uniformApproximation`),
  and the almost sure hypotheses of Lemma 4.22 are reduced
  (`QSH.LocalizationApproximationAtUniform.of_matched`) to properties of the corrected
  coordinates (sublinearity on `B_r(z)`, Gaussian energies at scale `√2 r`, the first-order
  Liouville representation of `A₁`) and to fields `V_i` matched with the localized coordinates in
  `L²(Φ_{z,r}, B_T(z))`; these fields are the corrected gradients of slopes close to the unit
  vectors (`Ch04/Sec04/SlopeMatchedColumns.lean`), whose closeness to the localized coordinates is
  the single-slope estimate of the next entries.
- **Lemma 4.21 with one slope** (`QSH.localizedEnergy_of_slope`). (5.85) is reduced to the
  first-order Liouville theorem and the single-slope estimate `QSH.LocalizationSlopeEstimate`:
  above a random radius `X` with `X^γ ≤ O_s(C)`, the gradient of each selected coordinate is within
  `√K₁ Y (t/r)` of one corrected gradient `W_i + ∑_j b_{ij} W_j` in `L̲²(B_t(z))` for
  `r ≤ t ≤ c r^{1+δ-ε}`, with `Y ≤ O_s(C r^{-γ})`. The book's proof (pp. 156-162) approximates
  the selected coordinates by heterogeneous polynomials of high degree at the intermediate scale and
  uses the case `k = 1` of Theorem 3.8 at the scale `r`; the single-slope step is the hypothesis
  `QSH.LocalizationSlopeEstimate` (the book's (4.101)) of these reductions, which are stated for it
  (it is proved on the classes of laws with the linear estimate in the next entries), and Theorem C
  of Armstrong, Kuusi and Loher is its source (`QSH.exists_highContrastExcessPackage`, used in
  `QSH.ballExcessDecay`; the Caccioppoli inequality on balls `QSH.caccioppoli_ball` is also proved). The decay `(t/S)^ϑ` of Theorem C with `ϑ < 1` cannot meet the book's exact budget
  `(r/S)² S^{-2α} = r^{-2γ}` at `α = d/2`; it can only work with a fluctuation bound at an exponent above the chosen `α < d/2`
  (`Fluc(s, d/2)` being the natural one).
  Above the slope scale the Lean route uses the total energy bound on `B_{r^{1+δ}}(z)`, summed over Gaussian shells
  (`QSH.LocalizationInnerSlopeData.toBallGrowthData`). Off the event `{X ≤ r}` both energies are
  bounded deterministically (`QSH.abs_J1Heat_sub_localizedJ1_le_cap`) and `1_{X > r} ≤ r^{-γ} X^γ`
  (`QSH.localizationApproximationUniform_of_ballGrowth`). The oscillation and energy bounds of the
  correctors at the center `z` come from Lemma 3.17 at the origin for the coefficients translated
  by a lattice point near `z` (`QSH.exists_translated_corrector_bounds`).
  `QSH.localizedEnergy_of_slope_only` gives the frozen localized-energy statement from `QSH.LocalizationSlopeEstimate` alone, with `QSH.firstOrderLiouville` and `QSH.harmonicApproximation` discharged.

## Section 4.5: Proposition 4.12

Lean: `QSH.fluctuationEstimatesFor_locFieldEstimate`
(`QuantitativeStochasticHomogenization/Ch04/Sec05/Proposition412.lean`), with (4.117) as
`QSH.exists_blockBound` and (4.115) as `QSH.exists_centeredOsBound_field`.

- **Localization by a measurable family.** The proof integrates the localized quantities
  `x ↦ J₁^{(δ)}(x, r)` over cubes and uses that the integrals over cubes at distance larger than
  one are independent. Definition 4.9 provides one `F(B_{r^{1+δ}}(z))`-measurable random variable
  for each center `z`; the proof needs a family that is jointly measurable in the coefficients and
  the center, with the restriction to a set of centers measurable for the coefficients in its
  neighbourhood. The proposition is stated with this localization (`LocFieldEstimate`, Section
  4.2), which implies Definition 4.9 (`LocFieldEstimate.locEstimate`). Integrals over the `2^d`
  large cubes, at mutual distance larger than one after thickening, are independent; the cells of
  the frame are handled by the colouring of Lemma A.12, as in the book.
- **The inner scale of Step 1.** `r₁ = (R/2)^{η₁}` in (4.120), as printed.
- **The decomposition in Step 2** (as printed): the `2^d` cubes `□_{R/2}(z)`, `z ∈ (R/4 + R'/2){−1,1}^d`, `R' =
  R^{1−2ε}`, and the grid cubes of side `R'` centred on `R'ℤ^d` with a zero coordinate index (they tile the cross, the
  rest of `□_{R+R'}`; their faces on the large cubes, a null set, are removed), at most `d(2n+3)^{d−1} ≤
  d 4^{d−1} R^{2ε(d−1)}` of them (4.122). The rest of space lies outside `□_{R+R'}`, at distance `R'/2` from `□_R`,
  where the Gaussian tail (4.123) is used. Status: printed route.
- **Step 3, `r := R^{η₁}`** (departure from the printed proof, erratum E-4.12-S3): the printed `r := ½R^{η₁}` lies below the range
  `[R^{η₁}, R^{η₂}]` of (4.124); with `r = R^{η₁}`, `r^{-α} = R^{-η₁α} ≤ R^{-β}`.
- **Hypotheses made explicit.** The field `J` is jointly measurable and bounded on the unit balls of
  `p, q`, the local σ-algebras have a unit range of dependence, are monotone and are contained in
  the σ-algebra of the coefficients; the book uses `0 ≤ J₁ ≤ C` and the corresponding facts for
  `J₁`.
- **Constants.** Lemma A.11 is used with equal scales and constant one
  (`centeredOsBound_sum_of_eq_scale`), which is the form needed at `β = d/2`.

## Section 4.5: Lemma 4.23 (`Ch04/Sec05/Lemma423.lean`)

- Status: printed route.
- Lean: `QSH.lemma_4_23` (Ch04/Sec05/Lemma423.lean), in the form of Proposition 4.12 (constant
  before the law, bounded jointly measurable J, unit range of dependence). (4.106)-(4.108):
  `exists_flucEstimateAt_of_centeredFieldBound`. A(R₁, C) = `PointBound`, base case
  `pointBound_base`. Step (4.110)-(4.112): `exists_centeredOsBound_field_step`
  (r = R^{β/α}, all cells of r^{1+δ}ℤ^d, A.10 per cell, A.12 by its proof with the colouring
  mod 8 and the limit over finite boxes by Fatou: filled gap, since the cell integrals depend on a
  half-width 3L/2 > L). ε > 0 iff δ < (α−β)(d−2β)/(βd) (`lemma423Exponent`). Iteration:
  `exists_centeredOsBound_field_of_induction`.
- The hypotheses `α > 0` and `d ≥ 1` of the book follow from `0 < β < α` and `β < d/2` and are not
  separate hypotheses. The book writes `Loc(s, α, δ)` in Lemma 4.23 and `Loc(s, δ, α)` in
  Definition 4.9 and Proposition 4.12; its proof of Lemma 4.23 uses `δ` as the localization
  exponent, as in Definition 4.9, which is the order used here.

## Section 5.4: Proposition 5.25 (`Ch05/Sec04/Proposition525.lean`, `Ch05/Sec04/Proposition525Steps.lean`, `Ch05/Sec04/Proposition525Induction*.lean`, `Ch05/Sec04/TrimmedBlocks.lean`)

- Lean: `QSH.proposition_5_25`: there is `η₁(d) ∈ (1/2, 1)` such that for every `Λ > 1`, every law
  with `LawHypotheses` and every homogenization datum `S` there is a Gaussian quadratic form `Q`
  (`IsGaussianQuadraticForm`, of law `μ` on matrices) with `Q(p, āp) = 0` almost surely (5.71)
  and (5.72) jointly over finitely many `(p, q)` (`IsJ1QuadraticLimit`). (5.71):
  `QSH.negligible_j1CubeFluctuation_homogenized`, from Lemma 4.17 and (4.14)
  (`QSH.exists_aeOsBound_J1Heat_homogenized`). (5.72): `QSH.tendstoInDistribution_j1CubeFluctuation`,
  from (5.85), Lemma 5.29 (iii) and the induction (5.106)-(5.115)
  (`QSH.exists_tendstoInDistribution_polarBlocks`); `Q` is Gaussian by
  `QSH.isGaussianQuadraticForm_map_polarMatrix`.
- (5.72): the matrix entries from the printed bilinear form
  ¼[J(p+p′,q+q′) − J(p−p′,q−q′)] at p, q, p′, q′ ∈ B₀, i.e. at (v, v′) = fᵢ ± fⱼ ∈ B₁² (`polarPoint`, `polarMatrix`,
  symmetrized in (i, j)). Filled gap: J₁^{(δ)}(·, v, v′) = 9 J₁^{(δ)}(·, v/3, v′/3) (`localizedJ1_smul`), through which (5.85),
  Lemma 5.29 and (5.106) are used at the points of B₁², stated for the unit ball.
- Independence of the trimmed blocks, (5.112) and (5.125) (`Ch05/Sec04/TrimmedBlocks.lean`):
  `QSH.iIndepFun_trimmedBlock`, from `QSH.separatedByUnit_trimmedCube` and
  `QSH.iIndepFun_of_localSigma`. Each side of `□_{r₀}(z)` is moved in by `2ρ + 2` (`trimWidth`)
  instead of the printed `□_{r₀ − ρ}(z)`, so that the
  `ρ`-neighbourhoods of distinct trimmed cubes are separated; only the exponents change.
- Step 2, the frame sum after (5.113) (p. 229): `QSH.exists_blockDecomposition_comboBlock_frameSum`
  (`Ch05/Sec04/Proposition525InductionDecomposition.lean`). Each frame is F of the `ρ^{1+δ}`-neighbourhood of the
  frame measurable (p. 229, `QSH.measurable_comboIntegral_localSigma`); Lemma A.9
  (`QSH.exists_centeredOsBound_of_osBound`, then `QSH.CenteredOsBound.osBound_and_neg`) and Lemma A.12
  (`QSH.centeredOsBound_sum_of_colouring` with `QSH.separatedByUnit_of_latticeResidue`, the cubes translated by the
  corner `z - Nρ/2 + ρ/2`) give the normalized frame sum with no factor `N^{d/2}`; `γ = 1 + (1 − η₁(1+δ))/16`, a
  function of `η₁` and `δ` with `γη₁(1+δ) < 1` as in (5.110) (`QSH.exists_blockDecomposition_comboBlock_window`).
  Step 3 sums its `2^d` frames as a finite sum (p. 230ff, `QSH.exists_blockDecomposition_comboBlock`).
- Status: printed route (the ×9 scaling is a filled gap).

## Section 5.4: Lemma 5.29

Lean: (i) `QSH.exists_blockBound_all_scales`
(`QuantitativeStochasticHomogenization/Ch05/Sec04/Lemma529Clt.lean`), (ii)
`QSH.exists_blockBound_layer` (`Lemma529Boundary.lean`), (iii) `QSH.exists_blockBound_change`
(`Lemma529Change.lean`), for centered local additive fields; for the localized energy
`QSH.blockCLT_of_inputs`, `QSH.blockBoundary_of_inputs` and `QSH.blockChange_of_inputs`
(`BlockEstimates.lean`, `BlockEstimatesBoundary.lean`), and from the law-uniform Theorem 4.6 (i)
`QSH.blockCLT_of_uniformAdditivityJ1`, `QSH.blockBoundary_of_uniformAdditivityJ1` and
`QSH.blockChange_of_uniformAdditivityJ1` (`LocalizedAdditivityProof.lean`).

- **Hypotheses made explicit.** The three parts are proved for any family with the properties used
  in the proof of Proposition 4.12 (`CenteredLocalFields`): boundedness, joint locality, centering
  and the additivity (5.88). For the localized energy these properties are
  `LocalizedFieldInput` (boundedness and joint locality of `J₁^{(δ)}`, proved) and
  `LocalizedAdditivityInput` ((5.88) with the exponent `γ`, deduced from the law-uniform
  Theorem 4.6 (i)); see the bullet on the two inputs below.
- **Part (i).** (5.89) at `β = d/2` is (4.117) for these fields; the statement at every scale
  `r ∈ [R^{η₁}, R]` follows by the decomposition of Step 2 of Proposition 4.12 at the scale of the
  block, with the Gaussian tail of the heat kernel summed over the lattice.
- **Part (ii).** The boundary layer is covered by the cells of side `R^β` around the center that
  meet it, at most `8 d (2N+1)^{d-1}` of them for `N = ⌈R/(2R^β)⌉ + 1`; the cells are coloured by
  their residues modulo `8` (`8^d` colours) for Lemma A.12.
- **Part (iii).** The book takes the layers of width `R^{(1+β)/2}`. Part (ii) at the scale `R^{η₁}`
  needs `R^{η₁(1+δ)}` at most the width of the layer, that is `η₁(1+δ) ≤ (1+β)/2`, which holds
  for every `β ≥ η₁` only when `η₁(1+2δ) ≤ 1`; the Lean proof takes the width `R^b` with
  `b = max((1+β)/2, (1+η₁(1+δ))/2)` and the gain `ε = min(η₁ α - d/2, (1-b)/2)`
  (`changeGain`). (5.96) uses part (ii) on the inner layer; (5.97) is cube by cube over
  `z + RZ^d \ {z}` as printed: part (ii) on each neighbouring cube's layer, and the Gaussian bound
  on `g` for the far part.
  Status: departure from the printed proof, erratum E-5.29-iii (layer width `R^b`).
- **The two inputs.** `LocalizedFieldInput` holds for every localized family
  (`QSH.localizedFieldInput`, `LocalizedFieldInputProof.lean`), with the bound `(d²Λ + d)²/2`
  (`abs_familyJ1_le`; the book uses the boundedness at (4.103) without a constant) and the joint measurability of the construction of Section 4.4. `LocalizedAdditivityInput`
  is deduced as in the book from Theorem 4.6 (i), Lemma A.3 (i) (for values in `[0, B]`,
  `QSH.osBound_increase_exponent_of_bounded`) and (5.85) (`QSH.localizedAdditivityInput_of_uniform`,
  `LocalizedAdditivityProof.lean`). Theorem 4.6 (i) is
  used at the stochastic exponent `t = sγ/d`, with its constant `C(2t, d, Λ)` (in the book's parametrization, where the exponent `s` of
  Theorem 4.6 (i) gives `O_{s/2}`) chosen before the law
  (`QSH.UniformAdditivityJ1`, `Ch04/Sec02/UniformAdditivity.lean`, a hypothesis of
  `QSH.localizedAdditivityInput_of_uniform`, proved by `QSH.uniformAdditivityJ1_holds`); since
  the defect lies in `[0, Λ + 1]`, it is `O_s(C r^{-γ})`. Integrating the localization error over
  the inner centers needs a version of `J₁(Φ_{x,r}, p, q)` jointly measurable in the coefficients
  and `x`, which the book does not discuss: where (4.12) holds and the corrected coordinates have
  finite Gaussian energy, `J₁` is the supremum of the trial functionals at `G ξ` over a dense
  sequence of slopes (`QSH.hasJointHeatVersion_of_lawHypotheses`, `JointHeatVersion.lean`), given
  homogenization data for the law. Hence `QSH.blockCLT_of_uniformAdditivityJ1`,
  `QSH.blockBoundary_of_uniformAdditivityJ1` and `QSH.blockChange_of_uniformAdditivityJ1` give the
  three frozen statements from `UniformAdditivityJ1` and the existence of homogenization data for
  every law satisfying the assumptions. That existence is also part of the conclusion of the
  frozen statement E1 (`QSH.Frozen.averagedCorrectorGradient`), so E2-E4 follow from E1 and
  `UniformAdditivityJ1`.

## Section 5.3 (`Ch05/Sec03/`) and the Gram space of Section 4.1 (`Ch04/Sec01/GramSpace.lean`)

- **Definition 5.23** (`coarsenedCoefficient`, `Ch05/Sec03HeuristicScalingLimit.lean`). The matrix
  is defined by its entries, `b_r(z)_{jk} = ½ (J₁(Φ_{z,r}, e_j + e_k, ā e_j) - J₁(Φ_{z,r}, e_j - e_k, ā e_j))`,
  which is (5.62) at `p = e_j`, `p' = e_k`. The identity (5.62) for all `p, p'` uses that
  `(p, q) ↦ J₁(Φ_{z,r}, p, q)` is a quadratic form; it is `dot_coarsenedCoefficient_mulVec` when the
  gradients of `A₁` have the structure (4.12) (`LinearA1Gradients`), which holds almost surely.

- **Lemma 5.24, (5.63)–(5.64), with `s = 1`** (`coarsenedCoefficientEstimates_of`,
  `coarsenedCoefficient_aeOsBound`). The proof departs from the book, which deduces (5.64) from
  (5.62) and Lemma 4.25. When the gradients of `A₁` are, up to null sets, the fields `G ξ` of a
  linear family ((4.12)), the form `⟨ξ, η⟩ = ∫ Φ_{z,r} G ξ · a G η` makes the separation quotient
  `H` of `ℝ^d` a real inner product space of dimension at most `d`; with `U ξ = ∫ Φ_{z,r} G ξ` and
  `V ξ = ∫ Φ_{z,r} a G ξ`, completing the square in (4.8) gives
  `J₁(Φ_{z,r}, p, q) = ½ ‖U^* q - V^* p‖²` (`GramFamily.J1_eq_gramEnergy`), and `b_r(z)` is the
  matrix of `b = V V^* - ā U V^*` (`toEuclideanCLM_coarsenedCoefficient`). The entries of `b` and
  of `U V^* - I` are combinations of the errors of (5.58) at finitely many loads rescaled into the
  unit ball (homogeneity of both sides). If `‖U V^* - I‖ ≤ 1/2`, then `V^*` is onto and
  `(V - (ā + b) U) V^* = b (I - U V^*)`, which gives
  `‖V - (ā + b) U‖ ≤ C (‖b‖ + ‖U V^* - I‖)²`; the flux defect is at most `√Λ ‖V - (ā + b) U‖`.
- The statement assumes (5.58) with a constant `C₀(d, Λ)` (`EnergyEstimate`), the structure (4.12)
  of `A₁` against every mask `Φ_{z,r}`, almost surely, with `∫ Φ_{z,r} |G ξ|² < ∞`
  (`LinearA1Gradients`), and the almost sure measurability of `J₁(Φ_{z,r}, p, q)` and of the flux
  defect, which the book does not discuss. The bound `|ā| ≤ 2Λd²` used for the rescaling is
  deduced from (5.58) and `0 ≤ J₁(Φ, p, 0) ≤ Λ|p|²` (`norm_toEuclideanCLM_le_of_energyEstimate`).
  `QSH.coarsenedCoefficientEstimates_of_energyEstimate` gives the frozen coarsened coefficient estimates from (5.58) alone, with `QSH.firstOrderLiouville` discharged.
- **Measurability of the flux defect of (5.64)** (`aemeasurable_coarseFluxDefect`), which the book
  does not discuss. On the event of (4.12) by the corrected fields `G ξ = ∑ᵢ ξᵢ Wᵢ` with finite
  Gaussian energy, the supremum in (5.64) is the supremum over the ellipsoid
  `{∑ ξᵢξⱼ ∫ Φ Wᵢ·Wⱼ ≤ 1}` of `|∑ ξᵢ ∫ Φ a Wᵢ - (ā + b) ∑ ξᵢ ∫ Φ Wᵢ|`; the flux averages are
  computed with a jointly measurable version of the coefficient field (the `liminf` of its
  mollifications, `coefficientVersion`, `Front/Assumptions/MeasurableVersion.lean`), and by
  continuity the supremum equals a supremum over a dense sequence. With it, Lemma 5.24 follows from
  (5.58), the measurability of `J₁`, (4.12) and the Gaussian energy of the corrected coordinates
  (`coarsenedCoefficientEstimates_of_corrected_energy`).
- **Lemma 5.24 for every `s ∈ (0, 2)`** (`lemma_5_24`, `Ch05/Sec03/CoarsenedCoefficientEstimatesAll.lean`).
  The same proof with the exponent as a parameter (`coarsenedCoefficient_aeOsBound_exponent`; the `s = 1`
  statement `coarsenedCoefficient_aeOsBound` is its instance, unchanged). The flux defect of (5.64) is
  also bounded by a deterministic constant, `H_r ≤ C(d, Λ)` (`coarseFluxDefect_le_const`), which is
  the first half of (5.131).
- Appendix A for almost surely measurable random variables (`AppA/AlmostSureOsBound.lean`):
  `AEOsBound P X s θ` holds if and only if `X` agrees almost surely with a measurable `Y ≤ O_s(θ)`.

## Chapter 4, opening: Theorem 4.1 (`Ch04/Opening/Theorem41.lean`)

- **Theorem 4.1, (4.2), with `s = 1`** (`averagedCorrectorGradient_of`). The book derives (4.2)
  from Theorem 4.6. Here (4.2) is deduced from the estimate `|∫ Φ_{z,r} ∇φ_{eᵢ}| ≤ O_s(C r^{-d/2})`
  in the coordinate directions for one exponent `s ≥ 1` (`CoordinateGradientEstimate`), which is
  the linear estimate obtained in the proof of the improvement of additivity once the exponent
  `d/2` is reached, from the linearity of the corrector gradients in the direction
  (`HasLinearCorrectorGradients`, a property of the construction of Lemma 3.16 by projection), and
  from the finite energy of the corrected coordinates against the masks
  (`HasGaussianCorrectorEnergy`, from Lemma 3.17). The exponent is lowered to `1` by
  `OsBound.mono_exponent`, with the constant `(2e - 1) d C`. For arbitrary homogenization data the
  linearity is obtained by replacing the correctors by the combinations `∑ᵢ eᵢ φ_{eᵢ}` of the
  coordinate correctors (`HomogenizationData.linearize`, `Corrector.linearCombination`, which
  proves that a finite linear combination of correctors is a corrector, including the sublinearity
  of Definition 3.15); this gives `averagedCorrectorGradient_of_coordinate`.
  Since the energy of the corrected coordinates follows from Lemma 3.17 (`exists_corrector_bounds`),
  `averagedCorrectorGradient_of_linearAverage_uniform` derives (4.2) from the linear estimate alone, for one
  exponent `s ≥ 1` and a constant chosen before the law.

## Section 4.6: (4.126) and Appendix D (`Ch04/Sec06/`, `AppD/`)

At `Λ = 1` choose `unitHomogenizationData` once for the law. The gradient, flux
and energy errors vanish for every slope. Convolution preserves constant fields.
This gives the three estimates `mollifiedNegativeSobolevCorrectorBelowLeHalf_of_one_le`,
`mollifiedNegativeSobolevCorrectorCriticalLeHalf_of_one_le` and
`mollifiedNegativeSobolevCorrectorAboveLeHalf_of_one_le`. The integer and fractional
estimates for (4.126) and the instance `negativeSobolevCorrector_of_one_le` follow
with the same order restrictions as for strict ellipticity.

- **(4.126), `p = 2`, integer `m > d/2`, `s = 1`** (`negativeSobolevCorrector_of_corrector_energy_bounds`).
  The book bounds negative Sobolev norms through the fractional heat-flow characterization of
  Appendix D and the full family of norms of Theorem 4.24. Non-integer orders at the critical exponent (α − ⌊α⌋)·p/(p−1) = 1 are excluded (statement erratum D6-frac for Theorem 4.24). Here only integer orders on the unit
  ball are needed, and the argument has three steps.
  1. *Pathwise bound.* For a test `ψ` of the unit ball of `H^{n+1}(B_1)` the Taylor formula of the
     heat semigroup `ψ = ∑_{k ≤ n} (-1)^k/k! Φ(1) ∗ Δ^k ψ - ∫₀¹ (-s)^n/n! Φ(s) ∗ Δ^{n+1} ψ ds`
     (`heatTaylor`) is paired with the field (`integral_mul_heatTaylor`, Fubini's theorem with the
     uniform Gaussian bound `abs_heatSmooth_le`), half of the derivatives of `Δ^k = ∑_w ∂_w²` are
     moved onto the kernel (`heatSmooth_iterLaplacian`, `integral_mul_heatSmooth_iterLaplacian_eq`),
     and Cauchy–Schwarz on `B_1` gives `‖F‖_{H^{-(n+1)}(B_1)} ≤ C heatBracket n F`
     (`negativeIntegerSobolevNorm_le_heatBracket`), where the heat bracket collects the `L²(B_1)`
     norms of `Y_{β,s} = ∫ F(x) ∂^β Φ(s)(x - ·) dx` for `|β| ≤ n` at `s = 1` and for `|β| = n + 1`
     integrated against `s^n ds` on `(0, 1]`.
  2. *Summation of the scales.* Per-scale majorants `O_1(c s^{-|β|/2 - d/4} ε^{d/2})` of these norms
     (`HeatScaleEstimate`) are summed by the averaging property of `O_1`; the weight `s^n` makes
     `s^{n - (n+1)/2 - d/4}` integrable exactly when `n + 1 > d/2` (`HeatScaleEstimate.osBound_heatBracket`,
     `negativeSobolevCorrector_of_heatScale`).
  3. *Per-scale estimates.* For `s ≤ 2ε²`, Young's inequality with a Gaussian weight
     (`eLpNorm_heatDerivativeAverage_le`) bounds `Y_{β,s}` by the Gaussian `L²` norm of the field,
     which is `O_1(C₁)`; for `s > 2ε²`, the heat time is split, `Y_{β,s}(F) = Y_{β,s/2}(A_{s/2} F)`
     (`heatDerivativeAverage_add`), and the Gaussian averages `A_t F(u)` are `O_1(C ε^{d/2} t^{-d/4})`
     at every center by (4.2) (respectively (4.3)) at the center `u/ε` and the radius `√t/ε ≥ 1`
     (`osBound_abs_heatAverage_rescaled`), their Gaussian square average being `O_1` by
     `osBound_rpow_integral_sq` (`heatScaleEstimate_of_gaussian`).
  The frozen statement is thus deduced from (4.2) for the correctors in the form of the frozen
  statement of Theorem 4.1, (4.3) in the same form for the flux (made jointly measurable through
  `coefficientVersion`), the bounds `1 ≤ ā ≤ Λ`, and the Gaussian energy estimate of the corrected
  field `e + ∇φ_e(·/ε)` at the unit scale, which dominates the components of both fields
  (`gaussianEnergyEstimate_of_vector`) and gives their Gaussian moments (`GaussianMoments`).
- **The inputs of (4.126)** (`Ch04/Sec06/NegativeSobolevLinearEstimates.lean`). The correctors are
  taken in the linear form `φ_e = ∑ᵢ eᵢ φ_{eᵢ}` (`HomogenizationData.linearize`), so that
  `e + ∇φ_e = G e`. Then (4.2) is the linear estimate `|∫ Φ_{z,r} G e - e| ≤ O_1(C r^{-d/2})`, and
  (4.3) follows from it and the commutator estimate (4.34) through
  `∫ Φ (a G e - ā e) = ∑ⱼ eⱼ (∫ Φ a G eⱼ - ā ∫ Φ G eⱼ) + ā (∫ Φ G e - e)` and `|ā v| ≤ Λ |v|`. The
  Gaussian energy of `e + ∇φ_e(·/ε)` at the unit scale is bounded by a change of variables by the
  mask of radius `ε⁻¹ √(8d) ≥ 1`. There `|G e|² ≤ ∑ᵢ |eᵢ + ∇φ_{eᵢ}|²`, and the energy bound of
  Lemma 3.17 on the balls `B_R`, `R ≥ Xᵢ`, with `Xᵢ = O_{d/2}(C)`, gives `C Xᵢ^d` for the Gaussian
  average of each term at every radius `≥ 1` (shells of the heat kernel above `Xᵢ`, the comparison
  `Φ_{0,ρ} ≤ (Xᵢ/ρ)^d Φ_{0,Xᵢ}` below it); the square root is at most `B ∑ᵢ Xᵢ^{d/2} = O_1`
  (`Ch04/Sec06/NegativeSobolevSublinear.lean`). Thus (4.126) rests on the commutator estimate and
  the linear estimate at `s = 1` and the exponent `d/2`, with constants chosen before the law
  (`negativeSobolevCorrector_of_commutator_linear`). The repository proves both estimates with
  constants chosen before the law for every `s ∈ (0, 2)` (`exists_uniform_commutator_linear_half_dim`,
  from the Gaussian inputs and Propositions 4.10 and 4.11 with constants chosen before the law,
  which are proved by `uniformGaussianInputs_holds`, `uniformImprovementOfAdditivity_holds` and
  `uniformLocalizationEstimates_holds`; `negativeSobolevCorrector_of_uniform_inputs`).
- **The bounds `1 ≤ ā ≤ Λ`** (`HomogenizationData.homogenizedMatrixBounds`) use the measurability of
  `a ↦ μ(U, e)`, which the book takes for granted. It is proved in
  `Ch01/Sec02/DirichletEnergyMeasurability.lean`: the infimum (1.7) over the gradients of `H¹₀(U)`
  equals the infimum over a countable subset dense among them in the separable space `L²(U)`,
  since `(G + W)·a(G + W) ≤ (1 + t) G·aG + (1 + t⁻¹) W·aW`, and the energy of each element of the
  subset is measurable once `a` is replaced by its jointly measurable version.
- **(4.126) at every exponent and every integer order** (`Ch05/Sec04/NegativeSobolevCorrectorAt.lean`,
  `Ch05/Sec04/NegativeSobolevCorrectorStageB.lean`). For integer `m > d/2` the steps above run at every `s ∈ (0, 2)`
  (`negativeSobolevCorrectorAt_holds`; E7 is its case `s = 1`). Below and at the critical order, `0 < m ≤ d/2`, the
  proof is the book's: the square-function bound (D.26)/(D.28) for `p = 2` and integer orders
  (`vectorNegativeIntegerSobolevNorm_le_heatSquareFunction`), split at the time `ε²`; large times by (4.142), i.e.
  Theorem 4.1 (4.2)-(4.3) at `m = d/2`, and for `m < d/2` Lemma A.3 between (4.2) and the Meyers bound with a decay
  weight `λ ∈ (2m/d, 1)`, which keeps the exponent above 2; small times by (4.143).
  - (D.26)/(D.28) for `p = 2` and integer orders (`AppD/RemarkD6Integer.lean`) is proved by the book's Step 2 of
    the proof of (D.1), localized as Remark D.6 says: Taylor's formula (D.21) of the printed order `k`,
    `k - 1 ≤ α/2 < k`, (D.22), Hölder in `(t, x)` and (D.3) by
    Lemma D.3 for (D.23), and for the boundary terms (D.24) the split at `1/2`, a time `τ ∈ (1/4, 1/2)` chosen by
    the mean value of the square function, and the contraction from `τ` to `1/2`. Filled gap: in the weight
    `Ψ = exp(-|x|)` of Remark D.6, "the heat kernel contracts `L^p`-norms" is
    `∫ Ψ |Φ(s) ∗ G|² ≤ 2^{d/2} e² ∫ Ψ |G|²` for `s ≤ 1` (Jensen's inequality and `Φ(s) ∗ Ψ ≤ 2^{d/2} e² Ψ`).
  - In (4.143) the book's mollified field `ζ_ε` is replaced by the Meyers estimate on balls
    (`weightedEnergy_rescaled_osBound`, from (3.87) on balls of every radius), as the book indicates for (4.126).
  - (4.143) for the mollified field itself, used in the proof for non-integer orders, `mollifiedCorrector_expWeight_Lp_osBound`
    (`Ch04/Sec06/MollifiedCorrectorLp.lean`), for `t ∈ (0, 1]`, `p ∈ [2, ∞)`, the components of `f_ε` and of the mollified
    flux. Departure from the printed proof (erratum E-4.143-t1): the weighted Young step uses the kernel weight `e^{|y|}` (constant
    `2^{d/2}e²`, `heatKernel_expWeight_integral_le`), valid for `t ≤ 1`, which is every use; (3.87) on `B₁(x/ε)` is
    `unitBallColumnEnergy_osBound`; Lemma A.4 is `osBound_integral_lemmaA4` with the measure `Ψ dx`.
  - The frozen E7 uses `ε < 1/2`. For (4.126), `negativeSobolevCorrectorLeHalf`
    includes `ε = 1/2` for all five integer and fractional cases. Along a sequence
    approaching this endpoint from below, the pairings converge by local integrability
    and dilation of each smooth test. Taking suprema gives lower semicontinuity.
    Fatou’s lemma preserves the exponential moment at the limiting scale, including
    the logarithmic factor in the critical case.
- **(4.126) for non-integer orders** (`Ch05/Sec04/NegativeSobolevCorrectorFracScales.lean`,
  `Ch05/Sec04/NegativeSobolevCorrectorFrac.lean`).
  `NegativeSobolevCorrectorFracBelow` (`α < d/2`, `O_{2+δ}(C ε^α)`) and `NegativeSobolevCorrectorFracAbove`
  (`α > d/2`, `O_s(C ε^{d/2})`, `s ∈ (0, 2)`), `α ∉ ℕ`, `p = 2`, no mollifier.
  - Two norms: here `H^{-α}(B₁)` is the norm (B.4) on `B₁` (`negativeSobolevNormBall α 2`, summed over the
    components); the integer statements use the normalized (0.29) (`vectorNegativeIntegerSobolevNorm`). On `B₁`
    the two are equivalent up to `C(α, d)`.
  - Statement erratum D6-frac: `α − ⌊α⌋ ≠ 1/2`, the critical order of (D.28). Then `α = d/2` cannot occur for `α ∉ ℕ`, so there is no logarithmic case.
  - The proof is the printed one for `α ∉ ℕ` (pp. 179–180) at `p = 2`: (D.28) (`remarkD6_D28`), the
    split at `t = ε²`; small times by (4.143) without the mollifier (Meyers, `weightedEnergy_rescaled_osBound`,
    and the weighted Young inequality); large times by (4.142), i.e. for `α < d/2` `heatKernel_component_below`
    at `λ = (2α/d + 1)/2 ∈ (2α/d, 1)` (Lemma A.3 (ii), exponent above 2) and for `α > d/2` Theorem 4.1
    (4.2)-(4.3); Lemma A.4 over `(x, t)`. The time integral is `∫_{ε²}^1 t^{α-1} (ε²/t)^b dt ≤ ε^{2 min(α,b)}/|b − α|`.
  - The rescaled form (4.149) (`negativeSobolevCorrectorRescaled_holds`, `Ch04/Sec06/NegativeSobolevRescaled.lean`):
    (4.126) at `ε = 1/(3L)`, the change of variables `x = ε⁻¹y`, the duality of (0.29) and the scaling of
    (0.26), `|e| ≤ 1` through the data `HomogenizationData.doubleHalf`. Only Proposition 4.27 uses it (pp. 183–184; it is printed in that proof, p. 182, and recorded under Proposition 4.27). The step (4.140) of
    Lemma 4.25, wrong for `α > d/2` (Lemma 4.25 section), is replaced there by the gap erratum E-4.27-S6.
- **Theorem 4.24, (4.125), mollified, `p ∈ [2, ∞)`: the statements** (`Ch05/Sec04/MollifiedNegativeSobolevCorrector.lean`;
  frozen statements). The proof is the next entry.
  `MollifiedNegativeSobolevCorrectorBelow` (`α < d/2`), `…Critical` (`α = d/2`), `…Above` (`α > d/2`); the terms
  `mollifiedCorrectorGradFlux` (gradient and flux) and `mollifiedCorrectorEnergy` (energy density), each a separate
  conjunct with its own `OsBound`; `ζ_ε` and `f ∗ ζ_ε` are `scaledMollifier ε` and `mollifierConv ε f` ((0.22)).
  - Two norms: here `W^{−α,p}(B₁)` is the norm (B.4) on `B₁` (`negativeSobolevNormBall α p`, summed over the
    components) at every order `α > 0`, integer or not; the `p = 2` integer statements of (4.126) use the normalized
    (0.29) (`vectorNegativeIntegerSobolevNorm`). On `B₁` the two are equivalent up to `C(α, d)`.
  - Status: STATEMENT ERRATUM (E-4.125-energy): The energy-density term of (4.125) is proved with `O_{1+δ}(Cε^α)`
    for α < d/2 and with s ∈ (0,1) for α ≥ d/2. The gradient and flux terms are as printed. The printed 'almost
    identical' argument does not give the printed exponents for this quadratic term. At (4.143), (3.87) and Young's
    inequality bound `|∇φ_e|²` only as `O_{1+δ/2}`. At (4.142), the energy bound is (4.4) of Theorem 4.1, proved only
    for s ∈ (0,1) (ERRATUM E-4.4-s / E-4.138-s). Not shown to fail. (DEVIATIONS.md, E-4.125-energy.)
  - Statement erratum D6-frac: the hypothesis `(α − ⌊α⌋)·(p/(p − 1)) ≠ 1` (for general
    `p`); it holds at every integer `α`. The excluded critical orders are not covered; the theorem is proved as
    corrected by D6-frac.
  - The range of `ε`: the print has `ε ∈ (0, ½]` (p. 172); the frozen statements take `ε < 1/2`, the convention
    of E7. The printed range is covered by the `ε ≤ 1/2` statements `MollifiedNegativeSobolevCorrectorBelowLeHalf`,
    `…CriticalLeHalf`, `…AboveLeHalf` (the frozen bodies with `ε ≤ 1 / 2`, defined in
    `Ch05/Sec04/MollifiedNegativeSobolevCorrectorHolds.lean`), proved in the next entry; the frozen statements follow from them by restriction.
  - The remark after the theorem (pp. 172–173) is outside the printed statement: (4.126) has its own entries above; the
    unmollified bound for `p` slightly larger than 2 (pp. 172–173) and (4.125) for every `p ∈ [2, ∞)` without the
    mollifier when `a` is uniformly continuous (p. 173) are not formalized and do not enter the status of Theorem 4.24.
- **Theorem 4.24, (4.125), mollified, `p ∈ [2, ∞)`: the proof** (on the printed range `ε ∈ (0, ½]`:
  `mollifiedNegativeSobolevCorrectorBelowLeHalf_holds`, `…CriticalLeHalf_holds`, `…AboveLeHalf_holds`; the frozen
  statements (`ε < 1/2`) by restriction: `mollifiedNegativeSobolevCorrectorBelow_holds`, `…Critical_holds`,
  `…Above_holds`; module `Ch05/Sec04/MollifiedNegativeSobolevCorrectorHolds.lean`). The printed proof (pp. 177–180) is written for
  the gradient; the book calls the flux and the energy density "almost identical" (p. 177). Here it is run
  for each component of the gradient and of the flux, and for the energy density (corrected route of E-4.125-energy).
  - Norm and mollifier: `W^{−α,p}(B₁)` is the norm (B.4) on `B₁`, `negativeSobolevNormBall α p`
    (`AppD/RemarkD6Statements.lean`), summed over the components; `ζ_ε = scaledMollifier ε` and
    `f ∗ ζ_ε = mollifierConv ε f` ((0.22)). The constants `(āe)_j` and `½e·āe` are subtracted after the convolution;
    moving them inside is `mollifierConv_sub_const` (`∫ζ_ε = 1`; the integrability holds almost surely since
    `∇φ_e ∈ L²_loc`), a difference of form with no mark.
  - The square functions of Remark D.6: `α ∉ ℕ` by (D.27) (`remarkD6_D27`, with the D6-frac hypothesis of the
    statement); `α ∈ ℕ`, `p > 2` by (D.26) (`remarkD6_D26`); `α ∈ ℕ`, `p = 2` by (D.28) (`remarkD6_D28`). The proof
    applies (D.26) for every `α ∈ ℕ` and `p ∈ [2, ∞)` (pp. 177–178), and (D.26) is printed for `p ∈ (2, ∞)`
    (p. 497): at p = 2 the (D.26) bound is (D.28) (Remark D.6), whose right side equals (D.26)'s at p = 2 by
    Tonelli. A difference of form, with no row in DEVIATIONS.md.
  - The pieces, in the order of the proof:
    - P1, (4.142) with a general decay for a scalar field (`Ch04/Sec06/MollifiedCorrectorAveragesDecay.lean`, 196
      lines): `osBound_abs_heatAverage_rescaled_decay`, `osBound_abs_heatAverage_mollifierConv_decay`. From
      `|∫Φ_{z,r}F| ≤ O_σ(A r^{−b})` for `r ≥ 1` it gives
      `|heatAverage t (mollifierConv ε F(·/ε))| ≤ O_σ(C A ε^b t^{−b/2})` for `t ≥ ε²` (Fubini, the Gaussian average at
      radius `√t/ε ≥ 1`, Lemma A.4 over `ζ(z)dz`, p. 178).
    - P2, the gradient and flux inputs by component (`Ch05/Sec04/MollifiedGradFluxInputs.lean`, 128 lines):
      `heatKernel_gradFlux_decay` ((4.2)-(4.3), `s ∈ (0, 2)`, decay `r^{−d/2}`, from `heatKernel_component_critical`),
      `heatKernel_gradFlux_below` (decay `r^{−λd/2}` at the exponent `4(2 + δ)/(4 + δ(1 + λ)) > 2`, from
      `heatKernel_component_below`), `ae_integrable_heatKernel_gradFlux`; the joint measurability
      (`measurable_grad_apply`, `measurable_fluxVersion_apply`) and the transfer to `fluxVersion`
      (`integral_heatKernel_mul_fluxVersion_apply`).
    - P3, the energy inputs (`Ch05/Sec04/MollifiedEnergyInputs.lean`, 302 lines): the jointly measurable
      `energyVersion` through `coefficientVersion` (`measurable_energyVersion`, `ae_energyVersion_eq`,
      `ae_energyVersion_rescaled_eq`; a difference of form as for `fluxVersion`); the pointwise bound
      `ae_abs_energyVersion_le` (`|E| ≤ Λ(1 + U)`, `U` the unit-ball energy of the corrector column);
      `heatKernel_energy_decay` ((4.4) at `s ∈ (0, 1)`, E-4.4-s); `heatKernel_energy_meyers` (`O_{(2+δ)/2}(C)` at
      radius `ρ ≥ 1`, from (3.87) and Lemma A.4); `heatKernel_energy_below` (Lemma A.3 (ii) between the two, at the
      exponent `energyBelowExponent`, above 1 by `one_lt_energyBelowExponent`).
    - P4, (4.143) for the energy term (`Ch04/Sec06/MollifiedEnergyLp.lean`, 233 lines):
      `abs_mollifierConv_le_unitBall`, `exists_osBound_expWeight_Lp_of_unitBall_abs`,
      `mollifiedEnergy_expWeight_Lp_osBound`, one `Z ≤ O_{(2+δ)/2}(C)` bounding `‖f_ε‖_{L^p(Ψ)}` and
      `‖heatAverage t f_ε‖_{L^p(Ψ)}` for `t ∈ (0, 1]`. For the gradient and the flux, (4.143) is
      `mollifiedCorrector_expWeight_Lp_osBound` (`Ch04/Sec06/MollifiedCorrectorLp.lean`, Departure from the printed proof, erratum
      E-4.143-t1, entry above).
    - P5, the right side of (D.27) for a random field (`Ch04/Sec06/MollifiedHeatPower.lean`, 450 lines):
      `heatSmooth_eq_heatAverage`; `exists_osBound_heatPowerFunction` (split at `ε²`: large times by (4.142) and Lemma
      A.4, small times from the uniform bound of (4.143), pp. 179–180); the three ranges `heatPowerScale_le_of_ne`
      (`C ε^{min(α, b)}`, `b ≠ α`) and `heatPowerScale_le_of_eq` (`C ε^α |log ε|^{1/2}`, with
      `rpow_abs_log_le_mul_sqrt`).
    - P6a, Lemma A.4 for the (D.26) square function (`Ch04/Sec06/MollifiedHeatSquarePowerA4.lean`, 177 lines):
      `osBound_setIntegral_weighted_sq`, `exists_osBound_heatSquarePower` (Lemma A.4 in `t`, the power `p/2`, Lemma
      A.4 in `x`).
    - P6b, the right side of (D.26) for a random field (`Ch04/Sec06/MollifiedHeatSquarePower.lean`, 437 lines):
      `exists_osBound_heatSquarePowerFunction` (split at `ε²`, small times by Jensen in `t`, p. 179, large
      times by P6a, p. 179), `heatSquarePowerScale_le_of_ne`, `heatSquarePowerScale_le_of_eq`,
      `heatSquarePowerScale_le_mul`.
    - P7, the gradient and flux terms per component and regime (`Ch05/Sec04/MollifiedGradFluxBound.lean`, 441
      lines): `exists_osBound_negativeSobolevNormBall_mollifierConv` (Remark D.6 by cases with P1, (4.143), and P5
      (`α ∉ ℕ`) or P6b (`α ∈ ℕ`)); the flux through `fluxVersion` (`ae_mollifierConv_flux_sub_eq`,
      `mollifierConv_congr_ae`); `exists_gradFluxComponentBound` with P2; the regimes `gradFluxComponentBound_below`,
      `gradFluxComponentBound_critical`, `gradFluxComponentBound_above`.
    - P8, the energy term per regime (`Ch05/Sec04/MollifiedEnergyBound.lean`, 260 lines): `½e·āe` inside the
      convolution and the transfer to `energyVersion` (`ae_mollifierConv_energy_sub_eq`); `exists_energyBound` from
      P7's Remark D.6 step with P3 and P4; `energyBound_below` (`α < d/2` at an exponent `1 + δ' > 1`),
      `energyBound_critical` and `energyBound_above` (`s ∈ (0, 1)`).
    - P9, the three statements (`Ch05/Sec04/MollifiedNegativeSobolevCorrectorHolds.lean`, 271 lines): the sums over
      the components (`exists_gradFlux_sum_bound`, `osBound_sum_fin_quasi`); for `α < d/2` one `δ` for both
      conjuncts, the minimum of the two (`OsBound.mono_exponent`); `C` after `p` (and `s`) and before the law; the
      datum `S` from `uniformGaussianInputs_holds`.
    - P9b, the printed range `ε ∈ (0, ½]` (p. 172): the P7 and P8 regime lemmas `gradFluxComponentBound_below`,
      `gradFluxComponentBound_critical`, `gradFluxComponentBound_above`, `energyBound_below`, `energyBound_critical`
      and `energyBound_above` take `ε ≤ 1/2`, and the P9 assembly is rerun for the Props
      `MollifiedNegativeSobolevCorrectorBelowLeHalf`, `…CriticalLeHalf`, `…AboveLeHalf` (defined in the P9 module):
      `mollifiedNegativeSobolevCorrectorBelowLeHalf_holds`, `…CriticalLeHalf_holds`, `…AboveLeHalf_holds`; the frozen
      `_holds` follow by restriction (the inputs take `ε < 1`, the critical regime `ε ≤ ½` for `|log ε| ≥ log 2`;
      no deviation).
    - Statements: `Ch05/Sec04/MollifiedNegativeSobolevCorrector.lean`, 156 lines (entry above). Total 3051
      lines.
  - Filled gap (on P2 and P3, and in the P7 and P8 docstrings): the extra δ below d/2 (pp. 179–180: 'α < d/2, (4.143) and Lemma A.3(ii)') needs a pointwise bound without decay, and (4.143) bounds only
    the L^p(Ψ) norm. Here Lemma A.3(ii) interpolates the Gaussian average at radius √t/ε ⩾ 1 between (4.2) [energy:
    (4.4) at s < 1, E-4.4-s] and its unit-scale bound from (3.87) and Lemma A.4 (the ingredients of (4.143)), before
    the average over ζ (Lemma A.4), as in (4.126) Stage B.
  - Filled gap (on P5, the (D.27) path only): on the (D.27) path the p-th root gives |log ε|^{1/p}, and |log
    ε|^{1/p} ⩽ (log 2)^{1/p−1/2}|log ε|^{1/2} for ε < ½, p ⩾ 2, which gives the printed |log ε|^{1/2}.
  - Errata. STATEMENT ERRATUM E-4.125-energy (statement entry above; DEVIATIONS.md): the energy term is proved through
    (4.143) at `O_{1+δ/2}` (P4) and (4.142) from (4.4) at `s ∈ (0, 1)` (P3, `heatKernel_energy_decay`), which is the
    consequence of E-4.4-s / E-4.138-s for Theorem 4.24 (Theorem 4.1 entry "(4.4) only for `s < 1`"); below `d/2` the
    extra δ is Lemma A.3 (ii) at an exponent above 1 (`heatKernel_energy_below`). The gradient and flux terms are as
    printed. Departure from the printed proof E-4.143-t1 for (4.143) (`t ∈ (0, 1]`, kernel weight `e^{|y|}`), in P4 as for the
    gradient (docstring of `mollifiedEnergy_expWeight_Lp_osBound`). The D6-frac hypothesis is the statement's (entry
    above; consequence line on the D6-frac row of DEVIATIONS.md). No other DEVIATIONS row.
  - The statements assume `1 < Λ`. The separate endpoint proofs above include `Λ = 1`. The route keeps `1 < Λ` only where
    an input needs it: in P2 `ae_integrable_heatKernel_gradFlux`, `heatKernel_gradFlux_decay`,
    `heatKernel_gradFlux_below` (Theorem 4.1 (4.2)-(4.3), through `heatKernel_component_critical` and
    `heatKernel_component_below`); in P3 `heatKernel_energy_decay` (`theorem_4_1_energy`), `heatKernel_energy_meyers`
    (`unitBallColumnEnergy_osBound`) and `heatKernel_energy_below` (both); in P4
    `mollifiedEnergy_expWeight_Lp_osBound` ((3.87)); in P7 and P8 the regime lemmas, and in P9 the three statements
    (through P2-P4). `ae_abs_energyVersion_le` takes `1 ≤ Λ`; P1, P5, P6a and P6b have no `Λ`.

## Proposition 4.3, Proposition 4.10 and Theorem 4.6 (ii) (`Ch04/Sec01/`, `Ch04/Sec02/`, `Ch04/Sec03/`)

- **The bounds `½|e|² ≤ μ(U, e) ≤ ½Λ|e|²`** (`le_dirichletEnergy`, `dirichletEnergy_le`, in
  `Ch01/Sec02/DirichletEnergyBounds.lean`), for a measurable set of finite positive volume: the
  lower bound uses `∫_U g = 0` for `g` the gradient of a function of `H¹₀(U)`
  (`setIntegral_eq_zero_of_H01`, by the approximation in the definition of `H¹₀(U)` and
  `∫ ∂ᵢφ = 0`) and Jensen's inequality (`sq_setAverage_le`). Consequently
  `homogenizedMatrixBounds_of_aestronglyMeasurable`: `I ≤ ā ≤ Λ I` for a homogenization datum, given
  the almost sure measurability of `a ↦ μ(□ₙ, ξ)`, which the limit (1.22) (a Bochner integral)
  needs.
- **Lemma 4.13 (deterministic step).** `corrected_averages_eq_sum`: at a good scale the averaged
  gradient and flux of `eⱼ + ∇φ_{eⱼ}` are combinations, with coefficients bounded by
  `2 √d (Λ + 1)`, of the averaged gradients and fluxes of the maximizers at the loads `(0, eᵢ/2)`,
  which are polarization vectors of `J₁` (`integral_maximizer_eq_polarizationVector`,
  `integral_flux_maximizer_eq_fluxPolarizationVector`).
- **Lemma 4.13, the steps in `Ch04/Sec03/Lemma413Statement.lean`.** Lemma 4.13 is `lemma_4_13`, by the
  printed Steps 1-4 (entry below). The module `Ch04/Sec03/Lemma413Statement.lean` holds the steps of a
  different argument for (4.34) for the corrected
  coordinates with the Gaussian masks, `|∫ Φ_{z,r} (a - ā)(eⱼ + ∇φ_{eⱼ})| ≤ O_s(C r^{-α})`
  (`CommutatorEstimate`), under `Fluc(s, α)` with `α ≤ d/2`, from Proposition 3.21 and the energy
  bound below the scale at one exponent `τ ≥ s d/2`, the expectations of the averages at the rate
  `r^{-α}` (`ExpectedAveragesEstimate`) and the measurability of the averages, which are
  hypotheses. The argument is not the book's: the polarization vectors `Bᵢ = 2 m(0, eᵢ/2)` and
  `Cᵢ = 2 f(0, eᵢ/2)` fluctuate by `O_s(C r^{-α})` (`polarization_pair_fluctuation`); the mean of
  `Bᵢ` is close to `ā⁻¹eᵢ` at large scales (`mean_polarization_near_inverse`), so the matrix `D₀`
  with `D₀ E[Bᵢ] = E[Cᵢ]` exists and is bounded (`exists_matching_matrix`); the commutator against
  `D₀` is bounded pointwise by the fluctuations and, at bad scales, by the energy
  (`commutator_matching_le`); the expectations of the averages give `|D₀ - ā| ≤ C r^{-α}`
  (`matching_matrix_near`, `commutator_assembly`); below the threshold the energy bound suffices
  (`commutator_small`). (5.58) and Theorem 4.6 (ii)
  are `J1Heat_sub_homogenizedJ1` and `uniformExpectationJ1_holds`, with constants chosen before the
  law.
- **The linear estimate (Step 1 of the route of Proposition 4.10).** `HeatIdentityBound` records,
  as a hypothesis, the bound that the heat identity (H) of the route gives for `r ≥ 2`:
  `|∫ Φ_{z,r} (eᵢ + ∇φ_{eᵢ}) - eᵢ| ≤ ∫_{u > r²/2} ∫ k_r(u, x) |commutator at (z - x, √u)| dx du`
  almost surely, for a positive kernel with `∫ k_r(u, ·) ≤ C_k/u`. From it and Lemma 4.13,
  Lemma A.4 on the product of the time and space measures gives
  `|∫ Φ_{z,r} (eᵢ + ∇φ_{eᵢ}) - eᵢ| ≤ O_s(C r^{-α})` (`gradient_sub_osBound_of_heat`,
  `gradient_sub_osBound`), and linearity in the slope gives `LinearAverageEstimate`
  (`linearAverageEstimate_of_heat`). The identity (H) itself is formalized below
  (**The heat identity (H)**).
- **Integrability and measurability of the averages.** The gradient averages are jointly
  measurable in the center, the radius and the coefficient field (`measurable_gradientAverage_uncurry`,
  from the joint measurability of the corrector gradients); the flux averages involve `a(x)`, and
  their joint measurability is a hypothesis. The averages and the trial are integrable at the
  scales `r ≥ 1` under the energy bound (`averagesIntegrable_of_energyBound`,
  `trialIntegrable_of_energyBound`). The energy bound below the scale follows from Proposition 3.21
  and the bounds on `ā` (`gaussianEnergyBound_of_rate`), by `Φ_{z,r} ≤ (R/r)^d Φ_{z,R}` for `r ≤ R`
  (`heatKernel_le_mul`).
- **The bounds `I ≤ ā ≤ Λ I` from the expectations (1).** Jensen's inequality for the heat kernel
  average and for the expectation (`euclideanSq_integral_le`), with `|av|² ≤ Λ v·av`
  (`euclideanSq_coefficient_mulVec_le`), gives `|E P ξ|² ≤ E[E ξ]` and `|E F ξ|² ≤ Λ E[E ξ]`; the
  limit `r → ∞` in (1) gives `|ξ|² ≤ ξ·āξ` and `|āξ|² ≤ Λ ξ·āξ`
  (`homogenizedMatrixBounds_of_expectedAverages`).
- **The expectations (1) (in the book, Lemma 3.23 and (3.92)–(3.93)).**
  `expectedAveragesEstimate_of_rate` (`Ch04/Sec03/ExpectedAveragesFromRate.lean`) proves
  `ExpectedAveragesEstimate P S β` for every `β > 0`, for a law satisfying (0.10)–(0.11), from
  Proposition 3.21 at one exponent with a positive rate. The proof is not the book's (which uses
  the Poincaré inequality on the torus): the densities `G ξ`, `a G ξ`, `G ξ · a G ξ`, formed with
  the jointly measurable version of the coefficients, are stationary, so their expectations are
  lattice periodic; by Poisson summation for the heat kernel (`Complex.tsum_exp_neg_quadratic`) the
  periodized mask `∑_{n ∈ ℤ^d} Φ_{z,r}(· + n)` is within `(1 + ∑_{k ≠ 0} e^{-4π²r²k²})^d - 1` of `1`
  (`abs_tsum_heatKernel_add_latticeShift_sub_one_le`), so every Gaussian average of a periodic
  function is within that error, times its cell integral of absolute values, of its cell mean
  (`norm_integral_heatKernel_smul_sub_cell_le`); the cell means are `ξ`, `āξ`, `ξ·āξ` because the
  averages at the origin converge almost surely to these values by Proposition 3.21, with the
  envelopes `|ξ|(1 + C(1 + X^d))/2`, `Λ|ξ|(1 + C(1 + X^d))/2`, `C(1 + X^d)|ξ|²` of the energy
  bound below the scale (dominated convergence, `norm_expectation_average_sub_le`). The error is
  `O(e^{-4π²r²})`, hence `O(r^{-β})` for every `β`.
- **The heat identity: absolute convergence of the time integral.** `HeatPathwiseBound` is the
  bound of `HeatIdentityBound` with lower integrals, which is what (H) and the triangle inequality
  give; `heatIdentityBound_of_pathwise_of_rate` derives `HeatIdentityBound` from it and
  Proposition 3.21: the expected commutator at scale `ρ` is `O(ρ^{-μ})` uniformly in the center
  (`expectedCommutatorDecay_of_rate`, using that a nonnegative `O_s(θ)` variable has mean at most
  `θ(1 + 2⌈1/s⌉!)`), so by Tonelli the first moment of the time integral is finite and the lower
  integral is almost surely the Bochner integral.
- **The heat identity (H).** Not the book's argument for the linear estimate (the book uses the
  multiscale estimates of Lemmas 4.14–4.16): `heatIdentity_bound`
  (`Ch04/Sec03/HeatIdentityDeterministic.lean`) proves (H) and the resulting bound for a fixed
  coefficient field from the weak gradient of the corrector, the divergence-free flux, their
  integrability against heat kernels and the sublinearity of the corrector. The homogenized matrix
  is diagonalized in an orthonormal frame (`exists_eigenframe`), in which the Gaussians of
  covariance `2B(u)`, `B(u) = r²I + 2(u - r²/2)ā`, are products of one-dimensional heat kernels
  (`anisoKernel`). The time derivative of their average of `∇φ_{eᵢ}` follows from the heat equation
  in each coordinate; the identities of the weak gradient and of the corrector equation extend from
  compactly supported tests to these Gaussian tests by cutoffs
  (`integral_mul_add_dot_gradient_eq_zero`), which turns `ā : ∇²` into the divergence of
  `(a - ā)(eᵢ + ∇φ_{eᵢ})`; the splitting `G_{B(u)} = G_{B(u) - uI} ∗ Φ_u` and Fubini's theorem
  give the Hessian of `G_{B(u) - uI}` against the commutator at scale `√u`. The terminal value at
  time `T` is at most `C T^{-1/2} ∫ Φ_{4ΛT}(z - y)|φ_{eᵢ}(y)| dy`, which tends to `0` because the
  Gaussian averages of `φ²_{eᵢ}` are `o(T)` by the sublinearity
  (`exists_integral_heatKernel_mul_abs_le_of_sublinear`, shells of radius `(k + 3)√T`). The
  Hessian is bounded by the isotropic kernel `(8Λ + 1)u⁻¹(4πu)^{-d/2}e^{-|x|²/(16Λu)}` of mass
  `(8Λ + 1)(4Λ)^{d/2}/u`, independent of the law (`heatPathwiseBound_of_lawHypotheses`), or by the
  sharp kernel `u⁻¹(1 + ½ x·E⁻¹x)G_E(x)`, `E = B(u) - uI`, of mass `(d + 1)/u`
  (`exists_heatPathwiseKernel`). For every law satisfying the assumptions and all homogenization
  data the almost sure inputs are the fields of `Corrector`, the finite Gaussian energy of the
  corrected coordinates (Lemma 3.17) and the bounds `1 ≤ ā ≤ Λ`.
- **(4.15), (4.22).** `J1_nonneg` and `J1_le`: `0 ≤ J₁(Ψ, p, q) ≤ Λ|p|² + |q|²` for every
  coefficient field and every nonnegative integrable mask of mass at most one, with the explicit
  constant and without Theorem 3.8 (the zero element of `A₁` and the Cauchy–Schwarz inequality
  for the form of `a`).
- **Proposition 4.3.** The deterministic part is `abs_J1_sub_homogenizedJ1_le`: if the gradients of
  `A₁` are exactly the fields `G ξ` of a family ((4.12)) and the functional of (4.8) at `G ξ` is
  within `ε (|ξ|² + |ξ| (|p| + |q|))` of `-½ ξ·āξ - p·āξ + q·ξ` ((4.11)) with `ε ≤ 1/5`, then (4.10)
  holds with the constant `7ε`; the proof is the two-sided argument of the book with the explicit
  threshold `1/5` in place of nondegeneracy. (4.11) follows from the bounds on the three averages
  (`abs_j1Functional_sub_le_of_averages`). `proposition43` is the random statement at every center,
  with a jointly measurable family of scales; its inputs are explicit hypotheses: the structure
  (4.12) of `A₁` (`GradientsOfA1AreCorrected`, from Theorem 3.8), the bounds `I ≤ ā ≤ Λ I`
  (`HomogenizedMatrixBounds`), and Proposition 3.21 at every center for the corrected fields
  `∑ ξᵢ (eᵢ + ∇φ_{eᵢ})`, including the cross terms of the energy matrix (`GaussianCorrectorRate`).
  The book takes the scale of Proposition 3.21 at the origin and translates it (Definition 4.5).
- **Step 2 of the proof of Theorem 4.6.** `flucJ1_of_gaussianCorrectorRate` gives
  `Fluc(s, min(μ, 1))` for `s ≥ 1` from Proposition 4.3 and the bound (4.24), and `flucJ1_base` is
  the initial exponent required by `additiveStructure_J1`. The measurability of
  `a ↦ J₁(Φ_{z,r}, p, q)` is a hypothesis.
- **Proposition 4.10.** The proof follows a route different from Lemmas 4.13–4.18: the trial at the
  deterministic slope `c* = -p + ā⁻¹q` (`homogenizedSlope`). The functional of (4.8) at a fixed
  field is averaged by the heat semigroup (`j1Functional_heatKernel_eq_integral`), and
  `J₁(Φ_{z,R}) ≤ ∫ Φ_{z,√(R²-r²)} J₁(Φ_{·,r})` (`J1Heat_le_integral_heatKernel_mul`), so the
  additivity defect lies between `0` and the average of the trial gap
  (`additivityDefect_le_trialGap`). A bound `O_t(C r^{-β})` on the trial gap at every center
  (`TrialGapEstimate`) gives `Add(t, β)` by Lemma A.4 (`addJ1_of_trialGapEstimate`), and with
  Proposition 4.3 at an exponent `τ > s d/2` it gives `Add(s, α + η)` with
  `η = min(μ/2, τ/s - d/2)` (`addJ1_improved_of_trialGap`, from `Δ ≤ √(2δ) √G + B`).
  `proposition410` proves the conclusion `ImprovementOfAdditivity` and (4.70) from the trial gap
  estimate `O_{s/2}(C r^{-2α})` under `Fluc(s, α)` and the expectation of the trial
  (`TrialExpectationEstimate`), which are hypotheses, together with the inputs of Proposition 4.3,
  the almost sure integrability of the trial (`TrialIntegrable`) and the joint measurability of
  `(a, x) ↦ J₁(Φ_{x,r}, p, q)`.
  Proposition 4.10 with constants chosen before the law follows the printed
  proof (next entry).
- **Proposition 4.10 by the printed route** (pp. 147–149; `Ch04/Sec03/Proposition410Printed.lean`,
  `Proposition410Interpolation.lean`, `Proposition410PrintedUniform.lean`, `Remark418Printed.lean`). `Fluc(s, α)` gives `Add(s/2, 2α)` by Lemma 4.17 (4.59), the triangle
  inequality (4.66) and quadratic response (4.67) (`addEstimateAt_half_of_lemma_4_17`); `Add(s, α + η)` with
  `η = ½ min(μ(t), (2 − s)/4)`, `t = d(2 + s)/4`, by the interpolation (4.68)-(4.69) with Proposition 4.3 and
  Lemma A.3 (i) (`addEstimateAt_improved_of_lemma_4_17`); `uniformImprovementOfAdditivity_of_gaussianInputs_printed`.
  (4.70) is Remark 4.18 from Lemma 4.17 and Lemma 3.23 (`uniformExpectationEstimates_printed`). The statements
  `uniformImprovementOfAdditivity_of_gaussianInputs` and `uniformExpectationEstimates_of_gaussianInputs`
  (`Proposition410Uniform.lean`) are proved by these. The homogenized matrix identity
  `HomogenizationData.homogenized_eq` (`Proposition410Base.lean`) and the Gaussian inputs
  (`uniformGaussianInputs_holds`, `uniformHeatPathwiseKernel`, `Ch05/Sec04/UniformGaussianInputsHolds.lean`) are
  in modules below the chain.
- **The trial gap estimate (Step 2 of the route of Proposition 4.10).** On a linear family of
  gradients spanning `A₁`, the functional of (4.8) is `-½ ξ·Aξ + l·ξ` (`j1Functional_fieldOf`),
  `J₁ = ½ l·A⁻¹l` and the gap to the trial at a slope `k` is `½ (k - c)·A(k - c)`
  (`J1_sub_j1Functional_fieldOf`); the averaged gradient `m` of the maximizer is the polarization
  vector of `J₁` ((4.16), `integral_maximizer_eq_polarizationVector`), whose fluctuations are
  bounded by `Fluc(s, α)` (`polarizationVector_fluctuation`). The comparison of the expectations of
  the gaps at the deterministic slopes `E[m]` and `c*` gives `|E[m] - c*| ≤ C r^{-α}`, and
  `trialGapEstimate_of_linearAverages` gives the trial gap estimate `O_{s/2}(C r^{-2α})` from the
  linear estimate of the gradient averages (`LinearAverageEstimate`, the output of Step 1, through
  the heat identity, in the route), the expectation of the trial at deterministic slopes
  (`TrialObjectiveExpectation`, from the cell averages of the stationary fields), the energy of
  the corrected fields below the scale (`GaussianEnergyBound`) and Proposition 3.21; these are
  hypotheses. `proposition410_of_linearAverages` and `estimate558_of_linearAverages` state
  Proposition 4.10 and (5.58) from them. The finite sums, squares and means of `O_s` variables at
  every exponent used here are `osBound_finset_sum_of_pos`, `OsBound.sq`, `OsBound.integral_sq_le`
  and `OsBound.integral_le_factorial_mul`.
- **Remark 4.18, (4.70), and Theorem 4.6 (ii).** `ExpectationEstimates` states (4.70);
  `expectationJ1Estimate_of_trialGap` proves it from the trial, with the mean bound
  `OsBound.integral_le_factorial_mul` for `O_t` variables with `t < 1`.
- **(5.58).** `theorem46_expectation_and_558`, `estimate558` and `estimate558_of_trialGap`:
  `|J₁(Φ_{z,r}, p, q) - (½ p·āp + ½ q·ā⁻¹q - p·q)| ≤ O_s(C r^{-d/2})` for every `s ∈ (0, 2)`, with
  Theorem 4.6 (ii), from Theorem 4.6 (iii) (`additiveStructure_J1`) and (4.70); for `s < 1` the
  triangle inequality is replaced by `X + Y ≤ 2 max(X, Y)`.

## Lemma 3.17, Lemma 6.1 and Proposition 6.2: sublinearity of the correctors

- Lean: `QSH.sublinearCorrectors : QSH.sublinearCorrectorsStatement`
  (`Ch06/Sec01/CorrectorSublinear.lean`), flux corrector `QSH.FluxCorrector` (`Ch06/Sec01/FluxCorrector.lean`).
- Route. The book proves Lemma 3.17 from the regularity theory of Chapter 3 and Proposition 6.2
  from the estimates of Chapter 4. Here both come from the homogenization theorem at a polynomial
  scale of Armstrong, Kuusi and Loher (*Homogenization at a polynomial scale in high contrast*,
  formalized in HighContrastHomogenization,
  `HCPoly.StatementAudit.UniformHomogenization.uniform_homogenization`), applied to the law of
  the dilated coefficient field `a(2·)`: above a multiple of its homogenization scale `X`, the
  corrector has bounded energy and oscillation `r^(1-θ) X^θ`, and the flux corrector, selected by
  the heat formula (6.7), has oscillation `r (r/X)^(-ϑ)`. The random radius is `(B X)^p` with
  `p = 2d/(d+s)`; its tail gives the stretched-exponential bound of order `s ∈ (0, d)`.
  This argument is `sublinearCorrectors`.
  `sublinearCorrectors_printed` in `Ch06/Sec01/SublinearCorrectorsPrinted.lean`
  combines the coordinate bound of Lemma 3.17 (`exists_corrector_bounds`)
  with (6.13) (`proposition_6_2_oscillation`). For any flux corrector with the same
  slope the difference is constant almost everywhere. Subtracting the ball mean
  removes the constant. Theorem 8.20 uses `nonempty_fluxCorrector_printed`
  and `exists_lattice_fluxCorrectorL2Above`.
- Statement of `sublinearCorrectors`. The exponent `1 - β(d - s)` is that of (3.85) and (6.13).
  The departures for this statement are that the
  random scale `X` depends on the slope `e`, on the corrector `φ` and on the flux corrector `S`,
  where the book uses one scale `X_s` for every slope in `∂B₁` (the supremum over `e` in (6.13)),
  that `X` is any measurable scale with `X ≤ O_s(C_s)` rather than the scale `X_s` of Theorem 3.8,
  and that (3.86), the bound on the gradient energy, is stated as well as the oscillation part of
  (3.85). The slope is a unit vector. The flux corrector is the
  selection (6.7) of Lemma 6.1, with its local Sobolev regularity and measurability explicit.
- Proposition 6.2, (6.13): for `d ≥ 2` and `Λ > 1`, `QSH.proposition_6_2_oscillation`
  chooses homogenization data and a family of heat-selected flux correctors for the linearized
  data before choosing `s ∈ (0,d)`. For each `s` it gives one measurable scale `X` and one
  almost-sure event on which `X ≥ 1` and the estimate holds for every unit slope and
  radius `r ≥ X`. A finite basis estimate and linearity of heat selection give the
  extension to all slopes, using invariance under adding a spatial constant to the flux. The scale has the stated stretched-exponential
  bound.
  Route: as printed, with three filled gaps ((1)-(3) below); Theorem 8.20 takes (6.13) by the same route
  (`exists_lattice_fluxCorrectorL2Above`).
  The flux family uses `nonempty_fluxCorrector_printed` in `FluxCorrectorPrinted.lean`.
  Lemma 3.17 supplies the energy and pairing bounds for the heat construction.
  Filled gap (3), part (i): (6.13) small scales:
  Lemma 6.1 Step 2 (deterministic) with Prop 3.21 / (3.103) in place of (3.87), per
  p. 250. `QSH.exists_fluxCorrector_smallScale_bound` gives one scale `X ≥ 1` with
  `X ≤ O_s(Cs)` above which the Gaussian energies of `∇S_e` at times `r ≥ R²` and the small-scale
  integral `∫ smallIntegrand R (∇S_e)` are `O((1 + log R)²)`; the weight `W_R` is dominated by
  Gaussian shells of time at most `R²`. Modules `Ch06/Sec01/Proposition62SmallScaleLargeTime.lean`
  (716 lines, Gaussian kernel tools and the part `t > 1` of the heat Hessian integral) and
  `Ch06/Sec01/Proposition62SmallScale.lean` (883 lines).
  Note (filled gap (3), part (ii)): the large scales `Y₃` of (4.131) at the far
  points and for `t ∈ [1, X'²]`. Filled gap (2), generalised to the points `1 + |x| ≤ 2(√t)^{2A}`
  (`heatHessian_correctedFlux_rate_of_gaussianRate_of_growth`, `Ch06/Sec01/Proposition62HeatHessianRate.lean`,
  in named steps `abs_heatAverage_sub_le_of_lattice_growth`, `abs_heatHessianConv_le_of_heatConv_growth`,
  `one_add_add_rpow_le_of_growth`, `div_rpow_mul_rpow_le_of_growth`; the theorem at `A = 1/2` is a
  corollary); step (b) at `1 + |x| ≤ 2r⁴` (`exists_fluxCorrector_heatGradient_rate_far`,
  `Ch06/Sec01/Proposition62OscillationRate.lean`) and the deterministic bound `Y₃ ≤ C(C_b² R^{2−2b}/(1−b) + K(X'² + R))` from Jensen
  (`lintegral_expMask_mul_euclideanSq_heatAverage_le`, componentwise from
  `lintegral_expMask_mul_heatSmooth_sq_le`) and the Y₂-type bound `∫Ψ_{2R}|∇S|² ≤ K`
  (`ofReal_largeIntegrand_le`, `lintegral_largeIntegrand_slice_le`,
  `integrable_and_integral_largeIntegrand_le`), `Ch06/Sec01/Proposition62Y3Far.lean` (522 lines).
  Note (filled gap (1)): Proposition 3.21 read with its proof's rate:
  `proposition_3_21_printed_rate` (`Ch03/Sec04/Proposition321Printed3.lean`), `μ(τ) = β(d − τ)`
  (Lemma 3.17 through Lemma 3.22).
  Note (filled gap (2)): the (6.11) analogue, not printed: the semigroup identity as in Lemma 6.1 Step 3,
  Prop 3.21 at the lattice centres, union bound (`heatHessian_correctedFlux_rate_of_gaussianRate_of_growth`,
  `Ch06/Sec01/Proposition62HeatHessianRate.lean`), and the time integral of Step 3 at the points
  `1 + |x| ≤ 2r⁴` (`exists_fluxCorrector_heatGradient_rate_far`).
  Note (filled gap (3), the assembly): the oscillation by Lemma 4.19 as for (6.14)/(6.15)
  (p. 250): `exists_ballOscillation_le_general` (`Ch06/Sec01/BallOscillationGeneral.lean`) at `e = 0`
  and the mean as least square deviation; `Y₁` at the far points `|τy| ≥ R⁴` by the change of variables
  `x = τy` (`expMask_mul_sq_le_far`, `integrable_and_integral_firstIntegrand_le`), `Y₂` part (i), `Y₃` part (ii),
  the bridge `∫Ψ_ρ|∇S|² ≤ C B(1 + log ρ)²`, `ρ ≥ R`, from part (i)'s Gaussian energies
  (`lintegral_expMask_le_of_heatEnergy`), the deterministic entry bound
  `exists_ballOscillation_le_of_heatRate`, the entries above the scale `exists_entry_oscillation_rate`, the
  Frobenius sum `exists_fluxCorrector_oscillation_rate`; `Ch06/Sec01/Proposition62OscillationAssembly.lean`.
  Parameters:
  `σ = (s + d)/2`, `s' = (5s + 3d)/8`, `ε = 16s/(5s + 3d)`, `β_in = min(c/2, 1/(4d))`; step (b) at `(s', σ)`,
  part (i) at `(s, σ)`, scale `max(X_i, max(X', 1)^{2/ε}, R_s) = O_s`. `β ≤ 1/(4d)` once for the whole of (6.13):
  at `β = 1/(2d)` the margin of the `X'²` term vanishes; the exponent of the statement is
  `β_in/2`, the factor 2 absorbing the constants that depend on `s` into the scale,
  `R_s = max(1, C'_s)^{1/(β_in(d − s))}` with
  `C'_s` fixed before the law.
- Proposition 6.2, stationary flux potential (as printed). For
  `d ≥ 3` and `Λ > 1`, `proposition_6_2_stationary` states the book's form: for each unit slope and
  each flux corrector `S` there exists a flux corrector `T` with the same gradient, a potential that
  is lattice stationary, an integrable unit-cell mean with expectation zero, an almost surely
  square-integrable Frobenius norm on the unit cell, and an unsquared cell `L²` norm `O_s(C)` with
  `s > 2` and `C` depending only on `d, Λ`; and every lattice-stationary flux corrector of the same
  corrector with zero expected unit-cell mean agrees with `T` almost surely and almost everywhere.
  Existence follows the proof of (4.5) (p. 250) entrywise. (6.9) with (6.8) gives
  `|∫ Φ_{x,r} ∇S_{e,ij}| ≤ O_s(C r^{-3d/8})`, so the dyadic heat averages converge to a limit
  `(S_{e,ij})_∞` at every centre (`heatDyadic_largeScaleLimit`, (4.136)); Lemma 4.19 at `R = 1` with
  (6.9) and the Gaussian energy bound from (6.8) gives the local bound
  (`exists_unitCell_heatOscillation_osBound`, (4.131)-(4.135)). The translation constants of
  `S_{e,ij}` pass to the limit (`ae_heatDyadicLimit_translate`), so `S_e - (S_e)_∞` is stationary;
  its lattice-cell form (`latticeCellRepresentative`) is stationary at every point, and subtracting
  the expected cell integral gives the normalization of pp. 175–176
  (`exists_stationary_fluxCorrector_cell_bound`). Uniqueness: two such potentials have the same
  heat-selected gradient, so they differ by a random spatial constant. That constant is lattice
  invariant, hence almost surely constant because a law with unit range of dependence is ergodic
  under lattice translations (`LawHypotheses.ae_eq_const_of_lattice_invariant`), and the zero means
  make it vanish (`FluxCorrector.ae_potential_eq_of_stationary`).
- **Erratum (6.14), p. 250.** Use the unsquared normalized cell `L²` norm
  of `S_e` with bound `O_{2+δ}(C)`. The cited proof of (4.5) gives this
  estimate from (6.8), (6.9) and Lemma 4.19. Squaring halves the
  stretched-exponential exponent.
- **Erratum (6.15), p. 250.** In dimension two, use the unsquared normalized
  `L²(B_r)` norm of `S_e − (S_e ∗ Φ_r)(0)` with bound
  `O_s(C sqrt(log(1+r)))` for `r ≥ 1` and `0 < s < 2`. The cited proof
  of (4.6) bounds the squared norm at exponent `s/2` with scale
  `C(1+log r)`, including the contribution from heat times below one.
  `proposition_6_2_planar_oscillation` proves the corrected estimate for
  every `Λ ≥ 1`, with a constant depending on `s` and `Λ` and chosen before
  the law, the slope and the correctors. Route: the print's (p. 250),
  (6.9), (6.8) and Lemma 4.19 as in the proof of (4.6)
  (`theorem_4_1_oscillation_ball`), run on each entry `S_{e,jk}`
  (`planar_entry_oscillation_osBound`), with the four entries combined in the
  unsquared norm (`proposition_6_2_planar_oscillation_of_heatCalculusData`).
  Filled gap: Lemma 4.19 needs `∫ Ψ_R S_{e,jk}² < ∞` and
  `Φ_{x,s}|∇S_{e,jk}| ∈ L¹`, which the print uses without comment, as for the
  corrector in (4.6). `FluxCorrector.ae_heatCalculusData`
  (`Ch06/Sec01/FluxCorrectorGrowth.lean`, every `d ≥ 2`) proves them: (6.8) at
  the scales `n + 1` bounds the expectations of `∫ Φ_{0,n+1}|∇S|²`, so their sum
  with weights `(n+1)^{-2}` is almost surely finite and `∫_{B_R}|∇S|² ≤ M R^{d+2}`;
  the Poincaré inequality on `B_R` gives `∫_{B_R} S² ≤ A R^{2d+4}`; shell sums
  give the two integrability statements.
  For unit ellipticity the gradient of a supplied flux corrector is zero almost everywhere.
  `proposition_6_2_stationary_of_one_le` keeps the supplied gradient pointwise. The corresponding
  unit estimate for (6.13) uses `proposition_6_2_oscillation_of_one_le`.
- **Proposition 6.2, (6.16)** (p. 250). In `Ch06/Sec04/FluxCorrectorOscillationSharp.lean`,
  `proposition_6_2_oscillation_sqrtLog` supplies the planar bound. The second center `y` is quantified
  as in (4.7). The dyadic entry bound `fluxCorrectorEntryDyadic_holds` and
  `proposition_6_2_oscillation_sqrtLog_of_entryDyadic` extend the centered off-diagonal estimate
  to both centers, all radii and every entry. The proof uses the Step 6 repair E-4.27-S6.
  Starting with `p616_flux_step0` and `fluxCorrectorRescaled_holds`, Steps 1–4 use (4.150) and
  the planar rotation in `p427_flux_term_eq_integral_xi`. Step 6 bounds the annuli with
  `p616_step6_fluxSk_term`. The expectation estimate `p616_expectation_heatGrad_bound` uses
  (3.107) and the small-time first moment. The separated Green sum is controlled by
  `p616_step7_expectation_Y`. This preserves the square root of the logarithm.
- Supporting modules in `Ch03/Sec04/` and `Ch06/Sec01/` were ported from
  einstein-relation-lean. Each port names its source file. The fixed-slope
  Poisson and simultaneous flux-oscillation modules were developed in this repository.

- For the corrector family `S.linearize`, the scalar oscillation in (3.85) and the gradient
  bound (3.86) hold above one random radius on one event for all unit slopes
  (`QSH.lemma_3_17_oscillation_gradient`, `Ch03/Sec04/Lemma317OscillationGradient.lean`).
  The proof selects the radius using the high-contrast homogenization law before applying
  the coordinate bounds to the homogenization data. A finite coordinate event and the
  normalized squared-norm bound for their linear combinations give both estimates.
  For `d ≥ 2` and `Λ > 1`, `QSH.lemma_3_17_unit_gradient` gives a measurable majorant
  with stretched-exponential exponent `2 + ε` for the unit-ball gradients of all unit
  slopes of `S.linearize` on one event. The proof applies the interior Meyers estimate
  to the corrected planes (`QSH.unit_ball_gradient_meyers`). The law-level theorem
  `QSH.lemma_3_17_unit_gradient_of_law` selects this corrector family from the existence
  of homogenization data under the admissible law.
  `QSH.affine_dirichlet_scale` proves the four-term input to (3.89) on the fixed
  half-unit ball for the coefficient `a(R ·)`. Theorem 2.18 provides an event
  covering every unit slope and every affine-boundary solution above one scale.
  `QSH.affine_dirichlet_physical_scale` transports the estimate to `B_r` for
  `d ≥ 2` and `Λ > 1`, with a zero-boundary affine residual and a weakly
  divergence-free flux. The pullback uses `R = 2r`. The scalar RMS scales by `R`.
  Each hatted vector norm sums the component norms and is bounded by `R` times
  its reference-ball norm before squaring. The unsquared `W^{-2,1}` norm of the
  energy difference is bounded by `R²` times its reference-ball norm.
  The bound is `R² C R^{-α(d-s)}`, with `C` allowed to depend on `s`.
  One scale and one almost-sure event work for all eligible radii and unit slopes.
  The deterministic comparison uses the ball Caccioppoli inequality on the difference
  from the corrected plane after centering the corrector on the larger ball
  (`QSH.Corrector.ae_dirichlet_comparison`, `Ch03/Sec04/CorrectorDirichletComparison.lean`).
  `QSH.lemma_3_17_dirichlet_comparison` (`Ch03/Sec04/CorrectorDirichletQuantitative.lean`)
  proves the rate in (3.90) for `d ≥ 2`, `Λ > 1` and `0 < s < d`.
  It takes the maximum of the affine comparison and corrector oscillation scales.
  This scale has an `Os` bound. On one almost-sure event, every eligible radius and
  unit slope has an affine Dirichlet solution, and every solution with the stated
  affine data and weak equation satisfies the half-ball RMS gradient bound
  `C r^(-min (α(d-s)/2) (β(d-s)))` against the corrected plane from `S.linearize`.
  `QSH.lemma_3_17_corrector_vector_rates` bounds the unsquared hatted norms of
  the selected corrector gradient and flux deviation on `B_(r/2)`. The affine
  half-ball bound uses a cutoff and an integrability exponent above two, and the
  comparison error uses the gradient RMS bound from (3.90) and ellipticity.
  `QSH.corrector_energy_rate_scale` gives the `W^{-2,1}` bound on the same
  half-ball domain for the actual corrected energy relative to
  `e · (homogenizedMatrix P)e / 2`. The energy error is bounded using
  normalized gradient RMS norms and the quadratic radius factor. Each theorem
  has one measurable `Os` scale and one almost-sure event for every eligible
  radius and unit slope, for `d ≥ 2`, `Λ > 1` and `0 < s < d`. The exponent
  coefficients are chosen before `s` and the prefactors may depend on `s`.
  `QSH.corrector_energy_endpoint_rate_scale` interpolates the order-two energy
  estimate on `B_(2r)` with a normalized integrable bound from the local gradient
  estimate to obtain the endpoint energy rate in (3.85) on `B_r`. The endpoint
  norm uses compact smooth tests bounded in normalized `W^{1,∞}`.
  `QSH.lemma_3_17_joint_rates_unit_gradient` combines the four rates in (3.85),
  the gradient bound (3.86) and the unit-ball majorant (3.87) for the same
  selected family on one almost-sure event. A deterministic enlargement of
  the common random scale allows the rate coefficient and bound to be chosen
  before `s`. `QSH.lemma_3_17_first_order_common_scale` bounds the sum in
  (3.85) and retains (3.86) and (3.87) on one event. Its measurable scale also
  supports the first-order approximation of Theorem 3.8(i)₁ with a prefactor
  that may depend on `s`. The maximum of the two scales preserves the
  stretched-exponential exponent. `QSH.lemma_3_17_first_order_common_scale_uniform`
  enlarges that scale by a deterministic factor and halves the first-order
  approximation decay exponent to obtain prefactor one. The four corrector
  rates and both gradient bounds retain their constants. The first-order argument is one input to Lemma 3.17.
  The full result `lemma_3_17_all_orders_of_one_le` takes a common
  scale for all orders of Theorem 3.8 as described below.

## Section 6.2: Theorem 6.4 and Lemmas 6.7–6.9, statements (`Ch06/Sec02/Statements.lean`)

- The four results are stated deterministically, as their proofs are: for a coefficient field `a`, a
  symmetric matrix `ā` with `|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²` (Theorem 6.4) and correctors and flux correctors given as
  data (`QSH.CorrectorData a ā`: for each unit slope `e`, `φ_e ∈ H¹_loc` with `−∇·a(e + ∇φ_e) = 0`, and a
  skew `S_e` with entries in `H¹_loc` and `∇·S_e = a(e + ∇φ_e) − āe`, the identity (6.6)). The link with
  the random correctors (Lemma 6.1, Proposition 6.2) is a separate statement.
- **Erratum (6.24), p. 252** (departure from the printed proof, erratum E-b; `DEVIATIONS.md`). The right side is `C ε^α (1 + X_{ε,p}) ‖u‖_{W^{1+α,p}(ℝ^d)}`, not
  `C ε^α X_{ε,p} ‖u‖`: the book's proof (pp. 257–258) bounds the term `(a^ε − ā)∇(u − ζ_ε ∗ u)` of (6.28)
  by `C ε^α ‖u‖` with no factor `X_{ε,p}`. For the laminate `a = (1 + ½ sin(2πx₁/ℓ)) I` and
  `u = λ^{1+α} cos(2πx₁/λ) χ`, `λ = ℓε`, the left side is of order `λ^α` while `X_{ε,p} = O(ℓ)`, so the printed
  form fails for `α < 1` as `ℓ → 0`. Remark 6.5, (6.25)–(6.26), and the uses through (6.26) are unchanged,
  since `X_{ε,p}` is of order one (`|log ε|^{1/2}` in `d = 2`). Direct later uses of (6.24): (6.56) in the
  proof of Theorem 6.11 goes through the `O_s` bound and is unchanged; Proposition 7.17 generalizes (6.24)
  with its own `Z_{ε,p,q}`.
- (6.28) prints `a_{ij} − ā_{ij}` in the first term; it is read `a^ε_{ij} − ā_{ij}`, as in the proof of
  Lemma 6.7 (`QSH.twoScaleFlux`).
- (6.32) is stated for the seminorm `[ζ_ε ∗ g]_{W^{β,p}(U)}`: with the norm `‖ζ_ε ∗ g‖_{W^{β,p}(U)}` it fails
  for a nonzero constant `g` (the left side is positive, the right side zero); Step 2 of the printed proof
  treats the seminorm (statement erratum (6.32)).
- (6.23): `X_{ε,p}` (`QSH.twoScaleX`) is summed over `z ∈ εℤ^d ∩ (B₁ + ε□₀)` instead of `εℤ^d ∩ B₁`, as in
  Lemma 6.9 applied with `U = B₁` (the cubes `z + ε□₀`, `z ∈ B₁`, do not cover `B₁`); this only enlarges
  `X_{ε,p}`, so the statement is slightly weaker than the print. The norms of `S^ε_e` and `φ^ε_e` on the
  cubes `z + 2ε□₀` are the normalized `L̲²` norms (scaling and Remark 6.5 require them), and the norm of a
  matrix is the sum of the norms of its entries (equivalent up to `C(d)`).
- Other choices: `u ∈ H¹_loc(ℝ^d)` in Lemma 6.7 (the print: `H¹(ℝ^d)`; Theorem 6.4 applies it to
  `W^{1+α,p}(ℝ^d)`, `p > 2`, which is not inside `L²(ℝ^d)`), and its conclusion includes the existence of
  the weak gradient of `w^ε`; `ε > 0` arbitrary in Lemmas 6.7–6.9 and `ε ∈ (0, 1/2]` in Theorem 6.4;
  `p = ∞` allowed in Lemmas 6.8–6.9 (Theorem 6.4 uses it), with the exponent `2p/(p − 2)` read as `2`;
  `[g]_{W^{α,p}}` is (B.2) for `0 < α < 1` (with its factor `1 − α`), the `L^p` norm for `α = 0` and the
  `L^p` norm of the gradient for `α = 1` (`QSH.sobolevSeminorm`); the hypotheses of Lemmas 6.8–6.9 are
  taken on `U + 3ε□₀`, where their right sides live; the `H⁻¹(B₁)` norm is the normalized one of (0.29).

- Proofs (`Ch06/Sec02/`): Lemma 6.7 (`lemma_6_7`, `Lemma67.lean`) by the book's route, with the field `G` of (6.30)
  written as the row divergences of the skew matrix field `Σ_k (ζ_ε ∗ ∂_k u) ε S^ε_{e_k}`, which is divergence free
  (`Lemma67Identity.lean`), and (6.29) with `C = 1`; Lemma 6.9 (`lemma_6_9`, `Lemma69.lean`) by Hölder on the lattice
  cubes; Lemma 6.8 (`lemma_6_8`, `Lemma68.lean`) by the book's route: Step 1 by `(a ∗ ζ_ε) = a` and Young's inequality
  for `ζ_ε` with the constant `2`, on the cubes `z + (5/2)ε□₀` of the mesh `ε/2` (erratum E-h: the printed cubes
  `z + 2ε□₀` do not contain the balls `B_ε(x)`, `x ∈ z + ε□₀`); Step 2 by the mean value inequality for `g ∗ ζ_ε`,
  the bound of `∇(g ∗ ζ_ε) = (g − (g)_{Q_x}) ∗ ∇ζ_ε` and the Poincaré inequality on the centred cube
  `Q_x = x + 3ε□₀ ⊆ U + 3ε□₀`, with the near pairs `|x − y| < ε/2` (erratum E-i: the printed cube `x + 2ε□₀` does
  not contain the balls `B_ε(z)`, `z ∈ B_ε(x)`), the Fubini step over `x ∈ U`, the far pairs `|x − y| ≥ ε/2` by the
  triangle inequality and (6.31), and `β = 1` by the same gradient bound; Theorem 6.4 (`theorem_6_4`, `Theorem64Final.lean`) from Lemmas 6.7, 6.8 (first bound, (6.31)) and 6.9
  (`theorem_6_4_of_lemma_6_9`, `Theorem64.lean`): the term `(a^ε − ā)(∇u − ζ_ε ∗ ∇u)` is bounded by (6.31) without
  `X_{ε,p}`, the corrector terms by (6.34). The stochastic link: for `d ≥ 2`, `Λ ≥ 1` and a law with `LawHypotheses`,
  `homogenizedMatrix P` is symmetric with ellipticity `[1, Λ]` and almost every field has `CorrectorData` for it, built
  from the correctors and flux correctors of the `d` coordinate slopes by linearity
  (`homogenizedMatrix_hypotheses_and_ae_correctorData`, `Bridge.lean`).
  Route (Lemma 6.8): errata E-h and E-i and the (6.32) statement erratum, see
  DEVIATIONS.md.

## Section 6.3: Theorems 6.11 and 6.15 and Lemmas 6.13 and 6.14, statements (`Ch06/Sec03/Statements.lean`)

As in Section 6.2 the main statements are deterministic, for a coefficient field `a`, a symmetric `ā` with ellipticity
`[1, Λ]` and corrector data `D : CorrectorData a ā`. The book's random variables are explicit functions of the corrector
data (`dirichletTwoScaleX`, `boundaryLayerZ`, `neumannTwoScaleX`); their stochastic integrability ((6.25) on `U` and (6.47))
is the separate statement `section_6_3_stochastic_input_statement`, and the printed random forms with the rates (6.37) and
(6.44) are `theorem_6_11_random_statement`, `lemma_6_13_random_statement` and `theorem_6_15_random_statement`.

- **(6.56), a mistake in the book** (p. 265; departure from the printed proof, erratum E-a; `DEVIATIONS.md`). The pairing of `a^ε∇w^ε − ā∇u` with `z^ε ∈ H¹₀(U)` is bounded by
  the `H⁻¹(B₁)` norm, which needs `z^ε`, extended by `0`, to lie in `H¹₀(B₁)`, that is `U ⊆ B₁`. For `U = B₂` and `u`
  supported in `B₂ \ B̄_{3/2}` the right side vanishes for small `ε` (then `w^ε`, built from `ζ_ε ∗ ∇u`, also vanishes on `B₁`)
  while `z^ε` does not. The minimal fix keeps the proof: `F^ε` of
  (6.28) is bounded in `L²(U)` as in the proof of Theorem 6.4, with `X_{ε,p}` taken on `U` (`twoScaleXOn U`), and
  `‖∇z^ε‖_{L²(U)} ≤ ‖F^ε‖_{L²(U)}` (`estimate_6_56_statement`).
- **Erratum (6.24)** (Section 6.2 above; departure from the printed proof, erratum E-b; `DEVIATIONS.md`): the factor `1 + X_{ε,p}` in `dirichletTwoScaleX`, `neumannTwoScaleX` and
  `estimate_6_56_statement`. The rate (6.37) is unchanged, since `1 + X_{ε,p} ≤ O_s(C|log ε|^{1/2})` (`d = 2`) or
  `O_{2+δ}(C)` (`d > 2`); Lemma 6.13 is not affected.
- **`α ≤ 1`** (the print: `α ∈ (0, ∞)` in Theorem 6.11 and Lemmas 6.13, 6.14). The proof of Theorem 6.11 starts "without
  loss of generality `α ≤ 1`" (p. 264), and every printed rate for `α ≥ 1` is the one at `α = 1`.
  This is `α ≤ 1` in the main statements; `α > 1` is in the `_gt_one` forms (`theorem_6_11_random_gt_one_statement`,
  `lemma_6_13_random_gt_one_statement`,
  `lemma_6_14_gt_one_statement`, `Ch06/Sec03/AlphaGtOne.lean`; for `d ≥ 3` `Ch06/Sec04/AlphaGtOneThreeLe.lean`)
  by the reduction to `α = 1` (the print's own reduction in Theorem 6.11, p. 264). The norm (B.3) for `s ≥ 1` is
  `sobolevNormWeak` (`Ch06/Sec03/SobolevNormWeak.lean`) on weak-derivative data `IsWeakDerivativeFamily`; the
  derivatives are indexed by lists, so it is (B.3) up to a factor `C(s, d)`, as `sobolevNormOn`; the family asks
  for the derivatives of order `≤ ⌊s⌋` in `L^p` only, so the statements also cover `u` with an infinite top-order
  seminorm, where the right side is infinite or the bound follows from the `W^{2,p}` one. Theorem 6.15 keeps the printed `α ≤ 1/2`.
- **Lemma 6.13 at `p = ∞`** (the print: `p ∈ (2, ∞)`): Theorem 6.11 uses it with `p ∈ (2, ∞]`. The exponent `γ ∈ [0, 1/p]`,
  `γ < α`, is the book's `1/p ∧ (α − σ)`; at `p = ∞` it is `0`, and `1/p.toReal = 0` is the book's `1/∞`.
- **(6.46)**: the lattice sums run over the open layer `{x ∈ U : dist(x, ∂U) < 3R(ε)}` (`boundaryLayer`), where `T_ε` and
  `∇T_ε` live (the print: `U \ U_{3R}`, a larger set), with the normalized `L̲²` cube norms as in (6.23); the sum over `k`
  is outside the power (a factor `C(d)` at most).
- **Distances** are those of the supremum norm of `Vec d` (the library's convention for boundary layers), within a factor
  `√d` of the Euclidean ones; the set `∂U + B_r` of Lemma 6.14 is the sup-norm thickening, a larger set, so the statement
  is stronger.
- **Lemma 6.14 is stated for `r ≤ 1`, as printed**; the proof of Lemma 6.13 applies it at radii `3R + 3ε√d/2`, which can
  exceed `1`. For `r ∈ [1, r₀]` Hölder on the bounded set `∂U + B_{r₀}` gives the bound with `C(r₀)`; the proof of Lemma
  6.13 writes that step.
- **Lemma 6.14, Step 1, a gap in the book** (p. 263): Proposition B.15 is applied on every level set
  `{dist(·, ∂U) = t}` with one constant. This is true and not stated. The proof here follows the book and fills the gap:
  for small `t` the level sets are locally Lipschitz graphs with the chart constants of `U` (the region on one side of a
  Lipschitz graph is invariant under the cone, so its parallel sets are graphs with the same constant); for larger `t`
  Hölder on the bounded set. The coarea step is used only as the inequality
  `‖f‖^p_{L^p(∂U+B_r)} ≤ C ∫_0^r ‖f‖^p_{L^p({dist = t})} dt`, proved chart by chart.
- **Lemma 6.14, the proof** (`lemma_6_14`, `Ch06/Sec03/Lemma614.lean`). Chart data of `U` (`exists_isLipschitzChartCover`,
  `AppB/LipschitzChartCover.lean`); the cone argument for one chart (`AppB/LipschitzParallelSets.lean`) and the chart data of
  the parallel sets for `t ≤ t₀`, with the same `J` and `L` (`levelSet_isLipschitzChartCover`, `AppB/LevelSetCharts.lean`); the
  coarea inequality (`coarea_inequality`, `AppB/BoundaryCoarea.lean`), proved per chart and side through the Lipschitz map
  `(v, t) ↦ Qᵀ(v, γ_t(v))`. In it the outer integral `∫⁻ t` of `t ↦ ∫_{dist=t} F dμH[d−1]` is the lower Lebesgue integral:
  no measurability in `t` is claimed or used, the bound goes through a minorant measurable in `t` on each chart. Proposition
  B.15 on each level set (Appendix B below); Step 1 for continuous `f` is their composition; Step 2 and every
  `f ∈ W^{α,p}` through `ζ_r ∗ f`, (6.31) and (6.32), with `σ` capped so that `σ + 1/p ≤ 1` (`β' = σ + 1/p` is taken in `[α, min(1, 1/q + α − β)]`, so the
  exponent of `r` is at least `β`; `Ch06/Sec03/Lemma614StepTwo.lean`,
  `Ch06/Sec03/Lemma614Reduction.lean`).
- **Lemma 6.13, the proof** (`lemma_6_13`, `Ch06/Sec03/Lemma613.lean`, `Ch06/Sec03/Lemma613Final.lean`): the book's Steps 1
  and 2, the pointwise bound of `∇T_ε` on the layer, (6.33) and (6.34) of Lemma 6.9 on the layer, and Lemma 6.14 for
  `‖∇u‖` and `‖ζ_ε ∗ ∇²u‖` on the layer. For radii `r > 1` (the radius `3R + 3ε√d/2` can pass `1`) the norm on the layer is
  bounded by the norm on `ℝ^d` and `1 ≤ r^γ`; for `γ = 0` Lemma 6.14 is not used.
- **Theorem 6.11 and (6.52), the proofs** (`theorem_6_11`, `estimate_6_52`, `Ch06/Sec03/Estimate652.lean`,
  `Ch06/Sec03/Estimate656.lean`, `Ch06/Sec03/Theorem611.lean`, `Ch06/Sec03/Theorem611Final.lean`): the book's Steps 1–3.
  (6.52), the book's Step 1 (variational formulation): `T_ε ∈ (w^ε − u) + H¹₀(U)`, and the variational principle
  `‖∇v^ε‖² ≤ ∫∇v^ε·a^ε∇v^ε ≤ ∫∇T_ε·a^ε∇T_ε ≤ Λ‖∇T_ε‖²` (the energy expanded by the symmetry of `a`, the pairing of
  `a^ε∇v^ε` with `∇v^ε − ∇T_ε` vanishing, ellipticity), so `‖∇v^ε‖ ≤ Λ^{1/2}‖∇T_ε‖ ≤ Λ‖∇T_ε‖`, then Lemma 6.13. (6.56), the
  book's Step 2: testing with `z^ε = u^ε + v^ε − w^ε ∈ H¹₀(U)`, ellipticity, Cauchy–Schwarz and division by `‖∇z^ε‖`; route
  deviation, errata E-a (the pairing through `‖F^ε‖_{L²(U)}`, not `H⁻¹(B₁)`) and E-b (the factor `1 + X_{ε,p}`), see
  `DEVIATIONS.md`. Theorem 6.11: `v^ε` from the existence result (`1 ≤ Λ` follows from the ellipticity of `a`), (6.52), (6.56)
  and the Poincaré inequality in `H¹₀(U)` for `v^ε − T_ε` and `z^ε`. The random form: entry "Theorem 6.11, the random
  form" below (`theorem_6_11_random` combines the cases `d ≥ 3` and `d = 2`
  using `section_6_3_stochastic_input`).
- **Theorem 6.15, the energy step** (`Ch06/Sec03/Theorem615Energy.lean`): with `z = u^ε − w^ε` tested in the weak form,
  `a^ε∇w^ε − ā∇u = F^ε + rowDiv M` (the skew field `M` of `SkewFluxRepresentation.lean`), split by the cutoff `η` of (6.41);
  the row divergence of the skew, compactly supported `(1 − η)M` pairs to `0` with `∇z`, so
  `‖∇u^ε − ∇w^ε‖_{L²(U)} ≤ ‖F^ε‖_{L²(U)} + ‖η rowDiv M + M∇η‖_{L²(U)}`.
- **Theorem 6.15, the proof** (`theorem_6_15`, `Ch06/Sec03/Theorem615Layer.lean`, `Ch06/Sec03/Theorem615.lean`): the energy step
  above, the bound of `F^ε` in `L²(U)` by `C ε^α (1 + X_{ε,p}(U))‖u‖`, and the layer bound of `η rowDiv M + M∇η` by
  `boundaryLayerBound` of the flux layer norm and of `1 + X²_ε` (the computation of Lemma 6.13 with `φ` replaced by `S` and `|∇φ|`
  by `1 + |∇φ|`, from (6.6) and `|ā| ≤ Λ`); the two summands of `neumannTwoScaleX`.
  Departure from the printed proof, erratum E-a (the pairing through `‖F^ε‖_{L²(U)}`, not `H⁻¹(B₁)`) and departure from the printed proof, erratum E-b (the
  factor `1 + X_{ε,p}` of (6.24)); `DEVIATIONS.md`.
- **(6.37), `d = 2`, `α = 1/2`**: the statement puts `α = 1/2` in the first
  line, `ε^α |log ε|^{1/2}` (`dirichletTwoScaleRate`), which is what the proof gives (p. 264: at `α = 1/2` the term
  `ε^α X_{ε,p}` of (6.56) is `ε^{1/2}|log ε|^{1/2}` by (6.25)). If the print puts `α = 1/2` in the second line, the claimed
  `ε^{1/2}|log ε|^{1/4}` at that one point does not follow from the proof.
  Section 6.4 gives evidence the other way: the printed proof of Proposition 6.19 in `d = 2` (p. 272) works only if
  (6.37) puts `α = 1/2` in its second line. So the book has a mistake either in that bracket or in that step; Section 6.4 avoids
  the question (Proposition 6.19 at `α₁ = 3/4`, below).
- **`Z_ε` of Lemma 6.13** is the explicit function of the correctors given by the proof (pp. 261–262), with a constant
  `C(p, α, γ, U, d)` that does not depend on `Λ` (`Λ` does not enter `∇T_ε`).
- **Theorem 6.11**: `ā` is a hypothesis (symmetric, ellipticity `[1, Λ]`), as in `theorem_6_4_statement`, and the bound
  holds for every `u^ε` with `u^ε − u ∈ H¹₀(U)` and `∇·(a^ε∇u^ε − ā∇u) = 0` weakly in `U`; existence is not part of the
  statement. The random form uses `homogenizedMatrix P`.
- **Theorem 6.15**: the Neumann problem in weak form, `∫_U ∇ψ·(a^ε∇u^ε − ā∇u) = 0` for every `ψ ∈ H¹(U)`; the print has no
  proof (Exercise 6.16), and `neumannTwoScaleX` is the random variable of the adaptation of the proof of Theorem 6.11.
- **Lemma 6.13, the random form** (`Ch06/Sec03/RandomForms.lean`): the random form follows from the stochastic input of
  Section 6.3, `lemma613RandomAt_of_section63StochasticInputAt` (fixed `d ≥ 2`, `Λ`) and
  `lemma_6_13_random_of_stochastic_input`. `Z_ε = C (c¹_ε X_ε₊ + c²_ε Y_ε₊)`, the coefficients of `boundaryLayerBound`, with
  `γ` as in the proof (p. 262): `γ = 1/p` if `α > 1/p`; `γ = α − σ`, `β = 1/2 + α − 1/p − 3σ`, if `α ≤ 1/p`, taken
  `≥ 0` as `lemma_6_13_statement` requires (for `α − σ ≤ 0`, (6.49) holds with the exponent `0`). The factors `|log ε|^{1/2}`
  (`d = 2`) are absorbed by `ε^{α − 1/p}` resp. `ε^σ`. The input's real `X_ε`, `Y_ε` enter through their positive parts.
- **Theorem 6.11, the random form** (`Ch06/Sec03/RandomForms.lean`): the random form follows from the stochastic input of
  Section 6.3, `theorem611RandomAt_of_section63StochasticInputAt` and `theorem_6_11_random_of_stochastic_input`.
  `X_ε = C (ε^α (1 + X_ε₊) + Z_ε)` (`dirichletTwoScaleX`, p. 259), `Z_ε` as for Lemma 6.13 with `β = α ∧ 1/2`;
  `ā = homogenizedMatrix P` is symmetric with ellipticity `[1, Λ]` (`homogenizedMatrix_symmetric_elliptic`).
- **Theorem 6.15, the random form** (`Ch06/Sec03/RandomForms.lean`): the random form follows from the stochastic input of
  Section 6.3, `theorem615RandomAt_of_section63StochasticInputAt` and `theorem_6_15_random_of_stochastic_input`.
  `X_ε = C (ε^α (1 + X_ε₊) + c¹_ε X_ε₊ + c²_ε (1 + Y_ε₊))` (`neumannTwoScaleX`: the flux layer norm and `1 + X²_ε`), with the
  rates of (6.37). The three statements are `∀ d Λ, 2 ≤ d → 1 ≤ Λ → <form> d Λ` with the forms `section63StochasticInputAt`,
  `lemma613RandomAt`, `theorem611RandomAt`, `theorem615RandomAt` (`..._iff_forall`, `Iff.rfl`).
- **Section 6.3, the random forms by dimension.** For `d ≥ 3` the stochastic input and the three random forms are
  proved (`section63StochasticInputAt_of_three_le`, `lemma613RandomAt_of_three_le`, `theorem611RandomAt_of_three_le`,
  `theorem615RandomAt_of_three_le`, `Ch06/Sec04/Section63InputThreeLe.lean`; entry "The stochastic input of Section 6.3
  for `d ≥ 3`" in Section 6.4 below). For `d = 2` they follow from `section63StochasticInputAt 2 Λ` by the implications
  above; that input is proved from (4.7) with `log^{1/2}` and (6.16) (`section63StochasticInputAt_two_of`; the
  forms `lemma_6_13_random_d2_of`, `theorem_6_11_random_d2_of`, `theorem_6_15_random_d2_of`;
  `Ch06/Sec04/Section64InputTwo.lean`, entry "The stochastic inputs of Sections 6.3 and 6.4 for `d = 2`" in Section 6.4
  below). Both inputs are supplied (`Ch06/Sec04/PlanarRandomInputs.lean`, entry "Sections 6.3 and 6.4,
  `d = 2`: the inputs of the random forms" below).
- **(6.41)**: `∂_{x_k}(u ∗ ζ_ε)` is written `ζ_ε ∗ ∂_k u` (equal for `u ∈ W^{1,p}`); **(6.40)**: the boundary condition
  `v^ε = w^ε − u` on `∂U` is `v^ε − (w^ε − u) ∈ H¹₀(U)`.
- **Norms**: `‖·‖_{H¹(U)}` is `w1pNorm U 2` (`‖·‖_{L²} + Σ_i ‖∂_i ·‖_{L²}`) and `‖f‖_{W^{α,p}(ℝ^d)}` is
  `‖f‖_{L^p} + [f]_{W^{α,p}}` (`sobolevSeminorm`, (B.2)), equivalent to the book's up to `C(d)`.

## Section 6.4: Theorem 6.17 and Propositions 6.18 and 6.19, statements (`Ch06/Sec04/Statements.lean`)

Deterministic forms, as in Section 6.3: a coefficient field `a`, a symmetric `ā` of ellipticity `[1, Λ]`, corrector data `D`
and `u ∈ W^{1+α,p}(ℝ^d)`. The random variables are explicit functions of the corrector data (`dirichletLayerY`,
`boundaryLayerSolutionX`, `optimalErrorX`); their integrability is `section_6_4_stochastic_input_statement`, and the printed
forms are `proposition_6_18_random_statement`, `proposition_6_19_random_statement`, `theorem_6_17_random_statement`.
Distances are those of the supremum norm.

Print errors and gaps:
- **P1, a mistake in the book, erratum E-c** (Proposition 6.18, Step 4, pp. 268, 270): "`R(ε)^{-1/2} X_ε` has the
  desired integrability, by (6.37)". (6.37) makes `X_ε` of size `ε^{α∧1/2}`, so for `α < 1/2` this quantity is of size
  `ε^{α−1/2}`; example `a = ā = I`, `φ = S = 0`, where `X_ε ≥ ε^α`. The step only uses `r^{−1/2} ≤ r^{α−1/2} R(ε)^{−α}` for
  `r ≥ R(ε)`, so `dirichletLayerY` has `R(ε)^{−(α∧1/2)}`. The random form then has the rate `|log ε|^{(1−α)/2}` for `d = 2`,
  `α ≤ 1/2` (`dirichletLayerRate`). The extra factor is removed by `proposition_6_18_printed`.
  Smooth the datum at `R = R(ε)` and apply the bulk estimate to `v = ζ_R ∗ u` at order one.
  The layer estimate still uses `α`. In `estimate_6_56_of_smoothDatum` the residual
  is `(aε − ā)(Du − Dv)`. The bound for the order-one norm introduces `R^{α−1}`.
  In `dirichletLayerYSharp` the bulk factor becomes `ε/R`, cancelling the corrector size.
  With `γ = max(0, α + 1/p − 1/2)` the remaining powers are bounded. This gives the
  printed estimate by the same energy argument, preserving the Step 4 correction E-c.
- **P2** (p. 269): "`U^r` is defined in (6.65)" refers to (0.19) (p. xxix), `U^r = {dist(·, U) < r}`.
- **P3, erratum E-d** ((6.68), p. 269): the printed pointwise bound `‖(∂_k u ∗ ζ_ε)∇φ^ε‖ ≤ ‖|∇u|(∇φ^ε ∗ ζ_ε)‖`
  does not hold (`g = 1_{B_ε}`, `h = 1_{B_δ}`, `δ ≪ ε`). Lean: Jensen `(g∗ζ_ε)² ≤ g²∗ζ_ε` and Fubini,
  `‖(g∗ζ_ε)h‖²_{L²(L)} ≤ ∫ g² (1_L h² ∗ ζ_ε)`, then the printed Hölder with `‖∇u‖²_{L^q}` ((6.66)) and
  `‖1_L|∇φ^ε|² ∗ ζ_ε‖_{L^{q/(q−2)}}` at `q = (p+2)/2` (`exists_eLpNorm_mul_mollifierConv_le_holder`, `LayerHolder.lean`).
  Difference of form: that norm is bounded by `C` times the square of the lattice layer norm of the statement (a cube
  majorant of `1_L|∇φ^ε|² ∗ ζ_ε`).
- **P4, erratum E-e** (Step 3, (6.69), "almost identical", p. 269): in `ε φ^ε ∇(∂_k u ∗ ζ_ε)` the gradient falls on
  `ζ_ε` and uses up the factor `ε`; replaced by (6.34), as in Lemma 6.13, at no cost in the rate.
- **P5** (p. 270): `W^{1+α,p}(U)` is `W^{1+α,p}(ℝ^d)`.
- **P6** ((6.75)–(6.80)): `Y_{R(ε),ε}` is `Y_{3R(ε),ε}`, the layer of (6.75); `3R(ε)` can exceed `1` (for `ε ∈ (1/3, 1/2]` if
  `d > 2`, for `ε ≳ 0.305` if `d = 2`), where the global energy bound of the dual problem is used.
- **P7** (pp. 271–272): Proposition B.18 is printed for `−Δ` and used for `−∇·ā∇` (a linear change of variables, which keeps
  convexity and `C^{1,1}`), and the extension B.14 for `H²` is used implicitly.
- **P8, a mistake in the book** (Proposition 6.19, Step 1, p. 272): in `d = 2`, Proposition 6.18 for the dual problem at
  `α = 1/2` gives `R^{−1/2}X_ε = O_s(C|log ε|^{1/4})` (first line of (6.37), the reading of Section 6.3), so the printed `d = 2`
  rates of 6.19, of 6.17 at `α = 1` and of (6.61) do not follow. The fix keeps the route (duality, embedding, 6.18) and
  changes only the exponents: Proposition 6.18 at `α₁ = 3/4`, `p₁ = 8d/(4d−1)`, `γ₁ = 1/p₁` (`dualProblemExponent`), through
  `H²(U) ⊆ W^{1+3/4, p₁}(U)` (`3/4 < 1 − d(1/2 − 1/p₁) = 7/8`, `dualProblem_exponents_admissible`); every printed rate is kept.
- **P9**: the display in the proof of 6.19 has `|log ε|^{1/2}` where the statement has `|log ε|^{1/4}`; the statement's `1/4`
  is what the argument gives.
- **P10** ((6.81)): not sharp (`ε^α` where `ε` suffices), and the sum runs over `εℤ^d ∩ (U + ε□₀)` as in Lemma 6.9.
- **P11** ((6.61)): read as `O_{1+δ}(Cε)`; its `d = 2` rate needs P8. Not stated separately.
- **P12** ((6.64), (6.66), (6.68), (6.69)): the layer norms are normalized; the Lean
  form uses the plain norm with the power `r^{α∧1/2}`, equivalent since `cr ≤ |U \ U_r| ≤ Cr` for `r ≤ 1`.

Deviations of the statements:
- **D1**: Proposition 6.18 is stated for `α ∈ (0, 1]` with the power `r^{α∧1/2}` on the plain norm. For `α ≤ 1/2`, the book's
  range, it equals the print; the extension to `α ∈ (1/2, 1]` is used by 6.19 (P8). For `α > 1/2` the printed power
  `r^{α−1/2}` fails (`a = I`, `u` smooth with `∇u ≠ 0` on `∂U`).
- **D2**: `Y_{r,ε}` is explicit: `dirichletLayerY = R^{−(α∧1/2)}X_ε + 1 + Y²_{2r} + ε^{α∧(1/2−1/p)}Y¹_{2r}`, with layer norms over
  the open layer of width `2r` (it contains `U \ U_r`) and the normalized cube norms of Section 6.3.
- **D3**: the rate of P1 in the random form of 6.18.
- **D4**: no corrector choice in the almost sure clause of 6.18 (`u^ε` does not depend on `D`).
- **D5**: in 6.19, `α ∈ (0, 1]` and `p ∈ (2, ∞]` (for `α ≥ 1` the printed rates are those of `α = 1`; Theorem 6.17 uses `p = ∞`).
  For `α > 1`, `proposition619RandomGtOneAt_of_three_le` treats `d ≥ 3` by
  reduction to `α = 1` as in Theorem 6.11 (p. 264). The final
  `proposition_6_19_random_gt_one` in `Ch06/Sec04/RandomFormsAllDimensions.lean`
  includes the planar case and uses the norm (B.3) `sobolevNormWeak` from
  `Ch06/Sec04/AlphaGtOneSolution.lean`.
- **D6, D7**: the random variables of 6.19 and 6.17 are explicit: `boundaryLayerSolutionX = R(ε)^{1/2} Y_{3R(ε),ε}(α₁, p₁, γ₁) Z_ε`
  and `optimalErrorX = ε^α (1 + X_{ε,p}(U)) + boundaryLayerSolutionX`.
- **D8**: (6.60) without `w^ε`, and (6.59) for every weak gradient of `w^ε` in `U`.
- **D9**: every solution, in weak form; `ā` a hypothesis in the deterministic forms, `homogenizedMatrix P` in the random forms.
- **D10**: supremum-norm distances (factor `√d`).
- **D11**: one stochastic input for all `p > 2`, `ε` and layer widths `ρ ≥ R(ε)`, with one choice of correctors.
- **D12**: (6.62) is not stated (the book gives no proof, pp. 267–268).

The proof first establishes Proposition 6.18. The intermediate forms of
Proposition 6.19 and Theorem 6.17 assume the regularity estimate (6.78)
for the dual problem. The final proofs supply it through
`proposition_B_18_matrix` and `proposition_B_14_H2`.

- **Proposition 6.18** (`proposition_6_18`, `Ch06/Sec04/Proposition618.lean`, `Ch06/Sec04/LayerFacts.lean`, `Ch06/Sec04/LayerHolder.lean`): the book's
  route. `‖∇u^ε‖ ≤ ‖Dw‖_{L²(U\U_r)} + ‖∇u^ε − Dw‖_{L²(U)}`, the second term by Theorem 6.11; `Dw` the explicit gradient of the
  two-scale expansion; `‖∇u‖_{L²(U\U_r)}` by Lemma 6.14 (`q = 2`); the `∇φ` term by Jensen, Fubini and the printed Hölder
  at `q = (p+2)/2` with Lemma 6.14 with `(p, q)` (P3, E-d); the `φ^ε` term by (6.34) (P4, E-e); `R(ε)^{−(α∧1/2)}X_ε` (P1, E-c).
  The errata are marked in the docstrings and in DEVIATIONS.md. Lemma 6.14 is used up to the radius `5r`; for
  radii above `1` it is Hölder on the bounded layer. `p = ∞` is covered (`q = ∞`, trivial bound).
- **Theorem 6.17 with the regularity (6.78) as a hypothesis** (`theorem_6_17_of_dual_regularity`,
  `Ch06/Sec04/Theorem617.lean`): the book's route, with `v^ε` the boundary layer solution of Section 6.3. (6.59) from (6.56),
  `ρ_U^ε ≤ C` on bounded `U` and Proposition 6.19; (6.60) from the Poincaré inequality in `H¹₀(U)`, Proposition 6.19 and
  `‖w^ε − u‖_{L²(U)} ≤ C ε^α X_{ε,p}(U) ‖u‖` (the first estimate of Lemma 6.9, P10). `theorem_6_17_of_dual_regularity_convexOrC11` gives
  `theorem_6_17_statement` from `dual_regularity_convexOrC11_statement` (the dual regularity on bounded convex or `C^{1,1}`
  domains, `d ≥ 2`).
- **The embedding `H¹ ⊆ W^{3/4, p₁}` for the dual problem** (`exists_eLpNorm_add_sobolevSeminorm_le_dualProblem`,
  `AppB/FractionalEmbedding.lean`): for `g ∈ H¹(ℝ^d)` vanishing outside a ball, `‖g‖_{L^{p₁}} + [g]_{W^{3/4,p₁}} ≤ C ‖g‖_{H¹}`, from
  the general case `α < 1 − d(1/2 − 1/p)`, `p ≥ 2` (`exists_eLpNorm_add_sobolevSeminorm_le`): the translation estimate
  `‖g(·+h) − g‖_{L²} ≤ |h| ‖∇g‖_{L²}`, Sobolev (Theorem B.8, `k = 1`) on the ball, and Hölder interpolation in the `h` integral. With
  Propositions B.18 and B.14 it gives the regularity (6.78) of the dual problem (applied to `Ψ` and to each `∂_kΨ`).
- **Step 2 of Proposition 6.19** (`weighted_caccioppoli_shell`, `weighted_caccioppoli_interior`,
  `weighted_caccioppoli_rescaled`, `Ch06/Sec04/WeightedCaccioppoli.lean`; `eLpNorm_boundaryWeight_mul_le`,
  `Ch06/Sec04/Proposition619.lean`), as printed (pp. 272–273). For
  `r > 0`: the Caccioppoli inequality on `B_{r/2}(x) ⊆ B_r(x)` at centres `x ∈ U_{2r} \ U_{4r}` (`boundaryShell U (2r) (4r)`),
  and a covering of `U_{2r} \ U_{4r}` by balls `B_{r/2}(x)` with centres in `U_{2r} \ U_{4r}`, give
  `∫_{U_{2r} \ U_{4r}} |∇v|² dist(·, Uᶜ)² ≤ C ∫_{U_r \ U_{5r}} v²`. The covering takes one centre in each cube of the lattice
  of mesh `r/(2(d + 1))` that meets the shell; the balls `B_r(x)` then overlap at most `(4d + 5)^d` times (the overlap
  count is stated for the outer balls `B_r(x)`, which is what the sum of the right sides uses; the print states it for the
  shell). The sum over `r = 2^{-k} diam U ≥ ε/4` (each point in at most three shells `U_r \ U_{5r}`) gives
  `∫_{U_ε} |∇v|² ρ² ≤ C(d, Λ) ∫_U v²` with `C = 786432 Λ (4d + 5)^d`, and on `U \ U_ε`, `ρ = ε`, so the integral there is at most
  `ε² ∫_U |∇v|²`, which (6.52) bounds in the proof of Proposition 6.19. Form: `U` bounded and open, `d ≥ 1` (for
  `dist(x, Uᶜ) ≤ diam U`); the distance is that of the supremum norm and the balls are Euclidean; the Caccioppoli inequality
  is used at every `r > 0` (the print: `r ∈ [ε, 1]`, while its sum runs over `r ≥ ε/4`; the inequality does not depend on
  `r`).
- **Proposition 6.19 with the regularity (6.78) as a hypothesis** (`proposition_6_19_of_dual_regularity`,
  `Ch06/Sec04/Proposition619.lean`): `DualRegularity U Λ C₀` says that for every symmetric `ā` of ellipticity `[1, Λ]` the
  solution `ψ ∈ H¹₀(U)` of `−∇·ā∇ψ = h` has an extension `Ψ` with `‖Ψ‖_{W^{1+3/4, p₁}(ℝ^d)} ≤ C₀ ‖h‖_{L²(U)}`, `p₁ = 8d/(4d−1)`
  (the fix P8). It follows from (6.77) (Proposition B.18 after the change of variables `x ↦ ā^{-1/2}x`), the `H²` extension
  (B.14) and the embedding `H²(ℝ^d) ⊆ W^{1+3/4, p₁}(ℝ^d)`. The proof is the book's: duality with `h = v^ε`, (6.74)-(6.75),
  Proposition 6.18 for `ψ` at `r = 3R(ε)` (the global energy bound if `3R(ε) > 1`, P6), Lemma 6.13; then Step 2 and (6.52).
  `proposition_6_19_of_dual_regularity_convexOrC11` gives `proposition_6_19_statement` from
  `dual_regularity_convexOrC11_statement` (the dual regularity on bounded convex or `C^{1,1}` domains, `d ≥ 2`), with
  `isLipschitzDomain_of_isConvexOrC11Domain` for the domains.
- **Proposition 6.19 and Theorem 6.17 on bounded `C^{1,1}` domains** (`dualRegularity_c11`, `proposition_6_19_c11`,
  `theorem_6_17_c11`, `Ch06/Sec04/DualRegularityC11.lean`): (6.78) on a bounded `C^{1,1}` domain, `d ≥ 2`, by the book's route:
  (6.77) from Proposition B.18 (matrix form, `proposition_B_18_matrix_c11`), the extension of Proposition B.14
  (`proposition_B_14_H2_c11`) and the embedding `H¹ ⊆ W^{3/4, p₁}` applied to `Ψ` and to each `∂_kΨ`. The two results are
  `proposition_6_19_statement` and `theorem_6_17_statement` with `IsCkAlphaDomain 1 1 U` in place of `IsConvexOrC11Domain U`;
  the convex case needs Propositions B.18 and B.14 on convex domains.
- **Proposition 6.19 and Theorem 6.17 as stated** (`proposition_B_18_matrix`, `dualRegularity_convexOrC11`,
  `dual_regularity_convexOrC11`, `proposition_6_19`, `theorem_6_17`, `Ch06/Sec04/DualRegularityConvex.lean`): the same proof of
  (6.78) (p. 271) on bounded convex or `C^{1,1}` domains, with the full statements `proposition_B_18_matrix`
  (`proposition_B_18_matrix_of_kadlec` and `kadlecInequality_of_isSmoothConvexDomain`) and `proposition_B_14_H2`, gives
  `dual_regularity_convexOrC11_statement`; with `proposition_6_19_of_dual_regularity_convexOrC11` and
  `theorem_6_17_of_dual_regularity_convexOrC11` it gives `proposition_6_19_statement` and `theorem_6_17_statement`. Composition
  only, as printed. The random forms (`proposition_6_19_random_statement`, `theorem_6_17_random_statement`) follow from
  the stochastic input below for every `d ≥ 2`.
- **Proposition 6.18, the random form** (`Ch06/Sec04/RandomForms.lean`): the random form follows from the stochastic input
  of Section 6.4, `proposition618RandomAt_of_section64StochasticInputAt` (fixed `d ≥ 2`, `Λ`) and
  `proposition_6_18_random_of_stochastic_input`. (6.63) for `Y_{r,ε}` (p. 270) is bounded by the explicit
  majorant `layerYMajorant`: `R(ε)^{−(α∧1/2)}` times `dirichletTwoScaleMajorant` (the random variable of Theorem 6.11
  with `β = α ∧ 1/2` in Lemma 6.13, the print leaves it implicit), plus `1 + Y_q` and the layer norms of width `2r`. The
  rate is `dirichletLayerRate` (P1, D3). The input's real `X_ε`, `Y_ε` enter through their positive parts. The exponent
  `γ` of Lemma 6.14 is `layerGamma`, taken `≥ 0` as for Lemma 6.13. Both are recorded in DEVIATIONS.
- **Proposition 6.19, the random form** (`Ch06/Sec04/RandomFormsConvex.lean`): the random form follows from the stochastic
  input of Section 6.4, `proposition619RandomAt_of_section64StochasticInputAt` and
  `proposition_6_19_random_of_stochastic_input`. `boundaryLayerSolutionX = R(ε)^{1/2} Y_{3R(ε),ε}(α₁, p₁, γ₁) Z_ε` (D6) is
  a product of two `O_s` variables, bounded by `OsBound.mul` (p. 272): `Y` by the majorant of 6.18 at
  `α₁ = 3/4`, `p₁ = dualProblemExponent d` (P8), and `Z_ε` by Lemma 6.13. The `β` of Lemma 6.13 is
  `max(β − 1/2, b₀)` with `b₀ = 1/4 ∧ (1/2 + α − 1/p)/2` (`solutionBeta` (private), the print leaves it implicit).
  The exponent of the bound is half of the input's.
- **Theorem 6.17, the random form** (`Ch06/Sec04/RandomFormsConvex.lean`): the random form follows from the stochastic
  input of Section 6.4, `theorem617RandomAt_of_section64StochasticInputAt` and
  `theorem_6_17_random_of_stochastic_input`. `optimalErrorX = ε^α (1 + X_{ε,p}(U)) + boundaryLayerSolutionX` (D7,
  pp. 273–274) is bounded by the sum of `ε^α (1 + X₊)` and the majorant of Proposition 6.19 at `β = α`. The rate is
  `ε^α |log ε|^{1/2}` in `d = 2` and `ε^α` in `d ≥ 3`.
- The four statements are `∀ d Λ, 2 ≤ d → 1 ≤ Λ → <form> d Λ`, with the forms `section64StochasticInputAt`,
  `proposition618RandomAt`, `proposition619RandomAt` and `theorem617RandomAt` (`..._iff_forall`, `Iff.rfl`).
- **Sections 6.3 and 6.4, `d = 2`: the inputs of the random forms** (`theorem_4_1_oscillation_sqrtLog_statement`,
  `proposition_6_2_oscillation_sqrtLog_statement`, `Ch06/Sec04/PlanarRandomInputs.lean`): (4.7) of Theorem 4.1
  (p. 124) and (6.16) of Proposition 6.2 (p. 250), each stated as printed, with the factor
  `log^{1/2}(2 + (R + |x − y|)/r)` and `Λ ≥ 1`, `s ∈ (0, 2)`; (4.7) for `e ∈ B₁`, `2 ≤ r ≤ R`, (6.16) for `|e| = 1`,
  `1 ≤ r < R/√2` (the print quantifies only `x` in (6.16); `y` is quantified as in (4.7)). In `d = 2`, (6.25) of Remark 6.5
  ("By Theorem 4.1, Proposition 6.2 and Lemma A.4", p. 252) needs both: (4.7) between the Gaussian averages at
  `z/ε` (scale 1) and at `0` (scale `1/ε`) bounds `φ^ε` on each cube `z + 2ε□₀`, `z ∈ B₁`, by `O_s(C log^{1/2}(1/ε))`,
  and (6.16) does the same for `S^ε`. The sharp estimates `theorem_4_1_oscillation_sqrtLog`
  and `proposition_6_2_oscillation_sqrtLog` give the two planar inputs. Together with the stationary
  construction for `d ≥ 3`, these give `section_6_3_stochastic_input` and
  `section_6_4_stochastic_input` in `Ch06/Sec04/RandomFormsAllDimensions.lean`.
- **Section 6.4, `d = 2`: (4.6) and (6.15) at the lattice centres** (proved; used by the `d = 2` random forms,
  entry "The stochastic inputs of Sections 6.3 and 6.4 for `d = 2`" below;
  `theorem_4_1_oscillation_ball_latticeShift`, `proposition_6_2_planar_oscillation_latticeShift`,
  `osBound_corrector_ballOscillation_latticeShift`, `osBound_fluxCorrector_ballOscillation_latticeShift`,
  `Ch06/Sec04/PlanarCorrectorFields.lean`). Filled gap (no DEVIATIONS row): the
  per-cube bound behind (6.25) at `d = 2` (p. 252, "By Theorem 4.1, Proposition 6.2 and Lemma A.4", not spelled
  out) uses (4.6) and (6.15), which are printed at centre `0`, at the lattice centre `n` through the `ℤ²`-stationarity
  of the gradient: almost surely `φ_e(τ_n a) = φ_e(a)(· + n) − κ(a)`
  (`CorrectorRepresentation.corrector_ae_exists_potential_translate`, in `Ch03/Sec04/CorrectorPotentialTranslate.lean`)
  and `S_e(τ_n a) = S_e(a)(· + n) − O(a)` (`FluxCorrector.ae_potential_add_latticeShift`); the quantity
  `‖φ_e − (φ_e ∗ Φ_r)(n)‖_{L̲²(B_r(n))}` does not see the additive constant (`∫ Φ_r = 1`), so it is the quantity at `0`
  composed with the measure-preserving `τ_n` (Frobenius norm for `S_e`). The uses of (4.7) and (6.16) and the radii of the
  per-cube bound are recorded with that bound. `log_div_le_mul_abs_log`: `log(A/ε) ≤ (1 + log A / log 2)|log ε|` for
  `A ≥ 1`, `0 < ε ≤ 1/2`.
- **Section 6.4, `d = 2`: corrector fields from the random inputs** (from the two oscillation estimates,
  `PlanarCorrectorFields`, `exists_planarCorrectorFields`, `Ch06/Sec04/PlanarCorrectorFields.lean`):
  for `Λ ≥ 1`, given (4.7) with `log^{1/2}` and (6.16) (`theorem_4_1_oscillation_sqrtLog_statement`,
  `proposition_6_2_oscillation_sqrtLog_statement`, `Ch06/Sec04/PlanarRandomInputs.lean`), every law with
  `LawHypotheses` has one jointly measurable choice of `φ_{e_k}`, `∇φ_{e_k}`, `S_{e_k}`, `∇S_{e_k}` at `d = 2`, almost
  surely `CorrectorData a ā`, with (3.87), (4.6) and (6.15) at the lattice centres (entry above), (4.7) and (6.16);
  `δ(Λ)` from (3.87), `C(s, Λ)` for `s ∈ (0, 2)`. For `Λ > 1`, `φ_{e_k}` is twice the jointly measurable potential
  (`exists_continuousPotentials`) of the linearized data at `e_k / 2` and `S_{e_k}` is the skew part of a flux corrector
  of the coordinate corrector; for `Λ = 1` all fields vanish.
- **Remark 6.5, (6.25) for `d = 2`** (proved from (4.7) with `log^{1/2}` and (6.16); `twoScaleXOn_stochastic_bound_two`,
  `PlanarCorrectorFields.ae_twoScaleXOn_le`, `exists_osBound_planarCubeBounds`, `exists_osBound_planarTwoScaleBound`,
  `Ch06/Sec04/PlanarTwoScaleX.lean`): (6.25) at `d = 2` is proved from (4.7)-sqrtLog and (6.16)
  (`theorem_4_1_oscillation_sqrtLog_statement`, `proposition_6_2_oscillation_sqrtLog_statement`, the hypotheses `h47`,
  `h616`). Theorem 4.1 supplies `h47` via `theorem_4_1_oscillation_sqrtLog`. The second input is `proposition_6_2_oscillation_sqrtLog`.
  For `Λ ≥ 1` there is `δ > 0` (unused at `d = 2`) such that for every `s ∈ (0, 2)` and bounded `U` there is
  `C(p)`, chosen before the law, with `X_{ε,p}(U) ≤ O_s(C(p)|log ε|^{1/2})` (`twoScaleXOn`, (6.23);
  `twoScaleIntegrabilityExponent 2 s δ = s`, `correctorSizeFactor 2 ε = |log ε|^{1/2}`) for every `p > 2` and
  `ε ∈ (0, 1/2]`, with one choice of correctors and flux correctors for every `p` and `ε`: the form of
  `twoScaleXOn_stochastic_bound` (`d ≥ 3`, entry below). Route of that entry with new per-cube bounds: `εn + 2ε□₀`
  rescales to `n + 2□₀ ⊆ B_2(n)` (`cubeMeanL2_sub_le_ball`, factor `π`); the per-cube majorants `corrCubeBound` ((4.6)
  at `n` and (4.7)) and `fluxEntryBound` ((6.15) at `n` and (6.16) twice); Lemma A.4 on the lattice box
  `|n_i| ≤ ⌈R₀/ε⌉ + 1` (`osBound_weighted_lq_finset_sum`); (6.25) at `max s 1`, then `OsBound.mono_exponent`. Filled gap
  (no DEVIATIONS row), marked on `exists_osBound_planarCubeBounds`: the per-cube
  bound behind (6.25) at `d = 2` (p. 252, "By Theorem 4.1, Proposition 6.2 and Lemma A.4", not spelled out).
  (4.6) and (6.15) are printed at centre `0` and are used at the lattice centre `n` through the `ℤ²`-stationarity of the
  gradient (the quantity does not see the additive constant; entry "Section 6.4, `d = 2`: (4.6) and (6.15) at the
  lattice centres" above). (4.7) is used once, at `(n, 2) ↔ (0, 1/ε)`. (6.16) is used twice at `r = 1`,
  `(n, 1) ↔ (n, 2)` and `(n, 1) ↔ (0, 1/ε)`, because the single use `(n, 2) ↔ (0, 1/ε)` needs `ε < 1/(2√2)` (printed
  range `r < R/√2`). Every use is inside the printed ranges; the factor `log^{1/2}` by `sqrt_log_le_mul_sqrt_abs_log`.
  Wider than the print, in the stronger direction (no DEVIATIONS row): every bounded `U` (the print:
  `B₁`; at `U = B₁` the constant is `C(s, p, Λ)`, as printed; in general `C` depends on `U` through a coordinate bound
  `R₀`, as the print's `C(s, α, p, U, d, Λ)` of Theorem 6.11, where `X_{ε,p}` is used on `U`) and `Λ ≥ 1` (the print:
  `Λ > 1`).
- **The layer norms of (6.46)-(6.47) and of (6.63), `d = 2`** (proved for the fields `PlanarCorrectorFields`, which
  exist given (4.7) with `log^{1/2}` and (6.16), `exists_planarCorrectorFields`; `Ch06/Sec04/PlanarLayerBounds.lean`):
  for `F : PlanarCorrectorFields P δ s C`, almost surely for every `p > 2`, `ε ∈ (0, 1/2]` and `ρ` at once, the
  layer norms of width `ρ` (`layerCorrectorX`), `X¹_ε` and the flux layer norm are at most the layer sums
  `layerMajorant` of the per-cube majorants `corrCubeBound`, `fluxCubeBound` of the (6.25) entry above, and
  `layerCorrectorGradX`, `X²_ε` at most those of `gradFieldCubeBound F.Dφ`
  (`PlanarCorrectorFields.ae_layerCorrectorX_le`, `ae_boundaryLayerCorrectorX_le`, `ae_boundaryLayerFluxX_le`,
  `ae_layerCorrectorGradX_le`, `ae_boundaryLayerCorrectorGradX_le`); for `ρ ≥ R(ε) = ε|log ε|^{1/2}` the first are
  `O_s(K|log ε|^{1/2})` (`exists_osBound_planarLayerMajorants`) and the gradient ones `O_{2+δ}(K)`, `K` uniform in `s`
  (`exists_osBound_planarLayerGradMajorant`), `K` chosen before the law. Route of (6.47), "By Theorem 4.1, (3.87) and
  Lemma A.4" (p. 261), and of the layer norms of (6.63) (p. 270): the `d ≥ 3` route of the entry
  "The layer norms of (6.46)-(6.47) and of (6.63), `d ≥ 3`" below, with the per-cube bounds
  `exists_osBound_planarCubeBounds` on the lattice box and `exists_osBound_layerMajorant_linear` (`ε ≤ 2ρ`), and for the
  gradients `exists_osBound_layerGradFieldMajorant` with `G = Dφ`. No new step; the per-cube bound is the
  Filled gap of the (6.25) entry above.
- **The stochastic inputs of Sections 6.3 and 6.4 for `d = 2`, and the random forms at `d = 2`** (proved from
  (4.7) with `log^{1/2}` and (6.16); `section64StochasticInputAt_two_of`, `section63StochasticInputAt_two_of`,
  `Ch06/Sec04/Section64InputTwo.lean`): for `Λ ≥ 1`,
  `section64StochasticInputAt 2 Λ` and `section63StochasticInputAt 2 Λ` are proved from
  `theorem_4_1_oscillation_sqrtLog_statement` and `proposition_6_2_oscillation_sqrtLog_statement` (the hypotheses
  `h47`, `h616`). Theorem 4.1 supplies the first by `theorem_4_1_oscillation_sqrtLog`. The second input is `proposition_6_2_oscillation_sqrtLog`.
  Route of the two `d ≥ 3` entries below, with the planar corrector fields of
  `exists_planarCorrectorFields` (entry "Section 6.4, `d = 2`: corrector fields from the random inputs" above;
  the zero fields for `Λ = 1`, no separate case): `δ` is the exponent of (3.87), chosen before `s`; for
  `s ∈ (0, 2)` the fields are taken at `s₁ = max s 1`; the majorants of `X_{ε,p}(U)` ((6.25),
  `exists_osBound_planarTwoScaleBound`), of `X¹_ε` and of the flux layer norm (Section 6.3) or of the layer
  norm of width `ρ` of `φ^ε` (Section 6.4) (`exists_osBound_planarLayerMajorants`) are `O_{s₁}(K|log ε|^{1/2})`,
  added by `osBound_add`, and `OsBound.mono_exponent` returns to `s` (the factor `(2e − 1)^{1/s}` enters the
  constant); the majorants of `X²_ε` and (Section 6.4) of the layer norm of width `ρ` of `(∇φ)(·/ε)`
  (`exists_osBound_planarLayerGradMajorant`) are `O_{2+δ}(K)`, with no logarithm; at `d = 2`,
  `twoScaleIntegrabilityExponent 2 s δ = s` and `correctorSizeFactor 2 ε = |log ε|^{1/2}`. `δ` and the
  constants are chosen before the law (for Section 6.4, for each `p`); the fields are chosen for each law. One
  almost sure event for every `p`, `ε`, `ρ`. No new step; the per-cube bound is the Filled gap of the (6.25)
  entry above. With the implications of Sections 6.3 and 6.4: `lemma_6_13_random_d2_of`,
  `theorem_6_11_random_d2_of`, `theorem_6_15_random_d2_of`, `theorem_6_17_random_d2_of`,
  `proposition_6_19_random_d2_of` (`lemma613RandomAt 2 Λ`, `theorem611RandomAt 2 Λ`, `theorem615RandomAt 2 Λ`,
  `theorem617RandomAt 2 Λ`, `proposition619RandomAt 2 Λ` for `Λ ≥ 1`, from the two inputs); Proposition 6.18 at
  `d = 2` is `proposition618RandomAt_of_section64StochasticInputAt` applied to
  `section64StochasticInputAt_two_of` (no separate theorem), with the rate `dirichletLayerRate` of its ROADMAP
  row.
- **Corrector data for the random forms of Sections 6.3 and 6.4, `d ≥ 3`** (proved;
  `StationaryCorrectorFields`, `exists_stationaryCorrectorFields`, `Ch06/Sec04/RandomCorrectorData.lean`): for every law with
  `LawHypotheses`, one choice of `ℤ^d`-stationary fields `φ_{e_k}`, `∇φ_{e_k}`, `S_{e_k}` (Definition 3.14) whose linear
  combinations `φ_e = ∑ₖ eₖ φ_{e_k}`, `S_e = ∑ₖ eₖ S_{e_k}` are `CorrectorData a ā` almost surely (Lemma 6.1, as in
  `ae_nonempty_correctorData`), with `‖φ_{e_k}‖_{L²(□₀)}`, `‖∇φ_{e_k}‖_{L²(□₀)}`, `‖S_{e_k}‖_{L²(□₀)} ≤ O_{2+δ}(C)`, `δ, C`
  depending on `(d, Λ)`, and the same bounds on every unit lattice cell by stationarity
  (`StationaryCorrectorFields.osBound_φ_latticeCell` and the like). `φ_{e_k}` is twice the stationary potential of (4.5)
  (`theorem_4_1_stationaryCorrector`) for the linearized data at the slope `e_k/2` (the theorem takes `|e| < 1`), whose
  gradient is half that of the coordinate corrector; `S_{e_k}` is the skew part of the stationary flux corrector of (6.14)
  (`proposition_6_2_stationary`): same gradient, no larger cell norm; the gradient bound is (3.87) on unit lattice cells
  (`exists_corrector_grad_lattice_cell_tail`, from the filled step "(3.87) on every ball of radius `ρ ≥ 1`", Section 4.6
  below). At `Λ = 1`, `ā = 1` and all fields vanish. The random forms for `d ≥ 3` are assembled
  from these fields in the two stochastic-input entries below.
- **Remark 6.5, (6.25) for `d ≥ 3`** (proved; `twoScaleXOn_stochastic_bound`,
  `StationaryCorrectorFields.ae_twoScaleXOn_le`, `StationaryCorrectorFields.osBound_twoScaleBound`,
  `Ch06/Sec04/RandomTwoScaleX.lean`): for `d ≥ 3`, `Λ ≥ 1` there is `δ(d, Λ) > 0` such that for every bounded `U` and
  `p > 2`, `X_{ε,p}(U) ≤ O_{2+δ}(C)` (`twoScaleXOn`, (6.23)), with one choice of correctors and flux correctors
  (`StationaryCorrectorFields`) for every `ε ∈ (0, 1/2]` and `p`, in the form of the conjunct
  `twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X p ε a)` of `section_6_4_stochastic_input_statement` and
  `section_6_3_stochastic_input_statement`. The proof is the printed one ("by Theorem 4.1, Proposition 6.2 and
  Lemma A.4"): the cube `εn + 2ε□₀` is covered by the `3^d` unit cells around `n` (`eLpNorm_rescaled_cube_le`), the
  constant `(φ_e ∗ Φ_{1/ε})(0)` of (6.17) is bounded by the Gaussian cell weights (`lintegral_heatKernel_mul_enorm_le`),
  the unit-cell bounds of `StationaryCorrectorFields` are summed by Lemma A.4 on `ℤ^d` (`osBound_tsum_countable`,
  `summable_and_osBound_heatCellSum`) and on the at most `(2R₀ + 5)^d ε^{-d}` lattice points of (6.23) after
  `OsBound.rpow` with `q = 2p/(p − 2)`. The random variable is the explicit majorant `twoScaleBound` (no supremum over
  `e`); `d = 2` is not covered.
- **The layer norms of (6.46)-(6.47) and of (6.63), `d ≥ 3`** (proved;
  `Ch06/Sec04/RandomLayerBounds.lean`): for `R : StationaryCorrectorFields P δ C`, explicit measurable majorants of
  `X¹_ε` (`boundaryLayerCorrectorX`), `X²_ε` (`boundaryLayerCorrectorGradX`), the flux layer norm of the Neumann case
  (`boundaryLayerFluxX`) and the layer norms of every width `ρ ≥ R(ε)` (`layerCorrectorX`, `layerCorrectorGradX`), almost
  surely for every `p > 2`, `ε ∈ (0, 1/2]`, `ρ` at once and for every corrector data with the linear form of
  `R.ae_correctorData` (`StationaryCorrectorFields.ae_boundaryLayerCorrectorX_le` and the like), each `O_{2+δ}(C_p)`
  (`StationaryCorrectorFields.exists_osBound_boundaryLayerCorrMajorant` and the like). Route of (6.47), "By Theorem 4.1,
  (3.87) and Lemma A.4" (p. 261): per cube `z + 2ε□₀` the unit-cell norms of (4.5), (3.87), (6.14) over the `3^d`
  cells, plus the heat term of `(φ ∗ Φ_{1/ε})(0)` (`Ch06/Sec04/RandomLatticeSums.lean`; the cube rescaling and the
  lattice norm over finitely many points are those of the (6.25) entry above); the normalization `R(ε)^{-1}`
  (resp. `ρ^{-1}`) by the layer count `latticeCount_cubeThickening_boundaryLayer_le` (widths `ρ + ε ≤ r₀`) and the count of
  `U + □₀` (larger widths); Lemma A.4 for the sums (`osBound_weighted_lq_finset_sum`). The flux layer norm has no printed
  proof (Exercise 6.16); it follows the same route with the cell bounds of (6.14). The constants depend on `d, Λ, U, p`
  only and are chosen before the law: `exists_osBound_layerMajorant_uniform`,
  `StationaryCorrectorFields.exists_osBound_layerCorrMajorant_uniform`,
  `StationaryCorrectorFields.exists_osBound_layerGradMajorant_uniform` (the forms with the constant after the law are
  their corollaries).
  The layer count and Lemma A.4 for the layer sums hold for `ε ≤ 2ρ` (`exists_layerWeight_le_two_mul`,
  `exists_osBound_layerMajorant_linear`; `ε ≤ 2R(ε)` by `le_two_mul_boundaryLayerWidth`), and the layer norms of the
  gradients are bounded for a stationary gradient field (`gradFieldCubeBound`, `osBound_gradFieldCubeBound`,
  `ae_layerCorrectorGradX_le_gradField`, `exists_osBound_layerGradFieldMajorant`, `d ≥ 2`, `ρ ≥ R(ε)`); the
  `StationaryCorrectorFields` gradient lemmas (`d ≥ 3`) are their corollaries (R3gen).
- **The stochastic input of Section 6.3 for `d ≥ 3`, and the random forms of Lemma 6.13, Theorems 6.11 and 6.15 for
  `d ≥ 3`** (proved; `Ch06/Sec04/Section63InputThreeLe.lean`): `section63StochasticInputAt_of_three_le` proves
  `section63StochasticInputAt d Λ` for `d ≥ 3`, `Λ ≥ 1`, with `δ` and the correctors of
  `exists_stationaryCorrectorFields`. `X_ε` is the sum of the majorants of `X_{ε,p}(U)` (`twoScaleBound`, (6.25)), of
  `X¹_ε` and of the flux layer norm (`3^{1/q}` times the layer majorants of width `3R(ε)`, (6.46)-(6.47)), and `Y_ε` the
  majorant of `X²_ε`; all are `O_{2+δ}` (for `d ≠ 2`, `twoScaleIntegrabilityExponent d s δ = 2 + δ` and
  `correctorSizeFactor d ε = 1`) and are added by the triangle inequality for `O_s`, `s ≥ 1`; one almost sure event for
  every `ε`, with the corrector data of `R.ae_correctorData`. No new mathematics: the route is the printed one of the two
  entries above. With the implications of Section 6.3: `lemma613RandomAt_of_three_le`, `theorem611RandomAt_of_three_le`,
  `theorem615RandomAt_of_three_le` (`lemma613RandomAt d Λ`, `theorem611RandomAt d Λ`, `theorem615RandomAt d Λ` for
  `d ≥ 3`, `Λ ≥ 1`). The planar case uses `section63StochasticInputAt_two_of`.
  The assembly in `Ch06/Sec04/RandomFormsAllDimensions.lean` supplies the planar
  estimates and gives `section_6_3_stochastic_input` for all `d ≥ 2`.
- **The stochastic input of Section 6.4 for `d ≥ 3`, and the random forms of Propositions 6.18, 6.19 and Theorem 6.17
  for `d ≥ 3`** (proved; `Ch06/Sec04/Section64InputThreeLe.lean`): `section64StochasticInputAt_of_three_le` proves
  `section64StochasticInputAt d Λ` for `d ≥ 3`, `Λ ≥ 1`, with the same `δ` and correctors. For every `p > 2`,
  `X_{p,ε,ρ}` is the sum of the majorants of `X_{ε,p}(U)`, of `X¹_ε` (width `3R(ε)`) and of the layer norm of width `ρ` of
  `φ^ε`, and `Y_{p,ε,ρ}` the sum of the majorants of `X²_ε` and of the layer norm of width `ρ` of `(∇φ)(·/ε)`; both
  widths are at least `R(ε) = ε`, so the constants of
  `StationaryCorrectorFields.exists_osBound_layerCorrMajorant_uniform` and
  `StationaryCorrectorFields.exists_osBound_layerGradMajorant_uniform` serve for both, and `C p` is chosen for each `p` before the law. One almost
  sure event for every `p`, `ε`, `ρ`. With the implications of Section 6.4: `proposition618RandomAt_of_three_le`,
  `proposition619RandomAt_of_three_le`, `theorem617RandomAt_of_three_le` (`d ≥ 3`, `Λ ≥ 1`).
  The planar result `section64StochasticInputAt_two_of` enters
  `section_6_4_stochastic_input` and the three random statements for all `d ≥ 2`.
- **Bounded convex open sets are Lipschitz domains** (`isLipschitzDomain_of_convex`, `AppB/ConvexLipschitz.lean`), used
  through the hypothesis `IsConvexOrC11Domain` of Theorem 6.17 and Proposition 6.19: near a boundary point `x`, in coordinates
  where `x₀ − x` is vertical for a fixed `x₀ ∈ U`, the boundary is the graph of the infimum of the vertical slices of `U`,
  which is Lipschitz by convexity and a ball around `x₀` in `U`.
- **`C^{1,α}` domains are Lipschitz domains** (`isLipschitzDomain_of_isCkAlphaDomain_one`, `AppB/C11Lipschitz.lean`): each chart
  is restricted to a ball of horizontal coordinates on which the derivative of the graph is bounded (mean value inequality); with
  the convex case, `isLipschitzDomain_of_isConvexOrC11Domain`.
- **L-H01: `H¹₀` from the zero extension** (`AppB/LipschitzDirichlet.lean`): on a bounded Lipschitz domain `U`, if the
  zero extension `1_U u` has the weak gradient `1_U g` in `ℝ^d` (`VanishesOnFrontierWithin univ U u g`), or in an open
  `V ⊇ Ū` (`VanishesOnFrontierWithin V U u g`, as in Theorem 3.26 with `V = B_R`, `R` large), then `u ∈ H¹₀(U)`
  (`H01_of_isLipschitzDomain`, `H01_of_vanishesOnFrontierWithin`; for `C^{1,γ}` domains
  `H01_of_isCkAlphaDomain`, `H01_of_isCkAlphaDomain_of_vanishesOnFrontierWithin`). Proof: a partition of unity on
  chart balls, each chart piece translated into `U` along the chart direction, with the `L²` continuity of
  translations; the remainder vanishes off a compact subset of `U`. With it: uniqueness for the Dirichlet problem
  (`ae_eq_zero_of_H01_of_hasWeakDivergence`, `ae_eq_zero_of_vanishesOnFrontierWithin`) and the weak maximum
  principle (`ae_le_of_H01_posPart`, `ae_le_of_vanishesOnFrontierWithin_posPart`), standard facts used by (3.114) at
  large scales. Status: filled gap L-H01.

## Section 3.3, (3.38)–(3.39), and Section 4.1, (4.8): the class A₁ and the energy J₁

- Lean: `ae_exists_harmonicA1_correctedAffine` (corrected affine functions belong to `A₁`),
  `ae_eq_zero_of_correctedAffineGrad_ae_eq_zero` (their gradients are linearly independent),
  `ae_gradients_harmonicA1` (`dim A₁ = d + 1`), `ae_J1Heat_eq_half_dot_inv` (`J₁ = ½ b·M⁻¹ b`),
  `J1Heat_bounds`, `aestronglyMeasurable_J1Heat`; `Ch03/Sec03/`, `Ch04/Sec01/`.
- The classification of `A₁` (Theorem 3.8 for `k = 1`) is `firstOrderLiouvilleStatement`, proved
  as `firstOrderLiouville`; the results that use it take it as the hypothesis `hL`. It is derived
  by the first-order route instead of the higher-order regularity theory of the book:
  `firstOrderLiouville_of_harmonicApproximation` proves it from two deterministic estimates on the
  ellipsoids `E_R = M B_R`, `M Mᵀ = ½(ā + āᵀ)`, with `ā` the homogenized matrix of the
  high-contrast theorem: the harmonic approximation on nearly full ellipsoids
  (`harmonicApproximationStatement`) and the decay `(t/b)²` of the part of degree at least two of
  harmonic functions (`harmonicExpansionStatement`). These give one step of the excess decay with
  the sharp factor `¼ (1 + C R^{-ν})` (`quarterExcessStepStatement`), and the iteration of this step
  classifies the subquadratic solutions. By the change of variables `x = M y` the second estimate
  reduces to square-integrable weakly harmonic functions on balls
  (`harmonicExpansionBallStatement`), proved as `harmonicExpansionBall` with the elliptic regularity
  library: Weyl's lemma, the Almgren frequency of the first-order Taylor remainder is at least two,
  so its sphere and ball means decay like `(t/r)⁴`, and it is orthogonal on balls to affine
  functions. Hence `firstOrderLiouville_of_harmonicApproximation_only` derives the classification
  from the approximation (2).
- The approximation (2) is proved as `harmonicApproximation`, with `ν = μ/(d + 2)`, by a route
  different from the comparison with a Dirichlet problem in the book. In the coordinates
  `y = M⁻¹x`, with `η = R^{-ν}`, the residual `u = v ∘ M` satisfies `|∫ u Δχ| ≤ ε ‖Δχ‖_{L²}` for
  tests `χ` in `B_{(1-2η)R}` (`exists_harmonic_ball_sq_le`). The test is smoothed with a round
  kernel at scale `ℓ = η²R`. The smoothed test `ψ` is paired with `v` by the tensor identity
  `∫ v ∑ᵢⱼ (ā eᵢ)ⱼ ∂ⱼ∂ᵢψ = ∑ᵢⱼₖ ∫ σᵢⱼₖ ∂ₖv ∂ⱼ∂ᵢψ + ∑ᵢⱼ ∫ φᵢ (a∇v)ⱼ ∂ⱼ∂ᵢψ`
  (`integral_mul_secondOrder_eq_tensor`), for the correctors recentred at their means on
  `B_{LR} ⊇ E_R`, together with the Caccioppoli inequality. The remainder is bounded by the
  mollification estimate `‖f - ρ_ℓ * f‖_{L²} ≤ ℓ ‖∇f‖_{L²}` and `‖∇²χ‖_{L²} = ‖Δχ‖_{L²}`. The orthogonal
  projection of `u` onto the closure of `{Δχ}` in `L²(B_{(1-2η)R})` has norm at most `ε`. The
  remainder is very weakly harmonic, and Weyl's lemma for very weak harmonic functions (the
  argument of the elliptic regularity library with locally integrable data) gives the smooth
  harmonic approximant (`exists_harmonic_sub_sq_le_of_laplacian_pairing`). The skew symmetry of
  `σᵢ` removes the third derivatives of the test.
- `J₁ = ½‖-V*p + U*q‖²` is stated in coordinates: `M` is the Gram matrix of the corrector columns
  `eᵢ + ∇φ_{eᵢ}` for the inner product `∫ Φ_{z,r} v·a w` and `b` the load `∫ Φ_{z,r}(-p·a Wᵢ + q·Wᵢ)`.
- The bound `0 ≤ J₁ ≤ Λ|p|² + |q|²` holds for every coefficient field, and so does the sharper
  `J₁ ≤ ½(√Λ |p| + |q|)²` (`J1Heat_le_half_sq`). The measurability of
  `a ↦ J₁(Φ_{z,r}, p, q)` is almost everywhere strong measurability for every finite law, proved
  through analytic sets: the strict upper level sets of `J₁` are projections of Borel sets.
- Lemma 6.1, (6.5)–(6.6). The heat-selected potential is skew up to a spatially constant
  matrix (`FluxCorrector.ae_add_transpose_eq_const`). The representative `FluxCorrector.skew`
  is pointwise skew and keeps the original gradient and heat selection. For `d ≥ 2` and `Λ > 1`,
  `FluxCorrector.ae_hasWeakDivergence_homogenized_all_slopes` gives the row divergence
  `(a(e + ∇φ_e))_j - (ā e)_j` for every fixed slope and the supplied correctors, with all
  rows on one almost-sure event. Here `ā` is the homogenized matrix of any supplied
  `HomogenizationData`. The route is Step 4 of the printed proof (p. 249): the
  solenoidal term vanishes by the trace identity of the truncations of (6.7)
  (`tendsto_integral_mul_heatConv_succ_of_isHeatSelectedFluxGradient`), and the large-time
  endpoint vanishes since `g_e = a(e + ∇φ_e) − ā e` has zero mean: tested against `ψ`,
  `∫ g_e (Φ(n+1) * ψ)` tends to `0` in `L¹(P)` by the decay of the Gaussian averages of `g_e`
  (Theorem 4.1, (4.3), `exists_corrector_flux_gaussian_average_bound_homogenized`)
  (`FluxCorrector.ae_trace_identity_of_test`). Filled gap: the almost sure statement for all
  tests at once, from a countable family of bumps and the Lebesgue differentiation theorem
  (`ae_eq_zero_of_integral_bumpTest_mul_eq_zero`). The identity also applies to the skew
  representative.

- Sign in (6.10). With the ordering of (6.7), the weak Poisson equation is
  `−ΔSᵢⱼ = ∂ᵢgⱼ − ∂ⱼgᵢ`. Indeed, applying `−Δ` to the heat convolution and using
  `ΔΦₜ = ∂ₜΦₜ` gives the small-time endpoint with positive sign. The large-time
  derivative endpoint vanishes under the decay used for the centered flux. Taking the
  divergence in the second index then gives
  `−Δ∑ⱼ ∂ⱼSᵢⱼ = −Δgᵢ`, since `∇·g = 0`, in agreement
  with the row divergence in (6.6). The opposite sign printed in (6.5) and (6.10)
  would reverse this identity. The integral weak form is
  `∫ ∇Sᵢⱼ · ∇ψ = ∫ (gᵢ ∂ⱼψ − gⱼ ∂ᵢψ)`.
- `integral_dot_heatSelectedGradient_gradient` gives the deterministic identity.
  For `d ≥ 2` and `Λ > 1`, `FluxCorrector.ae_weakPoisson_all_slopes` applies it to the
  heat-selected gradient of the given flux corrector under the law hypotheses. For each fixed
  slope and given correctors, one almost-sure event contains all coordinate pairs and compact
  smooth tests.
- Lemma 6.1, (6.8). For `d ≥ 2` and `Λ > 1`,
  `QSH.exists_fluxCorrector_gradient_unitBall_tail` gives a nonnegative majorant with
  a stretched-exponential exponent `2 + δ` and scale depending only on `d, Λ`. The law
  determines the majorant before the unit slope and the given first-order and flux
  correctors. For each such choice, one almost-sure event bounds the normalized
  unit-ball `L²` norm of every entry gradient of the given flux corrector. The proof
  follows Step 1 as printed (pp. 246–247): the heat formula (6.7) is split at `t = 1`
  only. The times `t < 1` are bounded by the local flux bound. The times `t ≥ 1` are bounded
  by `∫_{t>1} |∂ᵢ∂ⱼΦ_t * g_k| dt ≤ O_{2+δ}(C)`, from the `O_{2+δ}` branch of (6.11) and
  Lemma A.4 in time (`exists_osBound_eLpNorm_heatHessian_largeTime`), then Lemma A.4 over
  `B₁` for the square. The majorant precedes the slope and the correctors: it is built from
  the correctors of the basis slopes, and for a unit slope `e` the flux `a(e + ∇φ_e)` is
  almost surely the combination `Σ_m e_m a(e_m + ∇φ_{e_m})`, by the uniqueness of the
  corrector gradient (`Corrector.ae_grad_eq`) (filled gap, forced by the order of the
  quantifiers in the statement). Assembly:
  `exists_fluxCorrector_gradient_component_bound_largeTime`.
  In the near part of Step 2 (pp. 247–249), the small-time window
  `∫_{ε₁}^{ε₂} ∂ᵢ∂ⱼΦ_t * (1_{B2} g) dt` is `∂ᵢ∂ⱼG * (Φ_{ε₂} − Φ_{ε₁}) * (1_{B2} g)`; it is
  bounded in `L²` by Plancherel's formula, as in (6.12), since the Fourier multiplier
  `ξᵢξⱼ/|ξ|²` of `∂ᵢ∂ⱼG` is bounded by one (`integral_heatHessianWindow_sq_le_of_smooth`,
  `Ch06/Sec01/HeatHessianSmoothL2.lean`, for smooth compactly supported inputs, then
  `eLpNorm_heatHessianWindow_le` in `Ch06/Sec01/HeatHessianCauchy.lean` by density), and
  `‖Φ_{ε₂} * f − Φ_{ε₁} * f‖₂ ≤ 2‖f‖₂` bounds the second term
  (`exists_eLpNorm_heatHessianWindow_smallTime_ball_le`,
  `Ch06/Sec01/HeatFormulaSmallTimeBound.lean`). The bound is on all of `ℝ^d`, without the
  `B3` localization and its residual `R`: difference of form (the print's own proof of (6.12) uses the multiplier on `ℝ^d`, and
  nothing after Step 2 uses `R` or `B3`).
- Lemma 6.1, (6.9). For `d ≥ 2`, `Λ > 1`, and `0 < s < 2`,
  `QSH.exists_fluxCorrector_gradient_gaussian_decay` bounds the Euclidean norm of the
  radius-`r` Gaussian convolution of each entry gradient by `O_s(C r^{-d/2})`. The
  constant depends on `d, Λ, s` and precedes the law and the actual unit-slope and
  flux correctors. For each fixed center and `r ≥ 1`, the vector Gaussian pairing
  is integrable almost surely. Uniform polynomial ball bounds
  (`exists_corrector_flux_pairing_radius`, filled gap: from (3.85) by the duality (0.31), Lemma 3.17 at
  `s = 1`) justify passing the Gaussian through
  the local `L²` limit. The shifted Hessian integrals are bounded by (6.11) integrated in `t`
  (`exists_corrector_flux_integrated_heatHessian_bound`), as in Step 3 (p. 249).
- Lemma 6.1, (6.11). For `d ≥ 2`, `Λ > 1` and `0 < s < 2`,
  `exists_corrector_flux_heatHessian_vector_bounds` gives both stochastic
  estimates for the gradient of a coordinate derivative of a heat-smoothed
  component of the given centered flux. For every prescribed center and
  time `t ≥ 1`, the estimates are `O_s(C₁ t^(-1-d/4))` and
  `O_{2+δ}(C₂ t^(-5/4))`. The exponent improvement `δ` precedes `s`, and the
  constants precede the law and the unit slope. Each spatial Hessian integrand is
  almost surely integrable.
  The `O_s` branch is Theorem 4.24 at `α = m = d` for every `t ≥ 1`, as printed
  (`exists_corrector_flux_heatHessian_bound_of_one_le'`, the filled gap
  `exists_corrector_flux_heatHessian_bound_of_rate` at `m = d`, `β = d/2`).
  The `O_{2+δ}` branch: (6.11), O_{2+δ} branch: Theorem 4.24 at α = 1 (d ⩾ 3,
  `negativeSobolevCorrectorBelow_holds`) and at α = 3/4 (d = 2, `negativeSobolevCorrectorFracBelow_holds`);
  the print does not name α; both give O_{2+δ}(C t^{−1−α/2}) ⩽ O_{2+δ}(C t^{−1−1/4}) for t ⩾ 1, so
  (6.11) holds as printed (α = 1/2, the natural reading, is the order excluded at p = 2 by D6-frac).
  Filled gap (4.126) → (6.11) as for the `O_s` branch
  (`exists_corrector_flux_heatHessian_bound_of_rate`, `m = 1`); for `d = 2` through
  `negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall`
  (`Ch06/Sec01/NegativeSobolevBallComparison.lean`). Then the coordinates are summed
  (`exists_corrector_flux_strong_heatHessian_bound`, `Ch06/Sec01/CorrectorFluxStrongHeatHessian.lean`).
- Lemma 6.1 at unit ellipticity. For `d ≥ 2` and `Λ = 1`, each coefficient is
  the identity and the gradients of the supplied first-order and heat-selected flux
  correctors vanish almost everywhere. The normalized unit-ball bound (6.8) and
  Gaussian bound (6.9) carry spatial integrability witnesses for the actual entry
  gradients. The Gaussian bound holds for every `s > 0` at each prescribed center
  and radius `r ≥ 1`. The variational limit identifies the homogenized matrix of
  any supplied `HomogenizationData` with the identity.
  `FluxCorrector.ae_hasWeakDivergence_homogenized_of_unit_ellipticity` gives the
  original row divergence (6.6), and `FluxCorrector.ae_weakPoisson_of_unit_ellipticity`
  gives the corrected weak identity (6.10). The centered flux vanishes, so
  `exists_corrector_flux_heatHessian_vector_bounds_of_unit_ellipticity` gives both
  vector bounds in (6.11) for any positive exponents and each time `t ≥ 1`.
- Lemma 6.1, assembly. `lemma_6_1` (`Ch06/Sec01/Lemma61.lean`) states the lemma for `d ≥ 2`
  and every `Λ ≥ 1` as one conjunction: `∇S_{e,ij} ∈ L²_pot` and the weak identity (6.10)
  for every `e`, (6.8) with a majorant chosen per law before the unit slope, (6.9) for each
  `0 < s < 2`, (6.5) up to a spatially constant matrix, and (6.6) for the pointwise skew
  representative with the same gradient. The cases `Λ > 1` and `Λ = 1` come from the results
  listed in this section; at `Λ = 1` the stronger unit-ellipticity forms are used only in
  the common form.
  Route: as printed, with the Step 2 near part a difference of form.
- Lemma 6.1, stationary potential field. Under the law hypotheses,
  `FluxCorrector.grad_stationary` gives lattice stationarity for the gradient of
  each entry of the given heat-selected flux corrector. It translates the finite
  heat integrals and their local `L²` limit, then uses uniqueness of heat selection.
  `FluxCorrector.isStationaryPotentialField_grad` combines this with the given
  corrector’s joint measurability, weak gradient and local square integrability
  to give membership in `L²pot` in the sense of Definition 3.15.

## Lemma 1.1: basic properties of μ (`Ch01/Sec02/Lemma11.lean`, `Ch01/Sec02/DirichletMinimizer.lean`, `Ch01/Sec02/DirichletMinimizerExt.lean`, `Ch01/Sec02/H01Gluing.lean`, `Ch01/Sec02/TestPoincare.lean`)

- Status: printed route; difference of form F-1.1-aU (DEVIATIONS.md).
- Lean: `QSH.lemma_1_1`, with `coarseMatrix` (the matrix `a(U)` of (1.10)),
  `exists_isDirichletMinimizer`, `IsDirichletMinimizer.ae_eq`,
  `isDirichletMinimizer_iff_solvesDirichletProblem_of_isBounded`, `SolvesDirichletProblem.ae_eq`,
  `IsDirichletMinimizer.integral_dot_eq_zero`, `IsDirichletMinimizer.quadraticResponse` and
  `dirichletEnergy_le_sum_of_partition_of_isBounded`.
- Domain. The book fixes a bounded Lipschitz domain; the Lean statement holds for every bounded set
  `U` of positive measure in dimension `d ≥ 1`, and the subadditivity (1.11) for partitions of `U`,
  up to a null set, by pairwise disjoint open sets.
- The minimizer (1.8) is the pair `(u, g)` of a function of `H¹₀(U)` and its weak gradient, with
  `v(·, U, p) = ℓ_p + u`; it is unique up to null sets of `U`. Existence: the book refers to the
  weak lower semicontinuity of the energy. Here a minimizing sequence of smooth tests is Cauchy in
  `L²(U)`: by the parallelogram identity and `ξ·aξ ≥ |ξ|²`,
  `⨍_U |∇vₙ - ∇vₘ|² ≤ 8(½ E(vₙ) + ½ E(vₘ) - μ(U, p))`, and the tests themselves by the Poincaré
  inequality for the tests of a cube containing `U` (from the zero-trace Poincaré inequality on axis
  cubes of the coarse-graining library, `Homogenization.scaled_dirichlet_poincare`). The limit lies
  in `H¹₀(U)` and has energy `μ(U, p)`.
- (1.9)–(1.10), Step 3: follows the printed proof. (1.12) gives the linearity (1.15) of the minimizer
  (`solvesDirichletProblem_sum`), so `μ(U,p) = ½ p·Bp` with `Bᵢⱼ = ⨍_U ∇v(·,U,eᵢ)·a∇v(·,U,eⱼ)`
  ((1.16)-(1.17)). `coarseMatrix` (the polarization matrix of `μ(U,·)`) equals `B`
  (difference of form F-1.1-aU). The parallelogram forms `dirichletEnergy_eq_coarseMatrix`,
  `coarseMatrix_bounds` and `dirichletEnergy_parallelogram` are library forms, not used by `lemma_1_1`.
- First variation (Step 1, as printed): the energy of `v + t w` for `t > 0` is expanded, divided by
  `t`, `t → 0`, with `w` and `-w`; the solution of (1.12) is unique by testing both equations with
  the difference and subtracting (`SolvesDirichletProblem.ae_eq`; the functions then agree by the
  Poincaré inequality); so the minimizers are exactly the solutions of (1.12) in the weak sense,
  the test functions ranging over `H¹₀(U)`. The general-finite-measure library forms
  `isDirichletMinimizer_iff_solvesDirichletProblem` and `dirichletEnergy_le_sum_of_partition`
  (used for the triadic cubes of Section 1.3) are not used by `lemma_1_1`.
- Subadditivity (Step 5, as printed): the minimizers `v(·, Uᵢ, p)` glued as in (1.18) lie in
  `ℓ_p + H¹₀(U)` (`H01.sum_indicator_of_subset`) and test `μ(U, p)`. Quadratic response: the exact identity
  `⨍_U ½(p + h)·a(p + h) - μ(U, p) = ⨍_U ½(h - g)·a(h - g)` (`IsDirichletMinimizer.trialEnergy_sub_eq`).

## Section 1.3: Propositions 1.7 and 1.8 (`Ch01/Sec03/Proposition17.lean`, `Ch01/Sec03/Proposition18.lean`, `Ch01/Sec03/MinimizerOscillation.lean`, `Ch01/Sec03/LocalMeasurability.lean`, `Ch01/Sec03/TriadicPartition.lean`)

- Lean: `QSH.proposition_1_7`, `QSH.proposition_1_8`, with `homogenizedMatrix` (the matrix `ā` of
  Definition 1.2, the polarization matrix of the limit (1.22)), `omegaModulus` (the modulus `ω` of
  (1.27), a supremum over the open ball `B₁`, with its bound `bddAbove_omegaModulus`) and
  `measurable_dirichletEnergy_localSigma` ((1.29) for open sets of finite measure with nonempty
  complement: the coefficients have a representative on `U`, the upper limit of gated averages
  against smooth bumps, jointly measurable for `Borel ⊗ F(U)`, as in
  `Ch04/Sec04/LocalCoefficientRepresentative.lean` for balls).
- Both constants depend only on `d` and `Λ` and are chosen before the law; `⌈m/2⌉` is written
  `(m + 1)/2`.
- Proposition 1.7. The matrix norm is the Frobenius norm (the book leaves it unspecified; all norms
  are equivalent with constants depending on `d`), and the entries of `a(□_m) - ā` are recovered
  from the deviations `μ(□_m, q) - μ̄(q)` at the points `q = ¼(eᵢ ± eⱼ)` of `B₁`. The assumption
  (0.11) is stated with a strict separation (`t > 1`), so two subcubes `z + □_n` are counted as
  independent when their indices differ by at least `3` in one coordinate (distance at least `2`),
  and each subcube has at most `5^d` other ones (`card_near_le`). Step 2 uses
  `E|μ(□_m, p) - μ̄(p)| ≤ 2 E[(μ(□_m, p) - E μ(□_n, p))₊] + 2ω(n)`, from the same facts as the
  book's `… + ω(m) + 2ω(n)`. Step 1 as printed: for neighbouring subcubes, Hölder's inequality,
  stationarity and (1.14) give `cov ≤ var[μ(□_n, p)] ≤ (½Λ|p|²)²` (`integral_sq_posPart_le`).
  Status: printed route.
- Proposition 1.8. The minimizer is `v(·, □_m, p) = ℓ_p + u a` for any family of minimizers
  `a ↦ (u a, g a)` (unique up to null sets by Lemma 1.1). The book does not discuss the
  measurability of `a ↦ ⨍_{□_m} |v - ℓ_p|²`; it is proved (`measurable_setIntegral_sq_minimizer`):
  along tests of a countable family dense in `H¹₀`, selected measurably with energies within
  `1/(k+1)` of `μ(□_m, p)`, the mean squares converge to that of the minimizer by the quadratic
  response and the Poincaré inequality. In (1.35) the minimizers of the subcubes are replaced by
  tests with energies within `δ` of `μ(z + □_n, p)`, glued into a test of `□_m`, and `δ → 0`.
  In Step 2, `E[3^{-dr} Σ_z μ(z + □_n, p) - μ(□_m, p)] = E μ(□_n, p) - E μ(□_m, p) ≤ ω(n)` gives
  the bound `C 3^{-m} + C ω(⌈m/2⌉)`, which implies (1.33); the intermediate term `C 3^{-dm/8}` of
  the book is not needed.

## Section 1.4: Proposition 1.11 (`Ch01/Sec04/Proposition111.lean`)

- Status: printed route.
- Lean: `QSH.proposition_1_11`, `QSH.proposition_1_11_of_ne_four`, `QSH.proposition_1_11_four`,
  `QSH.tendsto_integral_coarseDeviation`, with `coarseDeviation` (the random variable `E(m)` of
  (1.39), for the Frobenius norm), `coarseDeviation_le` ((1.52), with the constant `3/2`) and
  `tendsto_omegaModulus` (the limit in (1.28)). The constants depend only on `d` and `Λ`.
- (1.41). The proof gives `E[E(m)] ≤ C Σ_{n=0}^m 3^{n-m}(3^{-dn/4} + ω(⌈n/2⌉))`
  (`proposition_1_11`), and the book then bounds `Σ_{n=0}^m 3^{n-m} 3^{-dn/4}` by
  `C 3^{-(d/4 ∧ 1)m}`. This holds for `d ≠ 4` (`proposition_1_11_of_ne_four`); for `d = 4` the sum
  is `(m + 1) 3^{-m}`, which is not bounded by `C 3^{-m}`. This is a mistake in the book; for
  `d = 4`, (1.41) holds with `C (m + 1) 3^{-m}` in place of `C 3^{-m}` (`proposition_1_11_four`),
  the minimal correction. The limit `E[E(m)] → 0`, the only use of (1.41), is proved for every `d`.
  Erratum E-1.41-d4 (DEVIATIONS.md); the printed `d = 4` bound is not shown to fail.
- `E[E(m)] → 0` as printed: since `ω` is nonincreasing (`antitone_omegaModulus`) and bounded by `Λ/2`,
  the sum in (1.41) is at most `C 3^{-(m - ⌊m/2⌋)} + C ω(⌈⌊m/2⌋/2⌉)` (`sum_omega_le_split`, split at
  `m/2`), and `ω(n) → 0` by (1.28): `ω(n) ≤ d Σ_i |E μ(□_n, e_i) - μ̄(e_i)|` since the matrix
  `E[a(□_n)] - ā` is nonnegative (`omegaModulus_le_sum`).

## Section 1.4: Propositions 1.10 and 1.12, Lemma 1.13, Corollary 1.14 (`Ch01/Sec04/Proposition112.lean`, `Ch01/Sec04/Proposition110.lean`, `Ch01/Sec04/Lemma113.lean`, `Ch01/Sec04/Corollary114.lean` and their proof modules)

- Lean: `QSH.proposition_1_12`, `QSH.proposition_1_10`, `QSH.lemma_1_13`, `QSH.corollary_1_14`,
  with `H1`, `h1Norm`, `hatNegativeSobolevNorm` and `vectorHatNegativeSobolevNorm`
  (`Ch01/Sec04/HatNegativeSobolev.lean`). The constants depend only on `d` (and on `Λ` for
  Proposition 1.10, chosen before the law).
- The norms. `‖f‖_{Ĥ̲⁻¹(U)}` of (0.31) is the supremum of `|⨍_U f v|` over `v ∈ H¹(U)` with weak
  gradient `g` and `|U|^{-1/d} ‖v‖_{L̲²(U)} + ‖g‖_{L̲²(U)} ≤ 1` (the normalized norm of (0.26), with
  the Euclidean norm of the gradient), valued in `[0, ∞]`. For a vector field the norm is the sum of
  the norms of its components, as for (0.29) in `Front/Notation.lean`; the book does not specify
  it, and the choices differ by factors depending on `d`. Proposition 1.10 and Lemma 1.13 are read
  with `Ĥ⁻¹`: their proofs pair with functions of `H¹` that do not vanish on the boundary (the test `g` of Proposition 1.12, `∇w` in (1.44), the
  fields `(e·x)e_i` in (1.45)).
- Proposition 1.12. `Z_n = 3^n ℤ^d ∩ □_m` is indexed by `k ∈ {0, …, 3^{m-n} - 1}^d`
  (`partitionCube n (m - n) k`) and `|Z_n| = 3^{d(m-n)}`. The book normalizes the tests by
  `3^{-2m}|(g)_{□_m}|² + ‖∇g‖²_{L̲²} ≤ 1`, here by the norm (0.26); the two are equivalent by the
  Poincaré inequality. The proof is the book's: the iteration over the scales with the Poincaré
  inequality (1.43) on the subcubes, proved from the mean-zero Poincaré inequality on axis cubes of
  the coarse-graining library (`Homogenization.scaled_meanZero_poincare`).
- Proposition 1.10. The statement is for every minimizer `(u, g)` of `μ(□_m, p)` (the minimizer is
  unique up to null sets), with the squared norms in `[0, ∞]`. (1.49) is proved as printed, for
  bounded `U` (`IsDirichletMinimizer.setAverage_flux_eq_of_isBounded`): the polarization of (1.10) with the minimizers
  `v(·, U, p ± q) = v(·, U, p) ± v(·, U, q)` (linearity (1.15) from the characterization (1.12)), then the first variation
  tested with `v(·, U, q) − ℓ_q`. The finite-measure form `setAverage_flux_eq` (energy comparison in `p + tq`) is a
  library variant; the book's results do not use it. In Step 2 the glued minimizers `v_n` are replaced by
  tests of the subcubes close in `L²` to the gradients of the minimizers of the subcubes, glued into
  a test of `□_m`, and `δ → 0` (`subcube_averages_le`); the bound of the averages by
  `|Z_n|⁻¹ Σ_z |a(z + □_n) - ā| + |a(□_m) - ā|` and the bound
  `Σ_{n<m} 3^{n-m}(...)^{1/2} ≤ (5/2) E(m)^{1/2}` follow the book.
  Status: printed route.
- Lemma 1.13. In `lemma_1_13_via_B19` the Neumann solution of (1.47) is
  `Homogenization.meanZeroNeumannPoissonSolutionOfCoerciveEstimate` on
  `originCube d m`, whose open realization is `□_m`. Subtract the mean of
  the test function to extend the variational identity to every `H¹` test.
  The right side is unchanged because the forcing has zero mean. Apply
  `lemma_B_19` for (1.48) and divide both norms by the square root of the
  volume. The same constant works at every scale.
  `lemma_1_13` uses the corresponding cube estimate from the coarse-graining
  library. The average of
  `∂_i w` is bounded by testing (1.47) with `x ↦ x_i`, as with `x ↦ p·x` in the book. For (1.45),
  `(v)_{□_m} = -⨍ x_1 ∂_1 v` for `v ∈ H¹₀(□_m)` (the field `(e·x)e` of the book with `e = e_1`).
- Corollary 1.14. The sum runs over `n = 0, …, m`, with the Euclidean norm of the vector averages
  `(∇u)_{y+□_n}` (`vectorAverage`), as in (1.46). The same estimate in the conventions of the
  coarse-graining library is `QSH.exists_originCube_multiscalePoincare`
  (`Ch03/Sec04/MultiscalePoincareVector.lean`): `corollary_1_14` (from Proposition 1.12 and Lemma 1.13 (1.44), constant C(d))
  with the cubes, norms and the order of the scales translated to the coarse-graining library, same constant.
  Status: printed route.

## Section 1.3 and Lemma 3.16: the homogenized matrix and the first-order correctors

- Lean: `QSH.exists_homogenizedMatrix` (`Ch01/Sec03/SubadditiveLimit.lean`),
  `QSH.homogenizationDataExists_of_measurable` (`Ch03/Sec04/HomogenizationDataExistence.lean`) and
  `QSH.homogenizationDataExists` (`Ch03/Sec04/Lemma316Corrector.lean`, printed route), with
  `Ch03/Sec04/Lemma316Printed.lean`, `Lemma316Bridge.lean`, `Lemma316Measurable.lean`, `Lemma316Liouville.lean`.
- Section 1.3, (1.21)–(1.22) and Definition 1.2. Route. The book obtains the quadratic form (1.10)
  from the existence and the linearity (1.15) of the minimizer (1.8). Here `μ(U, e)` is the infimum
  of the energies of the smooth compactly supported tests of `U` (by the approximation in the
  definition of `H¹₀(U)` and the continuity of the energy in `L²`), the tests form a vector space,
  and the parallelogram identity of the energy density gives
  `μ(U, e + f) + μ(U, e - f) = 2μ(U, e) + 2μ(U, f)` (`dirichletEnergy_parallelogram`). The
  expectations and the limit (1.22) inherit it, and a function with the parallelogram identity and
  the bound `|μ̄(e)| ≤ ½Λ|e|²` is a quadratic form `½ e·āe` with `ā` symmetric (the argument of
  Jordan and von Neumann, `exists_symmetric_of_parallelogram`). The subadditivity (1.11) is proved
  for partitions by disjoint open sets up to a null set, by gluing tests, and used for the
  partition of `□_{n+1}` into the `3^d` translates of `□_n`; stationarity enters through
  `μ(z + U, e)(a) = μ(U, e)(T_z a)` (`dirichletEnergy_preimage_sub`).
- Lemma 3.16. Route. The correctors are those of the homogenization theorem of Armstrong, Kuusi and
  Loher (Theorem C, `HCPoly.StatementAudit.UniformHomogenization.uniform_homogenization`) for the law of
  `a(2·)`, undilated:
  `φ_e(x) = 2 Φ_e(x/2)` (`UndilatedCorrector.lean`). Their sublinearity comes from the oscillation
  bounds of that theorem above its homogenization scale, as for Lemma 3.17 above. The stationarity
  of `∇φ_e` is the uniqueness argument of the proof of Lemma 3.16: `x ↦ φ_e(a)(x + z)` is a
  sublinear corrector of `T_z a`, and the Liouville classification of the high-contrast theorem on
  its event of full probability for `T_z a` (in place of Theorem 3.8) identifies its gradient with
  `∇φ_e(T_z a)` (`undilatedGradient_translate_ae_eq`). The homogenized matrix of
  `HomogenizationData` is the matrix of Definition 1.2 given by (1.22).
  The printed argument below supplies the classification used in the numbered
  applications, including the two applications in Corollary 8.21.
- Lemma 3.16, printed route (pp. 99–100): `IsSlopeCorrected a ξ u` (`u ∈ A₁`,
  `u − ℓ_ξ` sublinear); S1 (i)_1 every `u ∈ A₁` is `ℓ_ξ + φ_ξ` (`ae_exists_isSlopeCorrected`); S2 (ii)_1 every slope
  is reached (`ae_exists_isSlopeCorrected_of_slope`); S3 uniqueness up to constants by (i)_0
  (`IsSlopeCorrected.ae_eq_add_const`), linearity in `ξ` and the mean-subtracted sublinearity
  (`Lemma316Bridge.lean`), and the jointly measurable version (`exists_measurable_version_of_S3`); S4 stationarity
  by translation (`ae_isSlopeCorrected_translate_eq`). `homogenizationDataExists` assembles these with
  `exists_homogenizedMatrix`; `ae_gradientsOfA1AreCorrected_printed` (with `firstOrderLiouville_printed`) is the
  second half of the lemma. No result of the high-contrast theory is used.
  Status: printed route.
- Measurability. Definition 3.14 asks the stationary field to be measurable for `B × F`; the
  proof of Lemma 3.16 does not address the measurability of `(x, a) ↦ ∇φ_e(x, a)`, and the
  high-contrast theorem exports none for its corrector gradients. It is proved in
  `Ch03/Sec04/CorrectorMeasurability.lean` (`highContrastCorrectorMeasurable`) by the argument
  used for the measurability of `J₁` (`Ch04/Sec01/J1HeatMeasurability.lean`): the coefficient field
  is encoded in the Polish space `∏ₙ L²(B̄ₙ)`, the pairs of a coefficient field and an element of
  `A₁` whose potential minus `e·x` is sublinear on the closed balls `B̄ₙ` form a Borel set, and on
  the event of full probability its fibers have the single gradient `e + ∇φ_e` (the uniqueness of
  correctors). The events defined by the gradient are therefore preimages of analytic sets,
  universally measurable, and a jointly measurable representative of a measurable modification
  is the version of Definition 3.14. Hence `homogenizationDataExists`: every law satisfying
  (0.10)–(0.11) has homogenization data, and `blockCLT_of_uniformAdditivity` and its two
  companions (`Ch05/Sec04/BlockEstimatesFromCorrectors.lean`) give Lemma 5.29 (i)–(iii) from
  Theorem 4.6 (i) with constants uniform over the laws.
- **Continuous, jointly measurable corrector potentials** (filled gap; `Ch03/Sec04/ContinuousCorrectorsLocal.lean`,
  `Ch03/Sec04/ContinuousCorrectors.lean`). The book never chooses a representative of `φ_e`; Lemmas 9.15, 9.17, 9.18, (9.73)
  (Statements: joint measurability and a.s. continuity of `(a, x) ↦ φ_{e_k}(a, x)`) and Theorem 8.20 use one.
  `exists_continuousPotentials`: from any homogenization data, data with the same `ā` and the same gradients whose potentials
  `Ψ(a, x) = limsup_n ∫₀¹ (ζ_{1/(n+1)} ∗ ∇φ_e(a))(t x) · x dt` (`continuousPotential`) are jointly measurable
  (`measurable_lineMollified`, no measurable selection) and a.s. continuous (`exists_ball_holder` on `B_{2(n+1)}`); they differ
  from the given ones a.s. by a constant, a.e. in `x`. `homogenizationDataExists_continuous(_unitVector)`: such data for every
  law, `d ≥ 2`, `Λ > 1` (the case `Λ = 1` is not covered; the consumers have the same range). Status: proved (library).

## Remark 3.13: Theorem 3.8 on balls centred at other points (`Ch03/Sec03/Theorem38Translate.lean`, `Ch03/Sec03/Theorem38Lattice.lean`, `Ch03/Sec03/Theorem38Round.lean`, `Ch03/Sec03/Theorem38RoundIII.lean`, `Ch03/Sec03/Theorem38AllKAtRound.lean`, `Ch03/Sec03/Theorem38AllKAt.lean`)

- Lean: `QSH.stationaryScale X₀ a x = 2 + inf_{y ∈ ℤ^d}(2|y − x| + X₀(T_y a))` is the stationary extension `X̃_s`. `QSH.abs_stationaryScale_sub_le` is (3.84); `QSH.osBound_stationaryScale` is (3.77) for `X̃_s(x)` via `X̃_s(x) ≤ 2 + 2√d + X_s(T_{⌊x⌉} a)`; `QSH.measurable_stationaryScale` gives joint measurability; `QSH.exists_centre_stationaryScale` is "find y" (with slack 1). `QSH.scalarRms_ball_le_of_nearby_centre` (for (i)_k and (ii)_k) and `QSH.scalarRms_iii_two_ball` (for (iii)_k) compare `B_r(x) ⊆ B_{2r}(y)` and `B_r(y) ⊆ B_{2r}(x)` with the factor `2^d`. `QSH.ae_{i,ii,iii}_at_stationaryScale` pass from the origin to every centre (one null set for all `x`, by `ℤ^d`-stationarity). `QSH.theorem_3_8_origin_scale` is the single scale `X_s` of (i)_k–(iii)_k at the origin. `QSH.theorem_3_8_{i,ii,iii}_one_at`, `QSH.theorem_3_8_{i,ii,iii}_at` and `QSH.theorem_3_8_at` hold with the scale `X̃_s`; their statements carry joint measurability, `≥ 1` and `O_s(C)` at every `x`. The constants are chosen before the law.
- Departure from the printed proof (erratum E-3.13-lattice): the infimum is over `y ∈ ℤ^d`, not `y ∈ ℝ^d` (measurability of `X̃_s`; attainment of "find y"). Everything else is as printed.
- Difference (filled gap): for (iii)_k the book treats `r ∈ [X̃_s(x), R/4]`; for `R/4 < r ≤ R` the estimate follows from the triangle inequality and the doubling estimate `QSH.scalarRms_growth_of_close_of_deg`. The (3.84) property is proved about `stationaryScale`; the public statements do not export it.
- Status: departure from the printed proof, erratum E-3.13-lattice (DEVIATIONS.md).

## Section 4.1: the inclusions (4.25) (`Ch04/Sec01/MinimalScaleInclusions.lean`)

- Lean: `QSH.gradA1Ball a z r` is `∇A₁(z, r) = {∇w : w ∈ A₁, ‖∇w‖_{L²(Φ_{z,r})} ≤ 1}`, with the
  integrability of `Φ_{z,r}|∇w|²` as part of the condition (the Bochner integral of a
  non-integrable function is `0`). `QSH.gradA1Ball_inclusions`: on the event of the Gaussian
  average bounds (3.101)–(3.103) at `(z, r)` with `ε ≤ 1/4`, under (4.12)
  (`GradientsOfA1AreCorrected`) and `I ≤ ā ≤ ΛI`, the corrected fields `ξ + ∇φ_ξ` with
  `|ξ| ≤ 1/(Λ + 1)` lie in `∇A₁(z, r)`, and every element of `∇A₁(z, r)` is `ξ + ∇φ_ξ` almost
  everywhere for some `|ξ| ≤ √(2Λ)`, which is (4.25).
- Difference: the book obtains the first inclusion from (3.86) and (3.101); here both come from
  the energy bound (3.103) and the ellipticity of `a` and `ā`. The bound (4.24) of the indicator
  `1{𝒴ₛ ≥ r}` is `QSH.OsBound.indicator_le_of` (`AppA/OsNotation.lean`).

## Section 4.3: Definition 4.5, Lemma 4.13 in the printed form and Lemma 4.14 (`Ch04/Sec01/Definition45.lean`, `Ch04/Sec03/Lemma413Sup.lean`, `Ch04/Sec03/Lemma413Printed.lean`, `Ch04/Sec03/Lemma414*.lean`)

- Definition 4.5: `QSH.IsMinimalScale P S s δ μ C Y` records what the book uses of `𝒴ₛ(x)`: `Y` is
  jointly measurable in `(a, x)`, at least `1` and `O_s(C)` at every `x`, `S.homogenized = ā`, and
  `r ≥ Y(a, x)` gives Theorem 3.8 (i)₁–(iii)₁ on balls centred at `x` (one null set for all `x`),
  Proposition 3.21 ((3.101)–(3.103) at `Φ_{x,r}`) and Proposition 4.3 at `Φ_{x,r}` (a null set
  for each `x`). `QSH.exists_isMinimalScale` gives one with `δ, μ, C` chosen before the law.
  `IsMinimalScaleAllOrders` in `Ch04/Sec01/MinimalScaleAllOrders.lean`
  adds Theorem 3.8 at every order on the same scale. Its existence theorem
  `exists_isMinimalScaleAllOrders_of_one_le` includes `Λ = 1`. Start from
  `theorem_3_8_uniform_of_one_le` at the origin. Translate along the lattice
  and apply the stationary scale construction of Remark 3.13 to twice the
  origin scale. The countable intersection over lattice points and orders
  gives one event for the estimates on balls of every center and order.
  For (iii) on a small outer ball, use zero as the approximant and absorb the
  deterministic threshold into the constant depending on the order. The
  exponent and the bound on the random scale are independent of the order.
  Take the maximum with the first-order scale and the deterministic threshold
  `max 1 ((4 Λ C₁)^(1/μ))`. Above that threshold the error is at most
  `1/(4 Λ)`. This gives the Gaussian smallness bound and nondegeneracy (4.9)
  of Propositions 3.21 and 4.3, each almost surely at each fixed center.
  The identification (4.12) holds almost surely independently of the scale
  (`ae_gradientsOfA1AreCorrected_printed` for `Λ > 1` and
  `ae_gradientsOfA1AreCorrected_printed_of_one_le` for `Λ ≥ 1`). See Remark 3.13 for (3.84).
- Lemma 4.13, printed form (4.34): `QSH.commutatorSup a A z r` is `H_r(z)`, the supremum over
  `w ∈ A₁` with `‖∇w‖_{L²(Φ_{z,r})} ≤ 1` (integrable energy) of `|∫Φ_{z,r}(a − A)∇w|`;
  `QSH.lemma_4_13` (`Lemma413Printed.lean`): under `Fluc(s, α)` for a bounded jointly measurable version of
  `J₁`, `H_r(z) = O_s(C r^{-α})` for every `z` and `r ≥ 1`. Proof: the printed Steps 1-4 (pp. 135–138,
  `lemma_4_13_printed`). Step 1 (`Lemma413Step1.lean`,
  `Lemma413Step1Matrix.lean`): `J₁` is quadratic in the loads, the expected polarization matrices, invertibility
  above `r₀` by (4.28), `a_{x,r}`, (4.35) and (4.36) (assembled in `lemma_4_13_step_1_at`). Step 2 (`Lemma413Step2.lean`):
  (4.38)-(4.39) from `Fluc(s, α)` and (4.16), and (4.37) (`lemma_4_13_step_2_at`). Step 3 (`Lemma413Step3.lean`):
  (4.40) from (4.27), (4.41) and (4.24) (`lemma_4_13_step_3`). Step 4 (`Lemma413Step4.lean`,
  `Lemma413Step4Energy.lean`): (4.44) with `‖e + ∇φ_e‖_{L²(Φ_{x,r})} ≤ C` from (3.86) of Lemma 3.17 at the
  translated scale, by stationarity and the dyadic shells of the heat kernel (two filled gaps), and (4.42) from
  Lemma 3.23, Lemma A.3 and (4.44) (`lemma_4_13_step_4`; Lemma 3.23 used in the library's form,
  F-4.13-S4 in DEVIATIONS.md). Below `r₀`, the deterministic bound (4.15) (`commutatorSup_le`). The (4.27)
  identity and the energy bound (3.87) sit in `Lemma413Inputs.lean`, below Lemma 4.14. The bound is `AEOsBound`
  (the measurability of a supremum over the uncountable `A₁` is only almost sure, as in Remark 5.17). The commutator estimate for the corrected coordinates `eⱼ + ∇φ_{eⱼ}` with the
  constant chosen before the law (`exists_uniform_commutatorEstimateAt_of_lemma_4_13`,
  `Ch04/Sec06/UniformCommutatorLinear.lean`, for `0 < s < 2`) is derived from `lemma_4_13` (filled gap: the
  scaling bound `|∫Φ(a − ā)∇u| ≤ ‖∇u‖_{L²(Φ)} H_r(z)`, (3.86) at `σ = s d/2` above the scale `Y`, and below it
  `Φ_{z,r} ≤ (Y/r)^d Φ_{z,Y}` with (4.15), so the commutator is at most `2Λ√K Y^{d/2} r^{-α}`); with it
  `exists_uniform_commutator_linear` (with `s < 2`) and its downstream theorems are in that module.
- Lemma 4.14: `QSH.lemma_4_14`, (4.45) with `0 ≤ H_r(x) ≤ C` for every coefficient field and
  `H_r(x) = O_s(C r^{-α})`; (4.46) for every coefficient field, `r ≥ 1`, `u ∈ A₁` and `ψ ∈ H¹(ℝ^d)`
  with compact support and weak gradient `g`, with the integrability of the right side stated. The
  steps the book leaves implicit are separate lemmas: the Gaussian energy of `u ∈ A₁` is finite at
  every centre for every coefficient field (`QSH.HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad`,
  from the growth of `u` and Caccioppoli), `∇(u ∗ Φ_r) = (∇u) ∗ Φ_r`
  (`QSH.HarmonicA1.gradient_heat_convolution`), `∫ g · ((a∇u) ∗ Φ_r) = 0`
  (`QSH.HarmonicA1.integral_dot_heat_average_flux_eq_zero`), the scaling bound
  `|∫Φ_{x,r}(a − A)∇u| ≤ ‖∇u‖_{L²(Φ_{x,r})} H_r(x)` (`QSH.HarmonicA1.euclideanNorm_integral_sub_mulVec_le`),
  and the measurability of `x ↦ H_r(x)` (`QSH.measurable_commutatorSup`, a supremum of continuous
  functions).

## Section 4.3: Lemma 4.15 (`Ch04/Sec03/Lemma415.lean`, `Ch04/Sec03/Lemma415*.lean`, `Ch04/Sec03/CommutatorJointMeasurable.lean`, `Ch04/Sec01/MinimalScaleMaximizers.lean`)

- Statement: `QSH.smoothingDefect a z R r` is the left side of (4.47), the supremum over `w ∈ A₁`
  with `‖∇w‖_{L²(Φ_{z,R})} ≤ 1` of `inf_ξ ‖∇w ∗ Φ_r − ξ‖²_{L²(Φ_{z,√(R²−r²)})}`; `QSH.lemma_4_15`: under
  `Fluc(s, α)` for a bounded jointly measurable version of `J₁`, it is `O_{s/2}(C r^{-2α})` for every
  centre `z`, every `R` and `r ∈ [1, R/√2]`, with `C` chosen before the law.
- Difference (stronger statement): the book states (4.47) at the centre `z = 0`; here it holds at every
  centre `z` with the same constant. The proof is the book's, with every ball and mask centred at `z`.
  Lemma 4.16 uses it at the centre `x` in place of the stationarity step.
- Step 1: the first set of the step, printed `∇A₁(Φ_T)`, is read as `∇A₁(Φ_R)`: the supremum in (4.47)
  is over `A₁(Φ_R)`, (4.27) is used at the radius `R`, and the bound `|q| ≤ C` needs the normalization
  in `L²(Φ_R)` (`QSH.exists_isJ1Maximizer_grad_eq_heatKernel`, `QSH.smoothingDefect_le_sum_maximizers`).
  (4.27) needs the error of Proposition 4.3 at `Φ_{z,R}` to be at most `1/(4Λ)`; above the minimal scale
  it is `C R^{-μ}`, so for `R` below a constant `R₀` the bound `X ≤ 1 ≤ R₀^{2α} r^{-2α}` is used instead
  (deterministic; the book does not discuss this case).
- Step 2: `h_t` is `w + φ` with `φ ∈ H¹₀(B_t(z))` the solution of the Dirichlet problem for `ā` with
  right side `∇w` (`QSH.HarmonicA1.lemma_4_15_harmonicApproximation`), and (4.50) holds with the
  constant `1`; (4.46) is extended to `ψ ∈ H¹₀(B_t(z))` by density. (4.51) is
  `QSH.gradient_regularity_homogenized`. The iteration (4.52)–(4.53) and the sum over
  the shells of `Φ_T` are `QSH.Lemma415Iteration.gaussian_oscillation_le`, with the mean of `∇w` on
  `B_t(z)` as the slope; `ω(t) → 0` comes from the growth bound (4.55).
- Step 3: the gradient estimate (3.19) at a centre `x` is derived from the Theorem 3.8 (i) field of
  `IsMinimalScale` (Caccioppoli and Poincaré, `QSH.Lemma415Energy.gradient_estimate_at_centre`), so
  Definition 4.5 is unchanged; (4.55) and (4.54) are `QSH.Lemma415Energy.energy_growth_at_centre` and
  `QSH.Lemma415Energy.gaussian_energy_at_base_centre`. Steps 1–3 at one coefficient field are
  `QSH.smoothingDefect_le_weightedAverage`.
- Steps 4–5: (4.56) and the averages over balls and scales by Lemma A.4 on each ball and on `ℕ`
  (`Ch04/Sec03/Lemma415Os.lean`); the square roots of Step 5 are replaced by the Cauchy–Schwarz
  inequality `(Σ wₙ √Eₙ)² ≤ (Σ wₙ)(Σ wₙ Eₙ)`.
- Measurability: Step 5 integrates `H_r(x)` in `x`; a version of `H_r` jointly measurable in `(a, x)`
  and equal to it almost surely at every `x` is a separate lemma
  (`QSH.exists_measurable_commutatorSup_version_osBound`), and Lemma 4.14 is unchanged. The
  measurability of `X` is only almost sure (`QSH.aemeasurable_smoothingDefect`: on the event (4.12), `X`
  is a supremum over a dense sequence of slopes of an explicit quadratic form), so the bound is
  `AEOsBound`, as in Remark 5.17.

## Section 4.3: Lemma 4.16 (`Ch04/Sec03/Lemma416.lean`, `Ch04/Sec03/Lemma416Steps.lean`)

- Statement: `QSH.lemma_4_16`: under `Fluc(s, α)` for a bounded jointly measurable version of `J₁`, for every
  homogenization datum `S`, `|ξ| ≤ 1`, every centre `x` and `1 ≤ r ≤ R/√2`,
  `‖∇φ_ξ ∗ Φ_r‖_{L²(Φ_{x,√(R²−r²)})} = O_s(C r^{-α})`, with `C` chosen before the law. It is proved from `lemma_4_15`.
- Difference (every centre): the book proves the bound at the origin and passes to every `x` by stationarity. Here
  Lemma 4.15 holds at every centre (see above), so the book's argument runs at the centre `x` itself, with constants
  independent of `x`; no rounding to the lattice is needed (the stationarity of the repository is under integer shifts).
- Difference (one step of the proof): the book takes `ξ_x(∞) = 0` from the ergodic theorem, which is not in the
  repository. Here it follows from (3.101) of Proposition 3.21 at the centre `x`: `ξ_x(2ⁿr) = ∫Φ_{x,√5·2ⁿr} G_ξ − ξ`
  is at most `C (√5·2ⁿr)^{-μ}` above the minimal scale (`QSH.osBound_gaussianSmoothedMean_corrector`). The rest of
  the book's argument is unchanged: (4.58) (`QSH.osBound_gaussianSmoothedDefect_corrector`, normalized with the
  minimal scale at the exponent `sd/2`, which uses `α ≤ d/2`; normalized with the minimal scale at the exponent
  t = s·max(α, d/2) in the extension copy `osBound_gaussianSmoothedDefect_corrector_ext`; at α ⩽ d/2, t = sd/2), the
  Cauchy step for `ξ_x(r) − ξ_x(2r)`
  (`QSH.osBound_gaussianSmoothedMean_sub_corrector`) and the sum over the scales `2ⁿr` (Lemma A.4 on `ℕ`,
  `QSH.osBound_tsum_nat`).
- The last step writes `Φ_{x,T} ≤ (T'/T)^d Φ_{x,T'}` with `T' = √(T² + 4r²)` and `Φ_{x,T'} = ∫ Φ_{x,T}(x') Φ_{x',2r} dx'`,
  which covers the book's two cases `T ≤ 2r` and `T > 2r` at once, then Lemma A.4 in `x'`.
- The statement quantifies over every homogenization datum `S`; the proof compares its correctors with those of the
  minimal scale's datum by the uniqueness of corrector gradients (`QSH.Corrector.ae_grad_eq`, in
  `Ch06/Sec01/CorrectorFluxGaussianAverage.lean`, which `Lemma416.lean` imports; no module it imports depends on
  Lemmas 4.15–4.16).

## Section 4.3: Lemma 4.17 (`Ch04/Sec03/Lemma417.lean`, `Ch04/Sec03/Lemma417*.lean`)

- Statement: `QSH.lemma_4_17`: under `Fluc(s, α)` for a bounded jointly measurable version of `J₁`, for every
  homogenization datum `S`, every centre `x`, `r ≥ 1`, `p, q` in the open unit ball and every family `v` of maximizers of
  `J₁(Φ_{x,r}, p, q)` (almost surely), `‖∇v − (ξ* + ∇φ_{ξ*})‖_{L²(Φ_{x,r})} = O_s(C r^{-α})` with
  `ξ* = −p + ā⁻¹q` (`homogenizedSlope`) and `C` chosen before the law. The maximizer is unique up to gradients
  (Lemma 4.4), so the bound is stated for every such family; it is an `AEOsBound` (as in Remark 5.17), and the
  measurability of the left side is `QSH.aemeasurable_lemma_4_17_lhs` (`Lemma417Measurable.lean`), from the
  measurability in the coefficient field of the slope `M⁻¹b` of the maximizers (`QSH.measurable_J1Slope`).
- Step 1, (4.61) (`QSH.lemma_4_17_corrector_average`): Lemma 4.16 at `(R, r) = (r, r/√2)` with the semigroup property
  and Jensen's inequality. (4.60) is used in the pathwise form of Step 2: above the minimal scale `𝒴_{sd/2}(x)`
  (Definition 4.5), (4.12) gives `∇w = G_ξ` and (3.101) bounds `|ξ|` by `|(G_ξ)_{x,r}|` directly
  (`QSH.sqrt_integral_correctedField_le_average_l417`), so the comparison with `∇φ_ξ` through (4.61) that the book
  makes at this point is not needed for (4.60); (4.61) is used for the rate `r^{-α}` in (4.62).
- Step 2, (4.63) (`QSH.lemma_4_17_fluctuation`): the polarization (4.16) with `Fluc(s, α)`, as in (4.38). The printed
  identity uses `J₁(p, q + q')`, whose slope `q + q'` leaves the unit ball where `Fluc` is stated; by the homogeneity of
  `J₁` it is written with `J₁(p/2, (q + eᵢ)/2)`, `J₁(p/2, q/2)` and `J₁(0, eᵢ/2)` (`QSH.polarizationVector`, the argument
  of (4.38)). (4.62) (`QSH.lemma_4_17_near_average`): by (4.12), `∇v − G_L = G_{η−L}` for some `η`; on
  `{𝒴(x) ≤ r}` this is (4.64) with (4.61) and (4.63); on `{r < 𝒴(x)}` the bound is (4.15) and (3.103) times
  `1{r < 𝒴(x)} ≤ (𝒴(x)/r)^{d/2}`, as in the book.
- Step 3, (4.65) (`QSH.lemma_4_17_slope`, `QSH.lemma_4_17_slope_bound`): pathwise, the functional at `G_{ξ*}` is at most
  `J₁`, and `J₁` is at most the functional at `G_L` plus `(Λ/2) ∫Φ|∇v − G_L|²` (the second variation (4.19)); the
  expectations are compared by Lemma 3.23; the energy term is bounded by the mean of the square of (4.62).
- Step 4 as in the book, with `sup_{|e|=1} ‖G_e‖ = O_s(C)` from (3.103) and the minimal scale
  (`QSH.lemma_4_17_corrected_energy`).
- Small radii: for `1 ≤ r < r₀`, `r₀ = max(√2, (2C)^{1/μ})` with `C, μ` of the minimal scale at the exponent `sd/2`
  (so `r₀` depends only on `d, Λ, s`), the bound is direct: `‖∇v‖ + ‖G_{ξ*}‖ ≤ C + O_s(C) ≤ O_s(C r₀^α r^{-α})`
  by (4.15) and (3.103). This covers the range `[1, √2)`, where the book's use of Lemma 4.16 at `r/√2` does not
  apply, and the bounded range below the threshold where (3.101) has error at most `1/2`.
- The statement quantifies over every homogenization datum `S`; the proof compares its correctors with those of the
  minimal scale's datum by `QSH.Corrector.ae_grad_eq` (as for Lemma 4.16).
- Filled gap (Proposition 4.11 extension, α ∈ (d/2, d/s)): in Steps 1-2 the minimal scale Y_{sd/2} is replaced by Y_t,
  t = s·max(α, d/2), and the bad-event bounds use (4.24) at (t, max(α, d/2)); the print's O_s(Cr^{−d/2}) ⩽ O_s(Cr^{−α})
  holds only for α ⩽ d/2, the range of its proof (E-4.11-range). (`lemma_4_17_near_average_ext`,
  `sqrt_integral_sub_correctedField_le_rpow_l417`, `OsBound.div_rpow_real_l417`; the same replacement normalizes (4.58)
  in `osBound_gaussianSmoothedDefect_corrector_ext`, Lemma 4.16.)

## Proposition 3.21 with constants chosen before the law (`Ch04/Sec01/UniformGaussianRate.lean`, `Ch03/Sec04/Proposition321Printed.lean`, `Proposition321Printed2.lean`, `Proposition321Printed3.lean`, `Ch04/Sec01/UniformGaussianRatePrelim.lean`)

- Status: proved as printed.
- Lean: `QSH.uniformGaussianCorrectorRate` (for `d ≥ 2`, `Λ > 1`: `C(τ), μ(τ) > 0` for `0 < τ < d`, and for every law
  homogenization data `S` with `GaussianCorrectorRate P S τ C(τ) μ(τ)`) is `proposition_3_21_printed`.
- Rate form: `QSH.proposition_3_21_printed_rate` states the exponent of the proof, `μ(τ) = β(d − τ)` with
  `β > 0` from Lemma 3.17 (same proof); `proposition_3_21_printed` is its corollary with `μ` existential.
- Proof (pp. 103–104): Lemma 3.22 with `β = 2d`, `ψ(x) = exp(−|x|²/4)` and Lemma 3.17 (3.85) at `s = τ` under the
  printed `t`-integral.
  - `Proposition321Printed.lean`: `p321Gauss`, `heatKernel_eq_p321Gauss` (`Φ_{c,r} = (4π)^{-d/2} r^{-d} ψ_b(x/r)`,
    `b = c/r`; the shift `ψ_b` is a filled gap for centres `c ≠ 0`); `p321_lintegral_le` (the printed
    `r^{-1}∫₁^∞ t^{-d-1}(tr)^{1−δ} dt/t ≤ C r^{-δ}`, the power integral a filled gap); `p321_pairing_le` (Lemma 3.22 at
    `k = 1`, `β = 2d`, any `p ≥ 1`; the printed `k = 2` is not used); `p321_homogenized_eq_homogenizedMatrix`,
    `p321_eq_of_dot_mulVec_eq` (filled gap: the
    matrix of the data is that of Definition 1.2, both given by (1.22)).
  - `Proposition321Printed2.lean`: (3.104) for `ψ_b` at `k = 1`, `β = 2d`, one constant `A(d)` for every exponent and
    every centre `|b| ≤ 1` (`p321Gauss_decay`); the norms of Lemma 3.22 against the norms of (3.85): at `p = 2` the
    `Ĥ⁻¹` norm (`negativeSobolevNormK_two_le_hat`, `negativeSobolevNormK_two_le_vectorHat`), at `p = 1` the
    `W^{-1,1}` norm (`negativeSobolevNormK_one_le_endpoint`).
  - `Proposition321Printed3.lean`: Lemma 3.22 at the mask `Φ_{c,r}`, `|c| ≤ r` (`p321_heatKernel_pairing_le`);
    (3.101), (3.102) at `p = 2` and (3.103) at `p = 1` for a unit direction (`p321_unit_bounds`); every `ξ` by
    `G(tξ) = t G(ξ)` (filled gap) with the integrability of the three averages (filled gap)
    (`p321_gaussianAverageBounds`); every centre `z` from the lattice point nearest to `z` by stationarity, with the
    jointly measurable scale `max(X(T_k a), √d)` as in Definition 4.5 (filled gaps, translation tools in
    `UniformGaussianRatePrelim.lean`, `latticeRound` in `Ch03/Sec03/LatticeRound.lean`). The rate is the printed
    `δ = β(d − τ)` of (3.85) at `s = τ`, and `ā = S.homogenized`.

## Section 4.6: Lemma 4.25 (`Ch05/Sec04/Lemma425.lean`), and what it means for Proposition 4.27 and Theorem 4.1

Notation: `Φ = Φ_{x,r}`, `ξ = -p + ā⁻¹q`, `G_ξ = ξ + ∇φ_ξ` (`lemma425Field`), `v` the maximizer of
`J₁(Φ, p, q)`, `∇v = G_η` with `η` its slope, `ζ = η - ξ`, `δ = ∇v - G_ξ`.

- **A wrong step in the book.** Lemma 4.25 is stated for `α ∈ (0, d]`. Its proof reduces `α = d` to
  (4.140), `|∫Φ(∇v - G_ξ)| ≤ O_{s/2}(C r^{-d})`, "by (4.2), (4.25) and (4.128)". But
  `∫Φ(∇v - G_ξ) = ζ + ∫Φ∇φ_ζ`. The cited results bound `∫Φ∇φ_ζ` by `|ζ| O_s(r^{-d/2}) = O_{s/2}(r^{-d})`;
  the main term `ζ` is only `O_s(r^{-d/2})` by (4.128). The step is wrong in every dimension.
- **The statement is expected to fail for `α > d/2`.**
  - A model computation in `d = 1`, outside the book's standing `d ≥ 2`. Take `a` i.i.d. on unit cells and not
    constant, `ā = (E a⁻¹)⁻¹`. Then `G_η = āη/a`, `h_r := ∫Φ_r ā/a`, `J₁ = (q h_r - āp)²/(2ā h_r)`, and at `q = 0`
    `J₁ - ½∫Φ(-p·aG_ξ + q·G_ξ) = -½āp²(h_r - 1)/h_r`. Since `Var(h_r) ≥ c r^{-1}`, (4.137) fails for every
    `α > 1/2 = d/2`. Also `∫Φ(∇v - G_ξ) = p(h_r - 1)`, so (4.140) fails.
  - In `d ≥ 2` the same algebra reduces (4.137) at `q = 0` to `∫Φ∇φ_p·aG_p = O(r^{-α})`. This quantity fluctuates at
    `r^{-d/2}` for every law with a non-degenerate commutator (small-contrast i.i.d. laws; literature on the
    fluctuations of the homogenization commutator). Within the book, (4.137) at `α = d` for every law would make the
    Gaussian free field limit of Theorem 5.32 trivial for every law. Expected, not proved in Lean.
- **The corrected statements.** (4.137) and the energy reading of (4.138) hold for `α ∈ (0, d/2]`: this
  is the book's first paragraph, Lemma 4.17 at `α = d/2` with (4.13) and (4.14) (`lemma_4_25`,
  `lemma_4_25_energy`). At `α = d` only the variational form holds, which is what the book's "immediate consequence of
  (4.19) and (4.128)" proves: `0 ≤ J₁ - ∫Φ(-½G_ξ·aG_ξ - p·aG_ξ + q·G_ξ) = ½∫Φ δ·aδ ≤ O_{s/2}(C r^{-d})`
  (`lemma_4_25_variational`). In the `d = 1` model this is `½āp²(1 - h_r)²/h_r`, of order `r^{-1}`.
- **(4.138) only for `s < 1`.** With (4.14), `J₁ - ½∫Φ G_ξ·aG_ξ = ∫Φ δ·a∇v - ½∫Φ δ·aδ`. The first term is
  `O_s(C r^{-d/2})` for `s < 2`. The second is `≥ 0` and unbounded, bounded on `{Y > r}` only by `C(Y/r)^d` with
  `Y = O_σ`, `σ < d`, which is `O_s(C r^{-d/2})` only for `s ≤ σ/d < 1`. So the book's "implies the lemma for such
  `α` and `s`" does not give `s ∈ [1, 2)` for the quadratic term. That range stays open; it is not shown to fail.
  The same point limits (4.4) of Theorem 4.1 to `s < 1` by the book's argument.
  Statement erratum E-4.138-s (p. 176; cross-referenced with E-4.4-s): (4.138) is proved for s ∈ (0, 1). For s ∈ [1, 2) the printed step (the triangle inequality with (4.128)) bounds
  the nonnegative quadratic term `½∫Φ_r δ·aδ` only as `O_{s/2}(Cr^{−d})`, s/2 < 1 (ERRATUM E-4.4-s / E-4.138-s). Not
  shown false. Slightly larger s is reachable in d ⩾ 3 through (4.5).
  The range `α ∈ (0, d/2]` is statement erratum E-4.25-alpha (DEVIATIONS.md). `lemma_4_25_energy` also states the
  almost sure integrability of `Φ_{x,r} G_ξ·aG_ξ` (so its `∫` is a genuine integral), proved by the energy bound of the
  Gaussian masks (`ae_j1Mask_heatKernel`).
- The constants are chosen before the law, and the statements hold for every `S : HomogenizationData P`. The
  hypothesis `Fluc(s, d/2)` of Lemma 4.17 is discharged for every law (`exists_uniform_flucEstimateAt_half_dim`).
- **Consequences.**
  - Lemma 5.24 (5.64) does not need Lemma 4.25: by (4.16), `p·b_r p'` is the averaged commutator up to
    `O_{s/2}(C r^{-d})`. The repository proves (5.64) without it (`coarsenedCoefficientEstimates_of`).
  - Proposition 4.27, step (4.165), uses Lemma 4.25 with `α = 1 + δ₁ > d/2` in `d = 2`. Its left side equals
    `-e_j·∫Φ(∇v(·, Φ, -e, 0) - G_e)`, which is (4.140), of order `T^{-1/2}`. So the book's proof of Proposition 4.27
    is incomplete. So are the proofs of Theorem 4.1 (4.7) with `log^{1/2}` in `d = 2`, of Remark 4.28 (4.169) and of
    (6.16), which rest on it. (4.148) gives (4.7) with `log` in place of `log^{1/2}`. Proposition 4.27 is
    proved under the gap erratum E-4.27-S6 (next item).
- **Proposition 4.27 (`d = 2`), proved, under the gap erratum E-4.27-S6** (DEVIATIONS.md). The
  replacement of Step 6 works in the metric of `ā` (`Q = ā^{1/2}`, `D = det Q`); every lemma that uses it is marked
  `Departure from the printed proof (erratum E-4.27-S6)`. The pieces: the kernels `Φ^ā`, `H^ā`, `G^ā`, the cutoffs `η^ā` and the potential
  `Ψ ∈ C_c^∞` of item 4 (`Ch04/Sec06/Proposition427Kernels.lean`); pointwise heat kernel bounds
  (`HeatKernelPointwise.lean`); Steps 1-2, the partition (4.151), (4.152^ā) and the reduction by (4.149)
  (`Proposition427Steps.lean`); the bounds (4.155) and (4.155^ā) (`Proposition427Bounds.lean`); Step 3, (4.158)
  and (4.158^ā), with `G = −(2π)⁻¹ log|x|` and (4.156) for derivatives of order `m ≥ 1` only (erratum E-4.156: the
  printed `∫_0^∞ Φ dt` diverges in `d = 2`; `p427_iteratedFDeriv_logGreen`, `Proposition427Green.lean`); item 6, the
  `J₁` block algebra (`Proposition427Blocks.lean`); item 7, the interpolation of a coarse and a fine `O_s` bound
  (`OsInterpolation.lean`); Step 0 of the erratum, the change of Gaussian at one
  scale with the covariance field `W` in place of `V₁`: the bridge `p427AdaptedHeatKernel_frameRoot`, the identity
  `∫ Φ^ā_r φ − ∫ Φ_r φ = ∫ W · ∇φ` (`p427_integral_covGaussian_sub_eq`), the scaling of `W` as derivative bounds of
  its kernels, and `|∫ W · ∇φ_e| ≤ O_s(C)` through (4.149) on dyadic pieces (`p427_step0`;
  `Proposition427Change.lean`); Step 0 for every datum (`p427_step0_forall`,
  `Proposition427Step0All.lean`; filled gap: the printed proof fixes `φ_e`, the library's datum is not
  unique; the identity is deterministic, `ā` is the law's (`p321_homogenized_eq_homogenizedMatrix`) and
  `∫ W · ∇φ_e` is the same for all data since the corrector gradients agree a.s.);
  items 4-5, Steps 4-5 in the metric of `ā`: the `k`-th term is `−∫ ∇Ψ · Ξ_e` with
  `Ξ_e = (a − ā)(e + ∇φ_e)` (`p427_term_eq_neg_integral_xi`), and Step 5 for `Ξ_e` with (4.2), (4.3) of Theorem 4.1,
  small heat times by (4.4) at `r = 1` (a filled gap) and Lemma A.4 (`p427_step5_l267`, `Proposition427Commutator.lean`).
  Step 7, (4.168), as printed: Lemma A.9 on each term and Lemma A.12 on the `K` classes `k mod K` in its colouring
  form, with `k*^{1/2} ≤ 2^{1/2}(log(R/r)/log 2)^{1/2}` (a filled gap) (`osBound_sum_sub_integral_of_separated`,
  `Proposition427Sum.lean`), and the separation of the annuli of the metric of `ā` for `|k − l| ≥ 5`
  (`separatedByUnit_p427AdaptedAnnulus`). Step 5 at `χ = ∂_jΨ_k` and `|e| ≤ 1`: `Ψ_k` is a fixed test function
  composed with `x ↦ (r2^k)⁻¹Q⁻¹x` (`p427Psi_scale_eq`), so `|Δ∂_jΨ_k| ≤ C (r2^k)^{-3}` (`p427_abs_coordLaplacian_psi_le`),
  and the rate `O_s(C T^{1/2}(r2^k)^{-1})` for the correctors of `S.doubleHalf` by linearity in `e`
  (`p427Xi_doubleHalf`, `p427_step5_psi`; Step 5 on the Euclidean ball `QSH.ball`).
  Step 6, item 8 of the replacement (`Proposition427Local.lean`): `P_qq`, `B` and `𝕏̂ = (Bᵀ − āP_qq)ā` read off
  the values of `J₁` at loads in `B₁` (`p427HatX`, `p427HatX_blockJ1`), Lipschitz in those values
  (`p427_abs_hatX_sub_le`), and `S(T, x)` = `𝕏̂` of `J₁^{(δ)}(x, √T, ·, ·)` (`p427LocalS`):
  `F(B_{T^{(1+δ)/2}}(x))`-measurable and `O_s(C T^{-(1+3δ/2)/2})` from `𝕏̂` of `J₁(Φ_{x,√T}, ·, ·)` by Theorem 4.6 (iv)
  as printed with `ε = δ/2`, `1 + 2δ ≤ 2/s` (`p427_step6_localization`). Item 7 applied to the heat matrices:
  almost surely `J₁(Φ_{x,r}, ·, ·) = blockJ1 𝔾 𝔽 M⁻¹` and `𝕏 = 𝔽 − ā𝔾` (`p427_ae_blocks`, from (4.8)); on
  `Σ|𝔾 − I| ≤ 1/2`, `|𝕏 − 𝕏̂| ≤ 4Σ|𝕏|(Σ|𝔾 − I| + Σ|P_qq − ā⁻¹| Σ|ā|)` (`p427_abs_sub_hatX_le`, Neumann series);
  with (4.2), (4.3) and Theorem 4.6 (ii)-(iii) (`J1Heat_sub_homogenizedJ1`) at `s₁ = (s + 2)/2` and the
  interpolation lemma, `|𝕏 − 𝕏̂| = O_s(C T^{-(1+δ₃)/2})`, `δ₃ = (2 − s)/8`, for the correctors of `S.doubleHalf`
  (`p427_step6_quadratic`, inputs `p427_step6_inputs_l369`). In this filled gap the fine bound is used on
  `E = {Σ|𝔾 − I| ≤ 1/2}` only (no event on `P_qq` and no minimal scale: the `J₁` formula holds almost surely for
  every `r > 0`), and the coarse bound off `E` is `|𝕏| + K_A Σ_loads|J₁ − J̄|` by Theorem 4.6 (ii)-(iii) again, so
  that it is `O_{s₁}(C T^{-1/2})` as the interpolation lemma needs.
  Item 9 in part: `S(T, ·)` jointly measurable (filled gap, `uniformLocalizationJ1Full_holds_measurable`) and the
  measurability lemma for `S_k` (`p427_measurable_integral_mul_of_joint`); `Ξ_e = Σ e_j Ξ_{e_j}`
  (`p427_ae_xi_doubleHalf_eq_sum`); `|𝕏_{ij} − S(T, x)_{ij}| = O_s(C T^{-(1+3δ/2)/2})` entrywise (`p427_step6_pointwise`,
  `Proposition427Step6.lean`); Lemma A.4 over `x` with the joint measurability of `𝕏` and `S(T, ·)`
  (`p427_measurable_xiAvg_uncurry`, `p427_aeOsBound_integral_mul_sub`); `S_k = −∫ ∇Ψ_k · S(T_k, ·)e` at
  `T_k = (r2^{k−m})^{2/(1+δ)}` and its `F(Ã_k)`-measurability for `ā ≥ I` (`p427Sk`, `p427_measurable_sk`); the weight
  bound `∫|∂_iΨ_ρ| ≤ Cρ` with `supp ∂_iΨ_ρ ⊆ B_{κρ}` (`p427_coordinateDerivative_psi_bounds`) and Lemma A.4 at this
  weight, `|∫ ∂_iΨ_ρ 𝕏_{ij} − ∫ ∂_iΨ_ρ S(T, ·)_{ij}| = O_s(C T^{-(1+3δ/2)/2} ρ)` (`p427_step6_integral_sub`); almost
  surely `∫ Ξ_{e,i} Φ(T) ∗ g = Σ_j e_j ∫ g 𝕏_{ij}` (`p427_ae_integral_xi_heatSmooth_eq`); (4.163^ā) at a time `T ≥ 1`,
  `|S_k − Y_k| = O_s(C T^{1/2} ρ⁻¹ + C T^{-(1+3δ/2)/2} ρ)` (`p427_step6_sk_time`); (4.163^ā) at `T = T_k`,
  `|S_k − Y_k| = O_s(C (r2^k)^{-δ₅})` with `δ₅ = (δ/2)/(1+δ)` (`p427_step6_sk`, and for the `k`-th term
  `Y_k = ∫ η_k ā∇G^ā · ∇φ_e` itself `p427_step6_sk_term`); Step 7, item 10, for the local terms: from any index `k₀`
  (e.g. the first) with `r2^{k₀} ≥ 2^m` (where `T_k ≥ 1`), `Σ_{k<n} (S_{k₀+k} − E S_{k₀+k}) = O_s(C (θ + 1)
  log^{1/2}(R/r))` when the `k`-th term is `Y_k = O_s(θ)` at every real scale `ρ ≥ 2^m` (`p427StepS`,
  `p427_step7_sum`, `Proposition427Step7.lean`); items 2-3, (4.154^ā) per term for the `G^ā` terms (Step 2's reduction
  to (4.149), filled gap: printed for `H`): `Y_ρ = ∫ η_ρ^ā ā∇G^ā · ∇φ_e = O_s(C)` for every real `ρ ≥ 1` and every
  datum, by (4.149) (`m = 2`, `L = κρ`) against the test field `ā∇Ψ_ρ` with `‖(ā∇Ψ_ρ)_j‖_{H²(B_L)} ≤ Cρ^{-3}` and
  `Corrector.ae_grad_eq` (`p427TestField`, `p427_step2_term`), so that Step 7 needs no input
  (`p427_step7_sum_of_step2`, `Proposition427StepsRandom.lean`); item 2, (4.150^ā): almost surely, for all `0 < r ≤
  R`, `(φ_e ∗ Φ^ā_r)(0) − (φ_e ∗ Φ^ā_R)(0) = ∫ ā∇H^ā · ∇φ_e` in a frame `U ā v = λ ⊙ U v`, by the fundamental theorem
  of calculus along the times `λ_k(r² + (R² − r²)u)`, one integration by parts per frame direction, Fubini and `∇H^ā =
  ∫_{r²}^{R²} ∇Φ^ā(t, ·) dt` (`p427_heatField_eq`, `p427_integral_adaptedHeat_sub_eq`, `p427_ae_formula_4_150`,
  `Proposition427StepsRandomH.lean`); (4.154^ā) for the `H^ā` terms at the scales `ρ = r2^k`, `k ≥ 1`, under the
  erratum E-4.154-scale: `∫ η_ρ^ā ā∇H^ā · ∇φ_e = O_s(C exp(−c(ρ/R)²))` for every real `ρ ≥ 1`, `0 < r ≤ R` and every
  datum, by the middle display at the scale `ρ` (`p427_norm_iteratedFDeriv_heatPotential_le_scale`, and for `H^ā =
  D⁻¹H(Q⁻¹ ·)` `p427_norm_iteratedFDeriv_adaptedHeatPotential_le_scale`), (4.155) at the scale `ρ`
  (`estimate_4_155_scale`) and (4.149) at `L = κρ` for a general test field (`p427FieldTest`, `p427_step2_field`,
  `p427_step2_heat_term`, `Proposition427StepsRandom3.lean`); Step 1, the concrete partition (`m = 3`): `χ(v) =
  smoothTransition(4(1 − v)/3)`, `η̂(u) = χ(u) − χ(4u)` supported in `[1/16, 1]`, `η_0 = χ(·/r²)`, `η_k =
  η̂(·/(r2^k)²)`, supported in the printed `A_k` in the metric of `ā`, `Σ_{k≤N} η_k = χ(·/(r2^N)²)`
  and `Σ_k η_k^ā ≡ 1` (`p427PartCutoff`, `p427_tsum_partCutoff_eq_one`, `p427PartProfile_props`,
  `Proposition427StepsRandom2.lean`); (4.154^ā) at `k = 0`, `∫ η_0^ā ā∇H^ā · ∇φ_e = O_s(C)` for `1 ≤ r ≤ R`, as printed
  with `exp ≤ 1`, by (4.155^ā) and (4.149) at `L = κr` (`p427_step2_ball_term`); (4.157^ā) per term, `O_s(C((ρ/r)³
  exp(−(a/16)(ρ/r)²) + ρ/R))` for `r ≤ ρ ≤ 2R`, `r² ≤ 4aρ²`, from (4.158^ā) on `|Q⁻¹x| ⩾ r/2` (Filled gap: AKM applies
  (4.158), stated for |x| ⩾ r, on A₁, which reaches |x| = r/2; the bound holds there with a larger constant. From
  (4.158) at `r/2` and the finite heat band `∫_{r²/4}^{r²} Φ`: `estimate_4_158_half`, `estimate_4_158_half_adapted`,
  `Proposition427Green.lean`), (4.152^ā) and (4.149) at `L = κρ` (`estimate_4_157_field`, `p427_step3_term`), and its
  sum over `k ∈ {1, …, k*}` for the partition above (`a = 1/16`, `c = a/16 = 1/256`), `Σ_k |∫ η_k^ā ā(∇G^ā − ∇H^ā) ·
  ∇φ_e| = O_s(C)` (filled gap, the two elementary sums; `p427_step3_sum`,
  `Proposition427StepsRandom4.lean`); (3.106) for the adapted kernel, `|E(Φ^ā(t) ∗ ∇φ_e)(x)| ≤ C e^{-ct}` for
  `t ≥ 1/2`, every datum and `|e| ≤ 1` (`p427_expectation_adaptedHeat_grad`, `Proposition427AdaptedHeat.lean`):
  Step 1 (filled gap) is (3.106) for `Φ` at heat times `s ≥ 1/4` from Lemma 3.23 (one datum, `e ∈ ∂B₁`, `r ≥ 1`)
  by `ae_corrector_ae_eq_correctedField_l417` and linearity, heat times in `[1/4, 1)` by the trivial bound
  `E ∫ Φ(s, w − y)|∇φ_e(y)| dy ≤ M` (`p427_expectation_heat_grad`, `p427_lintegral_heat_grad_le`); Steps 2-3 (ROUTE
  DEVIATION, E-4.27-S6) split `Φ^ā(t) = Φ(t/2) ∗ K_t` in the frame `U` (heat times `λ_k t = t/2 + (λ_k − 1/2)t`,
  `K_t` the frame Gaussian at heat times `(λ_k − 1/2)t`, `K_t > 0`, `∫ K_t = 1`; `p427_adaptedHeatKernel_split`) and
  use Fubini. Print slip: the chain (p. 188) applies (3.106) to `Φ(t/2)` with `t ≥ r² ≥ 1`,
  i.e. at heat times `≥ 1/2`, below the printed range `r ≥ 1` of Lemma 3.23; hence `t ≥ 1/2` for `Φ^ā(t)` and the
  trivial bound at Euclidean heat times in `[1/4, 1)`; Step 7, the expectations, the part from (4.163^ā): `|Σ_{k<n} (E
  S_{k₀+k} − E Y_{k₀+k})| ≤ C` uniformly in `r, k₀, n`, from `E|S_k − Y_k| ≤ 2C (r2^k)^{-δ₅}` (a geometric sum)
  (`p427_step7_expectation_sum_sub`, `Proposition427ExpectationSum.lean`); Step 7 restated for given `δ, C_k,
  J₁^{(δ)}` of (4.163^ā) (one family `S_k` for every Step 7 bound; `p427_step7_sum_of_sk`,
  `p427_step7_sum_of_step2_of_sk`, `p427_step7_expectation_sum_sub_of_sk`, the names without `_of_sk` being
  corollaries) and the random half of (4.167) from (4.163^ā), `Σ_{k<n} |S_{k₀+k} − Y_{k₀+k}| = O_s(C)` uniformly in `r,
  k₀, n` (`p427_step7_abs_sub_sum_of_sk`, `Proposition427ExpectationSum.lean`); Step 4, (4.159^ā) as a random bound
  (Departure from the printed proof, E-4.27-S6 with E-4.154-scale): almost surely `ā∇H^ā · ∇φ_e` is integrable and `∫ ā∇H^ā · ∇φ_e =
  Σ_k ∫ η_k^ā ā∇H^ā · ∇φ_e` (`p427_integrable_heatField_dot`, `p427_hasSum_partCutoff_integral`), the `H^ā` tail
  `Σ_{k>k*} |∫ η_k^ā ā∇H^ā · ∇φ_e| = O_s(C)` for `R ≤ r2^{k*}` by (4.154^ā) at `ρ = r2^k` and Lemma A.4 on `ℕ`
  (`p427_aeOsBound_tsum`, `p427_step4_tail`), and `|∫ ā∇H^ā · ∇φ_e − Σ_{k=1}^{k*} ∫ η_k^ā ā∇G^ā · ∇φ_e| = O_s(C)` for
  `s ∈ [1, 2)` and `1 ≤ r ≤ R ≤ r2^{k*} ≤ 2R`, in a frame `U ā v = λ ⊙ U v` with `Q = Uᵀ diag(√λ)`
  (`p427_step4_random`, `Proposition427Step4.lean`); (3.106) for the kernel of `ā` integrated in time:
  the semigroup of the anisotropic products
  (`integral_anisoKernel_sub_mul_anisoKernel_zero`, `Ch04/Sec03/AnisotropicGaussian.lean`), the gradient semigroup `∫
  ā∇Φ^ā(t) · g = ∫ ā∇Φ^ā(t/2)(y) · (Φ^ā(t/2) ∗ g)(y) dy` (`p427_integral_adaptedHeatField_semigroup`; any matrix
  weight `B` in place of `ā`, for Proposition 6.2: `p427_integral_adaptedHeatField_semigroup_weight`) and `|E ∫ ā∇H^ā
  · ∇φ_e| ≤ C` uniformly in `1 ≤ r ≤ R` (printed `C + C exp(−cr)`) (`p427_expectation_heatGrad_bound`,
  `Proposition427HeatSemigroup.lean`); Step 7, the expectations, `|Σ_{k<n} E Y_{2+k}| ≤ C` uniformly in `1 ≤ r ≤ R ≤
  r2^{n+1} ≤ 2R` from (4.159^ā), `p427_expectation_heatGrad_bound` and (4.154^ā) for `G^ā` at `k = 1`
  (`p427_step7_expectation_Y`); the frame bounds of `Q = Uᵀ diag(√λ)` (`p427_frameRoot_bounds`); the assembly,
  (4.167^ā)-(4.168^ā) with Step 0 at `r` and `R`, (4.150^ā), `k* = n + 1` for `2^n ≤ R/r < 2^{n+1}`, `k₀ = 2`, `m = 3`
  and `s' = max s (3/2)` (`proposition_4_27` and `proposition_4_27_h427`,
  `Proposition427.lean`); the proof fixes `s ∈ (1, 2)` (p. 182), smaller `s` by monotonicity of `O_s` (Filled gap,
  `OsBound.mono_exponent`).
  - k = 1 term: Filled gap.
  - Status (erratum E-4.154-scale; DEVIATIONS.md row
    E-4.154-scale): Departure from the printed proof (erratum E-4.154-scale): Proposition 4.27, Step 2 (p. 183). The printed
    reduction "by (4.149) it suffices that `‖η_k∇H‖_{H²(B_r)} ⩽ C r^{−3} exp(−(r2^k)²/(CR²))`" fails for k ⩾ 1:
    `η_k∇H` is supported in `B_{r2^k}`, not `B_r`, and (4.149) at `L = r2^k` turns the bound `r^{−3}` into `O_s(C
    2^{3k} exp(…))`, which does not give (4.154) or the tail k > k* of Step 4. Same steps at the scale `r2^k`: on
    `A_k`, `|∇^m H| ⩽ C (r2^k)^{−m} exp(−(r2^k)²/(CR²))` (the printed time integral, bounded with `|x| ⩾ r2^{k−2}`
    over `(0, ∞)`), hence (4.155) with `(r2^k)^{−(m+1)}`, `‖η_k∇H‖_{H̲²(B_{r2^k})} ⩽ C (r2^k)^{−3} exp(…)`, and
    (4.154) as printed. k = 0 is as printed.
- **Proposition 4.27, Step 3, the sum over `k` (`p427_step3_sum`).** Filled gap (Proposition 4.27, Step 3,
  pp. 184–185): the print sums the bound `O_s(C 2^{3k} exp(−c2^{2k}) + C R^{−1} r2^k)`
  over `k ∈ {1, …, k*}` by Lemma A.4 without the two sums: `2^{3k} exp(−c4^k) ⩽ (6/c³) 8^{−k}` (`e^x ⩾ x³/6`) and
  `Σ_{k⩽k*} r2^k/R ⩽ 4` (`r2^{k*} ⩽ 2R`). In the metric of `ā` (Departure from the printed proof (erratum E-4.27-S6)), `c = a/16` with
  the cutoff support `|Q⁻¹x|² ⩾ a(r2^k)²`, `a = 1/16` (`estimate_4_158_half_adapted`).
- **Proposition 4.27, field-parametric forms for (6.16)** (helper lemmas, no book
  statement change): `p427_step2_term_of_field`, `p427_step2_heat_term_of_field`, `p427_step2_ball_term_of_field`,
  `p427_step3_term_of_field`, `p427_step3_sum_of_field` (a random field `F` with the conclusion of `p427_step2_field`
  as hypothesis in place of `∇φ_e`; the names without `_of_field` are the case `F = ∇φ_e`) and
  `p427_step6_integral_sub_index` (Lemma A.4 at the weight `∂_lΨ` against the entry `(i, j)`, `l` free;
  `p427_step6_integral_sub` is `l = i`).
  Step 4 (same pattern): `p427_step4_tail_of_field`, `p427_step4_random_of_field` (the field `F`
  with the conclusion of `p427_step2_field`, almost surely Gaussian integrable components and, for the second, jointly
  measurable; local integrability from Gaussian integrability, `p427_locallyIntegrable_of_gaussianIntegrable`;
  helpers `p427_measurable_integral_dot_of_field`, `p427_ae_gaussianIntegrable_grad`, `p427_measurable_cutoff`;
  `Proposition427Step4.lean`); the names without `_of_field` are the case `F = ∇φ_e`.
- **Sign erratum in (4.129), (4.130) and (4.164).** The polarization (4.16) is `IsJ1Maximizer.J1_add_add`. With
  `v = v(·, Φ, -e, 0)` and `a` symmetric it gives
  `q·∫Φ ∇v = J₁(Φ, -e, q) - J₁(Φ, -e, 0) - J₁(Φ, 0, q)` (printed (4.130) and (4.164): `+ J₁(Φ, 0, q)`) and
  `p·∫Φ a∇v = -J₁(Φ, p - e, 0) + J₁(Φ, -e, 0) + J₁(Φ, p, 0)` (printed (4.129): the opposite overall sign).
  Check at `a = 1`: `A₁` is the affine functions, `∇v = q - p`, `J₁(Φ, p, q) = ½|q - p|²`, so the left sides are `q·e`
  and `p·e`. The printed right sides give `½|q + e|² - ½|e|² + ½|q|² = q·e + |q|²` and
  `½|p - e|² - ½|e|² - ½|p|² = -p·e`; the corrected ones give `q·e` and `p·e`. With the printed `+` in (4.130) the
  deterministic parts do not cancel (`q·ā⁻¹q` is left over); with the corrected signs
  `h(-e, q) - h(-e, 0) - h(0, q) = q·e` and `-h(p - e, 0) + h(-e, 0) + h(p, 0) = p·āe` for `h = homogenizedJ1`.

## Section 4.6: Remark 4.28, (4.169), the statement (`Ch04/Sec06/Remark428Statement.lean`)

- `QSH.remark_4_28_statement`: (4.169), p. 188, in `d = 2`: for `f ∈ H²(ℝ²)` with
  `∫ f = 1` and `s ∈ (0, 2)` there is `C(f, s, Λ)` with `|(φ_e ∗ Φ_r)(x) − (φ_e ∗ f_r)(x)| ≤ O_s(C)`
  for `e ∈ B₁`, `r ≥ 1` and every `x`, `f_r = r^{−2}f(·/r)`; both convolutions exist a.s. (first
  conjunct, as in `theorem_4_1_oscillation_log`).
- ERRATUM (E-4.28-f): the printed `f ∈ H²(R²)` is too weak for the printed proof; hypotheses (A1)
  `∀ i, Integrable (g [i])` (`∇f ∈ L¹`, used on p. 189) and (A2) `∫ |z||f(z)| dz < ∞` added (binder
  `∀ g, IsSobolevFamily 2 f g → …`). The exercise estimate (p. 189) is used in its `L¹` form
  `‖w(t, ·)‖_{L¹} ≤ C r t^{−1/2}` (mass zero and (A2)), which is what the printed display for
  `t > r²` consumes. The closing paragraph ("by density, we only require that f ∈ W^{1,1}") is not
  formalized; `W^{1,1}` alone also lacks (A2).
- Quantifier order (D5-unif, bounded-class form): `C = C(M, s, Λ)` is chosen before `f` and
  the law, uniform over `‖f‖_{H²} + ‖∇f‖_{L¹} + ∫ |z||f| ≤ M` (`‖f‖_{H²}` as the sum of the `L²` norms
  of the family entries of length `≤ 2`); the printed `C(f, s, Λ)` depends on `f` through these
  quantities, and Lemma 9.14 for `d = 2` uses it at `f = P̄(1, ·)`, which depends on the law.
  Stronger than printed (uniform `C` over a bounded class): the printed proof gives it; Lemma 9.14 for `d = 2` needs it.
- The proof `remark_4_28` below supplies the statement by the argument of Proposition 4.27. The
  statement is frozen (erratum E-4.28-f, bounded-class form).
  Consumer: Lemma 9.14 for `d = 2` with `f = P̄(1, ·)` (p. 374).

## Section 4.6: Remark 4.28, (4.169) (proved; `Ch04/Sec06/Remark428*.lean`)

- **Remark 4.28 (proved), `QSH.remark_4_28 : remark_4_28_statement`** (`Ch04/Sec06/Remark428.lean`).
  The statement is the one above (erratum E-4.28-f, bounded-class form). The modules:
  `Ch04/Sec06/Remark428Kernel.lean`, the deterministic side of the
  difference of kernels `g = f_r(x - ·) - Φ_{x,r}` (pp. 188–189): mass zero, `‖g‖_{L¹} ≤ ‖f‖_{L¹} + 1`,
  `‖∂ᵢg‖_{L¹} ≤ r⁻¹(‖∂ᵢf‖_{L¹} + 4)` (the `‖∇f_r‖_{L¹} + ‖∇Φ_r‖_{L¹}` of p. 189), `∫|z - x||g| ≤
  r(∫|z||f| + 4)` (for the `L¹` form of the exercise estimate, p. 189), `‖f‖_{L¹} ≤ |B₁|^{1/2}‖f‖₂ + ∫|z||f|`,
  the weak gradient and the heat calculus of `g`, and the filled gap (E-4.28-f) of the small times:
  the unit-ball Sobolev sum `∫ ‖u‖_{L²(B₁(w))} dw ≤ C(‖u‖_{L¹} + ‖∇u‖_{L¹})` in `d = 2`
  (`Remark428.exists_lintegral_eLpNorm_ball_le`). `f` enters only through `‖f‖₂`, `‖∇f‖_{L¹}` and `∫|z||f|`.
  Also `Ch04/Sec06/Remark428Heat.lean` (deterministic, every `d`): the heat-flow identity of pp. 188–189 on
  a time window `[t₁, t₂]`, `∫ g (φ ∗ Φ(t₁) − φ ∗ Φ(t₂)) = ∫_{t₁}^{t₂} ∫ ∑_j ∂_jg (Φ(t) ∗ ∂_jφ) dt`
  (`Remark428.integral_mul_heatSmooth_sub_eq`), for `φ` with `HeatCalculusData φ ∇φ` and `g, ∇g ∈ L¹`, under the
  integrability of `|g| (Φ(2t₂) ∗ |∂_jφ|)` and `|∂_jg| (Φ(2t₂) ∗ |∂_jφ|)`. Filled gap (E-4.28-f): the print takes
  the identity for granted; proof by `∂_tΦ = ΔΦ`, one weak integration by parts of `φ` against `∂_jΦ(t, z − ·)`,
  one of `g` against `Φ(t, · − y)`, and Fubini in `(y, t)`, `(z, y)`, `(z, t)`. `f` does not enter this module.
  Also `Ch04/Sec06/Remark428Pieces.lean`: the piece `t ∈ (1, T)` as printed
  (p. 189, `Remark428.aeOsBound_pieceOne`):
  `|∫ u (φ ∗ Φ(1) − φ ∗ Φ(T))| ≤ O_s(2C₀√T(∑ⱼ‖∂ⱼu‖_{L¹} + ρ))` from the identity, (4.2) at the scale
  `√t` (`theorem_4_1_gradient`) and Lemma A.4 in `(t, y)`; the a.s. integrabilities of the identity
  by Lemma A.4 in `y` with the Gaussian averages of `|∇φ|` in `O_σ`
  (`Remark428.exists_absGradBound`, from (3.87) on unit balls). Deterministic inputs of the piece
  `t > T` (p. 189): the
  exercise estimate in its `L¹` form (erratum E-4.28-f), `‖Φ(τ) ∗ u‖_{L¹} ≤ 8τ^{-1/2}∫|z − x||u|`
  for `∫ u = 0` (`Remark428.lintegral_abs_heatSmooth_le`), and `∇w(t) = w(t/2) ∗ ∇Φ(t/2)` paired
  with `∇φ` (`Remark428.integral_mul_heatGradConv_eq_half`).
  Also `Ch04/Sec06/Remark428PieceTwo.lean`: the piece `t > T` (p. 189,
  printed route, `Remark428.aeOsBound_pieceTwo`, `T ≥ 4`):
  `|∫ u (φ ∗ Φ(T))| ≤ O_s(32C₀(12∫|z − x||u| + 1)·2T^{-1/2})` from the identity on `(T, 4ⁿT)`,
  `∇w(t) = w(t/2) ∗ ∇Φ(t/2)`, the inner factor `|∂ⱼΦ(t/2) ∗ ∂ⱼφ| = O_s(16C₀t⁻¹)` through
  `∂ⱼΦ(t/2) = ∂ⱼΦ(t/4) ∗ Φ(t/4)` and (4.2) at `√(t/4)` (`Remark428.osBound_heatGradConv_half`),
  the `L¹` exercise estimate (erratum E-4.28-f) and Lemma A.4 in `(t, y)`. Filled gap (E-4.28-f): the limit
  `T' → ∞` of the identity, `∫ u (φ ∗ Φ(4ⁿT)) → 0` a.s. by mass zero, (4.133), (4.2) at `√(4ⁿT)`
  and Lemma A.4 in `z` and on `ℕ` (`Remark428.ae_tendsto_integral_mul_heatSmooth`); the a.s.
  measurability of `∫ u (φ ∗ Φ(T₀))` as an a.s. limit
  (`Remark428.integrable_aemeasurable_integral_mul_heatSmooth`). For `g = f_r(x − ·) − Φ_{x,r}`
  (`Remark428.aeOsBound_kernelDiff_heatSmooth_one`): `|∫ g (φ_e ∗ Φ(1))| ≤ O_s(C(1 + ‖∇f‖_{L¹} +
  ∫|y||f|))`, the pieces `(1, T)` and `(T, ∞)` with `T = max(r², 4)`. Note: filled gap (E-4.28-f),
  the inner factor of p. 189 needs (4.2) at `√(t/4) ≥ 1`, so the time
  integral is split at `T = max(r², 4)` instead of `r²`; the window `t ∈ (r², max(r², 4))` goes to
  the printed step of the piece `t < r²` (no DEVIATIONS or ERRATA row). The integrabilities trace to
  the identity of `Remark428Heat.lean` (filled gap E-4.28-f).
  Also `Ch04/Sec06/Remark428Rough.lean` (`d = 2`): for every `t ∈ (0, 1]`,
  `∫ |g (φ_e − Φ(t) ∗ φ_e)| ≤ Z ≤ O_s(K c (‖f‖_{L¹} + Σⱼ‖∂ⱼf‖_{L¹} + 9))` almost surely
  (`Remark428.exists_osBound_rough`; at `t = 1` this bounds `I₀ = ∫ g(φ − φ ∗ Φ(1))`), with (4.4) at radius `√2`
  in `Remark428.exists_osBound_sqrt_gaussEnergy` (`∇φ_e = 0` at `Λ = 1`) and the limit `t → 0` in
  `Remark428.tendsto_lintegral_mul_sub_heatSmooth`. Filled gap (E-4.28-f):
  the printed bound on t ∈ (0, r²) uses (4.2) at scale √t, valid only for √t ⩾ 1 (pp. 124, 189). The piece
  t < 1, ∫ g(φ − φ ∗ Φ(1)), is bounded on unit balls B₁(w):
  - the Gaussian Poincaré inequality at time 2 around (Φ(2) ∗ φ)(w), with Jensen and Φ(s) ∗ 1_{B₁(w)} ⩽ CΦ(2, · − w)
    for s ∈ (0, 1], gives ∫_{B₁(w)}(φ − Φ(s) ∗ φ)² ⩽ C∫Φ(2, · − w)|∇φ|², bounded by (4.4) at radius √2;
  - then the d = 2 Sobolev inequality W^{1,1} ⊂ L² on unit balls and Lemma A.4 over the centres.

  The same estimate, uniform in s, gives the a.s. integrability and the a.e. measurability (limit s → 0).
  Also `Ch04/Sec06/Remark428Measurable.lean` (`d = 2`), under the same filled gap (E-4.28-f):
  the first conjunct of (4.169) (`Remark428.ae_integrable_remark428`; `g φ_e =
  g(φ_e − F₁) + g(F₁ − F₁(x)) + F₁(x) g`, the middle term by (4.133) and (4.2) at radius `1` with Lemma A.4 in `z` on
  `|z − x||g|`, `Remark428.ae_integrable_kernelDiff_mul_heatSmooth_sub`), the a.e. measurability of the difference
  (`Remark428.aemeasurable_remark428`: `∫ g φ_e = lim ∫ g F_{sₙ}`, `sₙ → 0`, each term `∫ g · gradHeatIncrement`
  measurable by mass zero), and `I₀` with `C(s, Λ)` chosen before the law and `f`:
  `|∫ g(φ_e − F₁)| ≤ O_s(C(‖f‖_{L¹} + Σⱼ‖∂ⱼf‖_{L¹} + 9))` (`Remark428.exists_aeOsBound_smallTimes`, exponent `max s 1`).
  The assembly (`Ch04/Sec06/Remark428.lean`, p. 189 "Combining the above yields (4.169)"): almost
  surely the difference is `−∫ g φ_e = −(I₀ + ∫ g F₁)` (`Remark428.ae_abs_remark428_le`), with the cut points `1` and
  `T = max(r², 4)`; `I₀` on `(0, 1]` by `exists_aeOsBound_smallTimes` (filled gap E-4.28-f),
  `∫ g F₁` on `(1, T)` and `(T, ∞)` by `aeOsBound_kernelDiff_heatSmooth_one` (filled gap
  E-4.28-f, the window `(r², max(r², 4))`; filled gap E-4.28-f, the limit `T' → ∞` of `Remark428PieceTwo.lean`; the exercise
  estimate in its `L¹` form, erratum E-4.28-f), with (4.2) from `theorem_4_1_gradient` (`exists_gradBound`). At
  `Λ = 1`, `∇φ_e = 0` a.s., `F₁` is constant and `∫ g F₁ = 0`
  (`Remark428.ae_integral_kernelDiff_mul_heatSmooth_one_eq_zero`). The pieces are summed at the exponent
  `max s 1` (`AEOsBound.add`), then `OsBound.mono_exponent` to `s ∈ (0, 2)`. Constant (D5-unif):
  `C = (2e − 1)^{1/s}(C₁((|B₁|^{1/2} + 2)|M| + 9) + C₀(4(|M| + 9) + 64(12(|M| + 4) + 1)))` with `C₁(s, Λ)`, `C₀(s, Λ)`
  chosen before `f` and the law; `f` enters through `‖f‖₂`, `Σⱼ‖∂ⱼf‖_{L¹}` and `∫|z||f|`, each `≤ |M|`. The
  route does not use Proposition 4.27: (4.2) is proved for every `s ∈ (0, 2)`.

## Section 4.6: Theorem 4.1 (`Ch05/Sec04/Theorem41*.lean`, `Ch04/Sec04/CorrectorHeatCalculus.lean`)

- **What is proved.** (4.2) and (4.3) for every `s ∈ (0, 2)` (`theorem_4_1_gradient`, `theorem_4_1_flux`) and (4.4) for
  `s ∈ (0, 1)` (`theorem_4_1_energy`), for every homogenization datum `S`, `e ∈ B₁`, every centre `x` and `r ≥ 1`, with
  constants chosen before the law. The frozen statement E1 also follows from (4.2) at `s = 1`
  (`averagedCorrectorGradient_of_theorem_4_1_gradient`); E1 also has a second proof in the library.
- **Route.** The book's Step 1: (4.127) from Theorem 4.6 (`J1Heat_sub_homogenizedJ1`), (4.128) from Lemma 4.17 at
  `α = d/2` (`maximizer_distance_corrector_l41`), and the polarization identities with the corrected signs (see the
  Lemma 4.25 section above for the erratum in (4.129), (4.130) and (4.164) and the check at `a = 1`). The identities are
  proved for arbitrary `e, p, q` (`Theorem41Polarization.lean`); the slopes `−e`, `½e_k` and `½(½e_k − e)` stay in `B₁`,
  and `J1Structure.J1_smul_smul` brings `p − e` back to `B₁`.
- **(4.4) only for `s < 1`** (consequence: E-4.125-energy, Theorem 4.24, energy term; Section 4.6: (4.126) and
  Appendix D). It is (4.127) at `(−e, 0)` together with the energy reading of Lemma 4.25, whose range is
  `s < 1` by the book's argument (Lemma 4.25 section). Statement erratum E-4.4-s (p. 174; cross-referenced
  with E-4.138-s): (4.4) is proved for s ∈ (0, 1). For s ∈ [1, 2) the printed step (the triangle inequality with (4.128)) bounds
  the nonnegative quadratic term `½∫Φ_r δ·aδ` only as `O_{s/2}(Cr^{−d})`, s/2 < 1 (ERRATUM E-4.4-s / E-4.138-s). Not
  shown false. Slightly larger s is reachable in d ⩾ 3 through (4.5).
- **A slip in (4.132).** The book interpolates (3.87), `O_{2+ε}(C)`, and (4.2), `O_{s₁}(C r^{-d/2})`
  with `s₁ < 2`, by Lemma A.3 and states `|∫Φ_{x,r}∇φ_e| ≤ O_s(C r^{-d/s̄})` for every `s < s̄ = 2 + ε`. At the decay
  `r^{-d/s̄}` Lemma A.3 forces the weight `t = 2/s̄` and gives only `s < s̄²/(2(s̄ − 1)) = 2 + ε²/(2 + 2ε)`, which is below
  `s̄`; a direct tail computation gives the same threshold. The fix states (4.132) in that range (still above 2). The rest
  of the proof needs only some `s > 2` and `d/s̄ > 1`, so the conclusions of Theorem 4.1 are unchanged. The interpolation
  is `OsBound.interpolate` and `OsBound.interpolate_rpow_neg_div` (`Theorem41Interpolation.lean`).
- **A filled step for (4.132) at every centre.** The book's (3.87) is on `B₁`, and the coefficient field is only
  `ℤ^d`-stationary; unit balls at lattice points do not cover `ℝ^d` for `d ≥ 5`. The same proof gives (3.87) on every
  ball of radius `ρ ≥ 1` (`exists_corrector_gradient_all_radii_bound`), which covers `ℝ^d` from lattice points once
  `ρ ≥ √d/2`.
- **Unit ellipticity in (4.5) and (4.6).** At `Λ = 1` the prescribed
  corrector has zero gradient almost everywhere. Take the zero stationary
  potential in (4.5). The unit-cell mean fixes the additive constant, so
  uniqueness holds. In (4.6), any potential is spatially constant almost
  everywhere. The heat average equals that constant and the ball oscillation
  vanishes. See `Ch05/Sec04/Theorem41PotentialEndpoint.lean`. The statement
  `theorem_4_1_oscillation_sqrtLog_statement` of (4.7) includes equality.
- **Step 2, (4.5)-(4.7).** (4.5) for `d ≥ 3` (`theorem_4_1_stationaryCorrector`), (4.6) in `d = 2`
  (`theorem_4_1_oscillation_ball`) and (4.7) with `log` in place of `log^{1/2}` (`theorem_4_1_oscillation_log`), all
  by the book's route: (4.131) is Lemma 4.19 at `σ = 1`; (4.133) comes from the heat calculus of the corrector
  potential (`Corrector.ae_heatCalculus`, `Corrector.ae_abs_heatAverage_sub_le`); (4.136) and the large-scale limit
  from Lemma A.4 for series (`theorem_4_1_heatAverage_doubling`, `theorem_4_1_largeScaleLimit`).
  - The small scales of (4.134) use the scale-one energy bound of Lemma 4.17 (`lemma_4_17_corrected_energy`) in
    `d = 2`, and (3.87) on lattice cells for (4.5) at `R = 1` (`theorem_4_1_localBoundAtOne`).
  - In (4.148) the integral `∫_{r²}^{R²} t⁻¹ dt` is a finite sum over radii `ρ_k` with `ρ_{k+1}² ≤ 2ρ_k²`; each step
    uses only (4.2), (4.133) and Lemma A.4.
- **(4.7) with `log^{1/2}`, from (4.147) as a named input** (`theorem_4_1_oscillation_sqrtLog_of_estimate_4_147`,
  `Ch06/Sec04/Theorem41OscillationSqrtLog.lean`): `h427` (Proposition 4.27 in the form of `proposition_4_27_h427`, as in
  `lemma_9_14_of`) gives `theorem_4_1_oscillation_sqrtLog_statement`, by the printed comparison with
  `φ_e ∗ Φ_{R+|x−y|}` and (4.146). Filled gaps: "by stationarity, x = 0" with `ℤ²`-stationarity is
  `Lemma915.scale_two` (lattice point `⌊x⌋`, then (4.146)); `r ≤ R < 2r` by (4.148)'s argument; `Λ = 1` by the zero
  corrector. Proved: `theorem_4_1_oscillation_sqrtLog : theorem_4_1_oscillation_sqrtLog_statement`
  (`Ch06/Sec04/Theorem41OscillationSqrtLogProof.lean`), the `_of_` theorem at `proposition_4_27_h427`.
- **The normalization `(φ_e)_∞ = 0` in (4.5).** A corrector here fixes `φ_e` only through `∇φ_e`, so the potential
  may carry an additive constant that depends on the field, and the limit `(φ_e)_∞` of `φ_e ∗ Φ_{2^n}(0)` need not be
  measurable. The candidate `φ_e − (φ_e)_∞` does not see that constant: it is rebuilt from `∇φ_e` alone (heat
  increments, ball averages and Lebesgue differentiation, `Corrector.stationaryPotential`), which makes it jointly
  measurable; it is stationary because the limit is the same at every centre. It is then centred by its expected
  mean on `□₀` (the reading `E ⨍_{□₀} φ_e = 0` of (4.5)), and it is unique by ergodicity
  (`ae_eq_of_stationary_potential`).

## Section 4.4: Lemma 4.19 (`Ch04/Sec04/MultiscalePoincare*.lean`, `Ch04/Sec04/Lemma419.lean`)

- **What is stated.** (4.72) for the heat extension `w(t) = Φ(t) ∗ f` (`heatSmooth`) of every measurable `f` with
  `∫ Ψ_R f² < ∞`, `Ψ_R = expMask d R` the weight (4.71), for every `R > 0` and `σ ∈ (0, 1]`, with `C = C(d)`
  (`lemma_4_19`). The book states it for solutions of the heat equation in the growth class of (4.71). Every use in
  the book is for a heat extension: Lemma 4.20, (4.5)-(4.6) in the proof of Theorem 4.1, and (6.15)-(6.16). The book's
  solutions in that growth class are heat extensions by uniqueness for the heat equation, which is not formalized
  here.
- **Route.** The book's: `d/dt ∫ Ψ_R w²`, Young's inequality on the cross term, absorption of the supremum over
  `(0, (σR)²]`. Filled steps: the integration by parts is done against a smooth weight comparable to `Ψ_R`
  (`smoothExpMask`, `|∇ψ| ≤ ψ/R`, `e⁻¹ Ψ_R ≤ ψ ≤ Ψ_R`), first for smooth compactly supported `f`
  (`lemma_4_19_smooth`, `C = 8e`); then `f ∈ L²(Ψ_R)` by density, with Fatou for the energy term
  (`lemma_4_19_energy`, `∫₀^T ∫ Ψ_R |∇w|² ≤ 6e ∫ Ψ_R f²`). The comparison of the Gaussian with the exponential
  weight is Jensen's inequality in `L²(Ψ_R)`.

## Section 4.4: An auxiliary argument for Lemma 4.21 from high-contrast excess decay (`Ch04/Sec04/`)

- **The zoom of Lemma 4.21** (pp. 157-158). The book zooms from the intermediate radius `S` to
  `r` with the `k = 1` regularity of Theorem 3.8. The auxiliary proof uses the excess-decay
  clause of the high-contrast homogenization theorem at an exponent `ϑ < 1`, transported from
  ellipsoids to balls (`QSH.ballExcessDecay`). The decay `(r/S)^ϑ` then closes the exponent budget
  `(r/S)^ϑ S^{-β} ≤ r^{-γ}` only when the fluctuation exponent `β` of the class of laws is larger
  than the construction exponent `α` (`QSH.exists_slope_budget`), so the single-slope estimate is
  proved on the classes of laws with the linear estimate at an exponent `β > α`
  (`QSH.slopeEstimateOnClass_of_linear_finiteBall`), and the auxiliary proof of (5.85) uses the construction exponent
  `d/2 - h` (`QSH.localizedEnergy_of_observation`, `QSH.localizedEnergy_of_finiteBall_linear`).
- **The observation step** is split into a deterministic finite-ball observation for
  `a`-harmonic functions (`QSH.FiniteBallObservation`, a hypothesis of these theorems) and the
  observation of the smoothed correctors (`QSH.smoothedCorrectorObservation_of_gaussianGradient`).
  For the latter, the truncated Gaussian observation of `φ - c` at `y ∈ B_{S/θ}(z)`, with `c` the
  cut-off Gaussian mean, is bounded along the segment from `z` to `y` by the Gaussian averages of
  `∇φ` (`QSH.abs_truncated_observation_le`), and the squares of these averages are averaged over
  the segments, which is `O_{s/2}` by Lemma A.4 below the exponent one
  (`QSH.osBound_sqrt_segmentAverage`). The cutoff is taken at `R = S r^{ε'}`; its error terms are
  Gaussian tails, and the smallness on the event `{X ≤ r}` comes from the oscillation bound of the
  correctors on `B_R(z)` above the minimal scale.
- **The finite-ball observation** (Lemma 4.20 and its transfer, pp. 152-155). The book proves the
  observation (4.73) for the elements of `A_k` with Theorem 3.8 at the order `k` and transfers it to
  general solutions by approximation. `ae_step3Event` applies Lemma 4.20 and
  Theorem 3.8 at order `m`. In the separate compact-test argument the
  finite-ball observation follows (`QSH.finiteBallObservation_of_compactTests`) from a deterministic
  finite-ball estimate with compact tests above a random radius (`QSH.CompactTestFiniteBall`), in
  which the tests may depend on the law through its homogenized matrix: the growth of `∫_{B_t(z)} u²`, `S ≤ t ≤ T`, is controlled by the
  pairings of `u` with finitely many tests supported in `B_S(z)` and the outer term. Each pairing
  differs from the pairing of the Gaussian average of `1_{B_T} u` by at most a Gaussian moment of
  the shifts times `σ` and the growth constant, which is absorbed for small `σ`
  (`QSH.integral_sq_ball_le_of_compactTests`); the observation ball is `B_{2S}(z)`, `θ = 1/2`.
  The estimate with compact tests is proved (`QSH.compactTestFiniteBall`, next section).

## Lemma 4.21: the estimate with compact tests and the frozen statements (`Ch04/Sec04/CompactTest*.lean`, `Ch05/Sec04/FrozenProved.lean`)

- The seven proofs in `FrozenProved.lean` use the printed Lemma 4.21 via
  `flucApproximationEstimates_holds` and Proposition 4.11. In (5.85) the uniform
  fluctuation estimate at `α = d/2` puts every law in the same class before
  Lemmas 4.21 and 4.22 are applied. The compact-test route below is
  an independent argument for the auxiliary single-slope estimates.
- **Lemma 4.20** (`Ch04/Sec04/Lemma420.lean`, `Lemma420Steps.lean`): `lemma_4_20`, at the origin, by the book's route.
  Departure from the printed proof, erratum L420-4.82: in (4.82) the inner variable
  is split at `|z| = r/(2θ)`, the inner part bounded by the Gaussian tail of the heat kernel with (4.74), (4.79). The subscripts
  `y,cr` and `y,δr` in (4.81)-(4.83) are typos for `y,σr`. Departure from the printed proof, erratum E-4.20-scale: the statement holds for
  `r ≥ max(X_s, H(s, k, d, Λ))`; consumers fix `k` first. (4.73) is stated with `r^{-d}` on the right (implies the print for
  `r ≥ 1`); `C`, `θ` independent of `σ`. The estimate enters Step 3 through `ae_step3Event`.
- **An alternative finite-ball bound.** The separate proof uses
  compact tests `QSH.CompactTestFiniteBall d Λ k`, proved for every `d ≥ 2`, `Λ > 1` and `k > 0`
  from the first-order and flux correctors only (`QSH.compactTestFiniteBall`):
  `∫_{B_t(z)} u² ≤ C (∑ₗ Oₗ² + (S/T)^{2k} ⨍_{B_T(z)} u²) (t/S)^{2k} |B_t|` for `S ≤ t ≤ T` above a
  random radius at every center, where `Oₗ` are the pairings of `u` with finitely many rescaled
  compact tests at the scale `S`. The absorption of the tests into the truncated Gaussian
  observation gives the finite-ball observation (`QSH.finiteBallObservation_of_compactTests`).
- **Flux correctors and the tensor identity.** For the symmetric part `Dₛ` of the homogenized
  matrix, the profile `ρ` and the partner `χ` with `Dₛ∇χ = yρ` (`QSH.adaptedRho`, `QSH.adaptedChi`)
  give `∂_b ρ_b = b L χ_b`, `L = -∇·Dₛ∇`. The pairing of a solution with `L χ_b` is computed with
  the tensor identity of Section 3.3, that is with the first-order correctors and the skew flux
  correctors of Lemma 3.17, Lemma 6.1 and Proposition 6.2 above their random scale
  (`QSH.exists_ae_sublinearCorrectorFamily`), in place of a weak flux pairing. So the averages
  `U_t = ρ_{λt} * u` change in the scale at the rate `t^{-|α|-1-μ}` in their derivatives of order
  `|α|`, and `u - U_t` is small by the translation estimate and the Caccioppoli inequality.
  Integrating the derivatives of order `< ⌈k⌉` outwards and those of order `⌈k⌉` inwards and
  absorbing gives the estimate (`QSH.compactTest_core`).
- **Tests depending on the law.** The tests are the rescaled derivatives of `ρ` of order `< ⌈k⌉`,
  so they depend on the law through `Dₛ`; `CompactTestFiniteBall` chooses them after the law, while
  their number, their bounds and the constants are chosen before it. The absorption uses only
  these.
- **Random radius.** The correctors above the random scale at the nearest lattice point are
  translated to the center (`QSH.SublinearCorrectorFamily.translate`), so the radius has the
  stochastic integrability of that scale at every center.
- **The seven frozen statements.** The proofs in `Ch05/Sec04/FrozenProved.lean`
  use `uniformLocalizationEstimates_holds` and the printed fluctuation argument
  `flucApproximationEstimates_holds`. For E6, take `α = d/2` and use
  `exists_uniform_flucEstimateAt_half_dim` in `localizedEnergy_of_uniformApproximation`.
  The separate implications from compact tests are in `FrozenFromCompactTests.lean`.
- **Lemma 4.21 as printed, Step 6: quantitative (4.88)** (`Ch04/Sec04/Lemma421PrintedFrame.lean`).
  Filled gap: the frame constant `√m/(2d)` on `{r ⩾ r₀ ∨ Y_γs}`, by (4.87),
  minimality and Steps 3 and 4 at `v = ℓ_{e_j} + φ_{e_j}`. For each of the finitely
  many unit directions take the weak gradient, local square integrability and
  harmonicity of the linearized corrector on their common event of full measure.
  The scalar term of (3.85) gives its centered oscillation on every ball above
  the same random scale as (3.86), at exponent `γs`. These are precisely the
  data of `SublinearCoordinates`. Include the scale in `Y_γs`.
  Apply the lower bound for the corrected coordinates above this scale
  (`QSH.SublinearCoordinates.frame_column`), then perturb the frame
  (`QSH.frame_of_perturb`) and use the spanning conclusion (`QSH.matchedColumns_of_frame`).
- **Lemma 4.21 for `α < d/s`** (`QSH.lemma_4_21_ext`, Proposition 4.11 extension): the printed steps with
  `exponents_421_ext`. Filled gap (Proposition 4.11 extension): for α > d the printed "εm/(1+δ) ⩾ d > α"
  (p. 160) fails ("d > α" holds only for α < d), and the printed m of (4.86) need not give εm ⩾ α(1+δ−ε);
  Step 3 is closed by the Lean bookkeeping γ < εm (`eventually_tail_421`), with the printed m where it gives γ < εm
  and m := ⌈((d ∨ α)(1+δ) + δ)ε^{−1}⌉ + 1 otherwise. Where the printed m
  meets the print but not the Lean bookkeeping γ < εm (s < 1, α ⩽ d), the same larger m: Departure from the printed proof RD-4.21-m
  (DEVIATIONS.md); the printed m wherever it gives γ < εm.
- **Lemma 4.21 as printed, (4.91)** (`QSH.lemma_4_21_printed`, `Ch04/Sec04/Lemma421PrintedStatement.lean`; proof in
  `Lemma421PrintedFrameSteps.lean`, `Lemma421PrintedAssembly.lean`). The
  printed steps: Step 2 (4.94) (`estimate_4_94`) at the maximizer `v'_j` of `J₁(·, Φ_{0,S}, 0, (2Λ)⁻¹ ā e_j)`, chosen for
  each `a` (`v_j = 2Λ v'_j`), with the constant `c` of (4.96) (`HarmonicA1.exists_normalization`); Step 3 (4.99) with the
  absorption (`estimate_4_99_absorbed`); Steps 4-5 (4.101)-(4.102) (`HarmonicA1.column_bound`); the printed `ρ` and its
  `O_s(C r^{−γ})` bound (`column_rhs_le_421`, `printed_column_on_good_event`); Step 6 with the frame of the corrected
  coordinates (`localizationDistance491_le_eventually`), and the cap `2` off `{Y_γs ⩽ r}` (`exists_osBound_of_cap`).
  `Y_γs` is the maximum of the scales of Lemma 4.20 (at `k = m` and `k = 1`), of the corrector family at `γs` (the
  sublinearity scale), of Definition 4.5 (Proposition 4.3 and Proposition 3.21 at `Φ_{0,S}`), of Lemma 3.17 ((3.86)) and
  of the deterministic `r₀`; all are `O_γs(C)`. Route (step 4, slope form): the energy of `u_j` on `B_T`
  in (4.102) is bounded through the slope of the Step-4 correction, `φ' = k + Σ b_i (x_i + φ_i)` a.e. on the event of the
  description of `A₁` (`SublinearCoordinates.exists_ae_eq_slope`), with `Σ|b_i| ≤ d 2^{d+2} ‖φ'‖_{L̲²(B_S)}/S`
  (`SublinearCoordinates.slope_le`). Filled gap (Step 5): the print's `‖∇u_j‖_{L̲²(B_T)} ⩽ C` (p. 161) is
  bounded through that slope; the bound is random through `Z` and enters `ρ` (`HarmonicA1.column_bound`). Filled gap
  (Step 3): Lemma 4.20 has no `1_{B_T}`; the remainder of (4.93) for `ũ_j − v_j` is bounded by
  Theorem 3.8 (i)_m, (3.27) and the Gaussian tail, and absorbed (`estimate_4_99_absorbed`). The constant `C₀` of (4.87) is
  `max(4Λ(2Λ)^{1/2}(2d(1 + C₃²))^{1/2}, 128 Λ^{1/2} 2^{d/2}(1 + C₁))`, `C₃` of (3.86) and `C₁` of the corrector family.

- **Lemma 4.22 from (4.91), at every centre** (`QSH.flucApproximationEstimates_holds`, `QSH.lemma_4_22_origin`,
  `Ch04/Sec04/Lemma421Bridge.lean`, `Ch04/Sec04/Lemma421BridgeTranslate.lean`). The printed proof
  (pp. 162–163): (4.91) from `lemma_4_21_printed`; the approximation properties "we can thus find `u ∈ A₁` and
  `w ∈ V_r^δ`" by homogeneity (`approximation_of_distance491`); (4.104) from (3.86) (Lemma 3.17 at `γs`) through the
  Gaussian energies of the corrected coordinates and their Gram bound (`integral_heatKernel_correctedColumn_le`,
  `localizationApproximationAtUniform_of_distance491`); the perturbation lemma
  (`LocalizationApproximationAtUniform.abs_sub_le`). The approximation clauses come from (4.91), not from the
  corrected-coordinate closeness. Filled gaps: the sup norm of the library's tuples against `L²(Φ_r^δ)` (factor `√d`)
  and the full heat norm of `A₁(Φ_r)` against the truncated one (factor `1 + κ`); the event `{X ≤ r} ∩ {R ≤ r}` (minimal
  scale of Lemma 3.17, deterministic radius), with the cap `localizationCap d Λ` off it; the passage from the origin to
  the centre `z` by the real translation of the law (`flucLaw_map_translate`, `J1Heat_translate`,
  `localizedJ1_eq_translate`). Status: proved.

## Appendix D: Propositions D.1, D.2 and D.5, Lemmas D.3 and D.4 (`AppD/`)

- **Remark D.6, D6-frac repair (i), the extension by zero for `βq < 1`** (`AppD/FractionalZeroExtension.lean`,
  `AppD/FractionalHardyGeometry.lean`, `AppD/FractionalHardy.lean`; library, filled gap). The proof of Remark D.6 (p. 497)
  uses that a test `h ∈ C_c^∞(B₁)` has `[h]_{W^{β,q}(ℝ^d)} ≤ C ‖h‖_{W^{β,q}(B₁)}` for `βq ≠ 1`. Proved for `βq < 1`:
  the split of the Gagliardo integral with the tail `∫_{ℝ^d \ B₁} |x − y|^{-d-βq} dy ≤ C (1 − |x|)^{-βq}`
  (`fractionalSeminorm_rpow_le_of_support`), the fractional Hardy inequality on `B₁` by averaging over balls deeper in `B₁`
  (`lintegral_hardy_weight_le`; the cone volume bound `volume_hardyCone_shell_le` by scaling), and the zero extension for
  tests (`fractionalSeminorm_rpow_le_of_test_of_lt_one`). `βq > 1`: `zeroExtensionBoundGT1` (`AppD/FractionalHardyGT1.lean`; next entry).
- **Remark D.6, local statements** (`AppD/RemarkD6Statements.lean`). `sobolevNormOn` and
  `negativeSobolevNormBall` are the norms (B.3)/(B.4) on `B₁`, unnormalized, summed over multi-indices (a factor `C(α, d)` from
  the book's sum over words). The class of `u` in (D.26)-(D.28) is narrower than all distributions in `W^{-α,p}(B₁)`: `u` is a
  function in `L^p(Ψ)` (it covers the functions `f_ε` of Section 4.6, which is the use). (D.28) is stated for every `α > 0`, as
  printed. (D.27) takes `C` after `α`, as printed. STATEMENT ERRATUM D6-frac (repair (i)):
  (D.27) excludes `(α − ⌊α⌋)·p/(p−1) = 1` and (D.28) excludes `α − ⌊α⌋ = 1/2`, the critical
  exponent at which the zero extension bound behind "localize in (D.22)" (p. 497) fails (`H^{1/2}_{00}(B₁) ⊊ H^{1/2}_0(B₁)`);
  the (B.4) norm on `B₁` of the tests is kept; the constant may depend on `|(α − ⌊α⌋)q − 1|`.
  Proofs: (D.26) for `p > 2` `remarkD6_D26` (`AppD/RemarkD6Local.lean`: Step 2 of Proposition D.1, pp. 492–494, with the weight `Ψ = exp(−|x|)`, Taylor order `k = ⌊m/2⌋ + 1`; filled gaps: the contraction of the heat flow in `L^p(Ψ)`, `lintegral_expWeight_rpow_heatKernel_le`, and the times `τ = 3/8`, `1/2` of (D.24)); (D.27) `remarkD6_D27` and (D.28) `remarkD6_D28` without hypothesis; the zero extension bound
  `[h]^q_{W^{β,q}(ℝ^d)} ≤ C (‖h‖^q_{L^q(B₁)} + [h]^q_{W^{β,q}(B₁)})` for tests `h` of `B₁`, `βq > 1`, behind "This allows us to localize in (D.22)" (p. 497),
  the hypothesis `ZeroExtensionBoundGT1` of `remarkD6_D27_of_zeroExtension` and `remarkD6_D28_of_zeroExtension`, is
  proved (`zeroExtensionBoundGT1` (library, filled gap), `AppD/FractionalHardyGT1.lean`, via the fractional Hardy inequality
  `fractionalSeminorm_rpow_le_of_test_of_one_lt`, `AppD/FractionalHardyChain.lean`, `AppD/FractionalHardyOuter.lean`).

- **Lemma D.4** (`lemmaD4`). The maximal function `maximalFunction f` is the centered maximal
  function over the open Euclidean balls, with values in `[0, ∞]`; it is lower semicontinuous
  (`lowerSemicontinuous_maximalFunction`), so its `L^p` norm is that of a measurable function. For
  `p < ∞` the proof is the printed one: (D.17) (`volume_lt_maximalFunction_le`) by (D.20)
  (`volume_ball_le_upperPart`), the bound on the radii by Hölder's inequality
  (`volume_ball_lt_of_lt_average`) and the Vitali covering Lemma C.5 (`lemma_C_5`); a filled gap,
  `M f < ∞` a.e. by (D.17) (`ae_maximalFunction_ne_top`); (D.18) and (D.19) by the layer-cake formula
  and Tonelli's theorem (`lintegral_rpow_maximalFunction_eq`, `lintegral_rpow_eq_tail`), combined in
  `lintegral_rpow_maximalFunction_le` with the constant `2^p 5^d p/(p - 1)` of the book.
  For `p = ∞` the constant of (D.16) is read as its limit `2` (`maximalConstant`).
- **Lemma D.3** (`lemmaD3`). `u ∈ H^α(ℝ^d)` is given with its weak derivatives `g l = ∂_{l₁} ⋯ ∂_{l_m} u`
  for the lists of coordinates `l` of length `m ≤ α`, each in `L²(ℝ^d)`, `g (i :: l)` being the weak
  `i`-th derivative of `g l` (`IsSobolevFamily`); `[u]²_{H^α} = ∫ ∑_{|l| = α} |g l|²` is the square of
  the `L²` norm of the tensor `∇^α u`, and `|∇^k Φ(t, ·) ∗ u|²` (`heatGradSq`) is the sum of the squares
  of the convolutions of `u` with the `k`-th derivatives `∂_{w₁} ⋯ ∂_{w_k} Φ(t, ·)` of the heat kernel.
  The integrals are lower Lebesgue integrals, and the time integral is over `(0, ∞)`. The proof is
  the book's: (D.6) is proved for smooth compactly supported functions from the energy identity
  `∫ w(a)² - ∫ w(b)² = 2 ∫_a^b ‖∇w‖²` (`integral_heatSmooth_sq_sub_eq`), integrated in time at every
  point and exchanged with the space integral by Fubini's theorem; the reduction to `k = 1` is the
  book's display: `‖∇^k Φ(t) ∗ u‖ = ‖∇Φ(t/2) ∗ ∇^{k-1}Φ(t/2) ∗ u‖ ≤ ‖∇Φ(t/2)‖_{L¹} ‖∇^{k-1}Φ(t/2) ∗ u‖
  ≤ C t^{-1/2} ‖∇^{k-1}Φ(t/2) ∗ u‖` (semigroup `kconv_heatKernelDeriv_cons`, Young
  `lintegral_enorm_kconv_heatKernelDeriv_cons_le`), giving `k → k - 1` with `t = 2s`
  (`lintegral_heatGradSq_succ_le`), iterated by induction on `k` down to (D.6)
  (`lintegral_heatGradSq_le_of_smooth`); the case `α = 0`
  for `u ∈ L²` follows by density and Fatou's lemma (`lintegral_heatGradSq_le`); for `α ≥ 1` the
  `α` derivatives are moved from the heat kernel onto the weak derivatives of `u`
  (`kconv_heatKernelDeriv_append_eq`), the weak derivative identity being extended from compactly
  supported tests to the derivatives of the heat kernel by the dilated cutoffs of the elliptic
  regularity library (`integral_mul_coordinateDerivative_of_hasWeakPartialDerivative`). The book
  reduces to `α = 0` by considering `∇^α u` in place of `u`, which is this step. Route: the printed proof;
  filled gap: the chain is proved for test functions and extended to `L²` once at the end by density and Fatou's
  lemma.
- **Proposition D.2** (`propositionD2_two`) is proved in the case `q = 2`, `α ∈ ℕ` of (D.3), in which,
  as the book remarks, its left-hand side is that of (D.5) by Tonelli's theorem.
- **Proposition D.2, (D.3), `α ∈ ℕ`, every `q ∈ (1, ∞)`** (`propositionD2_integer`, statement
  `propositionD2_integer_statement`, `AppD/PropositionD2Integer.lean`; book p. 482, proof
  pp. 485–491). `u ∈ W^{α,q}(ℝ^d)` is given with its weak derivatives (`IsSobolevFamilyLp`) and
  `[u]_{W^{α,q}} = ‖∇^α u‖_{L^q}` is `sobolevSeminormLp`. The route is the book's:
  reduction to `α = 0` (p. 485; `heatSquare_lq_le_of_sobolev`, constant `d^α C(k - α, q, d)`);
  (D.8) for `q ∈ (1, 2]` by Steps 1-2 (`heatSquareFunction_lq_le_of_le_two`, `AppD/HeatSquareLow.lean`),
  for `q ∈ [4, ∞)` by Step 3 (`heatSquareFunction_lq_le_of_four_le`, see the next item and erratum
  D2-reverse), for `q ∈ [2, 4]` by Step 4 (pp. 490–491; `heatSquareFunction_lq_le_of_interpolation`):
  the operator `T f = (∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)|² dt/t)^{1/2}` (`heatSquareOp`) is sublinear
  (`heatSquareOp_add_le`: linearity of the convolutions on `L^{3/2} + L^5`, the triangle inequality in
  `ℝ^{d^k}` and Minkowski's inequality in `L²(dt/t)`), bounded on `L^{3/2}` (Step 2) and on `L^5`
  (Step 3), and the Marcinkiewicz interpolation theorem with `p₀ = 3/2`, `p₁ = 5`
  (`marcinkiewicz_interpolation_strong`, `AppD/MarcinkiewiczInterpolation.lean`) gives `L^q`. Filled gap:
  Steps 2-3 are proved for smooth compactly supported `f` and the interpolation splits `f` into
  functions of `L^{3/2}` and `L^5`; the bounds are extended to all of `L^p` by density and Fatou's
  lemma (`heatSquare_lq_le_of_smooth`, used in `eLpNorm_heatSquareOp_le`), which is the book's "`T`
  can be extended to a bounded operator on `L^q`"; the same extension gives (D.8) on `L^q` for
  `q ∈ (1, 2]` and `[4, ∞)` (`heatSquareFunction_lq_le`).
- **Proposition D.2, (D.8) for `q ∈ [4, ∞)`, Step 3** (`heatSquareFunction_lq_le_of_four_le`,
  `AppD/HeatSquareHigh.lean`, `AppD/HeatSquareHighSteps.lean`), for smooth compactly supported `f`
  and `k ≥ 1`. Status: departure from the printed proof, erratum D2-reverse. The proof follows the book's Step 3:
  the comparison step (D.15) (`|∇^k v|²` is a smooth subsolution; comparison with the backward heat
  kernel from `t/2`: `heatGradSq_le_half_average`), (D.13) by Fubini and `t = 2s`
  (`lintegral_heatSquare_mul_le`), (D.14) by duality and density (`lintegral_rpow_le_of_dual`,
  filled gap), the energy identity for `t^k |∇w|² u` (`lintegral_energy_sum`), Hölder with
  `1/q + 1/q + 1/p = 1`, `sup_t t^{k/2}|∇^k v| ≤ C Mf` by (D.9) and Lemma D.4, (D.8) at `p ∈ (1, 2]`
  from Step 2 (`lintegral_heatCross_le`), (D.12) (`heatSquareFn_succ_sq_le`), Young's inequality
  and induction on `k` (`heatSquareFn_succ_le`); the finiteness of the left side of (D.12) before
  the absorption is a filled gap (`lintegral_heatSquareFn_rpow_ne_top`). Erratum D2-reverse:
  the "reverse inequality" closing (D.13) (p. 489) is not given by the
  printed reason (Young's inequality), since `Φ(t) ∗ g` depends on `t`; it is replaced by
  `Φ(t) ∗ g ≤ C(d) Mg` ((D.9)), Hölder and Lemma D.4 (`lintegral_heatSmooth_mul_heatGradSq_le`),
  so the second constant of (D.13) is `C(d, q) 2^k` and the factor of (D.12) changes accordingly.
- **Proposition D.2, (D.4)** (`propositionD2_fractional`, `AppD/PropositionD2Fractional.lean`) is
  proved for `α = m + β`, `m ∈ ℕ`, `β ∈ (0, 1)` and `k ∈ ℕ ∩ (α, ∞)`, with `C(k, α, d)` chosen before
  `q ∈ (1, ∞)` as printed. The space
  `W^{α,q}(ℝ^d)` is given as `u ∈ W^{m,q}(ℝ^d)` with its weak derivatives `g l` along lists of
  coordinates (`IsSobolevFamilyLp`), and `[u]_{W^{α,q}(ℝ^d)}` is `∑_{|w| = m} [∂_w u]_{W^{β,q}(ℝ^d)}`
  with the seminorm (B.2), `[v]^q_{W^{β,q}} = (1 - β) ∫∫ |v(x) - v(y)|^q / |x - y|^{d+βq}` (`fractionalSeminorm`,
  `fractionalSobolevSeminorm`); the sum over lists counts each multi-index of (B.3) with its
  multiplicity, which changes the constant only. The proof follows the book: the reduction R1 from
  `k` to `m + 1` by the semigroup property `∂_j ∂^l Φ(t) ∗ u = ∂_j Φ(t/2) ∗ (∂^l Φ(t/2) ∗ u)` and
  Young's inequality with `‖∂_j Φ(t/2)‖_{L¹} = C t^{-1/2}` (`timeIntegral_le`); the reduction R2
  to `∇^m u`, which moves the `m` derivatives onto `u` (`timeIntegral_add_one_le`); and (D.7) for
  `k = 1` (`lintegral_heatGradSq_one_le_fractional`) by the explicit gradient of the heat kernel,
  the annuli of radii `2^k √t`, Jensen's inequality, the comparison of the sum with an integral in
  `s`, Tonelli's theorem, the change of variables `r = s √t` and the integral in `r`. Status: route
  deviation, erratum D.2-frac: the annulus weights are `2^{k(d+1)} e^{-4^{k-2}}` (printed
  `2^{kd} e^{-4^{k-1}}`), the weight of the integral in `s` is `s^d e^{-s²/64}`, and Jensen's
  inequality takes the weights `2^{k(d+1+α)} e^{-4^{k-2}}`, so that the constant depends only on
  `k`, `α` and `d`.
- **Proposition D.1, the first inequality of (D.2)** (`propositionD1_distribution`,
  `AppD/PropositionD1Distribution.lean`) is proved for `α = m + β`, `m ∈ ℕ`, `β ∈ (0, 1)`, every
  `p ∈ (1, ∞)`, on the class of Remark B.6: `u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p(ℝ^d)` and `S` a finite set of
  lists of coordinates, paired with a test `g` as `∑_{l ∈ S} (-1)^{|l|} ∫ f_l ∂^l g` (`distribPairing`), with heat flow
  `∑_{l ∈ S} ∂^l Φ(t, ·) ∗ f_l` (`distribHeatFlow`). The norm (B.4) is the supremum of the pairing over `g ∈ C_c^∞(ℝ^d)`
  with `‖g‖_{W^{α,q}(ℝ^d)} ≤ 1`, `q = p/(p-1)` (`negativeFractionalSobolevNormDistrib`), with the norm (B.3)
  `∑_{j ≤ m} ∑_{|w| = j} ‖∂_w g‖_{L^q} + ∑_{|w| = m} [∂_w g]_{W^{β,q}}` over lists of coordinates
  (`fractionalSobolevNorm`), which counts each multi-index with its multiplicity and changes the
  constant only. The right-hand side is `(∫_0^1 t^{pα/2} ‖Φ(t, ·) ∗ u‖^p_{L^p} dt/t)^{1/p}` as a lower Lebesgue
  integral. The proof is the book's Step 1 with `k = ⌊m/2⌋ + 1`: the Taylor formula (D.21) for each `f_l` against
  `∂^l g` (`distribPairing_eq_taylor`, by `integral_mul_heatTaylor_ball`); (D.22) by
  `integral_mul_heatSmooth_iterLaplacian_foldr`, its last line by the semigroup (`heatSmooth_distribHeatFlow`);
  Hölder's inequality in space and time and Proposition D.2 (`propositionD2_fractional`) for the remainder;
  (D.24) with the contraction of the heat flow, the time `τ` taken in `(1/2, 1)` (the book: one `τ` between `1/4`
  and `1/2`; a filled gap). The case `u ∈ L^p(ℝ^d)` is `propositionD1_fractional` (`S = {[]}`).
  The second inequality of (D.2) is proved from the corrected (D.25) (named input; see the
  entry below). (D.1) for
  `α ∈ ℕ`: the first inequality is `propositionD1_integer_lower` (Step 2);
  the second inequality is `propositionD1_integer_upper` (Step 1; see the entry below). The local variant of the first inequality of (D.1) used for
  (4.126) is formalized separately (see Section 4.6 above).
- **Proposition D.1, the first inequality of (D.1)** (`propositionD1_integer_lower`, statement
  `propositionD1_integer_lower_statement`, `AppD/PropositionD1Integer.lean`; p. 481) is proved for
  `α ∈ ℕ`, `α ≥ 1`, every `p ∈ (1, ∞)`, on the class of Remark B.6 as above (`distribPairing`, `distribHeatFlow`),
  with the norm (B.4) taken against the norm (B.1) of `W^{α,q}(ℝ^d)`, `∑_{0⩽|β|⩽α} ‖∂^β g‖_{L^q}` over
  multi-indices (`integerSobolevNormLp`). The proof is the book's Step 2 (pp. 492–494) with `q = p/(p-1)`,
  `ρ(t) = ⟨u, Φ(t) ∗ g⟩` and the Taylor order `k = ⌊α/2⌋ + 1`, so that `k - 1 ≤ α/2 < k`
  (p. 493). (D.21)-(D.22): Taylor's formula for `ρ` (`distribPairing_eq_taylor`) and the split at `t/2`
  (`heatSmooth_distribHeatFlow`, `integral_mul_heatSmooth_comm`); (D.23): Cauchy–Schwarz in `t` and Hölder in `x`
  (`lintegral_remainder_heatSquare_le`), the side of `g` by (D.3) with `2k` derivatives (`propositionD2_integer`);
  the terms `j < k` (p. 493) with the derivatives on `Φ(1/2, ·)`
  (`eLpNorm_heatSmooth_iterLaplacian_le`); (D.24): the time `τ = 3/8 ∈ (1/4, 1/2)`
  (`lintegral_heatFlow_tau_le`, a filled gap) and the contraction of the heat flow from `τ` to `1/2`
  (`eLpNorm_heatFlow_half_le`). The second inequality
  is `propositionD1_integer_upper` (next entry).
- **Proposition D.1, the second inequality of (D.1)** (`propositionD1_integer_upper`, statement
  `propositionD1_integer_upper_statement`, `AppD/PropositionD1IntegerUpper.lean`; p. 481) is
  proved for `α ∈ ℕ`, `α ≥ 1`, every `p ∈ (1, ∞)`, on the class of Remark B.6 as above. Printed route (Step 1,
  p. 492), with three filled gaps: Remark B.6 at order α on ℝ^d, the heat flow independent of the
  representation, and the term β = 0. The steps:
  (a) p. 492, Remark B.6 at order `α` on `ℝ^d` (`remark_B_6_integer_euclidean`,
  `AppD/RemarkB6Euclidean.lean`, filled gap): Hahn–Banach and `(L^q)^* = L^p` on `ℝ^d` through the probability measure
  `Φ(1, ·) dx` and the isometry `f ↦ Φ(1, ·)^{-1/q} f` (`exists_lpDensity_euclidean`,
  `AppD/LpDualityEuclidean.lean`), the derivatives indexed by the words of length `⩽ α` (`ShortWord`), which
  changes the constant only; `|⟨u, g⟩| ⩽ ‖u‖ ‖g‖` for every test by scaling (`abs_distribPairing_le_norm`).
  (b) p. 492 (`abs_distribHeatFlow_le_of_representation`, `AppD/HeatFlowRepresentation.lean`, filled gap): the
  heat flow is the pairing with `Φ(t, x - ·)` (`distribHeatFlow_eq_of_representation`), by the cutoffs
  `χ(·/(n+1))`, the Leibniz rule of the library (`WhiteNoise.foldr_coordinateDerivative_mul`) and dominated convergence
  (`tendsto_integral_mul_foldr_heatCutoff`). (c) p. 492 (`AppD/HeatSquareWord.lean`): the terms
  `1 ⩽ |β| ⩽ α` as printed, `t^α ⩽ t^{|β|}` on `(0, 1]` and (D.3) with `α = 0` (`heatSquareFunction_lq_le`,
  `rpow_heatSquareWord_le_of_pos`); the term `β = 0` (filled gap) by (D.9) with `k = 0` (`ofReal_heatSmooth_le_maximal`)
  and Lemma D.4 (`lemmaD4`), with `t^{α-1} ⩽ 1` on `(0, 1]` (`rpow_heatSquareWord_nil_le`). The sum over the
  terms uses `(Σ_{i⩽N} a_i)² ⩽ N Σ a_i²` and `(Σ_{i⩽N} b_i)^s ⩽ N^s Σ b_i^s`, which only fixes `C`; if
  `‖u‖_{W^{-α,p}} = ∞` the inequality is trivial.
- **Proposition D.1 for `∂^l u`** (`propositionD1_fractional_foldr`, `AppD/PropositionD5Fractional.lean`): the norm of
  the distribution `∂^l u`, `u ∈ L^p(ℝ^d)`, in `W^{-α,p}(ℝ^d)` (`negativeFractionalSobolevNormDeriv`) is bounded by
  Proposition D.1 (`propositionD1_distribution`) applied to the distribution `∂^l u`, the case `S = {l}`, `f_l = u`,
  as printed.
- **Proposition D.1 for distributions: the interchange** (`map_eq_integral_of_apply_eq_integral`,
  `AppD/DistributionInterchange.lean`). Filled gap: the pairing of a distribution with a heat-represented test, used
  implicitly in D.1 for `u ∈ W^{-α,p}` (p. 481) and in Proposition 5.21 Step 1 (p. 212).
  For `T` continuous linear on `𝓓_K` and a family `F x ∈ 𝓓_K` whose derivatives of
  every order are Bochner integrable as bounded continuous functions, `T(∫ F x dμ) = ∫ T(F x) dμ`, the integral of
  tests taken pointwise. Proof: `T` is bounded by finitely many seminorms `sup |D^i f|`, extends by Hahn–Banach from
  the range of `f ↦ (D^i f)_i` to a finite product of Banach spaces, and the derivatives of the pointwise integral
  are the integrals of the derivatives (`iteratedFDeriv_integral_eq`). With it, D.1 covers compactly supported
  distributions (the case of Proposition 5.21, `G₄`); the application to `G₄` is written in
  `Ch05/Sec02/Proposition521HeatDuality.lean` (`exists_abs_map_cutoffTest_le_heatTimeIntegral`).
- **Proposition D.5** (`propositionD5_fractional_of_lifting`) is proved for `α = m + β`, `m ∈ ℕ`,
  `β ∈ (0, 1)`, `k ∈ ℕ ∩ (α, ∞)` and `q ∈ (1, ∞)`, for `u ∈ W^{m,q}(ℝ^d)` with its weak derivatives
  (`IsSobolevFamilyLp`) and the norm (B.3) (`fractionalSobolevFamilyNorm`), under the hypothesis
  `‖u‖_{W^{α,q}} ≤ C₀ (‖u‖_{L^q} + ∑_{|w| = k} ‖∂_w u‖_{W^{α-k,q}})` for every `u ∈ W^{m,q}(ℝ^d)` (for
  `u ∉ W^{α,q}(ℝ^d)` it says that the right-hand side is infinite). This is the observation with
  which the book's proof begins ("We simply observe that"), which the book does not prove; the rest
  of the proof is the book's: the first inequality of (D.2) for `∂_w u` with the order `k - α`
  (`propositionD1_fractional_foldr`) and `|∂_w Φ(t, ·) ∗ u| ≤ |∇^k Φ(t, ·) ∗ u|`. The case `α ∈ ℕ`
  is `propositionD5_integer_of_lifting` (below). With the observation supplied by `liftingObservation` (below), the
  proposition holds without hypothesis: `propositionD5_fractional` (`AppD/PropositionD5.lean`).
- **Proposition D.5 for `α ∈ ℕ`** (`propositionD5_integer_of_lifting`, `AppD/PropositionD5Integer.lean`): for
  `q ∈ (1, ∞)` and `α, k ∈ ℕ`, `α < k`, `u ∈ W^{α,q}(ℝ^d)` with its weak derivatives (`IsSobolevFamilyLp`) and the norm
  (B.1) of the family along words (`integerSobolevFamilyNorm`), from the first conjunct of the observation at
  `(q, k, α)` as hypothesis: the first inequality of (D.1) for `∂_w u` with the order `k − α ≥ 1`
  (`propositionD1_integer_lower`, the class of Remark B.6 with `S = {w}`, `f_w = u`), `Φ(t, ·) ∗ ∂_w u =
  ∂_w Φ(t, ·) ∗ u` (the definition of `distribHeatFlow`; the equality of p. 496), and
  `|∂_w Φ(t, ·) ∗ u|² ≤ |∇^k Φ(t, ·) ∗ u|²` summed over the `d^k` words (filled gap: the passage from the components of
  `∇^k u` to its norm). The right-hand side is the `L²(dt/t)` square function of (D.1) with
  `(t^{(k−α)/2} |∇^k Φ(t, ·) ∗ u|)² = t^{k−α} heatGradSq k t u x`. `α = 0` is included. With the observation supplied
  by `liftingObservation` (for `α = 0` it is `‖u‖_{L^q} ≤ ‖u‖_{L^q}`), the proposition holds without hypothesis:
  `propositionD5_integer` (`AppD/PropositionD5.lean`).
- **Proposition D.1, the second inequality of (D.2), and (D.25).** The statement
  `propositionD1_fractional_upper_statement` (`AppD/PropositionD1FractionalUpperStatement.lean`) is on the class and
  with the integrand of `propositionD1_distribution`: `(∫_0^1 t^{pα/2} ‖u ∗ Φ(t, ·)‖^p_{L^p} dt/t)^{1/p} ≤ C ‖u‖_{W^{−α,p}}`,
  `α = m + β`, `p ∈ (1, ∞)` (proved; see below). Its printed proof
  (Step 2, p. 495) rests on (D.25),
  "Δ^m f = u, f ∈ W^{2m−α,p}_loc, [f]_{W^{2m−α,p}} ⩽ C‖u‖_{W^{−α,p}}", which is false as printed:
  ERRATUM E-D.25. Under the dilation `u ↦ u(·/λ)` the left side scales like
  `λ^{α+d/p}` and the right side is at most of order `λ^{d/p}` (the norm (B.4) is tested against the full norm (B.3),
  which contains `‖g‖_{L^q}`); example `d = 1`, `p = 3`, `α = 1/2`, `m = 1`. The corrected (D.25) is the named input
  `besselLift_statement` (`AppD/LaplacianLiftStatement.lean`): `(1 − Δ)^M F = u` tested against `C_c^∞`,
  `F ∈ W^{2M−α,p}(ℝ^d)` with its weak derivatives (`IsSobolevFamilyLp`), and the full norm (B.3)
  `‖F‖_{W^{2M−α,p}} ≤ C ‖u‖_{W^{−α,p}}` (`fractionalSobolevFamilyNorm`), for `u` of finite norm; cited as the lifting
  property of `W^{s,p} = B^s_{p,p}`, `s ∉ ℕ` (e.g. [128]), not as [128, Lemma 5.3.1], which is unverified. The book's
  `m` is `M`, and `k ≤ 2M < k + 2`, `k > α` (written `m < k`) are kept as printed. In the
  printed route the term `j = M` of `u ∗ Φ(t) = ∑_{j ≤ M} (M choose j)(−1)^j Δ^jΦ(t) ∗ F` is the printed display, and the
  terms `j < M` are added. Status: proved (filled
  gap, cited [128]): `besselLift : besselLift_statement d` (`AppD/BesselLift*.lean`, 1953 lines). No printed proof (the book cites [128];
  not [128, Lemma 5.3.1], E-D.25 (2)), so the route is a filled gap, not a deviation (no DEVIATIONS row). Route: `F = B ∗ u`
  with the Bessel kernel `B = Γ(M)^{−1}∫_0^∞ t^{M−1}e^{−t}Φ(t) dt` (`L¹`), `F`'s derivatives `G_ν = ∂^νB ∗ u`
  through the heat flow of `u`. R1: `‖∂^νΦ(t) ∗ u‖_{L^p} ≤ C N t^{−(|ν|+α)/2}` for `t ≤ 1` (`C N` for `t ≥ 1`) by duality,
  the cutoff bound `|⟨u, ψ⟩| ≤ C N ‖ψ‖_{W^{α,p'}}` for smooth ψ with all derivatives in `L^{p'}` (it is
  `distribPairing` on `C_c^∞`, with the test norm of (B.4)) and the heat-kernel bounds at the heat scale
  (`exists_lintegral_kernel_le` by the dilation `z = √t y`). R2: the family `G_ν`, `|ν| ≤ 2M − m − 1`, in `L^p` by
  Minkowski (`|ν| + α < 2M`), its weak derivatives and `∫ F φ = ⟨u, B ∗ φ⟩` by Fubini. R3: `(1 − Δ)^M F = u`, i.e.
  `B ∗ (1 − Δ)^M g = g` for `g ∈ C_c^∞`, by integration by parts in `t` on `(0, ∞)`, induction on `M` and the binomial.
  R4: `∂_w(1 − Δ)^{−M}`, `|w| = 2M`, bounded on `L^{p'}` by `Φ(t) = Φ(t/2) ∗ Φ(t/2)`, Cauchy–Schwarz in `t`, Hölder in `x`
  and (D.8) on both sides (`heatSquare_test_le`), then on `W^{α,p'}` by commutation with `∂^v` and translations. R5: the
  full norm (B.3) of `G` by the observation of Proposition D.5 (`liftingObservation_fractional` at
  `(p, 2M − m − 1, 1 − β, 2M)`, whose negative order is exactly `W^{−α,p}`) with R2, R1 and R4; not circular (it uses
  the integer case of D.1's second inequality, not the fractional one; the import closure of the `BesselLift` modules
  does not contain `PropositionD1FractionalUpper`, the proof of (D.2)). `d = 0` separately.
  The second inequality of (D.2) is proved from it: `propositionD1_fractional_upper_of_besselLift`
  (`AppD/PropositionD1FractionalUpper.lean`), the printed route of Step 2 with the book's free `k > α` taken as
  `k = m + 1` and `M = ⌊(m + 2)/2⌋` (a choice). The heat flow of the lift,
  `u ∗ Φ(t) = ∑_{j ≤ M} (M choose j)(−1)^j Δ^jΦ(t) ∗ F`, is `distribHeatFlow_eq_of_besselLift` (filled gap, as the
  independence of the representation for (D.1): `iterLaplacian_eq_sum` and `distribHeatFlow_eq_of_representation`). The
  term `j = M` is the printed display ((D.4) with `k = 2M`, `propositionD2_fractional`; `exists_lintegral_kconv_top_le`).
  The terms `j < M` (ERRATUM E-D.25) are bounded with all derivatives on the kernel (`k = m + 1` gives `2j ≤ m < α`):
  Young and `‖∂^{2j}Φ(t)‖_{L¹} = c t^{−j}` (`exists_lintegral_kconv_low_le`). The constant depends on `(α, p, d)` only.
- **Proposition D.1 as one statement** (`propositionD1_statement`, `AppD/PropositionD1Full.lean`):
  the two inequalities of (D.1) and of (D.2) in the printed order (p. 481), on
  the class of Remark B.6, every `d`. Proved: `propositionD1` (`AppD/PropositionD1Proof.lean`), `propositionD1_of_besselLift`
  (`AppD/PropositionD1FullOf.lean`) applied to `besselLift` (the corrected (D.25), ERRATUM E-D.25; see the entry above).
- **The observation of the proof of Proposition D.5** (`liftingObservation_statement`, `AppD/LiftingObservation.lean`;
  proved as `liftingObservation`): p. 496, "We simply
  observe that `‖u‖_{W^{α,q}} ⩽ C ‖u‖_{L^q} + ‖∇^k u‖_{W^{α−k,q}}`", part of the heat kernel characterization cited from
  Triebel [127] (Theorems 1.8.1, 1.8.3; pp. 481–482, 495). One conjunct per case of D.5, each exactly the
  hypothesis of `propositionD5_integer_of_lifting` resp. `propositionD5_fractional_of_lifting`: `C₀` on the whole
  right-hand side (weaker than the printed form), `‖∇^k u‖_{W^{α−k,q}}` as the sum over the words `w` of the norms
  (B.4) of `∂_w u`, quantifiers as in D.5 (`q`, `k`, `α`, then `C₀(k, α, q, d)`, then `u`). Class of `u`: stronger than printed in the class (fractional case: u ranges over W^{⌊α⌋,q}; the printed sentence assumes u ∈ W^{α,q}); the constant's dependence C₀(k, α, q, d) is as printed (one C₀ on the whole right side, weaker than printed). Status: proved (`liftingObservation`, `AppD/LiftingObservationFractional.lean`).
  The observation (p. 496) is a filled gap, with no printed proof (cited from Triebel [127]); both conjuncts are proved,
  `liftingObservation : liftingObservation_statement d`. The first conjunct (`α ∈ ℕ`) is proved from the second inequality of (D.1)
  (`propositionD1_integer_upper_statement`, taken as a hypothesis) as `liftingObservation_integer_of_upper`
  (`AppD/LiftingObservationInteger.lean`), by a shorter route: duality over `C_c^∞` tests
  (`eLpNorm_restrict_le_testSup`, `AppD/LpTestDuality.lean`, generic), the Taylor formula (D.21) at order `k + 1` moving `k`
  derivatives onto `u` (`enorm_distribPairing_le_taylor`), Cauchy–Schwarz in `s` and Hölder in `x`
  (`lintegral_remainder_heatSquare_le_of_le`), Proposition D.1 for `∂_w u` at the order `k − α` and (D.3) at order `0` for
  the test (`propositionD2_integer`). Instead of Triebel's Fourier-analytic proof (another route: the borderline
  order by `Φ(s) = Φ(s/2) ∗ Φ(s/2)` and (D.8) on both sides). With `propositionD1_integer_upper` supplied, the first
  conjunct holds unconditionally: `liftingObservation_integer` (its type is checked by `rfl` to be the first conjunct).
  The second conjunct (`α = m + β ∉ ℕ`) is `liftingObservation_fractional` (`AppD/LiftingObservationFractional.lean`):
  the integer part by the first conjunct and `exists_negativeIntegerSobolevNormDistrib_le_fractional`; the Gagliardo
  seminorm of `∂_w u` by duality on `ℝ^d × ℝ^d` (`fractionalSeminorm_le_testSup`, `AppD/LiftingGagliardoDuality.lean`),
  the Taylor formula (D.21) with the kernel `P = ∫_0^1 s^n Φ(s) ds` (`distribPairing_eq_taylor_kernel`,
  `AppD/LiftingTaylorKernel.lean`), the uniform bounds of the tests `P ∗ ∂ TH` by Minkowski and a weighted Schur test
  with power weights, the logarithms absorbed by `0 < β < 1` (`AppD/LiftingKernelBounds.lean`,
  `AppD/LiftingSchurTest.lean`, `AppD/LiftingDualKernel.lean`, `AppD/LiftingTestBounds.lean`), and cutoffs for tests
  without compact support (`AppD/LiftingCutoff.lean`); for `d = 0` the seminorm vanishes. It is supplied to
  `propositionD5_integer_of_lifting` and `propositionD5_fractional_of_lifting` in `propositionD5_integer` and
  `propositionD5_fractional` (`AppD/PropositionD5.lean`).

## Appendix B: Definition B.4 for `α = 1` and Remark B.6 on balls and on open subsets of a ball (`AppB/DivergenceRepresentation.lean`)

- **Definition B.4** has a general form `negativeSobolevNormOn` for all orders
  and `p ∈ [1, ∞]` in `AppB/DefinitionB4.lean`. For the representation
  argument here the specialization at `α = 1` and `p ∈ (1, ∞)` is the normalized norm
  `negativeSobolevOneNorm p U f F` of a distribution `h = f + ∇·F` (see the Appendix C section);
  for `α ∉ ℕ` and `p ∈ (1, ∞)` the norm (B.4) on `ℝ^d` of `u ∈ L^p(ℝ^d)` and of its derivatives is
  `negativeFractionalSobolevNorm` / `negativeFractionalSobolevNormDeriv` (Appendix D section,
  Propositions D.1 and D.5), and the order `2` normalized as in (0.29) is `negativeSobolevTwoNorm`
  (Section 1.4). See the generic Definition B.4 section below for the
  agreement results and the endpoint test exponents.
- **Remark B.6** (`remark_B_6`) is formalized on balls `B_r(z)`, for `d ≥ 1`, `p ∈ (1, ∞)` and
  `h = f + ∇·F` with `f, F ∈ L¹(B_r(z))`, with the normalized norms: there is `H ∈ L^p(B_r(z); ℝ^d)`
  with `∫ h ψ = -∫ H · ∇ψ` for every `ψ ∈ C_c^∞(B_r(z))` (the book's (B.5) is stated with the
  opposite sign convention `∫ w h = ∫ F · ∇w`, i.e. `F = -H`, and for `w ∈ W_0^{1,p'}(U)`; the
  pairing of a distribution with `W_0^{1,p'}` is its extension from `C_c^∞` by density) and
  `‖h‖_{W̲^{-1,p}(B_r(z))} ≤ ‖H‖_{L̲^p(B_r(z))} ≤ C(d) ‖h‖_{W̲^{-1,p}(B_r(z))}`, where
  `C(d) = 2 (2^d + 1) |B_1|^{-1/d} + d` (`divergenceRepresentationConstant`). On an open set
  `U ⊆ B_R(z)` of positive measure the same holds with `C = 2 (2^d + 1) R |U|^{-1/d} + d`
  (`remark_B_6_of_subset_ball`, `boundedDivergenceRepresentationConstant`), by the Poincaré
  inequality for the tests of `B_R(z)`. The endpoint `p = ∞` is not formalized. The proof is the
  book's: on the tests the
  gradient map into `L^{p'}(B_r(z); ℝ^d)` is injective, the test norm `‖ψ‖_{W̲^{1,p'}}` is at most
  `C(d) ‖∇ψ‖_{L̲^{p'}}` by the Poincaré inequality for tests of the elliptic regularity library
  (`PDE.eLpNormOn_testFunction_le_two_pow_add_one_mul_diameter_grad`, constant `(2^d + 1)·2r`), and the
  functional `ψ ↦ ⨍ h ψ` is represented through the Hahn–Banach theorem and the duality
  `(L^{p'})^* = L^p` (`PDE.exists_nativeLp_density_through_injective`). The lower bound is Hölder's
  inequality (`negativeSobolevOneNorm_zero_le`). For `d = 0` the statement fails (the ball is a
  point and `h = f` is not a divergence).
- For `p = 2`, `exists_zeroBoundary_dual_representation` starts with an arbitrary continuous
  functional on the zero-boundary Sobolev graph of an open set. It extends the functional
  to the product of the scalar and vector `L²` spaces and represents its restrictions to
  the factors by Riesz representation. This gives `h = f + ∇·F` on all compact smooth tests.

## Appendix C: Theorem C.1, Lemmas C.2 and C.4–C.6, Corollary C.3 (`AppC/`)

- **Norms and right-hand sides.** The normalized norms `‖·‖_{L̲^s(U)}` are `PDE.eLpMeanNormOn U s`
  of the elliptic regularity library, and `‖∇u‖_{L̲²(B)}`, `‖u - (u)_B‖_{L̲²(B)}` are `vectorRms` and
  `scalarRms`. A right-hand side `h ∈ H^{-1}(U)` is written `h = f + ∇·F` with `f ∈ L²(U)` and
  `F ∈ L²(U; ℝ^d)` (every element of `H^{-1}(U)` has this form), the equation `-∇·(a∇u) = h` is
  `HasWeakDivergence U (a∇u + F) (-f)`, and the normalized `W^{-1,p}(U)` norm of Definition B.4 and
  (0.29) is `negativeSobolevOneNorm p U f F`, the supremum of `|⨍_U (fψ - F·∇ψ)|` over
  `ψ ∈ C_c^∞(U)` with `‖ψ‖_{W̲^{1,p/(p-1)}(U)} ≤ 1`, the test norm being (B.1) normalized with `k = 1`
  (`sobolevOneTestNorm`). For `p = 2` and `F = 0` it has the same tests and the same pairing as
  `negativeIntegerSobolevNorm 1 U f` of `Front/Notation.lean`, and on tests the two test norms agree
  term by term (`PDE.eLpMeanNormOn U 2` in place of `scalarRms`); the equality of the two norms is
  not stated in Lean. The bound `|⨍_U h v| ≤ ‖h‖_{H̲^{-1}(U)} ‖v‖_{H̲¹(U)}` is extended from smooth
  tests to `v ∈ H¹₀(U)` through the smooth approximants of `PDE.H10Function`
  (`abs_integral_pairing_le_of_h10`).
- **Lemma C.2** (`lemma_C_2`; `interiorCaccioppoli` on balls with any center). The book's proof, with
  the test function `φ (φ (u - (u)_{B_r})) ∈ H¹₀(B_r)` built by the product lemmas of the elliptic
  regularity library and a cutoff with `|∇φ| ≤ 64/r`.
  Status: printed route.
- **Corollary C.3** (`corollary_C_3`) is stated for `d ≥ 2`, the book's standing assumption: the exponent `2_* = 2d/(d+2)` is at
  least `1` only then, and the Sobolev–Poincaré inequality used, the convex-domain inequality
  `PDE.exists_convexSobolevPoincare_constant` with `p = 2_*`, is for `p ∈ [1, d)`.
- **Lemma C.4** (`lemma_C_4`). The book's proof, with these changes. The stopping radius is the printed (C.8):
  `r_z = sup{r ∈ (0, (t − s)R/10] : λ ≤ E(z, r)}`, with `E(z, r_z) = λ` and `E ≤ λ` above `r_z`, by the continuity of
  `r ↦ E(z, r)` (`continuousAt_eLpMeanNormOn_ball`, a filled gap). The bound `∫_{B_{5 r_z}(z)} f² ≤ 5^d λ² |B_{r_z}|` is the book's, with
  the printed `λ₀ = (20/(t − s))^{d/2}(…)`. When `10 r_z > (t − s)R/10` it follows from `B_{5r_z}(z) ⊆ B_R` and the choice
  of `λ₀` (`eLpMeanNormOn_five_le_lambda0`), the case that 'by (C.8)' leaves to the reader. The truncated quantity of the absorption is `∫_{B_{sR}} f² (|f| ∧ m)^ε`
  rather than `‖f_m‖^{2+ε}_{L^{2+ε}(B_{sR})}`: the first identity of the integration after (C.10)
  is an inequality, and the integral of `λ^{1+ε-q} μ_f({|f| ≥ λ})` is bounded by the truncated
  weighted quantity through `|f|^q ((8K|f|) ∧ m)^{2+ε-q} ≤ (8K)^{2+ε-q} f² (|f| ∧ m)^ε`
  (`rpow_mul_min_rpow_le`), not by `‖f_m‖^{2+ε}`. The level sets are `{|f| > λ}`. The Lebesgue
  points are those of the Lebesgue differentiation theorem on Euclidean balls, deduced from
  Mathlib's theorem on cubes (`ae_tendsto_ballAverage_abs_sub`), and `f, g` are replaced by
  measurable representatives. The exponent is `δ = (1/2) ∧ (2 - q)/(2 · 5^d (8K)^3)`, and Lemma C.6
  is used with a constant uniform in `dε/2 ∈ [0, d/2]` (`lemma_C_6_uniform`), since `ε = δ ∧ (p - 2)`
  depends on `p`.
- **Lemma C.5** (`lemma_C_5`). The family is indexed by a type, the subfamily is a countable set of
  indices on which the balls are pairwise disjoint; the proof is Mathlib's Vitali selection
  `Vitali.exists_disjoint_subfamily_covering_enlargement` with factor `2`.
- **Lemma C.6** (`lemma_C_6`) holds for every real `ξ`. It follows the printed proof with `δ = 1 − (2/3)^{1/ξ}` for `ξ > 0`.
  Status: departure from the printed proof, erratum E-C.6: at `ξ = 0` the printed `δ` is undefined and `δ = ½` is taken (also for `ξ < 0`,
  outside the book). `lemma_C_6_uniform` (for Lemma C.4) gives the constant `2^{ξ₀}·4·(1 − (2/3)^{1/ξ₀})^{−ξ₀}`, uniform in
  `ξ ∈ [0, ξ₀]`.
- **Theorem C.1.** For `d ≥ 2`, `theorem_C_1_divergence` is the case `h = ∇·H`, `H ∈ L^p`, of the
  book's proof, with `‖H‖_{L̲^{(2+δ)∧p}(B_r)}` on the right-hand side, from Corollary C.3 on every
  ball `B_ρ(z) ⊆ B_r`, the bound `‖∇·H‖_{H̲^{-1}} ≤ ‖H‖_{L̲²}` and Lemma C.4. The book applies Lemma C.4
  with `q = 2_*`, which is `1` for `d = 2`, outside the range `(1, 2)` of the lemma; the proof uses
  `q = max(2_*, 3/2)`. The general case is reduced to this one in the book by Proposition B.16
  (the Dirichlet problem `-Δw = h` in `W^{1,s}_0(B_r)`, `H = -∇w`); the Lean proof uses instead the
  representation of Remark B.6 on balls (`remark_B_6`, see the Appendix B section): every
  `h ∈ W^{-1,s}(B_r)` is `∇·H` with `‖H‖_{L̲^s(B_r)} ≤ C(d) ‖h‖_{W̲^{-1,s}(B_r)}`, which is what the
  reduction uses. `theorem_C_1_of_divergenceRepresentation` is the reduction under this
  representation as a hypothesis (`DivergenceRepresentation d C`), `exists_divergenceRepresentation`
  discharges it, and `theorem_C_1` is the statement of the book, for `d ≥ 2` and
  `h = f + ∇·F` with `f ∈ L²(B_r)`, `F ∈ L²(B_r; ℝ^d)`.
  The elliptic regularity library proves a Meyers estimate on the unit ball for divergence-form
  right-hand sides with exponents up to `2 + c/√Λ` (`PDE.MeyersProof.result`, via a
  Gehring lemma on cubes with the lower exponent `2d/(d+1)`); the proof here follows the book through
  Lemma C.4, which holds for every `q ∈ (1, 2)`.
  Status: departure from the printed proof, erratum E-C.1-q (DEVIATIONS.md): Lemma C.4 at `q = max(2_*, 3/2)`, not
  at the printed `q = 2_*`, which is `1` for `d = 2`.

## Appendix C: Theorem C.7 for `h ∈ W^{-1,p}(U)` (`AppC/TheoremC7.lean`)

- The book's `h ∈ W^{-1,p}(U)` is a distribution on `U` with finite norm (B.4). In Lean `h` is a
  linear map `PDE.WeakTestFunction U →ₗ[ℝ] ℝ` on the smooth functions with compact support in `U`,
  and `QSH.negativeSobolevNorm p U h` is the supremum of `|U|⁻¹ |h ψ|` over the tests with
  normalized norm `‖ψ‖_{W̲^{1,p'}(U)} ≤ 1`, the norm (B.4) normalized as in (0.29), as for
  `QSH.negativeSobolevOneNorm`. The hypothesis `negativeSobolevNorm p U h ≠ ⊤` is `h ∈ W^{-1,p}(U)`.
- Lean: `QSH.theorem_C_7`, for `d ≥ 2` and a bounded Lipschitz domain `U`: there are `δ > 0` and
  `C`, depending on `U`, `d` and `Λ`, such that for every `p > 2`, every coefficient field, every
  `f ∈ W^{1,p}(U)` with gradient `G` and every `u ∈ f + H¹₀(U)` with gradient `g` and
  `∫_U a∇u · ∇φ = h(φ)` for all tests `φ`, `u ∈ W^{1,(2+δ)∧p}(U)` and
  `‖∇u‖_{L̲^{(2+δ)∧p}(U)} ≤ C (‖∇f‖_{L̲^{(2+δ)∧p}(U)} + ‖h‖_{W̲^{-1,(2+δ)∧p}(U)})`.
- Proof: Remark B.6 for such `h`, `QSH.exists_divergence_representation_of_functional`, gives
  `h(φ) = −⨍_U H · ∇φ` with `H ∈ L^p(U; ℝ^d)`; the norms of `h` and of `∇·H` agree at every
  exponent, and `QSH.theorem_C_7_isW1p_of_isLipschitzDomain` with the data `(0, H)` concludes.

## Appendix C: Corollary C.9 for `h ∈ H^{-1}(U)` (`AppC/CorollaryC9.lean`, `AppC/ReverseHolderCoverDual.lean`)

- Lean: `QSH.corollary_C_9`, for `d ≥ 2` and a bounded Lipschitz domain `U`, with `h` and its norm
  as in Theorem C.7 at `p = 2` and `u ∈ H¹₀(U)` solving `∫_U a∇u · ∇φ = h(φ)`: there is `C(U, d, Λ)`
  such that for every `z ∈ U` and `r > 0`, `‖1_U ∇u‖_{L̲²(B_{r/2}(z))}` is at most `C` times
  `‖∇u‖_{L̲^{2_*}(B_r(z) ∩ U)}` plus the norm of the restriction of `h` to the test functions of
  `B_r(z) ∩ U`, which is (C.19).
- Proof: `h = ∇·H` on `U` (`QSH.exists_representer_of_negativeSobolevNorm_ne_top`), and the norm
  of the restriction of `h` to a subset is the norm of `∇·H` there
  (`QSH.negativeSobolevNorm_restrict_eq`).
  The step from `B_{ρ/8}(y)` to `B_ρ(y)` runs for every `ρ > 0` by Lemma C.8 with `κ_U` of (C.13)
  (`QSH.reverseHolder_eighth_lipschitz_dual`, `AppC/GlobalReverseHolderKappa.lean`), and a covering by balls centred in `U`
  (`QSH.reverseHolder_half_of_eighth_dual`) concludes at every radius; there is no large-radius case and no use of (C.17).
  Status: departure from the printed proof, erratum E-C.9 (the covering; "the rest of the proof of Corollary C.9" read as Corollary C.3).

## Appendix C: Theorem C.7, Lemma C.8 and Corollary C.9 on domains with boundary density (`AppC/GlobalCaccioppoli.lean`, `AppC/GlobalCaccioppoliBoundary.lean`, `AppC/GlobalCaccioppoliLemma.lean`, `AppC/VanishingSobolevPoincare.lean`, `AppC/ReverseHolderRatio.lean`, `AppC/GlobalReverseHolder.lean`, `AppC/GlobalMeyers.lean`)

- **Domains.** The book assumes that `U` is a bounded Lipschitz domain (Definition B.1). The Lean statements use the assumption that `U` is a bounded open set of positive
  measure with interior and exterior density at its boundary up to a scale `R₀`:
  `c |B_r| ≤ |B_r(z) ∩ U|` and `c |B_r| ≤ |B_r(z) \ U|` for `z ∈ ∂U` and `0 < r ≤ R₀`
  (`HasBoundaryDensity U c R₀`). Bounded Lipschitz domains have this property for every `R₀`, with
  some `c > 0` (`QSH.hasBoundaryDensity_of_isLipschitzDomain`, `AppC/LipschitzBoundaryDensity.lean`).
  Lemma C.8 uses only the interior bound;
  Corollary C.9 and Theorem C.7 use both. The book controls the volume factor
  `|B_r(z) ∩ U| / |B_{r/2}(z) ∩ U|` of (C.18) by the constant `κ_U` of (C.13) (`kappaConstant`),
  whose second term is the exterior density. The two suprema are finite on bounded Lipschitz
  domains in positive dimension (`QSH.kappaConstant_lt_top_of_isLipschitzDomain`,
  `AppC/LipschitzKappa.lean`). The proof uses density at bounded scales and ball-volume growth
  at large radii. Lemma C.8 (C.18) follows the printed proof with `κ_U` (below). The exterior density is the measure bound of
  the Sobolev–Poincaré inequality in the proof of Corollary C.9.
- **Lemma C.8.** (C.17) holds on every bounded open set of positive measure (`lemma_C_8_energy`), by
  testing the equation with `u` (`H01.toH10Function`). (C.18) is the computation of Lemma C.2 with
  the test `θ² u ∈ H¹₀(B_r(z) ∩ U)` (`h10MulCutoff`, `caccioppoli_of_cutoff`): on every ball with
  `|B_{r/2}(z) ∩ U| > 0`, as printed: the Poincaré inequality in `H¹₀(V)` with constant `C(d)|V|^{1/d}` for the test norm
  (`h10_volume_poincare`, a filled gap, from the sharp `p = 1` Sobolev inequality), and the volume factor
  `|B_r(z)∩U|/|B_{r/2}(z)∩U| ≤ κ_U²` from (C.13) (`volume_ball_inter_le_kappa_sq`, `boundaryCaccioppoli_of_kappa`), `κ_U < ∞` on
  bounded Lipschitz domains (`kappaConstant_lt_top_of_isLipschitzDomain`). `boundaryCaccioppoli_of_density` (the volume factor by
  interior density) is used for the global reverse Hölder inequality.
  `QSH.lemma_C_8` applies this result on bounded Lipschitz domains and gives both estimates
  with one constant for every boundary center and every positive radius. Its source is represented
  as `h = f + ∇·F` with `f` and `F` square-integrable.
  `QSH.lemma_C_8_zeroBoundaryDual` applies the estimate to any continuous linear functional
  on the zero-boundary `H¹` graph via its square-integrable representation. The normalized
  local norm is the supremum of the volume-normalized functional evaluations on unit-norm
  smooth tests supported in the subdomain (`QSH.zeroBoundaryDualLocalNorm`). These
  evaluations agree with the restricted representation, so both inequalities use the
  same dual element.
  Status: printed route.
- **Corollary C.9** (`reverseHolder_eighth_global`) is proved for `d ≥ 2` and `h = ∇·H` with
  `H ∈ L²(U; ℝ^d)`, the form that Theorem C.7 uses after Remark B.6, for the zero extensions of `|∇u|`
  and `|H|`, from `B_{ρ/8}(y)` to `B_ρ(y)` for every `y ∈ ℝ^d` and `ρ ≤ R₀`:
  `‖∇u‖_{L̲²(B_{ρ/8}(y))} ≤ K (‖∇u‖_{L̲^{2_*}(B_ρ(y))} + ‖H‖_{L̲²(B_ρ(y))})`, `K(d, Λ, c)`. The book
  states (C.19) from `B_{r/2}(z)` to `B_r(z) ∩ U`; its proof applies Lemma C.8 on `B_{4r}(z')` for a
  point `z' ∈ ∂U ∩ B_r(z)`, which gives the right-hand side on `B_{4r}(z') ∩ U`, a larger ball. The
  Lean proof applies Corollary C.3 when `B_{ρ/4}(y) ⊆ U`, and otherwise Lemma C.8 on `B_{3ρ/4}(z')`
  for a point `z' ∈ ∂U ∩ B_{ρ/4}(y)`, with the Sobolev–Poincaré inequality for functions vanishing on
  a set of measure at least `c |B|` ([79, Lemma 4.8]; `sobolevPoincare_of_vanishing`, from the
  inequality for mean-zero functions). The form from `B_{r/2}(z)` to `B_r(z)` that Lemma C.4 needs
  follows by the Vitali covering lemma (`reverseHolder_half_of_eighth`). The separate dual formulation `corollary_C_9` on bounded Lipschitz
  domains uses `h ∈ H^{-1}(U)` and the norm of its restriction to `B_r(z) ∩ U`.
- **Theorem C.7** (`theorem_C_7_of_boundaryDensity`) is proved for `d ≥ 2`, an open set `U ⊆ B_R` of
  positive measure with `HasBoundaryDensity U c (2R)`, `c ∈ (0, 1]`, `p ∈ (2, ∞)`, `h = f + ∇·F` with
  `f ∈ L²(U)`, `F ∈ L²(U; ℝ^d)` and `‖h‖_{W̲^{-1,p}(U)} < ∞`, a boundary datum `w ∈ W^{1,p}(U)` with
  weak gradient `G` (`IsW1p`; the book's `f`) and `u` with `u - w ∈ H¹₀(U)` of weak gradient `g - G`.
  As in the book, the case `w = 0` (`theorem_C_7_zero_of_boundaryDensity`) gives the general case,
  with `F + a G` in place of `F` and `‖h + ∇·(a G)‖_{W̲^{-1,s}(U)} ≤ ‖h‖_{W̲^{-1,s}(U)} + Λ ‖G‖_{L̲^s(U)}`
  (`negativeSobolevOneNorm_add_le`, `negativeSobolevOneNorm_zero_le`). The case `w = 0` follows the
  proof of Theorem C.1, as the book says: Remark B.6 on `U` (`remark_B_6_of_subset_ball`) writes
  `h = ∇·H` with `‖H‖_{L̲^s(U)} ≤ C ‖h‖_{W̲^{-1,s}(U)}`, `s = (2 + δ) ∧ p` (in place of Proposition
  B.16, which is not used); Corollary C.9 and the covering argument give the hypothesis of Lemma C.4
  on `B_{2R}` for the zero extensions; Lemma C.4 with `q = max(2_*, 3/2)` (erratum E-C.1-q) and
  (C.17) give the estimate. The constants depend on `d`, `Λ` and `U` (through `c`, `R` and
  `|U|`). On a bounded
  Lipschitz domain, `QSH.theorem_C_7_isW1p_of_isLipschitzDomain` applies the density theorem
  to the represented forcing and gives both the gradient estimate and the full
  `W^{1,(2+δ)∧p}(U)` membership of the solution. The function component follows by extending
  the zero-boundary difference to a containing ball and using the improved gradient
  integrability there. For arbitrary `W^{-1,p}` forcing on bounded Lipschitz domains,
  `theorem_C_7` uses `exists_divergence_representation_of_functional`
  to reduce to this result.

## Section 2.1: Lemmas 2.1, 2.2 and 2.7 (`Ch02/Sec01/DualEnergy.lean`, `Ch02/Sec01/DualMaximizer.lean`, `Ch02/Sec01/Lemma21.lean`, `Ch02/Sec01/DefectMaximizer.lean`, `Ch02/Sec01/Lemma22.lean`, `Ch02/Sec01/Lemma27.lean`)

- Lean: `QSH.lemma_2_1`, `QSH.lemma_2_2`, `QSH.lemma_2_7`, with `dualEnergy` (`μ*(U, q)` of (2.1)),
  `dualityDefect` (`J(U, p, q)` of (2.6)), `defectTrialEnergy` (the functional of (2.9)),
  `IsAHarmonic` (`A(U)` of (0.38) intersected with `H¹(U)`), `IsDualMaximizer`, `IsDefectMaximizer`
  (the maximizer `v(·, U, p, q)`), `coarseDualInvMatrix` (`a*⁻¹(U)`) and `coarseDualMatrix`
  (`a*(U)`), and the inequality (2.4) `dot_le_dirichletEnergy_add_dualEnergy`.
- Domain. As printed, `lemma_2_1`, `lemma_2_2` and `lemma_2_7` are for every bounded Lipschitz
  domain (`(hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)`; open and nonempty are parts
  of `IsLipschitzDomain`); in `lemma_2_7` the constant `C = C(d, Λ)` is chosen before `U`
  (frozen statements; `lemma_2_x_statement_holds`,
  `Ch02/Sec01/LipschitzStatements.lean`). The statements for bounded open convex
  nonempty sets are `lemma_2_1_convex`, `lemma_2_2_convex` and `lemma_2_7_convex` (by
  `isLipschitzDomain_of_convex`), and the helpers used on cubes have `_convex` forms as well. The
  inequality (2.4), the bound `≤` in (2.9) and (2.13) hold for every bounded open set; the pieces
  `U₁, …, U_N` of the partition in (2.15) are open sets, with no shape condition (the print asks
  Lipschitz pieces, p. 42). On bounded open convex nonempty sets the maximizer of (2.1) is also
  given by the Neumann maximizer of the coarse-graining library (`exists_isDualMaximizer`,
  `dualTrialEnergy_eq_symmetricNeumannEnergyValue`), used for `d ≤ 1` and by other sections.
- Maximizer of (2.1) on a bounded Lipschitz domain (`exists_isDualMaximizer_of_isLipschitzDomain`,
  `Ch02/Sec01/LipschitzDualMaximizer.lean`), the input of Lemmas 2.1, 2.2 and 2.7 for every bounded
  Lipschitz domain (statements `lemma_2_1_statement`, `lemma_2_2_statement`, `lemma_2_7_statement`,
  `Ch02/Sec01/LipschitzStatements.lean`). Filled gap:
  the existence of the maximizer of (2.1), 'routine' in the print (p. 38), by the direct
  method with the L² Poincaré inequality on bounded Lipschitz domains (Proposition B.11).
  The Poincaré inequality is Proposition B.11 at `p = 2d/(d+2)`, `p* = 2`
  (`exists_poincare_sq_of_isLipschitzDomain`, `AppB/LipschitzPoincareL2.lean`), for `d ≥ 2`; its
  constant, which depends on `U`, enters only the existence (`exists_isDualMaximizer_of_poincare`),
  never a bound. For `d ≤ 1` a Lipschitz domain is convex and `exists_isDualMaximizer` applies (for
  `d = 1`, `convex_of_isPreconnected_vec_one`: a connected subset of `ℝ¹` is an interval; for
  `d = 0`, `Vec 0` is a point); `d = 1` is outside the standing assumption `d ≥ 2` (p. xvii).
- `A(U)`. The suprema (2.3) and (2.9) are over `u ∈ H¹(U)` with `a∇u` weakly divergence-free in `U`
  (tested against smooth compactly supported functions), where the integrals are defined; for such
  `u`, `∫_U ∇w·a∇u = 0` for every `w ∈ H¹₀(U)` by density (`IsAHarmonic.setIntegral_dot_eq_zero`).
- Lemma 2.1 and its maximizer: the maximizer is stated for every maximizer `(u_*, g_*)` of (2.1) and
  every minimizer `ℓ_p + u` of (1.7), as the pair `(u_* - ℓ_p - u, g_* - (p + g))`; the gradient of
  the maximizer of (2.9) is unique up to null sets (the book: unique up to additive constants).
  Status: printed route (the BddAbove of the (2.9) set is the printed comparison); the bound `≤` of (2.9),
  `defectTrialEnergy_le_dualityDefect`, by the printed route on every bounded `U` (the minimizer `v` of `μ(U, p)`,
  (2.10) at `w + v` and (2.1)).
- Lemma 2.2. Step 2 as printed: by (2.18) the maximizer
  `v(·, U, 0, q)` is `Σᵢ qᵢ v(·, U, 0, eᵢ)`, so by (2.6) and (2.19) `μ*(U, q) = ½ q·Bq` with
  `B_{ij} = ⨍_U ∇v(·, U, 0, eᵢ)·a∇v(·, U, 0, eⱼ)` (2.20), and `a*⁻¹(U) = B` (`coarseDualInvMatrix`, the
  symmetric matrix of the form); then `p·a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, p)·a∇v(·, U, 0, q)` and (2.14) by (2.16).
  Filled gap: the book defines `a*(U)` through `a*⁻¹(U)` (p. 44) without showing that the matrix of
  `μ*(U, ·)` is invertible; `Λ⁻¹ Id ≤ a*⁻¹(U)` by (2.4) and Lemma 1.1. The first variation (2.16) and the
  quadratic response (2.17) are stated with averages over `U`, the test functions ranging over
  `A(U) ∩ H¹(U)`; (2.13) and (2.14) are stated for every maximizer, componentwise.
  Status: printed route.
- Lemma 2.7 (`lemma_2_7`, Ch02/Sec01/Lemma27.lean): for the Frobenius norm, with the supremum over the open ball `B₁` of
  `J(U, p, āp)^{1/2}` (a set bounded above, which the statement includes; (2.25) prints this supremum of `J^{1/2}`). The proof
  follows the printed proof: the a*(U) half minimizes `q ↦ J(U,p,q)` at `q̂ = a*(U)p` (`dualityDefect_eq_completedSquare`); the
  a(U) half minimizes `p ↦ J(U,p,q)` at `p̂ = a(U)⁻¹q` (`dualityDefect_eq_completedSquare_left`), its remainder `≥ 0` by (2.11)
  (`dot_inv_coarseMatrix_le`).
  Status: printed route.

## Section 2.2: Lemma 2.12 and Definition 2.14, and the measurability of μ* (`Ch02/Sec02/Lemma212.lean`, `Ch02/Sec02/Definition214.lean`, `Ch02/Sec01/DualEnergyMeasurability.lean`)

- Lean: `QSH.lemma_2_12`, `QSH.averagedDualMatrix` (`ā_U` of (2.41)) with `expectedDualInvMatrix`,
  `QSH.averagedDualMatrix_bounds_of_isLipschitzDomain` ((2.42)) and `QSH.measurable_dualEnergy`.
- Lemma 2.12: for a bounded open set `U`, a partition of `U`, up to a null set, by pairwise disjoint
  open sets, and given maximizers of (2.9) on `U` and on the pieces (they exist on convex sets); the
  norm `½‖a^{1/2}X‖²_{L̲²(Uⱼ)}` is `⨍_{Uⱼ} ½ X·aX`. The proof is the book's, with the additivity of the
  functional of (2.9) over the partition (`defectTrialEnergy_eq_sum_of_partition`).
- Definition 2.14: the expectation of the matrix `a*⁻¹(U)` is taken entrywise. Its entries are
  measurable (`measurable_coarseDualInvMatrix_apply`): `μ*(U, q)` is the supremum of the functional
  of (2.1) over a countable dense set of gradients of `H¹(U)` in `L²(U)`, independent of the
  coefficient field (`exists_countable_dualEnergy_eq_iSup`), as for the Dirichlet energy (`measurable_dirichletEnergy`), for the
  σ-algebra F of (0.8). The local analogue of (1.29) for open `U` of finite positive measure
  with nonempty complement follows separately from `measurable_dualEnergy_localSigma`
  and `measurable_coarseDualInvMatrix_apply_localSigma` in `Ch02/Sec02/DualEnergyLocal.lean`.
  (2.42) comes from `Λ⁻¹ Id ≤ a*⁻¹(U) ≤ Id` and the bounds of the inverse of a symmetric positive
  definite matrix (`inv_mulVec_bounds`). On every bounded Lipschitz domain, the bounds
  give entrywise integrability and invertibility. For (2.43), `exists_isDefectMaximizer`
  provides the maximizers and `IsDefectMaximizer.setAverage_grad_eq_of_isLipschitzDomain`
  identifies their spatial mean gradient with `a*⁻¹(U) q − p`. Integrating componentwise
  gives (2.43) by `integral_meanGradient_apply_of_isLipschitzDomain` and
  `inv_averagedDualMatrix_of_isLipschitzDomain`. The convex versions remain available.

## Section 2.1: Theorem 2.4 (`Ch02/Sec01/Theorem24Prelim.lean`, `Ch02/Sec02/Theorem24Printed.lean`, `Ch02/Sec02/Theorem24Printed2.lean`, `Ch02/Sec01/Theorem24.lean`)

- Lean: `QSH.theorem_2_4`, for `d ≥ 2` and `Λ > 1` (the book: `Λ ≥ 1`; `Λ > 1` as in the frozen
  statements), with the Frobenius norm of matrices as in Lemma 2.7.
- Theorem 2.4, (2.21): `∃ α ∈ (0, ½], ∀ s ∈ (0, d), ∃ C > 0`, for every law satisfying (0.10)–(0.11)
  and every `n`, `OsBound P (X - C 3^{-nα(d-s)}) 1 (C 3^{-ns})` with
  `X = |a(□_n) - ā| + |a*(□_n) - ā|`: the inequality `X ≤ A + O₁(θ)` of (0.42) is `X - A ≤ O₁(θ)`.
  The constants are chosen before the law; `α` does not depend on `s`. `ā` is the matrix of
  Definition 1.2 (`homogenizedMatrix`) and `a*(□_n)` the matrix of Lemma 2.2 (`coarseDualMatrix`),
  whose entries are measurable (`measurable_coarseDualMatrix_apply`).
  Status: printed route.
- Proof: the book's (pp. 61–62), from Proposition 2.11. `theorem_2_4` is
  `theorem_2_4_printed` (`Ch02/Sec02/Theorem24Printed2.lean`), with the same statement.
  - Step 1 (p. 61): `J(U, p, ā p)` is `F(U)`-measurable, subadditive and bounded by (2.11),
    so Lemma A.7 (`osBound_triadicCube_sub_two_integral`) gives, for `m ≤ n` and `p ∈ B₁`,
    `J(□_n, p, ā p) ≤ 2 E[J(□_m, p, ā p)] + O₁(C 3^{-d(n-m)})`
    (`osBound_dualityDefect_sub_two_integral`). The variable `ρ(U)` of Lemma A.7 is `J(U, p, ā p)`
    on nonempty sets and `0` on the empty set (`cubeDefect`), since Lemma A.7 quantifies over all
    cubes; the case `m = n` is by the deterministic bound (filled gaps).
  - Step 2 (pp. 61–62): (2.64) from Proposition 2.11 (`estimate_2_64`).
  - Step 3 (p. 62): (2.64), Lemma 2.7 and (2.65) `(a + b)^{1/2} ≤ a^{1/2} + ½ a^{-1/2} b`
    (`sqrt_add_le_sqrt_add_div`) give
    `X ≤ C 3^{-mα/2} + O₁(C 3^{mα/2 - d(n-m)})` (`estimate_step_3`). Lemma 2.7 is used in its form
    without bounds on the matrix (`frobeniusNorm_sub_add_le_of_dualityDefect_le`). The supremum
    over `B₁` of the nonnegative quadratic form `p ↦ J(□_n, p, ā p)` is at most
    `2^d · 4 Σᵢ J(□_n, eᵢ/2, ā eᵢ/2)` (filled gap), and (2.64) is applied at the points `eᵢ/2 ∈ B₁`.
  - Step 4 (p. 62): `m` is the closest integer to `(d - s) n / (d + α/2)` (filled gap:
    `|m - x| ≤ ½`), and `α` is shrunk to `α / (2d + α)` (`theorem_2_4_printed`).
  - The elementary lemmas used by Proposition 2.11 and by this proof (measurability of `a*(U)`,
    the structural bound `X ≤ C(d, Λ)`, `frobeniusNorm_sub_homogenizedMatrix_add_le`) are in
    `Ch02/Sec01/Theorem24Prelim.lean`, a module below Proposition 2.11, which therefore does not
    depend on Theorem 2.4.

## Section 2.2: Proposition 2.11 (`Ch02/Sec02/Proposition211Iteration.lean`, `Ch02/Sec02/Proposition211Iteration2.lean`, `Ch02/Sec02/Proposition211Iteration3.lean`, `Ch02/Sec02/Proposition211Iteration4.lean`, `Ch02/Sec02/Proposition211Iteration5.lean`, `Ch02/Sec02/DualityDefectMeasurable.lean`, `Ch02/Sec02/Proposition211.lean`)

- Lean: `QSH.proposition_2_11`, for `d ≥ 2` and `Λ > 1` (the book: `Λ ≥ 1`; `Λ > 1` as in the
  frozen statements). (2.29): `∃ α ∈ (0, ½], C ≥ 0`, for every law satisfying (0.10)–(0.11) and
  every `n`, the expectations `E[J(□_n, p, ā p)]`, `p ∈ B₁`, are of integrable variables, their set
  is bounded above and its supremum is at most `C 3^{-nα}`. The constants are chosen before the
  law. The steps of the iteration hold for `Λ ≥ 1`.
- Proof: the book's iteration (pp. 58–61).
  - The quantities `E_n`, `F_n` of (2.57) and `F̃_n` (`propIterE`, `propIterF`, `propIterFTilde`),
    with `ā_n` the matrix of Definition 2.14.
  - (2.45)-(2.46): `integral_dualityDefect_eq`, `integral_dualityDefect_bounds`. The integrability
    of `J(□_n, p, q)` for all `p, q` is added; the book does not discuss it.
  - (2.58): `propIterE_le_and_propIterF_le`.
  - (2.59) through (2.60) and (2.42): `additivityDefect_le_two_pow_mul_propIterF_sub`, with
    `c = 2^{-d}`.
  - `F_0 ≤ C` and the lower bound of `F̃_n − F̃_{n+1}`: `propIterF_le_const`,
    `propIterFTilde_sub_succ_ge`.
  - Lemma 2.16 summed over the `eᵢ`: `propIterF_le_four_mul_of_forall`. The `eᵢ` are not in the
    open ball `B₁`, so Lemma 2.16 is used at `eᵢ/2` and transported by 2-homogeneity.
  - The double sum (2.62): `propIter_tilde_le`, `propIterFTilde_le`.
  - (2.61) with `θ ∈ [½, 1)`: `propIterFTilde_succ_le`. `θ` is raised through `max c₁ 1`, using
    `F̃_n ≥ 0`.
  - The iteration `F̃_n ≤ C θ^n` and (2.56) `E_n ≤ C 3^{-nα}`: `propIter_iterate`,
    `propIter_sum_pow_le`, `estimate_2_56`.
  - `τ_n ≤ C 3^{-nα}`: `propIter_estimate_tau`.
  - (2.44) and `|ā_n − ā_m|² ≤ C 3^{-nα}`: `propIter_averagedDualMatrix_sub_le`. (2.44) is stated
    for `ā⁻¹` and is moved to `ā` by (2.42).
  - The matrix `â` as a limit: `propIter_mat_limit`, `propIter_limit_matrix`.
  - (2.63): `propIter_estimate_2_63`.
  - Lemma 2.7 for `â`: `propIter_limit_symm_bounds`, `propIter_estimate_lemma_2_7`. Lean proves
    `E|a(□_n) − â| ≤ C 3^{-nα/2}`; the `a*`-part of the printed display is kept pointwise, and its
    expectation is not formed, since it is not used afterwards.
  - `â = ā` by Definition 1.2, and (2.63) gives (2.29): `propIter_tendsto_expectedDirichletEnergy`,
    `propIter_eq_of_dot_eq`, `propIter_estimate_2_29`. `α` is replaced by `α ∧ ½`, as (2.29) asks
    `α ≤ ½`.
  - The measurability of `J(U, p, q)` (`measurable_dualityDefect`) is in
    `DualityDefectMeasurable.lean`, a module below the additivity defect.
- Erratum E-2.62a (p. 60): the display (2.62) opens with `F̃_{n+1} ⩽ F̃_n`, which the cited
  facts do not give (`F̃_{n+1} = 3^{-κ/2} F̃_n + F_{n+1}`).
  - Lean uses `F̃_{n+1} ≤ 2 F̃_n` (`propIterFTilde_succ_le_two_mul`), from `F_{n+1} ≤ F_n` ((2.59)
    and `τ_n ≥ 0`) and `F_n ≤ F̃_n`.
  - The constant of the comparison (p. 60) doubles; (2.61) is unchanged.
- Erratum E-2.56-alpha (p. 61): "α := log 3/|log θ| so that θ = 3^{-α}" has the quotient
  inverted. `3^{-log 3/|log θ|} ≠ θ`, and for `θ ∈ (1/3, 1)` the printed `α` does not give
  `F̃_n ≤ C 3^{-nα}`.
  - Lean takes `α := |log θ'|/log 3` (`estimate_2_56`), i.e. the stated property `θ' = 3^{-α}`.
  - Compare p. 53, `κ := log θ/log 3` (E-2.13-kappa).
- Status: printed route; errata E-2.62a and E-2.56-alpha
  (DEVIATIONS.md).

## Section 2.2: Lemma 2.13 (`Ch02/Sec02/AdditivityDefect.lean`, `Ch02/Sec02/MaximizerAverage.lean`, `Ch02/Sec02/DualEnergyLocal.lean`, `Ch02/Sec02/DualEnergyTranslation.lean`, `Ch02/Sec02/SubcubeMeanGradient.lean`, `Ch02/Sec02/SubcubeVariance.lean`, `Ch02/Sec02/Lemma213.lean`)

- Lean: `QSH.lemma_2_13`: `∃ κ > 0, C ≥ 0` (depending only on `d`; the book: `C(d, Λ)`), for every
  `Λ`, every law satisfying (0.10)–(0.11), `p, q ∈ B₁`, `m ∈ ℕ` and every choice of maximizers
  `v(·, □_m, p, q)` of (2.9), the averages `⨍_{□_m} ∇v` are integrable and
  `var[⨍_{□_m} ∇v(·, □_m, p, q)] ≤ C 3^{-mκ} + C Σ_{n=0}^m 3^{-κ(m-n)} τ_n`, with
  `var[X] = E|X - E[X]|²` (`vecVariance`, the expectation taken componentwise) and
  `τ_n = sup_{p, q ∈ B₁} (E[J(□_n, p, q)] - E[J(□_{n+1}, p, q)])` (`additivityDefect`, the supremum
  of a set bounded above; `τ_n ≥ 0`).
- Ingredients: (2.43) for every maximizer, `⨍_U ∇v(·, U, p, q) = a*⁻¹(U) q - p`
  (`IsDefectMaximizer.setAverage_grad_eq`); the `F(U)`-measurability of `μ*(U, q)` and `a*⁻¹(U)`
  (`measurable_dualEnergy_localSigma`), the analogue of (1.29); the translation covariance of
  `μ*`, `J` and `a*⁻¹(U)` (`dualEnergy_preimage_sub`), which gives the stationarity used in Steps 1
  and 2.
- Proof: the book's three steps, at one scale (`m = n + 1` in (2.36), which is what Step 3 uses).
  Step 1: `E|M_{n+1} - 3^{-d} Σ_z M(z + □_n)|² ≤ 2 τ_n` by Jensen's inequality and Lemma 2.12
  (`integral_euclideanSq_meanGradient_succ_sub_le`). Step 2: the covariances of the subcube averages
  are expanded as in the book; each is at most `var[M_n]`, and the two opposite corner subcubes
  give independent averages (`indepFun_meanGradient_corner`). Two departures: (i) `LawHypotheses`
  asks for a separation larger than `1` (the frozen form of (0.11)), and the corner subcubes of `□_1`
  are at distance exactly `1`, so the contraction is used for `n ≥ 1`, with `var[M_1] ≤ 4` as the
  starting point; (ii) the recursion is written for `σ²_n` with
  `var[X + Y] ≤ (1 + t) var[Y] + (1 + t⁻¹) var[X]`, `t = 9^{-d}`
  (`vecVariance_add_le`), in place of the triangle inequality for `σ_n`:
  `σ²_{n+1} ≤ (1 - 9^{-d}) σ²_n + 2(1 + 9^d) τ_n` (`vecVariance_meanGradient_succ_le`), and
  `3^{-κ} = 1 - 9^{-d}`.
- Lemma 2.13, κ: departure from the printed proof, erratum E-2.13-kappa (print slip in the sign of κ on p. 53; κ := −log θ / log 3, so
  3^{−κ} = θ; display kept verbatim).

## Section 2.2: Lemmas 2.15 and 2.16, and (2.44) (`Ch02/Sec02/MaximizerMeasurability.lean`, `Ch02/Sec02/PartitionMeanGradient.lean`, `Ch02/Sec02/SubcubeDeviation.lean`, `Ch02/Sec02/Lemma215.lean`, `Ch02/Sec02/CubeCaccioppoli.lean`, `Ch02/Sec02/Lemma216.lean`)

- (2.44): `QSH.euclideanSq_inv_averagedDualMatrix_sub_le`, `|ā_{m+r}⁻¹ q - ā_m⁻¹ q|² ≤ 2 Σ_{k=m}^{m+r-1} τ_k`
  for `q ∈ B₁` (the book: `C Σ τ_k`), with `ā_U⁻¹ = E[a*⁻¹(U)]` (`inv_averagedDualMatrix`). The proof is
  the book's, on the partition of `□_{m+r}` into `3^{dr}` translates of `□_m`.
- Lemma 2.15: `QSH.lemma_2_15`: `∃ κ > 0` (depending only on `d`), `∀ Λ, ∃ C ≥ 0`, for every law, `n`,
  `p, q ∈ B₁` and every choice of maximizers `v(·, □_{n+1}, p, q)`, with `ℓ(x) = (ā_n⁻¹ q - p)·x`,
  the centered mean square `⨍_{□_{n+1}} |v - ℓ - (v - ℓ)_{□_{n+1}}|²` (`centeredMeanSq`) is integrable
  and its expectation is at most `C 3^{2n} (3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ_m)`. The maximizer is
  defined up to a constant, which the book's (2.47) leaves implicit; the centered form is the
  statement for the maximizer with `⨍ (v - ℓ) = 0`. The measurability of this quantity, which the book
  does not discuss, is `measurable_centeredMeanSq_defectMaximizer`: the maximizer is approximated in
  `H¹` by functions chosen measurably from countable families, through Lemma 2.1 (a maximizer of
  `μ*` minus a minimizer of `μ`) and the quadratic responses of `μ*` and `μ`, as in Proposition 1.8.
- Proof of Lemma 2.15: the book's three steps. Corollary 1.14 in Lean also has the scale `n + 1`;
  its term is bounded through `var[M_{n+1}] ≤ 2 var[M_n] + 4 τ_n` (`vecVariance_meanGradient_succ_le_two`)
  and (2.44). Step 2 uses the triangle inequality for squares with the factor `3` and is applied to
  measurable majorants (`scaleMajorant`), so that only the left side of (2.47) needs a measurability
  argument. Step 3 uses `κ = min(κ_{2.13}, ½)` and geometric sums.
- Lemma 2.16: `QSH.lemma_2_16`: `∃ κ > 0` (depending only on `d`), `∀ Λ, ∃ C ≥ 0`, for every law, `n`
  and `p ∈ B₁`, `J(□_n, p, ā_n p)` is integrable and `E[J(□_n, p, ā_n p)] ≤ C (3^{-κn} + Σ τ_m ...)`.
  The proof is the book's, with three changes: since `|ā_n p| ≤ Λ` lies outside `B₁` in general,
  Lemma 2.15 and the definition of `τ_n` are used at `(p/Λ, ā_n p/Λ)` and scaled (`J` and `v` are
  homogeneous, `dualityDefect_smul_smul`, `IsDefectMaximizer.const_mul`); the Caccioppoli inequality is
  proved on the triadic cubes `□_n ⊆ □_{n+1}` (`caccioppoli_triadicCube`, from the Caccioppoli
  inequality of the elliptic regularity library for a quantitative cutoff, with the inner cube cutoff
  of `□_{n+1}`); and (2.55) is as printed: (2.19) and Hölder in `L̲²(□_n)` with the norm
  bounds per field (`dualityDefect_triadicCube_le_holder`), Cauchy–Schwarz in expectation
  (`integral_sqrt_mul_sqrt_le`), `E J(□_{n+1}) ≤ E J(□_n)`, Young.
  Status: printed route; a difference of form: per-field norm bounds before Cauchy–Schwarz in P.

## Section 4.1: Definition 4.2 and Lemma 4.4 (`Ch04/Sec01/Lemma44.lean`)

- Definition 4.2: `QSH.J1Nondegenerate S a Ψ`: `J₁(Ψ, p, 0) ≥ ¼ p·āp` and `J₁(Ψ, 0, q) ≥ ¼ q·ā⁻¹q`
  for all `p, q`, with `ā = S.homogenized`, the homogenized matrix of the homogenization data used in
  Chapter 4.
- Masks: `QSH.J1Mask S a Ψ`: `Ψ ≥ 0`, `Ψ ∈ L¹`, `∫ Ψ = 1`, the corrector columns `Wᵢ = eᵢ + ∇φ_{eᵢ}`
  belong to `L²(Ψ)` and their Gram matrix `M_{ij} = ∫ Ψ Wᵢ·a Wⱼ` is invertible. Given the first-order
  Liouville theorem, this says that `∇A₁` is a `d`-dimensional subspace of `L²(Ψ)`, which is the
  property the book uses for the existence of the maximizer (after (4.9)) and leaves implicit for a
  general mask. It holds almost surely for every heat kernel mask `Φ_{z,r}`
  (`QSH.ae_j1Mask_heatKernel`, from `ae_integrable_heatKernel_mul_euclideanSq_correctorColumn` and
  `ae_J1Heat_eq_half_dot_inv`).
- Lemma 4.4: `QSH.lemma_4_4`: almost surely, for every mask: existence of a maximizer
  (`IsJ1Maximizer`, the objective of (4.8) at `∇v` equals `J₁`), the first variation (4.13) as a
  characterization, uniqueness of `∇v` up to a null set, (4.14), (4.15), (4.16), (4.19), (4.20) and
  (4.21) at every maximizer, linearity of `(p, q) ↦ ∇v` (`IsJ1Maximizer.grad_add`, `grad_smul`),
  `J₁(Ψ, tp, tq) = t² J₁(Ψ, p, q)`, and, when `J₁` is nondegenerate at `Ψ`, (4.17) and (4.18) with
  `C = 16` and `C = 16 Λ`. Every integral in the statement comes with the integrability of its
  integrand. The derivatives are Fréchet derivatives (`HasFDerivAt`) represented by the vectors
  `-∫ Ψ a∇v` and `∫ Ψ ∇v`, taken componentwise.
  - Proof: follows the printed proof. Existence of the maximizer comes from ∇A₁ being d-dimensional in L²(Ψ)
    (a.s. A₁ = corrected affine functions, `QSH.ae_j1Structure`; invertible Gram matrix, `J1Mask`).
    - (4.13): test (4.8) with v + tu, divide by t, let t → 0 (`isJ1Maximizer_iff_firstVariation`).
    - (4.19): from the same display at t = 1 (`secondVariation`); this also gives the characterization and uniqueness.
    - Linearity and (4.14) from (4.13); (4.15) from (4.14) and (4.22) (`J1_le`); (4.16) through (4.23).
    - (4.20)–(4.21) from (4.16) and (4.22); (4.17)–(4.18) from (4.23) at p₁, p₂ with p' = ∓½(p₁−p₂), linearity, (4.9)
      (`J1_midpoint`).
  Departure from the printed proof (erratum E-4.15-half): the left inequality of (4.15) is `½‖∇v‖²_{L²(Ψ)} ≤ J₁` (the printed one lacks the ½).
  Status: printed route; erratum E-4.15-half.
- Proof: almost surely `A₁` consists of the corrected affine functions (`QSH.ae_j1Structure`, from
  `firstOrderLiouville_printed` and `ae_exists_harmonicA1_correctedAffine`), and the objective at slope `c`
  is `b·c - ½ c·Mc` with the load `bᵢ = ∫ Ψ (-p·a Wᵢ + q·Wᵢ)`. The maximizers are the elements of
  slope `M⁻¹ b` (`J1Structure.isJ1Maximizer_iff`), `J₁ = ½ b·M⁻¹b`, and each item of the lemma is an
  identity for this quadratic, with `b` linear in `(p, q)` (`J1Mask.J1Load_add_smul`). The book's
  proof of (4.13) by the variation `v + tu` is replaced by this computation; (4.17)–(4.18) follow from
  the midpoint identity `½ J₁(p₁, q₁) + ½ J₁(p₂, q₂) - J₁(½(p₁ + p₂), ½(q₁ + q₂)) = ¼ J₁(p₁ - p₂, q₁ - q₂)`
  (`J1Structure.J1_midpoint`), (4.9), `ā ≥ 1` and `|q|² ≤ Λ q·ā⁻¹q`.
- Misprint in (4.15): the book's left inequality `‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q)` holds with the factor
  `½`: `½ ‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q)`, from (4.14) and `a ≥ 1`. For `a = 1` the elements of `A₁` are
  the affine functions, `J₁(Ψ, p, q) = ½ |q - p|²` and `∇v = q - p`, so the book's form fails for
  `p ≠ q`. The right inequality holds with `C = Λ`: `J₁(Ψ, p, q) ≤ Λ |p|² + |q|²` (`J1_le`).
- Definition 4.5 appears in `Ch04/Sec01/Definition45.lean`. See the entry on the
  minimal scale for the properties used here and the choice of order in Lemma 4.21.

## Section 3.2: Lemmas 3.4 and 3.6 (`Ch03/Sec02/Lemma34.lean`, `Ch03/Sec02/Lemma36.lean`)

- Setting: the balls are Euclidean balls centered at the origin, `‖·‖_{L̲²(U)}` is `scalarRms volume U`,
  `(u)_U` is `⨍ x in U, u x`, and "`w ∈ H¹(B_r)` is a weak solution of `-∇·(ā∇w) = 0` in `B_r`" is
  `IsL2HarmonicOn A (ball 0 r) w`. The statements hold for every symmetric matrix `A` with
  `1 ≤ A ≤ Λ` (`HomogenizedMatrixBounds A Λ`), in particular for `ā`, with constants depending only
  on `α, K, d, Λ` (not on `A`).
- (3.24) for `k = 1`: `QSH.exists_affine_scalarRms_ball_le`: for `h` `A`-harmonic in `B_ρ` there is an
  affine `c + q·x` with `‖h - c - q·x‖_{L̲²(B_t)} ≤ C (t/ρ)² ‖h‖_{L̲²(B_ρ)}` for `t < ρ/√Λ` and
  `|q| ≤ C ρ⁻¹ ‖h‖_{L̲²(B_ρ)}`, `C = C(d, Λ)`. The book derives (3.24) from (3.7) and leaves it as
  Exercise 3.5; here it follows from the harmonic expansion on balls (`harmonicExpansionBall`, the
  case `A = 1`) by the change of variables `x = M y` with `M Mᵀ = A`, which maps balls to
  ellipsoids `M B_t` with `B_t ⊆ M B_t ⊆ B_{√Λ t}`; the constant is uniform in `A` because
  `|det M| ≥ 1` and `Σ (M⁻¹)²_{ij} = tr A⁻¹ ≤ d`.
- Lemma 3.6, `k = 1`: `QSH.lemma_3_6_one`, with `affineFlatness u r = inf_ℓ ‖u - ℓ‖_{L̲²(B_r)}` over the
  affine functions (the `ā`-harmonic polynomials of degree at most one), for `α > 0` (the book has
  `α ∈ [0, 1]`; for `α = 0` see `QSH.lemma_3_6_alpha_zero` below, erratum E-3.6-alpha0). The proof is the book's, through the improvement step
  for a given affine function (`QSH.exists_affine_improvement`), with `θ ≤ (16 (C + 1) 2^{d/2})^{-2/α}`
  and `θ < 1/(2√Λ)`.
- Lemma 3.6, every `k`: `QSH.lemma_3_6` (`Ch03/Sec02/Lemma36.lean`), for `α > 0`, with
  `harmonicFlatness A k u r = inf_{p ∈ Ā_k} ‖u - p‖_{L̲²(B_r)}` and `Ā_k = QSH.harmonicPolys A k`, the
  functions `x ↦ P(x)` with `P` a polynomial of total degree at most `k` that are weakly `A`-harmonic
  on every ball. The book defines `Ā_k` by (3.23) (the `ā`-harmonic functions on `ℝ^d` with
  `‖u‖_{L̲²(B_r)} = o(r^{k+1})`) and identifies it with the `ā`-harmonic polynomials of degree at most
  `k` by (3.7); `lemma_3_6` uses that characterization. The identification is
  `Ch03/Sec02/HarmonicGrowth.lean`: `QSH.growthHarmonicSpace A k` is (3.23) (weakly `A`-harmonic in
  `H¹(B_R)` for every `R`, with `r^{-(k+1)} ‖u‖_{L̲²(B_r)} → 0`; the norm is the normalized one, as
  (3.7) requires); it contains `harmonicPolys A k`
  (`QSH.harmonicPolys_subset_growthHarmonicSpace`), and each of its elements agrees almost everywhere
  with an element of `harmonicPolys A k` (`QSH.exists_harmonicPoly_ae_of_growth`; the book's spaces
  are spaces of classes of functions). The proof of the second inclusion takes, after `x = M y`, the
  representative of Weyl's lemma on every ball and bounds `D^{k+1}` at every point by the pointwise
  derivative bounds of the elliptic regularity library on balls of radius `b → ∞`,
  `(C (k+1)/b)^{k+1} ‖u‖_{L̲²(B_b)} → 0`, so that the representative is its Taylor polynomial of
  degree `k` (the Liouville theorem of the library, for `O(r^{k+1})` growth, is not needed). Hence the
  distances to the two spaces coincide (`QSH.growthFlatness_eq`), and the printed (3.29) with the
  book's `Ā_k` is `QSH.lemma_3_6_growth`. The proof of `lemma_3_6` is the book's, with (3.24)
  in the `L̲²` form `‖h - q‖_{L̲²(B_t)} ≤ C (t/ρ)^{k+1} ‖h‖_{L̲²(B_ρ)}` for `t ≤ ρ/(4√Λ)`
  (`QSH.exists_harmonicPoly_scalarRms_ball_le`) applied to `w_r - p`, `p ∈ Ā_k`, and
  `θ = min(1/(8√Λ), (4 (C + 1) 2^{k+1} 2^{d/2})^{-2/α})`. (3.24) is proved for the Laplacian on balls
  (`QSH.TaylorHarmonic.harmonicTaylorBall`, `Ch03/Sec02/HarmonicTaylorBall.lean`) with the Taylor
  polynomial of degree `k` at `0` of the smooth representative (Weyl's lemma of the elliptic
  regularity library): Taylor's formula with Lagrange remainder along segments and the pointwise
  derivative bounds `|Dᵐv(z)| ≤ (C m/r)ᵐ ‖u - (u)_{B_r(z)}‖` of the library ((3.7) for the Laplacian),
  at the points of `B_{b/4}` after a translation; the Taylor polynomials of a harmonic function are
  harmonic (Exercise 3.5, `QSH.TaylorHarmonic.laplacian_eval_taylorPoly`,
  `Ch03/Sec02/TaylorHarmonic.lean`, from the symmetry of the derivatives of an analytic function and
  `∑ᵢ Dᵐ⁺²f(0)(x, …, x, eᵢ, eᵢ) = Dᵐ(Δf)(0)(x, …, x)`). The passage to `A` is the change of variables
  `x = M y`, `M Mᵀ = A` (`Ch03/Sec02/HarmonicPolynomials.lean`), as for `k = 1`.
- Lemma 3.6 at `α = 0`: `QSH.lemma_3_6_alpha_zero` (`Ch03/Sec02/Lemma36.lean`, `K ≥ 1`).
  Departure from the printed proof (erratum E-3.6-alpha0): the book's `θ = (C_k 2^{2+d/2})^{-2/α}` is undefined at
  `α = 0`. The printed chain is used at the fixed `θ = 1/4` (`t = r/4`, the end of the printed range
  `t ∈ (0, r/4]`, with (3.24) on the printed range `t ≤ ρ/2`,
  `QSH.exists_harmonicPoly_scalarRms_ball_le_half`), and its first term is absorbed by
  `inf_p ‖u − p‖_{L̲²(B_r)} ≤ ‖u − (u)_{B_r}‖_{L̲²(B_r)}` and `K ≥ 1`.
- (3.26)–(3.27): `QSH.equation_3_27` (`Ch03/Sec03/HomogeneousParts.lean`), for `p ∈ Ā_k`, every center
  `y` and `r > 0`, with the Taylor parts `(π_{m,y} - π_{m-1,y}) p (x) = (1/m!) ∇^m p(y) (x - y)^{⊗m}`
  written with `iteratedFDeriv`, and `C(k, d)` (the book's `C_k` comes from (3.7) and depends on `Λ`;
  here `A` is arbitrary). The book derives the second inequality from (3.7) for
  `ā`-harmonic polynomials; the proof here holds for every polynomial of degree at most `k`
  (`QSH.scalarRms_homogeneousComponents_zero`): by homogeneity `Q(t v) = ∑_i t^i Q_i(v)`, each
  homogeneous component is a combination of the dilates `Q(t_j ·)`, `t_j = (j + 1)/(k + 1)`, with the
  coefficients of the inverse Vandermonde matrix, and `‖Q(t ·)‖_{L̲²(B_r)} ≤ t^{-d/2} ‖Q‖_{L̲²(B_r)}`.
  The Taylor part of degree `m` at the origin is the homogeneous component of degree `m`
  (`QSH.eval_homogeneousComponent_eq_iteratedFDeriv`); the center `y` is reached by translation.
  Status (restatement): (3.27) is restated in the book's setting, `d ⩾ 2`, `1 ⩽ Λ`, `ā` symmetric
  with `HomogenizedMatrixBounds ā Λ` and `C(k, d, Λ)` chosen before `ā` (`QSH.Equation327Statement`,
  `Ch03/Sec03/Equation327Statement.lean`; the conclusion is that of `QSH.equation_3_27`), and (3.7) is stated as a library
  lemma (`QSH.Equation37Statement`, p. 71: smooth representative on `B_R`, bound on `B_{R/2}`, as
  in `QSH.lemma_3_30`). Their proofs follow the print: (3.7) at the centre `y`, then the Taylor parts
  summed over `m ⩽ k`. `QSH.equation_3_27` and the call sites of
  `QSH.scalarRms_homogeneousComponents_zero` do not use the restatement.
- (3.7): `QSH.equation_3_7` (`Ch03/Sec03/Equation37.lean`, p. 71), and
  `QSH.equation37Statement_holds : Equation37Statement d`. Filled gap (p. 71, cited from [53],
  [79]): the book cites the estimate; the proof is the one of the cited sources. The smooth
  representative on `B_R` is `QSH.exists_contDiffOn_of_constant`. For `x ∈ B_{R/2}`, the change of
  variables `x' = M y + x`, `M Mᵀ = ā` (`|M⁻¹ x'| ⩽ |x'|`, `M B_ρ ⊆ B_{Λ^{1/2} ρ}`), makes
  `y ↦ v(M y + x)` weakly harmonic on `B_ρ`, `ρ = R / (2 Λ^{1/2})`
  (`QSH.Equation37.isL2HarmonicOn_comp_affine`); the bound at the centre of `B_ρ` is the Laplacian
  estimate (`PDE.harmonicPointwise_of_representative` through `TaylorHarmonic.frob_iteratedFDeriv_le`
  for `k ⩾ 1`, the mean value bound `PDE.abs_harmonic_le_pow_mul_sqrt_integralAverage_sq` for `k = 0`,
  on the representative of `PDE.exists_harmonicWeylRepresentative`;
  `QSH.Equation37.frob_iteratedFDeriv_zero_le`); the derivatives return through `M⁻¹`, whose entries
  are at most `1` (`QSH.Equation37.frob_iteratedFDeriv_comp_mulVec_le`), and
  `‖·‖_{L̲²(M B_ρ + x)} ⩽ (Λ^{d/2} 2^d)^{1/2} ‖·‖_{L̲²(B_R)}` (`QSH.Equation37.scalarRms_comp_affine_le`).
  `C = d^{2k} K_k (2 Λ^{1/2})^k Λ^{d/4} 2^{d/2}`, `K_k = K(k, d)` of the Laplacian.
- (3.27) restated: `QSH.equation_3_27_symmetric` (`Ch03/Sec03/Equation327.lean`, p. 77), and
  `QSH.equation327Statement_holds : Equation327Statement d`. The proof is the printed one: the first
  inequality is the triangle inequality for the exact Taylor expansion `p = ∑_{m ⩽ k} (π_{m,y} −
  π_{m−1,y}) p`; the second is the sum over `m ⩽ k` of
  `‖(π_{m,y} − π_{m−1,y}) p‖_{L̲²(B_r(y))} ⩽ r^m |∇^m p(y)|` (`QSH.Equation327.scalarRms_taylorPart_le`)
  and `r^m |∇^m p(y)| ⩽ C_m ‖p‖_{L̲²(B_r(y))}` by (3.7) at the centre `y` of `B_r(y)` after a translation
  (`QSH.Equation327.pow_mul_frob_le`), so `C_k = ∑_{m ⩽ k} C_m`, `C_m = C(m, d, Λ)` of (3.7);
  `|∇^m p(y)|` is the Euclidean (Frobenius) tensor norm, as in (3.7). It does not use
  `QSH.scalarRms_homogeneousComponents_zero`.
- Lemma 3.4: `QSH.lemma_3_4`: `α > 0` (the bound `α ≤ 1` of the book is not used), `K ≥ 1`, `X ≥ 1`,
  `R ≥ 2X`, `u ∈ L²(B_R)` with the approximation (3.21) for `r ∈ [X, R/2]`; then (3.22) for every
  `r ∈ [X, R]`. The proof is the book's improvement-of-flatness iteration along the radii
  `r_j = θ^j R/2`, with two changes: the maximal function `M = sup_{r ∈ [R₀, R]} r⁻¹ ‖u - (u)_{B_r}‖`
  is replaced by the maximum over the radii `r_j ≥ R₀` (the other radii are compared with the
  neighbouring `r_j` at the end), and the affine minimizers `p_j` of `E₁(r_j)` are replaced by the
  affine functions produced by the improvement step, whose slopes are controlled by the same
  step; the bookkeeping is the discrete lemma `QSH.discrete_flatness_iteration` and the geometric
  bound `QSH.sum_rpow_neg_le`. The proof uses the approximation `w` only on `B_{r/2}`, and
  `QSH.lemma_3_4_halfBall` is Lemma 3.4 with `w` an `A`-harmonic function in `B_{r/2}` (the hypothesis
  of Lemma 3.6), which is what Proposition 3.2 provides; `QSH.lemma_3_4` follows from it.

## Section 3.2: Theorem 3.3 (`Ch03/Sec02/Theorem33.lean`)

- Lean: `QSH.theorem_3_3`, for `d ≥ 2` and `Λ > 1` (the hypotheses of Proposition 3.2; the book:
  `Λ ≥ 1`). For `s ∈ (0, d)` there is `C > 0` such that, for every law satisfying (0.10)–(0.11), there is
  a random variable `X_s ≥ 1` with `OsBound P X_s s C`, (3.15), such that, for almost every
  coefficient field, every `R ≥ X_s`, every `u ∈ H¹(B_R)` with `a∇u` weakly divergence free in `B_R`
  (`u` and its weak gradient in `L²(B_R)`) and every `r ∈ [X_s, R]`, (3.17) and (3.18) hold in the
  normalized `L̲²` norms. Departures, as in Proposition 3.2: `X_s` is real valued and the estimates hold
  for almost every coefficient field (the book's `X_s` takes values in `[1, ∞]`); `Λ > 1`.
- Proof: the book's. Proposition 3.2 at every radius `r ∈ [X, R/2]` gives an `ā`-harmonic function in
  `B_{r/2}` with (3.21) on `B_{r/2}` for `K = max(C, 1)` and the exponent `α(d - s)`, the input of
  `lemma_3_4_halfBall` (the book states Lemma 3.4 with `w` harmonic in `B_r`, which Proposition 3.2
  does not give; the proof of Lemma 3.4 needs only `B_{r/2}`); `ā` is symmetric with `1 ≤ ā ≤ Λ`
  (`homogenizedMatrix_transpose`, `euclideanSq_le_dot_homogenizedMatrix`,
  `homogenizedMatrix_dot_bounds`). `X_s = 2X`, `X` the random variable of Proposition 3.2, so that
  `R ≥ X_s` gives `R ≥ 2X`. (3.18) is Step 3 of the book: the averages on `B_ρ` and `B_{2ρ}` differ by
  at most `2^{d/2} ‖u - (u)_{B_{2ρ}}‖_{L̲²(B_{2ρ})}` (`abs_setAverage_ball_sub_le`), and (3.17) sums
  these differences to `|(u)_{B_r} - (u)_{B_R}| ≤ 3 · 2^{d/2} C ‖u - (u)_{B_R}‖_{L̲²(B_R)}`
  (`abs_setAverage_ball_sub_le_of_decay`, an induction on the number of doublings);
  `scalarRms_ball_le_of_decay` concludes.

## Section 3.3: Theorem 3.8 for `k = 0` (`Ch03/Sec03/Theorem38Base.lean`)

- Lean: `QSH.theorem_3_8_zero`, for `d ≥ 2` and `Λ > 1` (the hypotheses of Theorem 3.3). For
  `s ∈ (0, d)` there is `C > 0` such that, for every law satisfying (0.10)–(0.11), there is a random
  variable `X ≥ 1` with `OsBound P X s C` such that, for almost every coefficient field `a`:
  (i)₀ every `u ∈ A_0` agrees almost everywhere with an element of `Ā_0` (a constant), which gives
  (3.40) for every exponent; (ii)₀ `Ā_0 ⊆ A_0`; (iii)₀ for `R ≥ X`, a solution `u ∈ H¹(B_R)` and
  `r ∈ [X, R]`, `‖u - φ‖_{L̲²(B_r)} ≤ C (r/R) ‖u‖_{L̲²(B_R)}` with `φ = (u)_{B_X} ∈ A_0`. `A_k` of
  (3.38) is `QSH.solutionGrowthSpace a k` (solutions in `H¹(B_R)` for every `R` with
  `r^{-(k+1)} ‖u‖_{L̲²(B_r)} → 0`) and `Ā_0 = QSH.harmonicPolys ā 0`. Departures: the scale is that of
  Theorem 3.3, not one scale for every `k`; the constant `C` of (iii)₀ depends on `s` (the book prints
  `C(k, d, Λ)`, but its proof enlarges the constants by `H^{d/2}` with `H(s, k, d, Λ)`); as in
  Theorem 3.3, `X` is real valued, the statements hold for almost every coefficient field and `Λ > 1`.
- Proof: the book's base case. (iii)₀ is (3.17) with the averages on `B_X` and `B_r` compared as in
  the proof of (3.18) (`QSH.scalarRms_sub_setAverage_scale_le`); (i)₀ is (iii)₀ with `R → ∞`, which
  gives `‖u - (u)_{B_X}‖_{L̲²(B_r)} = 0` for every `r ≥ X`; (ii)₀ holds since `Ā_0` consists of
  constants.

## Section 3.3: the implication (3.48) (`Ch03/Sec03/Implication348.lean`)

- Lean: `QSH.implication_348`, for every `k`, deterministic, for one coefficient field `a` and any matrix
  `A` in place of `ā`: with `θ ∈ (0, 1)`, `δ ∈ (0, 1]` and a scale `r₀ > 0`, if (3.50) holds above `r₀`
  in the form `harmonicFlatness ā k v (θ r) ≤ ¼ θ^{k+1-δ/2} harmonicFlatness ā k v r + C r^{-δ}
  ‖v‖_{L̲²(B_r)}` for every solution `v` in `B_r`, `r ≥ r₀` (the book's (3.50) multiplied by `(θr)^k`,
  with `θ^k ≤ 1` absorbed in the constant), `(i)_k` holds above `r₀` with a constant `C₁` and `(ii)_k`
  with a constant `C₂`, and `r₀` is large (`C r₀^{-δ} ≤ θ^{k+1-δ/2}/8`, `C₂ r₀^{-δ} (θ^{-d/2} + 1) ≤
  θ^{k+1-δ/2}/2`, `C₂ r₀^{-δ} ≤ 1/2`, `C₁ r₀^{-δ} ≤ 1/2`, the book's conditions on `H`), then `(iii')_k`
  holds: every solution `u` in `B_R` (`QSH.IsSolutionBall`), `R ≥ r₀`, has some `φ ∈ A_k` with
  `‖u - φ‖_{L̲²(B_r)} ≤ C' (r/R)^{k+1-δ/2} ‖u‖_{L̲²(B_R)}` for every `r ∈ [r₀, R]`, with `C'` explicit in
  `θ, δ, k, d`.
- Departures: (3.50), `(i)_k` and `(ii)_k` are hypotheses (the derivation of (3.50) from Proposition 3.2
  and Lemma 3.6 for a random scale is a separate step); `δ ≤ 1` (the book: `δ ≤ 1/2`).
- Proof: as printed (pp. 92–93). (3.73) at every `r ∈ [r₀, R]` from the corrections along the radii (`QSH.estimate_3_73`,
  with `QSH.exists_correction_step` and `QSH.exists_correction_iteration`); `φ_r` attains the bound of
  (3.73); the growth `‖φ‖_{L̲²(B_s)} ≤ C (s/r)^k ‖φ‖_{L̲²(B_r)}` of every `φ ∈ A_k` from `(i)_k` and
  (3.27) (`QSH.scalarRms_growth_of_near_harmonicPoly`); `‖φ_r - φ_{2r}‖_{L̲²(B_r)} ≤ C (r/R)^{k+1-δ/2}`
  (`QSH.scalarRms_dyadic_step`), the sum over the dyadic radii `2^i r₀` (`QSH.scalarRms_dyadic_sum`)
  and `φ := φ_{r₀}` (`QSH.scalarRms_sub_fixed_le`).
  - Reading: the exponent `k + α` of the summed display (p. 93) is `k + 1 - δ/2`.
  - Filled gaps: a radius `r` that is not dyadic, `2^n r₀ ≤ r < 2^{n+1} r₀`, is compared with `2^n r₀` by
    the growth; radii `r ∈ (R/2, R]` need no separate case (the dyadic steps stay below `r`).
  - Difference of form: the radii of the iteration giving (3.73) are `θ^j R` from `R` downward (the
    book: `θ^{-j} r₀` upward); the endpoint costs a bounded factor.
- Status: printed route.

## Section 3.3: the estimate (3.50) (`Ch03/Sec03/Equation350.lean`)

- Lean: `QSH.equation_3_50`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: with `δ₀ = min(α(d - s), 1/2)` (the
  `δ` of (3.44)), for every exponent `δ ∈ (0, δ₀]` there are `θ_k ∈ (0, 1/2)` and `C_k > 0` for every
  `k`, such that, for every law satisfying
  (0.10)–(0.11), the random variable `X ≥ 1` of Proposition 3.2 gives, for almost every coefficient
  field, every `k`, and every solution `v` in `B_r`, `r ≥ X`, `harmonicFlatness ā k v (θ_k r) ≤ ¼
  θ_k^{k+1-δ/2} harmonicFlatness ā k v r + C_k r^{-δ} ‖v‖_{L̲²(B_r)}`: the book's (3.50) multiplied by
  `(θ r)^k`. The proof is the book's: Proposition 3.2 at every radius in `[X, r]` gives (3.28) with the
  exponent `α(d - s) ≥ δ`, and `QSH.lemma_3_6` for `k` and `δ` concludes. The scale is that of
  Proposition 3.2 (the book: `r₀ = H ∨ X_s` with the scales of Theorem 2.18 and Proposition 3.2); as
  there, the estimate holds for almost every coefficient field. The exponent `δ`, the random variable `X`
  and the exceptional set do not depend on `k`, as Theorem 3.8 requires.
- `QSH.implication_348_random` combines it with `QSH.implication_348`: for almost every coefficient
  field, every `k` and every `r₀ ≥ X` that satisfies the smallness conditions of (3.48) for the constants
  of (3.50), `(i)_k` and `(ii)_k` (the book's `r₀ = H ∨ X_s`, `H` large) and at which `(i)_k` and
  `(ii)_k` hold gives
  `(iii')_k` above `r₀`.

## Section 3.3: the estimate (3.52) (`Ch03/Sec03/Equation352.lean`)

- Lean: `QSH.equation_3_52`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `γ = α(d - s) > 0`,
  constants `C_k` and, for every law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with
  `OsBound P X s C` such that, for almost every coefficient field, every `k`, every `r ≥ X` and every
  `q ∈ Ā_k`, some weak solution `u` of `-∇·(a∇u) = 0` in `B_r` satisfies
  `‖u - q‖_{L̲²(B_r)} ≤ C_k r^{-γ} ‖q‖_{L̲²(B_r)}`; `γ`, `X` and the exceptional set do not depend on
  `k`. The solution is that of the Dirichlet problem in `B_r` with the values of `q` (the Dirichlet
  condition is not part of the statement, which (3.46) does not use).
- Proof: the book's Step 1 of (3.46), with Theorem 2.18 on `B_{1/2}` after the dilation `x ↦ 2r x`
  (`QSH.dirichletApprox_of_bound`, `QSH.dirichletApproximation`, the analogue of Proposition 3.2 with
  the roles of `a` and `ā` exchanged): `q` is the solution of the homogenized problem, the data
  gradient is the weak gradient of `q`, in `L^{2+δ}(B_r)` by the Meyers estimate for the constant
  coefficient field `ā` on `B_{2r}`, and `‖q‖_{L̲²(B_{2r})} ≤ C 2^k ‖q‖_{L̲²(B_r)}` by (3.27)
  (`QSH.scalarRms_poly_growth`). The heterogeneous Dirichlet problem is solved by
  `QSH.exists_ballDirichlet_field` (`Ch03/Sec03/BallDirichletField.lean`). The exponent is `α(d - s)`
  with `α` built as in Proposition 3.2 (in Lean a separate constant of `QSH.dirichletApproximation`);
  the book has `δ = α(d - s) ∧ 1/2`, and the later steps can use the minimum of the two exponents.

## Section 3.3: the reduction to homogeneous `q` and the estimate (3.53) (`Ch03/Sec03/`)

- "Due to `(ii)_{k-1}` and (3.27), we may assume that `q ∈ Ā_k` is homogeneous of degree `k`": the
  homogeneous components of `q ∈ Ā_k` belong to `Ā_m` (`QSH.homogeneousComponent_mem_harmonicPolys`,
  `Ch03/Sec03/HomogeneousHarmonic.lean`), since the dilates `q(t ·)` are in `Ā_k`
  (`QSH.dilate_mem_harmonicPolys`) and each component is a fixed combination of the dilates by
  `t_j = (j + 1)/(k + 1)` (`QSH.exists_vandermonde_combination`, the inverse Vandermonde matrix).
- (3.53): `QSH.bound_353` (`Ch03/Sec03/Bound353.lean`), deterministic, for one coefficient field, a
  homogeneous `q ∈ Ā_k` of degree `k ≥ 1` and the radii `r_m = 2^m r₀` (the book: `θ^{-m} r₀`): for
  sequences `u_m` (solutions in `B_{r_m}` with (3.52)), `φ_m ∈ A_{k-1}` (with `(iii')_{k-1}` for `w_m =
  u_{m+1} - u_m`) and `p_m ∈ Ā_{k-1}` (with `(i)_{k-1}` for `φ_m` (`(i)_{k-1}` is available for `k = 1`
  from `QSH.theorem_3_8_zero`; for `k ≥ 2` it is (3.47), proved in `theorem_3_8_uniform`), and `C₁ r₀^{-δ} ≤ 1/2`),
  with one exponent `δ ∈ (0, 1)` for the three estimates, `v_n = u_n - ∑_{m<n} φ_m` satisfies `‖v_n -
  q‖_{L̲²(B_{r_j})} ≤ C r_j^{-δ} ‖q‖_{L̲²(B_{r_j})}` for `j ≤ n`, and `‖v_{n+1} - v_n‖_{L̲²(B_{r_j})} ≤ C
  2^{-(n-j)δ/2} r_j^{-δ} ‖q‖_{L̲²(B_{r_j})}` for `j ≤ n`, the summability used in Step 2. The book's
  proof, with the growth `‖p‖_{L̲²(B_{tρ})} ≤ C t^{k-1} ‖p‖_{L̲²(B_ρ)}` of `Ā_{k-1}` from (3.27) and the
  exact scaling `‖q‖_{L̲²(B_{tρ})} = t^k ‖q‖_{L̲²(B_ρ)}` of the homogeneous `q`.

## Section 3.3: (3.46) for homogeneous `q` and statement (ii)₁ (`Ch03/Sec03/`)

- Step 2 of (3.46): `QSH.solution_limit` (`Ch03/Sec03/SolutionLimit.lean`). The book extracts a
  subsequence by weak compactness in `H¹` and Rellich's theorem; here no compactness is used: the
  increments `v_{n+1} - v_n = w_n - φ_n` are geometrically small in `L̲²(B_{r_j})` by (3.53), so `v_n`
  converges almost everywhere and in `L²` on every ball (`QSH.ae_limit_of_geometric`, from the
  completeness of `L²` in Mathlib), the gradients converge by the Caccioppoli inequality applied to
  the increments (`QSH.vectorRms_grad_sub_le`), and the weak forms pass to the limit. The limit is
  the whole sequence, not a subsequence, and no diagonal argument is needed.
- `QSH.implication_346_homogeneous` (`Ch03/Sec03/Implication346.lean`): deterministic, for one
  coefficient field and any matrix `A`, a homogeneous `q ∈ Ā_k` of degree `k ≥ 1`, one exponent
  `δ ∈ (0, 1)`, and a scale `r₀` at which (3.52), `(iii')_{k-1}` and `(i)_{k-1}` hold (with
  `C₁ r₀^{-δ} ≤ 1/2`): there is `u ∈ A_k` with `‖u - q‖_{L̲²(B_{2^j r₀})} ≤ C (2^j r₀)^{-δ}
  ‖q‖_{L̲²(B_{2^j r₀})}` for every `j`, with `C(k, d, δ, C₅₂, C₃)` chosen before the coefficient field.
  The growth `‖p_m‖_{L̲²(B_{tρ})} ≤ C t^{k-1} ‖p_m‖_{L̲²(B_ρ)}` that `QSH.bound_353` takes as a
  hypothesis is supplied here by `QSH.scalarRms_poly_growth`.
- Statement `(ii)_1`: `QSH.theorem_3_8_ii_one` (`Ch03/Sec03/Theorem38IIOne.lean`), for `d ≥ 2`,
  `Λ > 1` and `s ∈ (0, d)`: with `δ = min(γ, 1/2)` (`γ` the exponent of (3.52)) and the random
  variable `X = max(X₀, X₅₂)` of Theorem 3.8 for `k = 0` and of (3.52), for almost every coefficient
  field, every `p ∈ Ā_1` has some `u ∈ A_1` with `‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every
  `R ≥ X`. The inputs of (3.46) for `k = 1` are all proved: (3.52) (`QSH.equation_3_52`),
  `(iii')_0` from `(iii)_0` (exponent `1 ≥ 1 - δ/2`) and `(i)_0` (with `C₁ = 0`, since the elements
  of `A_0` are constants almost everywhere), both from `QSH.theorem_3_8_zero`; `p = p(0) + ℓ` with the
  homogeneous part `ℓ` of degree one handled by (3.46) and the constant in `A_0 ⊆ A_1`. Departures: the
  scale is `X₀ ∨ X₅₂` rather than one scale for every `k`; `X` is real valued and the statement holds
  for almost every coefficient field; `Λ > 1`; the constant `C` depends on `s`, as for `k = 0`.

## Section 3.3: the estimate (iii')₁ (`Ch03/Sec03/Theorem38IIIPrimeOne.lean`)

- Lean: `QSH.theorem_3_8_iii_prime_one` (and `QSH.theorem_3_8_iii_prime_one_le`, the same for every
  exponent below a threshold), for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `δ ∈ (0, 1/2]`,
  `C` and, for every law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with `X ≤ O_s(C)` such
  that, for almost every coefficient field, every `R ≥ X` and every solution `u` in `B_R`, some
  `φ ∈ A_1` satisfies `‖u - φ‖_{L̲²(B_r)} ≤ C (r/R)^{2-δ/2} ‖u‖_{L̲²(B_R)}` for every `r ∈ [X, R]`. This is
  `(iii')₁`, (3.45) for `k = 1`; statement `(iii)₁` of Theorem 3.8, with the exponent `2` of (3.41),
  is `QSH.theorem_3_8_iii_one`, from (3.49) (see below).
- Proof: (3.48) for `k = 1` above the random scale (`QSH.implication_348_random`) with `(i)₁`
  (`QSH.theorem_3_8_i_one`) and `(ii)₁` (`QSH.theorem_3_8_ii_one`); the exponent is
  `δ = min(δ₂, δ_I, δ₀)` with `δ_I`, `δ₂` those of `(i)₁`, `(ii)₁` and `δ₀` that of (3.50), which is why
  (3.50) and its combination with (3.48) are stated for every exponent below `δ₀`; the scale is
  `X = X₁ ∨ X₂ ∨ X₃ ∨ H`, the scales of `(i)₁`, `(ii)₁` and (3.50) and a constant `H` large enough for
  the smallness conditions of (3.48) (the book's `r₀ = H ∨ X_s`, (3.43)). Departures: as in Theorem 3.3, `X` is real valued, the
  estimate holds for almost every coefficient field and `Λ > 1`; the constants depend on `s`.

## Section 3.3: statement (i)₁ (`Ch03/Sec03/Theorem38IOne.lean`)

- Lean: `QSH.theorem_3_8_i_one`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `δ ∈ (0, 1/2]`, `C`
  and, for every law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with `X ≤ O_s(C)` such that,
  for almost every coefficient field, every `u ∈ A_1` has some `p ∈ Ā_1` with
  `‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X`. This is `(i)₁`, obtained by the implication (3.47) for `k = 1`.
- Proof: the implication (3.47) for `k = 1`, from (3.51) (`QSH.equation_3_50` for polynomials of degree two), `(i)₀`
  (`QSH.theorem_3_8_zero`) and `(ii)₁` (`QSH.theorem_3_8_ii_one`). Steps 1–3 as printed, for every `k ≥ 1`
  (`QSH.exists_homogeneous_growth`, `Ch03/Sec03/GrowthIterationHigher.lean`, here with `k = 1`):
  along `r_j = θ^{-j} r₀`, `p_j ∈ Ā_{k+1}` is the minimizer in
  `E_{k+1}(r_j) = r_j^{-(k+1)} ‖u - Ā_{k+1}‖_{L̲²(B_{r_j})}` (`QSH.exists_eq_harmonicFlatness`,
  orthogonal projection onto the finite-dimensional `Ā_{k+1}` in `L²(B_{r_j})`). Steps 1–2
  (`QSH.steps_12_347`, from `QSH.step_356`, `QSH.step_2_increment`, `QSH.steps_354_358`,
  `QSH.step_361`, `QSH.step_363_364`): (3.51) at `r_{j+1}`, the triangle inequality with `p_{j+1}` and (3.55) give
  (3.56); (3.57)–(3.60) are `QSH.iteration_356_360`: (3.56) summed over `j ≥ m` and reabsorbed
  (`QSH.tsum_le_of_le_mul_succ_add`), (3.58) from `u ∈ A_k` and (3.25), the telescoping sum for
  `|∇^{k+1} p_m|`, and the smallness (3.59) of `r₀^{-δ}`, giving (3.60). Filled gap in (3.57):
  "since `lim E_{k+1}(r_j) = 0` we may sum" needs finite sums; iterating (3.56)
  upward with `E_{k+1}` bounded gives `E_{k+1}(r_m) ≤ Σ_{i ≥ 0} l^i a_{m+1+i}`
  (`QSH.le_tsum_of_le_mul_succ_add`), hence `E_{k+1}(r_j) → 0`, and the finite sums of (3.56) are
  reabsorbed before the limit. Then (3.61) and, by (3.63), (3.64) `Ẽ_k(r_m) ≤ C r_m^{-(k+δ)} ω(m)`.
  Step 3 (`QSH.iteration_361_369`, from `QSH.iteration_365`, `QSH.iteration_366`,
  `QSH.iteration_367_368`, `QSH.iteration_369`): (3.62) and the increments of `π_k p_j`
  (`QSH.increment_362`) give (3.65) for each
  `ω_h`, summed into (3.66); the smallness (3.67) of `r₀^{-δ}` and the induction (3.68) give the
  growth bound of `ω` and (3.69): `Ẽ_k(r_m) ≤ C r_m^{-δ}` and `‖(π_h - π_{h-1}) p_m‖ ≤ C r_m^{k-δ}`
  for `h < k`. (3.70)–(3.71): the parts of degree `k` form a Cauchy sequence in the
  finite-dimensional space of homogeneous `Ā`-harmonic polynomials of degree `k`
  (`QSH.homogeneousHarmonic`, `QSH.exists_limit_homogeneousHarmonic`), whose limit `q` satisfies
  `‖u - q‖_{L̲²(B_{r_j})} ≤ M r_j^{k-δ}` (`QSH.step_371`). The radius `r₀` of the smallness conditions (3.55), (3.59),
  (3.67) is taken above the scale of (3.51) inside the lemma (the book's `r₀ ≥ H`). Steps 1–3 are used
  qualitatively: the constant `C` of `(i)₁` comes from `(ii)₁` and (3.27) only.
  Step 4 as in the book: `φ_q ∈ A_1` from `(ii)₁`, `u - φ_q ∈ A_0`, a constant `c` by `(i)₀`, and
  `p = q + c` with `‖q‖_{L̲²(B_R)} ≤ C ‖p‖_{L̲²(B_R)}` by (3.27). Departures: the exponent `δ` is that
  of `(ii)₁`; the scale is `X₀ ∨ X₂ ∨ X₅`, the scales of `(i)₀`, `(ii)₁` and (3.50); as in Theorem 3.3,
  `X` is real valued, the estimate holds for almost every coefficient field and `Λ > 1`; the constants
  depend on `s`. The qualitative description of `A_1` through the first-order correctors of
  Section 3.4 is `QSH.firstOrderLiouville_printed`. For the passage from
  `solutionGrowthSpace a 1` to `HarmonicA1 a` see `exists_harmonicA1_of_mem_solutionGrowthSpace`.

## Section 3.3: statement (ii)₂ (`Ch03/Sec03/Theorem38IITwo.lean`)

- Lean: `QSH.theorem_3_8_ii_two`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `δ ∈ (0, 1/2]`, `C`
  and, for every law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with `X ≤ O_s(C)` such that,
  for almost every coefficient field, every `p ∈ Ā_2` has some `u ∈ A_2` with
  `‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X`. This is `(ii)₂`, obtained by the
  implication (3.46) for `k = 2`.
- Proof: the part of degree two of `p` by (3.46) for homogeneous `q` (`QSH.implication_346_homogeneous`
  with `k = 2`), whose inputs are (3.52) (`QSH.equation_3_52`), `(iii')₁` (`QSH.theorem_3_8_iii_prime_one_le`)
  and `(i)₁` (`QSH.theorem_3_8_i_one`); the part of degree at most one by `(ii)₁`
  (`QSH.theorem_3_8_ii_one`) and `A_1 ⊆ A_2`; the dyadic radii of (3.46) are passed to every `R` as for
  `(ii)₁`, and the parts of `p` are bounded by `p` through (3.27). The common exponent is the minimum of
  those of `(i)₁`, `(ii)₁` and (3.52) and of an exponent at which `(iii')₁` holds, which is why `(iii')₁`
  is also stated for every exponent below a threshold; the smallness condition of (3.46) on the
  constant of `(i)₁` is met by a constant scale `H`. Departures: the scale is `X₁ ∨ X₂ ∨ X₃ ∨ X₅₂ ∨ H`;
  as in Theorem 3.3, `X` is real valued, the estimate holds for almost every coefficient field and
  `Λ > 1`; the constants depend on `s`.

## Section 3.3: the estimate (iii')₂ (`Ch03/Sec03/Theorem38IIIPrimeTwo.lean`)

- Lean: `QSH.theorem_3_8_iii_prime_two`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are
  `δ ∈ (0, 1/2]`, `C` and, for every law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with
  `X ≤ O_s(C)` such that, for almost every coefficient field, every `R ≥ X` and every solution `u` in
  `B_R`, some `φ ∈ A_2` satisfies `‖u - φ‖_{L̲²(B_r)} ≤ C (r/R)^{3-δ/2} ‖u‖_{L̲²(B_R)}` for every
  `r ∈ [X, R]`. This is `(iii')₂`, (3.45) for `k = 2`; `(iii)₂` is the case `k = 2` of
  `QSH.theorem_3_8` (below).
- Proof: `QSH.iii_prime_of_ii` (`Ch03/Sec03/Theorem38IIIPrimeOne.lean`, which also derives `(iii')₁`
  from it), the argument of `(iii')₁` for every `k`: (3.48) above the random scale
  (`QSH.implication_348_random`) with `(i)_k` and `(ii)_k` given as hypotheses, the scale
  `X₁ ∨ X₂ ∨ X₃ ∨ H`; applied with `(i)₂` (`QSH.theorem_3_8_i_two`) and `(ii)₂`
  (`QSH.theorem_3_8_ii_two`). Departures: as for `(iii')₁`.

## Section 3.3: statement (i)₂ (`Ch03/Sec03/Theorem38ITwo.lean`)

- Lean: `QSH.theorem_3_8_i_two`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `δ ∈ (0, 1/2]`, `C`
  and, for every law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with `X ≤ O_s(C)` such that,
  for almost every coefficient field, every `u ∈ A_2` has some `p ∈ Ā_2` with
  `‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X`. This is `(i)₂`, obtained by the
  implication (3.47) for `k = 2`.
- Proof: `QSH.implication_347`, the implication (3.47) for every `k ≥ 1`, deterministic, applied with
  (3.51) (`QSH.equation_3_50` for polynomials of degree three), `(ii)₂` (`QSH.theorem_3_8_ii_two`) and
  `(i)₁` (`QSH.theorem_3_8_i_one`). Steps 1–3 are those of `(i)₁`, as printed, for every `k`
  (`QSH.exists_homogeneous_growth`, `Ch03/Sec03/GrowthIterationHigher.lean`; see `(i)₁`): the
  minimizers `p_j ∈ Ā_{k+1}`, (3.56)–(3.60) (`QSH.steps_12_347`, `QSH.iteration_356_360`), the sums
  `ω(m)` of (3.61)–(3.69) (`QSH.iteration_361_369`) and the limit (3.70)–(3.71) of the parts of degree
  `k` in `QSH.homogeneousHarmonic`, giving `q` with `‖u - q‖_{L̲²(B_{r_j})} ≤ M r_j^{k-δ}`; this is
  qualitative, as for `(i)₁`. Step 4 as in
  the book: `φ_q ∈ A_k` from `(ii)_k`, `u - φ_q ∈ A_{k-1}`, `p̃ ∈ Ā_{k-1}` from `(i)_{k-1}`, and
  `p = q + p̃` with `‖q‖ ≤ C ‖p‖` by (3.27) and `‖p̃‖ ≤ ‖p‖ + ‖q‖`; the exponent is `min(δ₁, δ₂)`, those
  of `(i)_{k-1}` and `(ii)_k`. Departures: the scale is `X₁ ∨ X₂ ∨ X₅`, the scales of `(i)₁`, `(ii)₂`
  and (3.50); as in Theorem 3.3, `X` is real valued, the estimate holds for almost every coefficient
  field and `Λ > 1`; the constants depend on `s`. The case `k = 1` (`QSH.theorem_3_8_i_one`) uses the
  same Steps 1–3 and `(i)₀` in the form of `QSH.theorem_3_8_zero`.

## Section 3.3: statement (iii)₁ (`Ch03/Sec03/Theorem38IIIOne.lean`)

- Lean: `QSH.theorem_3_8_iii_one`, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there is `C` and, for every
  law satisfying (0.10)–(0.11), a random variable `X ≥ 1` with `X ≤ O_s(C)` such that, for almost
  every coefficient field, every `R ≥ X` and every solution `u` in `B_R`, some `φ ∈ A_1` satisfies
  `‖u - φ‖_{L̲²(B_r)} ≤ C (r/R)² ‖u‖_{L̲²(B_R)}` for every `r ∈ [X, R]`. This is `(iii)₁`, (3.41) for
  `k = 1`, obtained by the implication (3.49) for `k = 1`.
- Proof: `QSH.implication_349`, the implication (3.49) for every `k`, deterministic, as in the book:
  `ψ ∈ A_{k+1}` from `(iii')_{k+1}`, `p_ψ ∈ Ā_{k+1}` from `(i)_{k+1}`, `ψ̃ ∈ A_{k+1}` from `(ii)_{k+1}`
  for the part `q` of degree `k + 1` of `p_ψ`, and `φ = ψ - ψ̃`; (3.75) is
  `‖ψ̃‖_{L̲²(B_r)} ≤ (1 + C)(r/R)^{k+1} ‖q‖_{L̲²(B_R)}` with `‖q‖ ≤ C ‖p_ψ‖` by (3.27) and
  `‖p_ψ‖_{L̲²(B_R)} ≤ 2 ‖ψ‖_{L̲²(B_R)}`, which uses the smallness `C R^{-δ} ≤ 1/2` of the constant of
  `(i)_{k+1}` (a constant scale `H`, in place of the book's `R ≥ 2X_s`); `φ ∈ A_k` since
  `‖φ‖_{L̲²(B_r)} = O(r^{k+1-δ}) + O(r^k)`. Applied with `(i)₂` (`QSH.theorem_3_8_i_two`), `(ii)₂`
  (`QSH.theorem_3_8_ii_two`) and `(iii')₂` (`QSH.theorem_3_8_iii_prime_two`). Departures: the scale is
  `X₁ ∨ X₂ ∨ X₃ ∨ H`; as in Theorem 3.3, `X` is real valued, the estimate holds for almost every
  coefficient field and `Λ > 1`; the constant depends on `s`.

## Section 3.3: (3.42), the ā half (`Ch03/Sec03/HarmonicPolyDimension.lean`)

- Lean: `QSH.finrank_harmonicPolySpace_eq_choose_add`: a partial form of (3.42), its ā half on the algebraic polynomials
  (dim Ā_k equals the printed count). The link to `harmonicPolys`
  and dim A_k = dim Ā_k ((3.76)) are not part of the module.

## Section 3.3: Theorem 3.8 with one exponent and one random scale (`Ch03/Sec03/Theorem38UniformScale.lean`)

- Lean: `QSH.theorem_3_8_uniform`: Theorem 3.8 with one exponent `δ` and
  one random scale for every `k`. The proof follows the printed route. Status: departure from the printed proof, erratum E-T38c-enlarge
  (p. 83) in the enlargement below `H`: factors `H^{d/2+k}` for `(i)_k`, `(ii)_k` and `H^{d/2+k+1}` for `(iii)_k`.
  The printed proof gives `C(s, k, d, Λ)` through `H` (p. 83) while the statement prints `C(k, d, Λ)`; the Lean constants
  are `C(s, k, d, Λ)`; `theorem_3_8` keeps `C` after `s`.

## Section 3.3: Theorem 3.8 for every `k` (`Ch03/Sec03/Theorem38AllK.lean`)

- Lean: `QSH.theorem_3_8`, for `d ≥ 2`, `Λ > 1`, `s ∈ (0, d)` and every `k`: `QSH.StatementI`,
  `QSH.StatementII` and `QSH.StatementIII` for `k`, that is `(i)_k`, `(ii)_k` and `(iii)_k` of
  Theorem 3.8 (with (3.40) and (3.41)) for almost every coefficient field above a random scale
  `X ≥ 1` with `X ≤ O_s(C)`, for an exponent `δ ∈ (0, 1/2]` and constants `C`.
- Proof: induction over `k` (`QSH.statements_all`) on `(i)_k`, `(ii)_k` and `(iii')_k`
  (`QSH.StatementIIIPrime`, for every exponent below a threshold): the case `k = 0` from
  `QSH.theorem_3_8_zero` (`QSH.statements_zero`); `(ii)_{k+1}` by (3.46) for the part of degree
  `k + 1` (`QSH.implication_346_homogeneous`, with (3.52), `(iii')_k` and `(i)_k`) and `(ii)_k` for the
  part of degree at most `k` (`QSH.statementII_succ`); `(iii')_{k+1}` by (3.48) (`QSH.iii_prime_of_ii`);
  `(i)_{k+1}` by (3.47) (`QSH.implication_347`, `QSH.statementI_succ`); then `(iii)_k` by (3.49) from the
  statements for `k + 1` (`QSH.implication_349`, `QSH.statementIII_of`). The separate statements for
  `k = 1, 2` are `QSH.theorem_3_8_i_one`, …, `QSH.theorem_3_8_iii_one`. Departures: the exponent
  `δ`, the constants and the random scale `X` depend on `k`, whereas Theorem 3.8 has one exponent
  `δ(s, d, Λ)` and one scale `X_s` for every `k` (with constants depending on `k`); as in Theorem 3.3,
  `X` is real valued, the statements hold for almost every coefficient field and `Λ > 1`; the constants
  depend on `s`, as for `k = 0, 1, 2`. For one `k`, the minimum of the three exponents and the maximum of
  the three scales (`osBound_max`) serve all of (i)–(iii). One scale for every `k` is
  `QSH.theorem_3_8_uniform`, and (3.42) is `QSH.equation_3_42`; Theorem 3.8 as one statement is
  `QSH.theorem_3_8_full` (section "Theorem 3.8 as one theorem" below).

## Section 3.4: Lemma 3.23 (`Ch03/Sec04/Lemma323.lean`)

- Lemma 3.23: `QSH.lemma_3_23`, for `d ≥ 2` and `Λ > 1`, with `c = 4π²` and `C` chosen before the
  law, for the homogenization data given by Proposition 3.21 (`uniformGaussianCorrectorRate`).
  The gradient `∇φ_e` is `G e - e` for the corrected field `G e = ∑ᵢ eᵢ (eᵢ + ∇φ_{eᵢ})`
  (`correctedField`). The statement includes the almost sure integrability in `x` of the three
  densities against `Φ_{x,r}` and the integrability in the coefficient field of their averages.
- Proof: not the book's Poincaré inequality on the torus ((3.109) and Exercise 3.24), but the bound
  of the periodized heat kernel by Poisson summation (`abs_tsum_heatKernel_add_latticeShift_sub_one_le`),
  whose error `(1 + ∑_{k ≠ 0} e^{-4π² r² k²})^d - 1` is at most `C exp(-4π² r²)` for `r ≥ 1`
  (`periodizationError_le_exp`); the expectations of the Gaussian averages of the stationary
  densities are within this error of their cell means (`expectedAveragesBounds_of_scales`, the
  bound of the expectations (1) at a general rate `exp(-h(r))`, of which the rate `r^{-β}` of
  `expectedAveragesEstimateAt_of_scales` is the case `h(r) = β log r`), and the cell means are
  identified by Proposition 3.21 as in the expectations (1) above.

## Section 3.4: Definitions 3.14 and 3.15 (`Ch03/Sec04/StationaryFields.lean`)

- Definition 3.14: `QSH.IsStationaryRandomField P F` for `F : CoefficientField d Λ → Vec d → S`
  (the book's `F(x, a)` is `F a x`), with the joint measurability and, for every `z ∈ ℤ^d`,
  `F(x + z, a) = F(x, T_z a)` for almost every `x`, `P`-almost surely; `T_z` is `translate`.
- Definition 3.15: `QSH.IsStationaryPotentialField P F`; `F(·, a)` is the gradient of a function in
  `H¹_loc(ℝ^d)` in the sense of the library: a weak gradient on `ℝ^d`, the function and the field
  being square integrable on every ball. The corrector gradients belong to `L²_pot`
  (`Corrector.isStationaryPotentialField_grad`).

## Section 5.1: Definition 5.1 (`Ch05/Sec02/WhiteNoiseL2.lean`)

- `QSH.WhiteNoise.IsScalarWhiteNoise` specifies measurable scalar evaluations on the spatial
  `L²` equivalence classes. For each scalar and pair of fixed tests, (5.3) holds almost surely.
  Each evaluation has law `gaussianReal 0 (v * ‖f‖₊ ^ 2)`, where `v` is the variance parameter.
- `QSH.WhiteNoise.exists_isScalarWhiteNoise` constructs this family from a Hilbert basis and
  independent Gaussian coordinates, through a linear map of `L²` spaces. The compact smooth-test
  distribution of Proposition 5.14 is constructed separately.

## Section 5.1: Lemma 5.2 (`Ch05/Sec01/Lemma52.lean`)

- Lemma 5.2 (1): `QSH.lemma_5_2_tendstoInDistribution`: for `Vec d`-valued random variables `Xₙ` on
  probability spaces `(Ωₙ, Pₙ)` and `X` on `(Ω', P')`, almost everywhere measurable, if
  `λ·Xₙ → λ·X` in distribution (`TendstoInDistribution`) for every `λ`, then `Xₙ → X` in
  distribution.
- Lemma 5.2 (2): `QSH.lemma_5_2_map_eq`: if the laws of `λ·X₁` and `λ·X` agree for every `λ`, then
  the laws of `X₁` and `X` agree (`P₁.map X₁ = P.map X`).
- Proof: the book refers to the Fourier transform. The vectors are carried to
  `EuclideanSpace ℝ (Fin d)` (`⟪x, t⟫ = t·x`, `inner_euclideanSpace_equiv_symm`); (1) is Lévy's
  continuity theorem (`TendstoInDistribution.of_tendsto_charFun`) with
  `charFun_map_eq_charFun_map_inner_one`, as in Mathlib's Cramér–Wold theorem
  `tendstoInDistribution_iff_tendstoInDistribution_inner` (one probability space there), and (2) is
  the uniqueness of characteristic functions (`Measure.ext_of_charFun`).

## Section 5.1: Lemma 5.10 (`Ch05/Sec01/Lemma510.lean`)

- Lemma 5.10: `QSH.lemma_5_10`: for `f : Vec d → ℝ` smooth (`ContDiff ℝ ⊤`) with compact support and
  `∫ f = 0` there is a smooth compactly supported `F : Vec d → Vec d` with
  `∑ᵢ ∂ᵢ Fᵢ = f` (`coordinateDerivative`).
- Proof: the book's construction, with `h` the normalized smooth bump of `ContDiffBump` supported
  in `(-R, R)`, where `R ≥ 1` bounds the support of `f` in the sup norm (in place of the reduction
  to `supp f ⊆ B₁`), `g₀ = f`, `g_{k+1}(x) = h(x_k) ∫ g_k(x + s e_k) ds` (`bumpLineSeq`; this is the
  book's `g_{k+1}` after the translation `y_k = x_k + s`) and
  `F_k(x) = ∫_{-∞}^0 (g_k - g_{k+1})(x + s e_k) ds`. The smoothness of the `g_k` and the `F_k` is
  `QSH.contDiff_setIntegral_add_smul` (differentiation under the integral, by induction on the
  order); `∂_k F_k = g_k - g_{k+1}` is the fundamental theorem of calculus on `(-∞, 0]`
  (`fderiv_setIntegral_Iic_apply`); `F_k` has compact support because
  `∫ g_{k+1}(x + s e_k) ds = ∫ g_k(x + s e_k) ds` (`integral_bumpLineSeq_succ`). The book observes
  `g_d = h(x₁)⋯h(x_d) ∫ f = 0`; here `g_d = c ∏ h(x_j)` (`bumpLineSeq_eq_prefix_mul`,
  `eq_of_invariant`) and `c = ∫ g_d = ∫ f - ∫ ∇·F = 0`.

## Section 5.2: Definitions 5.5 and 5.8 (`Ch05/Sec02/VectorWhiteNoise.lean`, `Ch05/Sec02/GradientGFF.lean`)

- Definition 5.5: `QSH.WhiteNoise.IsVectorWhiteNoise d n P Q W` for a family
  `W : L²(ℝ^d; ℝ^n) → Ω → ℝ`, with the clauses of `QSH.WhiteNoise.IsScalarWhiteNoise`: each `W f`
  is measurable, `W(λf + g) = λW(f) + W(g)` almost surely, and `W f` has the centered Gaussian law
  of variance `∫ f · Qf`. The book's premise that `Q` is nonnegative and symmetric is a hypothesis
  of the theorems that use the definition, not part of it.
- Exercise 5.6 (existence): `QSH.WhiteNoise.exists_isVectorWhiteNoise` for `Q` positive
  semidefinite. Writing `Q = BᵀB`, the family `W f = W₀(Bf)` with `W₀` a Gaussian family on
  `L²(ℝ^d; ℝ^n)` of variance `‖·‖²` has the required law. The covariance of finitely many `W(f)`
  and the decomposition (5.8) (Exercise 5.7) are not formalized.
- Definition 5.8: `QSH.WhiteNoise.IsHelmholtzProjection ā f G` says that `G ∈ L²(ℝ^d)` is the
  weak gradient of a locally integrable `u` with `∇ · (ā∇u − f) = 0` weakly in `ℝ^d`, the weak form
  of (5.11); then `G` is `P_ā f`. The book writes `u ∈ H¹(ℝ^d)`; read literally (`u ∈ L²`) this has no
  solution for some `f ∈ L²`, in every dimension: `f = ā∇w` with `w = (1 + |x|²)^{−β/2}`,
  `β = d/2 − 1/4`, has `f ∈ L²`, while its potentials `w + c` are not in `L²`; in `d = 2` already a
  smooth compactly supported `f = χ e₁` gives `u = x₁/(2π|x|²)` outside a ball. With
  `u ∈ L²(ℝ^d)` the definition could not be satisfied by any family `W`, so it uses the
  homogeneous space `Ḣ¹(ℝ^d)` the book means. `QSH.WhiteNoise.IsGradientGFF d P ā Q W` has the clauses of Definition 5.5, with the law
  of `W f` the centered Gaussian of variance `∫ G · QG` for a `G` with
  `IsHelmholtzProjection ā f G`. For `ā` positive definite, as in the book, `G` is unique in `L²`
  (and `u` up to an additive constant) and exists for every `f` (Lax–Milgram on the closure in `L²`
  of the gradients of test functions), so this is the variance `∫ P_ā f · Q P_ā f` of the book. The premises on `ā` and `Q` are hypotheses of the theorems that use the definition.

## Section 5.2: Proposition 5.14 (`Ch05/Sec02/Existence.lean`)

- The theorem `QSH.WhiteNoise.whiteNoiseExistence` gives a
  probability law on scalar distributions on `Fin d → ℝ`, equipped with the sigma algebra
  generated by evaluations on compact smooth tests. For every such test `f`, the characteristic
  function of its evaluation is Gaussian with mean zero and variance `∫ f²`. Linearity holds
  simultaneously for all compact smooth tests on every sample.
- The construction uses an independent Gaussian family indexed by a Hilbert basis of spatial
  `L²`. The signed box kernel gives a Brownian sheet as a convergent series in a weighted
  `L²` space. Its mixed derivative is the stated random distribution. This is the construction
  from einstein-relation-lean used for Proposition 7.1 there.
- `QSH.WhiteNoise.map_cellProjection` gives the Gaussian variance in (5.29) for finite
  projections. `QSH.WhiteNoise.exists_hasSum_cellProjection_gaussian` proves the variance
  formula for the `L²` limit over disjoint measurable cells of positive finite measure.
  It uses normalized cell indicators, Bessel summability and the Hilbert-space Gaussian
  family. The half-open cells `QSH.WhiteNoise.dyadicCell` represent the open cubes (5.28)
  up to null boundaries and partition the whole space at each scale. Each cell is the
  disjoint union of its dyadic children. The specialization
  `QSH.WhiteNoise.exists_hasSum_dyadicProjection_gaussian` gives (5.29) at every scale.
  The Haar functions from (5.30) on the children of one parent form an orthonormal family
  (`QSH.WhiteNoise.orthonormal_dyadicHaar`). Their coefficients are the product signs divided
  by the square root of the parent volume. The zero mask gives the normalized parent indicator,
  and the Haar functions span the child-indicator space by the inverse Walsh transform.
  Each cell has a unique ancestor at every coarser scale. The family in (5.31) is
  orthonormal (`QSH.WhiteNoise.orthonormal_dyadicHaarFamily`) and spans the algebraic
  subspace of `L²` generated by the level-`n` indicators
  (`QSH.WhiteNoise.span_dyadicHaarFamily`). It includes all integer positions.
  The level-zero indicators and nonconstant Haar functions at every natural level
  share the Gaussian coordinates indexed by `QSH.WhiteNoise.DyadicHaarGlobalIndex`.
  Nested finite-level families use the same coordinates at their common indices.
  The canonical unit-cube increment uses the finite set of dyadic positions and
  the nonzero masks, with distinct coordinates at distinct levels.
  `QSH.WhiteNoise.integrable_and_osBound_abs_unitCubeHeatHaarIncrement`
  gives integrability of the heat pairings and the pointwise `O₂` bound in
  (5.38) when the heat scale is at least the side length. The spatial factor
  uses the distance `max (‖y‖∞ - 1) 0` and the bound uses a positive variance
  envelope even when the actual variance vanishes.
  `QSH.WhiteNoise.abs_unitCubeHeatHaarIncrement_le_dyadicMesh_of_time_lower_bound`
  bounds each spatial value by the value at a lattice-cell center plus a measurable
  error using the same Gaussian coordinates. The mesh width is `2^(-(2+d/2)n)`.
  `QSH.WhiteNoise.osBound_unitCubeHeatHaarMeshError` bounds this error by
  `O₂(C(d) 2^(-n) t^(-(d+2)/4))` for `0<t≤1`. Together the estimates cover the
  approximation and error in (5.41)–(5.43) for `2^(-2n)≤t≤1`. At each fixed
  time in this range, the centered lattice maximum and the mesh error give
  a measurable majorant on the same Gaussian sample for the spatial essential
  supremum in (5.40). The increment vanishes in dimension zero. For `α>d/2`
  and positive levels, the weighted sum at times `2^(-(k+1))`, `0≤k<2n`, is
  bounded by a finite sum of these majorants on the common sample. The centered
  sum has exponent-2 scale `C(d,α) 2^(-(β/2)n)`, with `β=min(α-d/2,1)` and an
  extra `√(n+1)` factor in the deterministic center. The level-zero sum is empty.
  The maximum-principle step, the time integral and the convergence across levels are below.
- For (5.35), `QSH.osBound_gaussian_maximum` bounds the maximum of the absolute values of
  finitely many standard Gaussians, centered at `√(2 log (2N))` for a family of size `N`.
  The proof bounds both tails and takes a union bound, so independence is unnecessary.
  `QSH.WhiteNoise.osBound_dyadic_gaussian_maximum` specializes to the cell and mask indices
  at level `n` in the unit cube, with a shift of order `√(n+1)` and a uniform residual scale.
  For the finite sum in Step 2e, `QSH.WhiteNoise.heatScaleSum_le` uses decay
  `2^{-βn/2}` with `β = min (α-d/2) 1`. The smaller rate absorbs the number of terms,
  including when the geometric ratio is one.
- **The smooth-test form of (5.20) is proved** (`QSH.WhiteNoise.smoothUnitBallSobolevMajorant`,
  `Ch05/Sec02/Proposition514.lean`). `QSH.WhiteNoise.SmoothUnitBallSobolevMajorant` states the corrected
  smooth-test bound: `C` is chosen after `d` and `α`, the law is a joint law of the noise and a
  measurable real majorant, and the inequalities hold for all unit-norm tests supported in the unit
  ball on one event of full probability; the norm is the unnormalized norm of (B.1)–(B.3). The proof
  is the book's construction:
  - Step 2b, (5.36)-(5.37): the small times, by the maximum principle (`HeatHaarSmallTime.lean`);
    `t ↦ ‖u_n(t)‖_∞` is nonincreasing, and the time integral (5.34) holds with the rate `2^{-βn/2}`
    of the repository's Step 2e in place of the printed `2^{-βn}`; any summable rate is enough for the
    Cauchy argument (`HeatHaarTimeIntegral.lean`).
  - **A filled step.** The book's "by Propositions B.13 and D.1, it suffices to
    show (5.34)" uses Proposition D.1 at `p = ∞`, which D.1 does not cover. The upper bound needed,
    `|∫ u f| ≤ C (∫₀¹ t^{α/2-1} ‖Φ(t) ∗ u‖_∞ dt + ‖Φ(1) ∗ u‖_∞) ‖f‖_{W^{α,1}}` for tests supported in a
    ball of any radius, is proved directly from the heat Taylor formula with `L¹` bounds on the test
    side (`abs_integral_mul_le_heatTimeIntegral_of_norm_le`, `HeatDualityEndpoint.lean`).
    The print cites B.13, which does not cover this case (p = 1 source, order
    α > d/2 ≥ 1, full norms on ℝ^d; B.13 has p ∈ (1,∞), α ∈ (0,1), seminorms). Our route: the endpoint
    duality bound `abs_integral_mul_le_heatTimeIntegral_of_norm_le` (heat Taylor formula, L¹ on the
    test side). It needs neither B.13 nor an embedding into W^{α',p'}.
  - The limit across levels exists almost surely for every test on one event, and is bounded by an
    `O₂` majorant (`unitCubeWhiteNoise_limit`, `WhiteNoiseLimit.lean`); translated copies on the
    cells `z + [0,1)^d`, `z ∈ ℤ^d`, give the field on `ℝ^d` (`globalWhiteNoise_ae`).
  - The law: `W(f)` is the almost sure limit of finite Gaussian sums whose variances converge to
    `‖f‖²₂` by Parseval for the Haar system on test functions (`hasSum_inner_dyadicHaarGlobalFamily_sq`,
    proved by approximation with dyadic step functions), so the characteristic function is that of
    white noise (`integral_cexp_globalWhiteNoise`). The field is a distribution by
    `TestFunction.mkCLM` and measurable for the evaluation sigma algebra (`exists_measurable_noiseSample`).
  - The unit ball is covered by the `3^d` cells `z + [0,1)^d`, `z ∈ {-1,0,1}^d`; the bound holds for
    all tests on one event through a countable family that is sequentially dense among the tests
    supported in a compact set (`exists_countable_seq_dense`). Dimension zero is treated separately.
- `QSH.WhiteNoise.whiteNoiseLocNegSobolev` (`Ch05/Sec02/WhiteNoiseLocNegSobolev.lean`) proves
  `WhiteNoiseLocNegSobolev`: for `α > d/2`, one law of `(W, M)` with
  `W` white noise, `M 0 ≤ O₂(C(d, α))` bounding every smooth test supported in `B₁` with
  `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1` ((5.20)), and almost surely `W ∈ W^{-α,∞}_loc(ℝ^d)` in the sense of
  (B.4): `negSobolevInftyNormOn α (ball 0 r) W ≠ ⊤` for every `r > 0`, with the tests in
  `C_c^∞(B_r)` normed by (B.3) on `B_r` (`sobolevNormOn`). The majorants on every ball `B_{R+1}`
  come from the cell bounds of Step 2 (`whiteNoise_ballMajorants`).
- Filled gap (Proposition 5.14, W^{-α,∞}_loc in the sense of (B.4): the zero extension of tests
  from `B_r` (fractional Hardy inequality, σ < 1, q = 1), not stated in the print; as Remark D.6).
- `WhiteNoise.proposition514` joins the local distribution and Sobolev test evaluations
  on one law. Compactly supported tests in `W^{α,1}` are obtained by mollification.
  The same evaluation satisfies (5.20), the law for each test, and (5.21).
  In `WhiteNoise.proposition514_measurable`, the evaluation at each fixed
  compactly supported Sobolev test is measurable up to a null set on this
  law. The evaluations on smooth mollifications at radii `1/(n+1)` are
  measurable and converge almost surely by the common ball bounds. This
  identifies the random variable in the Gaussian characteristic function.
  The dependence on `α` is the correction E-5.44-alpha.


- In (5.20), the constant must be $C(d,\alpha)$, as in the increment bound (5.33). To see why,
  fix $d=3$. Put $\alpha_n=3/2+1/n$ and $\lambda_n=2^{-n}$, and choose disjoint radius-$\lambda_n$
  balls inside $B_1$ with their number tending to infinity. For a fixed smooth bump $\psi$
  compactly supported in $B_1$, use the tests
  $f_{n,j}(x)=c\lambda_n^{\alpha_n-3}\psi((x-z_{n,j})/\lambda_n)$.
  The scaling of (B.3) gives a uniform $W^{\alpha_n,1}$ bound for these tests. Indeed,
  the first derivative seminorm scales with power $\lambda_n^0$ and the orders
  $\alpha_n-1$ stay in $[1/2,3/4]$ for $n\ge4$. Choose one $c>0$ so all these norms are at most one.
  The squared $L^2$ norms are all $c^2\|\psi\|_2^2/4>0$. The evaluations are independent
  Gaussians by linearity, the Gaussian law for every linear combination, and the disjoint
  supports. Their maximum exceeds any fixed threshold with probability tending to one.
  A uniform $\mathcal O_2(C(d))$ majorant would bound this probability by
  $2\exp(-(t/C(d))^2)$ at threshold $t$, a contradiction for sufficiently large fixed $t$.
  The smooth-test estimate is proved with a constant chosen after $d$ and $\alpha$ (above).

## Section 5.2: Lemma 5.16 (`Ch05/Sec02/HolderTestNorm.lean`, `Ch05/Sec02/Lemma516.lean`)

- `QSH.WhiteNoise.lemma_5_16` is the reading of Remark 5.17: for `α < d/2`, for almost every sample of a
  scalar white noise, `sup {|W(f)| : f ∈ C_c^∞, supp f ⊆ B₁, ‖f‖_{W^{α,∞}} ≤ 1} = ∞`, with an exceptional
  set measurable for the evaluation σ-algebra. The norm `smoothSobolevInftyNorm` is (B.3) at `p = ∞`
  for smooth tests: all derivatives of order `≤ ⌊α⌋` in `L^∞` and, when `α` is not an integer, the
  Hölder seminorms of order `α - ⌊α⌋` of the top derivatives.
- **Print errors corrected:** the rescaled bumps `f_{ε,z} = ε^{d/2} f(ε⁻¹(· - z))`
  have `‖f_{ε,z}‖₂² = ε^{2d}‖f‖₂²` (the book's scaling of the variance is off), and the threshold of the
  Chebyshev step is the corresponding multiple of `‖f‖₂`; the conclusion is unchanged. (5.23) is
  `exists_smoothSobolevInftyNorm_sum_scaledNoiseTest_le`.
- The grid of centres has mesh `ε_K = 1/(2dK)` inside `[0, 1/2]^d`, so that all bumps lie in the
  Euclidean `B₁` in every dimension (the book's `[-1/2, 1/2)^d` is not inside `B₁` when `d ≥ 4`).
  Independence of the evaluations against disjointly supported tests follows from the factorization
  of their joint characteristic function. The exceptional set is the `liminf` of the events of the
  Chebyshev step, so no almost surely convergent subsequence is needed.

## Section 5.5: Lemma 5.36 (`Ch05/Sec05/Lemma536*.lean`)

- **The printed statement is false.** The book's (5.130) bounds the pairing by `O_s(C r^{-d/2-κ})` with
  `C` independent of `ψ`, for every `ψ` with (5.129). Counterexample:
  `ψ_ε = c(|x|² + ε²)^{-d/2}` satisfies (5.129) once `c ≤ 1/(d+1)`; since `ψ_ε ≈ c|x|^{-d}` near 0, an
  integration by parts leaves a term `c|S^{d-1}| log(1/ε) ∇·G(0)`, unbounded on `{∇·G(0) ≠ 0}`. The
  printed form would also be too weak for Theorem 5.32.
- **Corrected statement:** `QSH.lemma_5_36` is the `L¹`-weighted form the proof
  gives, `O_s(C ‖∇ψ‖_{L¹} r^{-d/2-κ})`, with (5.129) only for `|x| ≥ 1` (`DecaysAtInfinity`) and `ψ`
  not identically 0, for every `s < 2` with the book's `κ` (`lemma536Kappa`). `QSH.lemma_5_36_rescaled`
  is its change of variables `ψ = h(·/r)`, the form used in the proof of Theorem 5.32.
- The proof is the book's, (5.131)-(5.134), with these filled gaps:
  - **(5.134), a filled step:** the norm `‖e + ∇φ_e‖_{L²(Φ_{x,r})}` is bounded by
    `√(2Λ)` plus the distance of the maximizer of `J₁(Φ_{x,r}, -e, 0)` to the corrected field, which is
    `O_t(C r^{-d/2})` for every `t < 2` by (4.128) (`maximizer_distance_corrector_l41`); the product with
    `H_r ≤ C ∧ O(r^{-d/2-κ})` is interpolated with `λ = (2-s)/(2+s)`. The book's quoted `r^{-d/2}` bound
    on `‖∇φ_e‖_{L²(Φ_{x,r})}` is not available; (4.4) would reach only `s < 1`.
  - (5.133): the cut-off `χ(·/R)ψ` and dominated convergence against the weight `(1 + |x|)^{-(d+1)}`.
  - (5.64) uses the repository's proof, without Lemma 4.25.
  - Lemma A.4 against the measure `|∇ψ| dx` (`osBound_integral_lemmaA4`), with the almost sure
    integrability of the weighted norm by Tonelli and the almost sure measurability of the pairing,
    through jointly measurable versions of `b_r(x)` and `H_r(x)` (`coarsenedCoefficientVersion`,
    `coarseFluxDefectVersion`), which agree with them at every centre on an almost sure event
    (`Lemma536Event`).

## Section 5.4: the notation (5.79) and Lemmas 5.27, 5.28 and 5.30 (`Ch05/Sec04/NearGaussian.lean`)

- (5.79), `X = N(σ², λ₁, c)`: `QSH.IsNearGaussian P X v λ₁ c` with `v = σ²`; for every
  `λ ∈ (-λ₁, λ₁)` the integrability of `exp(λ X)` is part of the definition.
- Lemma 5.27: `QSH.lemma_5_27`, for a measurable `X` with `exp(2|X|)` integrable; the constant
  is that of Lemma A.8 (`exists_abs_log_integral_exp_sub_le`), since `C|λ|³ ≤ C λ₁ λ²` for
  `|λ| < λ₁`.
- Lemma 5.28: `QSH.lemma_5_28`, for `X : Fin k → Ω → ℝ` measurable and independent in the sense
  of `iIndepFun`; the conditions `σ, λ₁, c ≥ 0` are not needed. The proof is the book's, from the
  additivity of the logarithm of the moment generating function (`iIndepFun.cgf_sum`).
- Lemma 5.30: `QSH.lemma_5_30`, for `s ∈ (1, 2]` (the book fixes `s ∈ (1, 2)` in (5.82)) and every
  real `λ₂`; the hypotheses are `σ ∈ ℝ`, `c ≥ 0`, `λ₁ ≤ λ₂`, `θ ∈ (0, 1/2]`, `X₁` measurable with
  `X₁ = N(σ², λ₁, c)`, and `X₂` centered with `X₂ ≤ O_s(θ)` and `-X₂ ≤ O_s(θ)` (the notation
  `X₂ = O_s(θ)` after (A.2)); `X₁` need not be centered. The constant is `C = 4 + K C_A²` with
  `K = max(1, (C_A λ₂)^{s/(s-1) - 2})` and `C_A` the constant of Lemma A.9. The proof is the book's:
  Hölder's inequality (5.100)–(5.101) with `ρ = (1 - θ^{1/2})⁻¹` and `ρ' = θ^{-1/2}`
  (`log_integral_exp_add_le`), and Lemma A.9 for `X₂`, which gives
  `log E[exp(ρ' λ X₂)] ≤ K C_A² θ λ²` for `|λ| ≤ λ₂` (`CenteredOsBound.log_integral_exp_le`).

## Section 9.1: statements of Theorem 9.1 and Lemmas 9.2-9.10 (`Ch09/Sec01/Statements.lean`)

- The solution of (9.1) is defined by the book's formula (9.2), `semigroupSolution`, from a parabolic Green function
  `G a` of every coefficient field (`IsSemigroupDecayData`); the gradients of `G` in `x` and `y` are weak gradients on
  every time slice, so that `u(t, x)` is defined at every fixed time. `P̄` is the heat kernel (8.45) of the homogenized
  matrix `ā` (`homogenizedHeatKernel`).
- `X = O_σ(θ)` is `AEOsBound P |X| σ θ`; "`|X| ≤ A ∧ O_σ(B)`" in (9.26) and (9.44) is "a.s. `|X| ≤ A`, and `O_σ(B)`".
- Filled gap (measurability left implicit in the book): the joint
  measurability of `G`, `∇_yP` and `∇u` in `(a, t, x, y)`: `IsSemigroupDecayData.measurable_gradY` and
  `IsSolutionGradient` (`∇u` as given data `Du`), the hypotheses
  `Measurable G`, `Measurable DyG` of `lemma_9_3_statement`, and `IsGreenFamily.measurable_green` in Section 9.2.
  Used by Lemma A.4 in the proof of Theorem 9.1 (pp. 368–369) and for (9.10)
  (p. 351). They exclude no law: a jointly measurable version of `∇_yP` exists,
  `GreenGradientVersion.gradYVersion` (Section 9.2, Lemma 9.14 for `d > 2`).
- Lemma 9.2: `u` solves (9.1) weakly in `H¹_par,loc((0, ∞) × ℝ^d)` with gradient `Du` (`IsHalfSpaceParabolicSolution`; filled gap),
  and the gradient half of (9.8) is in the local form `t^{1/2}‖∇u(t, ·)‖_{L̲²(B_{√t}(x))} ⩽ Ct^{−1/2}` for every `x`:
  departure from the printed proof, STATEMENT ERRATUM L92-grad.
- Lemma 9.3: the localized Green function is locally bounded for each `a`, and `Pr` and `∇_y Pr` are jointly
  `F(B_r(x)) ⊗ Borel`-measurable: the form that the proof of Lemma 9.4 uses.
  Proof: proved as `lemma_9_3_of_duhamel` (`Ch09/Sec01/Lemma93Step1.lean`) from Proposition E.1,
  `greenDuhamel_statement` and `greenHolderGain_statement`: departure from the printed proof, errata 9.16-t, 9.16-t2 and
  L93-norm. 9.16-t: the identity (9.16) is the library statement `greenDuhamel_statement`,
  the book's `∇_z P(s, y, z)` is `∇_z P(t − s, y, z)`, limit form. L93-norm: the normalized
  construction for `t ⩽ c r²`, a deterministic unit-mass bump `φ(x − y)` for `t > c r²`. 9.16-t2:
  the bound after (9.16) near `s = t` uses the Hölder gain of the Green function (`greenHolderGain_statement`), since
  Proposition E.3 on balls does not apply to the Green function. Filled gap (Minkowski):
  the bound of `∇_y ∫ P̃_r dx'` (pp. 354–355) uses (9.19), an `L²` bound on balls, through Minkowski's
  integral inequality (`lintegral_euclideanSq_integral_le`, `Ch09/Sec01/Lemma93Gradient.lean`); the weak
  gradient of `P̃_r / N` uses the Sobolev quotient rule (`HasWeakGradient.div_of_ge`, `AppB/SobolevQuotient.lean`).
  Filled gap (measurability of the normalizer): the book takes the `F(B_r(x))`-measurability of `P_r = P̃_r / N`
  as clear; `N(y) = ∫ P̃_r(t, x', y) dx'` and `∇N` are, on `x + 12ρ□₀` (the support of `P̃_r(t, x, ·)`), integrals in
  `x'` of finite sums over the boxes inside `B_r(x)` (`measurable_localizedGreen`, `Ch09/Sec01/Lemma93Measurable.lean`);
  jointly in `(x', y)` on `x' ∈ B_s(x)` for the field `measurable` of `IsLocalizedGreenFunction`
  (`measurable_indicator_localizedGreen`).
  Assembly: `lemma_9_3_of` (`Ch09/Sec01/Lemma93Of.lean`), from Proposition E.1 and (9.15) as the hypothesis
  `greenLocalization_statement` (Step 1: departure from the printed proof, errata 9.16-t and 9.16-t2, the bound after (9.16) split at
  `s = t/2`, the Hölder gain `greenHolderGain_statement` on `(t/2, t)`); lattice scale `ρ = r/(36(d + 1))` (the
  reindexing on p. 350). Step 1: `greenLocalization_of` (`Ch09/Sec01/Lemma93Step1.lean`) proves (9.15) from Proposition E.1,
  `greenDuhamel_statement` and `greenHolderGain_statement`: the integrand of (9.16) vanishes on `B_{3r}(x)`
  (the fields agree there; the book's `ℝ^d \ (x' + 2r□₀)`), the covering by balls of radius `√s/4` with (9.9) for both
  gradients on `s ∈ (0, t/2]`, balls of radius `√(t − s)/16` with Lemmas 8.1-8.2 and the Hölder gain (cylinder
  `Q_{5R}(s + R², z')`) on `(t/2, t)`, then `∫_{t/2}^t (t − s)^{γ/2 − 1} ds`. `lemma_9_3_of_duhamel` assembles Lemma 9.3
  from Proposition E.1, `greenDuhamel_statement` and `greenHolderGain_statement`.
- Lemma 9.4: "`u'(r, t, x)` is `F(B_r(x))`-measurable" is read as "almost surely equal to an `F(B_r(x))`-measurable
  random variable".
  The statement includes `Du` and `IsSolutionGradient`, supplied by `semigroupSolution_regular_of`.
  Its two conclusions do not use that gradient.
  (9.24) is omitted: departure from the printed proof, STATEMENT ERRATUM L94-grad: it bounds
  `∇ₓ(u − u′)` while (9.14) is a `∇_y` bound; no consumer uses it (Lemma 9.10, Step 2, uses (9.23) and the measurability).
  Proof: `lemma_9_4_of` (`Ch09/Sec01/Lemma94Of.lean`), printed step proved from Proposition E.1 (proved, `propositionE1_holds`; supplied in `lemma_9_4`, `Ch09/Sec01/InputsSupplied.lean`).
  Filled gap, a difference of form: `g` is not given jointly `F(B_r(x)) ⊗ Borel`-measurable, so the `y`-integral of the
  per-`y` `F(B_r(x))`-measurable integrands is shown almost surely equal to `E[u′ | F(B_r(x))]` (Fubini and pull-out,
  `exists_localSigma_ae_eq_semigroupSolution_localized`). Filled gap: the integrability of `∇P(t, x, ·)` and `∇P_r(t, x, ·)`
  by (9.9) (`exists_lintegral_greenGradient_le`, from Proposition E.1) and (9.36) (`lintegral_gradY_localized_le`).
- Lemma 9.8: `∇P̄(·, x − y)` is the gradient in `y`. Proof: `lemma_9_8_of` (`Ch09/Sec01/Lemma98Kernel.lean`, with
  `Ch09/Sec01/Lemma98Of.lean`; pp. 361–362), printed step proved from Proposition E.1 and
  `semigroupSolution_regular_statement` (proved from E.1 as `semigroupSolution_regular_of`); input Proposition
  E.1 proved (`propositionE1_holds`; supplied in `lemma_9_8`). Filled gap: the printed proof tests (9.1) with `P̄(s + t₂ − t, x − ·)`; since the equation of `semigroupSolution_regular_statement` is local, the
  test is cut off to `χ_R P̄` on the cylinder `B_{R+2} × [t₁, t₂]`, the weak form is integrated in `t`, and `R → ∞` by
  dominated convergence (`kernel_identity_core`).
- Lemma 9.9: (9.40) holds for almost every `a`; the random
  variable `Y_σ` is chosen before `g`, as printed. The exponents `δ(d, Λ)` of Lemmas 9.6, 9.9 and 9.10 are chosen
  before `σ`.
- Lemma 9.10, Step 1 (p. 366): Departure from the printed proof L910-input:
  the quenched bound is the named library statement `quenchedGreenGradient_9_10_statement`
  (`Ch09/Sec01/QuenchedGreenGradientStatement.lean`, named input L910-input, proved from Proposition E.1, see below), deterministic and for
  every `s ⩾ t`, in place of Lemma 8.19 (which needs `s ⩾ X_σ(y)²`); it implies the printed bound at time `t/2`.
  Filled gap: proved from Proposition E.1 as `quenchedGreenGradient_9_10`
  (`Ch09/Sec01/QuenchedGreenGradient.lean`; from (E.7)-(E.8), (9.9) with any exponent `α₁ < Λ⁻¹` and Lemma 8.2).
- Lemma 9.10: Status: proof erratum L910-S2 (DEVIATIONS.md). Step 1's representation display
  exchanges the integration domains (the cube belongs on `y`), so the printed estimates give the z-localized (9.46′); Step 2
  runs on the z-side with `h(z) = u(t/2, z)W(z)`, localized by `u′` (9.23) and `Pr` (9.14). The statement (9.45) is
  as printed; Step 1 (`lemma_9_10_step1_of`) carries a `Departure from the printed proof (erratum L910-S2)` docstring; the proof
  `lemma_9_10_of` (`Ch09/Sec01/Lemma910Of.lean`) carries it too (its docstring begins
  `Departure from the printed proof (erratum L910-S2):`).
- Lemma 9.10, Step 1 (9.46′): `lemma_9_10_step1_of` (`Ch09/Sec01/Lemma910Step1.lean`), from `lemma_9_9_statement`
  (with `Y_σ(x) ⩾ 0`) and `quenchedGreenGradient_9_10_statement`. Status: departure from the printed proof, erratum L910-S2 (the z-localized
  bound; the estimates as printed: (9.40) on the good event `{Y_θ(z) ∨ Y_θ(x) ⩽ t^{1/2}}` at time `t/2`, the quenched bound
  on the bad event with `1{bad} ⩽ (2/t)^{θ/(2σ)}(1 + Y_θ(z)^{θ/σ} + Y_θ(x)^{θ/σ})`, Lemma A.4 twice, `δ = min(δ₉d/4, d/16)`).
  The bad event enters through the jointly measurable event `{|W(z)| > D(z)}`; `W` is jointly measurable via
  `∇ₓP(t/2, y, z) = ∇_yP(t/2, z, y)` (symmetry (E.3) and uniqueness of weak gradients).
- Lemma 9.10, Step 2 (z-side), first pieces; status: departure from the printed proof, erratum L910-S2. Representation
  (`Ch09/Sec01/Lemma910Step2.lean`): `integral_flux_eq_integral_semigroup`,
  `∫ (A − a(y))∇u(t, y)·∇P̄_A(s, x − y) dy = ∫ u(t/2, z) W(z) dz`, from the first equality of (9.29)
  (`semigroupSolution_semigroup`), the symmetry (E.3), the weak gradient of a superposition against a Gaussian weight
  (`hasWeakGradient_superposition_weighted`; `u(t/2, ·)` is bounded, not integrable), uniqueness of weak gradients and
  Fubini (`lintegral_lintegral_gradY_gauss_lt_top`, from (9.9)). Localization error (`Ch09/Sec01/Lemma910Step2Local.lean`):
  `abs_flux_sub_localized_le`, `|W(z) − W_r(z)| ⩽ 2ΛC_w e^{-β|x−z|²/(8s)} K τ^{-1/2} e^{-r²/(2C′τ)}` from (9.14)
  (`lintegral_gradY_sub_localized_mul_exp_le`), and `abs_mul_sub_mul_localized_le` (`|uW − u′W_r|` from (9.23)).
  Gaussian form `exists_abs_localizedFlux_sub_le`: `|u(τ,z)W(z) − u′(r,τ,z)W_r(z)| ⩽ Kτ^{-1}e^{-r²/(cτ)}s^{-1/2}
  ((τ+s)^{-d/2}e^{-|z−x|²/(8Λ(τ+s))} + s^{-d/2}e^{-β|x−z|²/(8s)})` from (9.23) (two-conjunct Lemma 9.4, erratum L94-grad),
  `|u| ⩽ C/√τ`, the quenched bound and (9.14).
  Locality (`Ch09/Sec01/Lemma910Step2Locality.lean`): `exists_localSigma_ae_eq_setIntegral_localizedFlux`, for measurable
  `Q ⊆ B_ρ(z′)` the integral `∫_Q u′(r, τ, z)W_r(z) dz` is almost surely equal to an `F(B_{ρ+r+1}(z′))`-measurable
  random variable: each integrand `g(y)·∇_yP_r(τ, z, y)W_r(z)`, `|y − z| ⩽ r − 1`, is local (`localDependence`, (9.10),
  `measurable_coefficientVersionEntry_local` for `W_r`), the integrands vanish a.e. off `B̄_{r−1}(z)` ((9.11)); difference of
  form (L910-RQ1; DEVIATIONS.md row L910-RQ1), as in Lemma 9.4: `g` is not jointly `F(U) ⊗ Borel`-measurable, so by conditional expectation
  (`integral_mul_integral_eq_condExp_mul_l910`, `ae_eq_condExp_of_forall_integral_mul_eq`).
  The per-cube centring, the sum (9.47) with Lemma A.12 and `lemma_9_10_of`: below.
- Lemma 9.10, Step 2, the mean term of the centring; status: filled gap L910-S2d
  (DEVIATIONS.md row L910-S2d). The print centres `f`, `f(r)` per point (p. 366)
  and drops the mean `∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under ℤ^d-stationarity: the total of the means `E∫h = ∫ m(y)·∇P̄(s, x − y) dy`,
  `m(y) = E[(ā − a(y))∇u(t, y)]` ℤ^d-periodic, is bounded by periodization (`Ch09/Sec01/Lemma910Step2Mean.lean`):
  `exists_abs_integral_dot_gradient_homogenizedHeatKernel_of_periodic_le`,
  `|∫ F(y)·∇P̄(s, x − y) dy| ⩽ C‖F‖_{L¹(□)}((1 + θ(s/4))^d − 1)` for `s ⩾ 1`, from
  `∂_iP̄(2τ) = P̄(τ) ∗ ∂_iP̄(τ)` (`coordinateDerivative_homogenizedHeatKernel_two_mul`, the semigroup property of `P̄`),
  the bounded, periodic, mean-zero `H = F ∗ ∂_iP̄(τ)` (`abs_integral_mul_coordinateDerivative_of_periodic_le`) and (3.109)
  for `P̄` (`abs_integral_mul_homogenizedHeatKernel_of_periodic_le`, Lemma 9.7).
  The mean itself (`Ch09/Sec01/Lemma910Step2Expect.lean`): `exists_abs_integral_expectation_flux_le`, for `t, s ⩾ 1` the
  pairing `∫ (ā − a(y))∇u(t, y)·∇P̄(s, x − y) dy` is integrable in `a` and its expectation is
  `⩽ C t^{d/4}((1 + θ(s/4))^d − 1)`: Fubini, `m` periodic a.e. (`ae_solutionGradient_translate`: stationarity of `u` and
  uniqueness of weak gradients; `ae_coefficientVersion_add`) replaced by its periodic version
  (`exists_periodic_ae_eq_l910`), `‖m‖_{L¹(□)} ⩽ C t^{d/4}` (`integrableOn_expectation_cell` and
  `exists_integral_solutionGradient_mul_gauss_le`, from the local `L²` bound of Lemma 9.2).
- Lemma 9.10, Step 2, the cube sums (9.47) with Lemma A.12 (`Ch09/Sec01/Lemma910Step2Cells.lean`); status: filled gap
  L910-S2d for the per-cube centring; departure from the printed proof, errata E-L910-r / E-L910-A12 for the cube lattice. `exists_local_setIntegral_latticeCell`: from the locality of the integrals over
  subsets of balls (the form of `exists_localSigma_ae_eq_setIntegral_localizedFlux`), the integral over `latticeCell L j`
  is a.s. `F(□_{2L}(L j))`-measurable when `4(R + 1) ⩽ L` (subcells of side `L/(4d + 2)`); difference of form
  (L910-RQ1): Lemma A.12 is applied to the local versions, a.s. equal to the cell integrals.
  `exists_osBound_integral_sub_of_local`: `|∫H − E∫H| ⩽ O_σ(C (∑_j θ_j²)^{1/2})` from `|∫_{cell j} H| ⩽ O_σ(θ_j)`, by
  Lemma A.9 (`exists_centeredOsBound_sub_integral`) on each cell and Lemma A.12 over the boxes with the a.s. limit
  (`osBound_abs_of_tendsto_lattice_sum`). Departure from the printed proof, erratum E-L910-A12 (DEVIATIONS.md):
  cells of side `L ⩾ 4(R + 1)` in place of the printed lattices `rℤ^d` and `2^k rℤ^d`, at which no `R` admits A.12.
  Print slip (cited in E-L910-A12): p. 367 says `g_k(r, y)` is `F(B_{2^k r}(y))`-measurable; it is
  `F(B_{2^{k+1}r}(y))`-measurable (`g_k = f(2^{k+1}r, ·) − f(2^k r, ·)`).
- Lemma 9.10, Step 2, the sizes of the cube sums (`Ch09/Sec01/Lemma910Step2Sizes.lean`,
  `Ch09/Sec01/Lemma910Step2Family.lean`); status: proved, filled gap L910-S2d for the centring.
  `sum_sq_setIntegral_latticeCell_le`: `∑_j (∫_{cell j} f)² ⩽ L^d ∫ f²` (the step "`= O_σ(… r^{d/2} ‖Φ‖_{L²})`",
  p. 368); `integral_sq_exp_neg_euclideanSq_sub` (Gaussian `L²` norms); `exists_rpow_mul_exp_neg_le`
  (`exp(−C⁻¹t^ε)` against powers of `t`); `exists_osBound_family_l910`: one family of cube integrals with
  `|∫_{cell j} H| ⩽ Z_j + ∫_{cell j} F`, `Z_j ⩽ O_σ(θ_j)` (the `O_σ` bound of Step 1 for `f(r, ·)`; none for `g_k`)
  and `F` the bound of Lemma 9.4: `|∫H − E∫H| ⩽ O_σ(C((∑θ_j²)^{1/2} + L^{d/2}‖F‖_{L²}))`.
- Lemma 9.10, Step 2, the families and the dyadic sum (`Ch09/Sec01/Lemma910Step2Apply.lean`,
  `Ch09/Sec01/Lemma910Step2Dyadic.lean`, `Ch09/Sec01/Lemma910Bounds.lean`); status: proved, departure from the printed proof L910-S2 and
  Filled gap L910-S2d. `exists_abs_fluxDensity_le` (`|h(z)| ⩽ Mt^{−1}s^{−1/2}(t/2+s)^{−d/2}e^{−α|z−x|²/(4(t/2+s))}`),
  `measurable_fluxDensity_l910`, `measurable_localizedDensity_l910`; `integral_sq_errorGauss_le`,
  `integral_sq_heatKernel_le` (`L²` norms `⩽ Cs^{−d/2}`); `thetaError_le_mul_exp_quarter`, `one_add_pow_sub_one_le_l910`
  (the mean term `(1 + θ(s/4))^d − 1 ⩽ Ce^{−π²s}`); `osBound_abs_of_dyadic_l910` ((9.47): the centred `f(r, ·)` family,
  the `g_k` families with scales `B2^{−k}` summed by Lemma A.4, the means adding up to `E∫h`); `geom_exp_le_l910`
  (`(2^k)^{d/2}e^{−4^k y} ⩽ 2^{−k}e^{−y}`, `y ⩾ 2d`), `sqrt_pow_cell_le_l910`.
- Lemma 9.10 (`Ch09/Sec01/Lemma910Of.lean`): `lemma_9_10_of`, from Proposition E.1, `lemma_9_3_statement`,
  `lemma_9_4_statement`, `lemma_9_9_statement` and `quenchedGreenGradient_9_10_statement`; status: departure from the printed proof,
  erratum L910-S2 (docstring begins `Departure from the printed proof (erratum L910-S2):`), with Filled gap L910-S2d. Step 2 as printed
  (pp. 366–368): `r = M t^{(1+ε)/2}`, `ε = δ₁(2−σ)/d` (`δ₁` of Step 1), the family `f(r, ·)` on cubes of side
  `4(r + 2)` (Step 1 (9.46′) plus Lemma 9.4 on each cube), the families `g_k` on cubes of side `4(2^{k+1}r + 2)` (Lemma 9.4
  only), Lemma A.12 on each (centred), Lemma A.4 over `k`, the mean by periodization, `δ = δ₁/2` ("shrinking δ").
  Status for Step 2's `r` and cube lattice: departure from the printed proof, errata E-L910-r / E-L910-A12
  (docstring `Departure from the printed proof (errata E-L910-r, E-L910-A12):`): `M = 2 + (cd)^{1/2}` (`c` of Lemma 9.4's Gaussian form)
  so that `r ⩾ 2` (Lemma 9.3, the printed `r < 2` for `t < 2^{2/(1+ε)}`) and the `g_k` scales are geometric; the cube
  side `4(R + 1)` for the locality radius `R = r + 1` (`f(r, ·)`), `R = 2^{k+1}r + 1` (`g_k`, the print slip of p. 367 above).

## Section 9.1: regularity of the solution (9.2) (`Ch09/Sec01/SemigroupRegularity*.lean`)

- `semigroupSolution_regular_statement` (`Ch09/Sec01/SemigroupRegularity.lean`, a named input): a library
  statement, not a numbered result of the book; filled gap behind p. 347 (the solution (9.2) of (9.1) is taken as a
  solution without proof). Status: proved from Proposition E.1 as `semigroupSolution_regular_of`
  (`Ch09/Sec01/SemigroupRegularityOf.lean`); input Proposition E.1 proved (`propositionE1_holds`; supplied in `Ch09/Sec01/InputsSupplied.lean`). Route: P1 Bounds (space-time L¹ of ∇_yP from
  (E.8)); P2 Identity (averaged semigroup identity, the first equality of (9.29)); P3 Continuity; P4 Gradient
  (`semigroupGradient`, weak gradient); P5a ParH1 (H¹_par on cylinders, Cauchy–Schwarz with (9.9)); P5b Equation
  (superposition of the time-shifted (E.2) columns, Fubini with (E.4)/(E.8)). No printed proof; no deviation row.

## Section 9.1: Theorem 9.1 and Lemma 9.5 from their inputs (`Ch09/Sec01/Theorem91Of.lean`, `Ch09/Sec01/Lemma95Of.lean`)

- `theorem_9_1_of`: printed step proved; input `semigroupSolution_regular_statement` proved from Proposition E.1
  as `semigroupSolution_regular_of`; inputs: `propositionE1_statement` (through `semigroupSolution_regular_statement`), `lemma_9_2_statement`, `lemma_9_5_statement`, `lemma_9_7_statement`, `lemma_9_8_statement`, `lemma_9_10_statement` (all proved; supplied in `theorem_9_1`, `Ch09/Sec02/Theorem820Supplied.lean`).
  Step 1 is (9.48) (`step48`, Lemma A.4 as `osBound_integral` over the window `[t, 2t]`); Step 2 starts the recursion at
  `T = 4` from Lemma 9.7 instead of `T = 1` (difference of form: Step 1 needs `t ≥ 1` and `t′/2 ≥ 1`); exponents
  `σ ≤ 1` come from `σ = 3/2` by `AEOsBound.mono_exponent`.
- `lemma_9_5_of`: printed step proved; input `semigroupSolution_regular_statement` proved from Proposition E.1
  as `semigroupSolution_regular_of`; inputs: `propositionE1_statement` (Proposition E.1), `lemma_9_2_statement`, `lemma_9_6_statement` (all proved; supplied in `lemma_9_5`, `Ch09/Sec02/Theorem820Supplied.lean`). The first equality of
  (9.29), `u(2t, x) = ∫ u(t, y) P(t, x, y) dy` (pp. 356–357), is stated without proof in the book: filled gap,
  `SemigroupRegularity.semigroupSolution_semigroup` (from Proposition E.1). The `L^∞` bound of Lemma 9.2 is used at
  every point through the continuity in `semigroupSolution_regular_statement` (`abs_le_of_essSup_le`).

## Section 9.1: Lemma 9.6 from Theorem 8.20 (`Ch09/Sec01/Lemma96Of.lean`)

- `lemma_9_6_of`: printed step proved; inputs (all proved; supplied in `lemma_9_6`, `Ch09/Sec02/Theorem820Supplied.lean`): `theorem_8_20_statement` (`theorem_8_20`), `propositionE1_statement`
  (Proposition E.1), `homogenizationDataContinuous_statement` (homogenization data with continuous potentials),
  `heatKernelIsGreen_statement` (the case `Λ = 1`). As printed (p. 356): `θ = d(σ + 2)/4`; on
  `{Y_θ(y) ⩽ √s}` the second summand of (8.70) and Lemma A.4 with (9.26); on `{Y_θ(y) > √s}` the Nash–Aronson bound (E.7),
  the Gaussian bound of `P̄`, `1{Y_θ ⩾ √s} ⩽ (Y_θ/√s)^{θ/σ}` with `Y_θ = O_θ(C)`, the deterministic half of (9.26) and
  Lemma A.4. `δ_{9.6} = min(δ_{8.20} d/4, d/16)`. Typo reading: p. 356 prints `s^{−δ(d−σ)}`; Theorem 8.20 at the
  exponent `θ` gives `δ(d−θ) = δ·d(2−σ)/4` (`σ` for `θ`). Filled gap: the measurability of the left side of (9.27) (the semigroup
  identity of Proposition E.1 and the joint measurability of `u`); the deterministic half of (9.26) for a.e. `y`, a.s.
  (`ae_ae_comm`). `theorem_8_20` assumes `Λ > 1`. In this argument the case
  `Λ = 1` gives a zero integrand since `P = P̄` by uniqueness. The separate result
  `theorem_8_20_of_one_le` includes equality.

## Section 9.1 integrability

In `Ch09/Sec01/Lemma92Of.lean`, `exists_lintegral_greenGradient_le` and
`exists_abs_semigroupSolution_le` bound the integral defining the solution and its Gaussian
pairings. For (9.30), `lemma_9_7_of` uses these bounds and `integrable_homogenizedHeatKernel`
to prove integrability on the product space. For (9.29), `integrableOn_slicePairing_flux` in
`Lemma98Of.lean` and the Gaussian cutoff argument in `Lemma98Kernel.lean` justify the limit.
For (9.40) the bounds are `integrable_heatKernel_mul_grad_sq` in `Lemma99Step1.lean` and
`integrable_heatKernel_mul_abs_grad_l99` in `Lemma99Step1Bound.lean`. For (9.45),
`integral_flux_eq_integral_semigroup` in `Lemma910Step2.lean` verifies the Fubini step and
`exists_abs_integral_expectation_flux_le` in `Lemma910Step2Expect.lean` handles integration over the law.

## Section 9.1: Lemma 9.7 from its inputs (`Ch09/Sec01/Lemma97*.lean`)

- `lemma_9_7_of` (`Ch09/Sec01/Lemma97Proof.lean`): printed steps proved; input `semigroupSolution_regular_statement`
  (the equation for `u`) proved from Proposition E.1 as `semigroupSolution_regular_of`; inputs (both proved; supplied in `lemma_9_7`):
  `propositionE1_statement` (Proposition E.1) and `lemma_9_3_statement`. `lemma_9_2_statement` is not an input:
  Lemma 9.2 is `lemma_9_2_of` from Proposition E.1.
- Step 1, (9.33) (pp. 358–359), as printed: the equation for `u` tested with the time-independent cutoff
  `ψ_R = R^{-d}ψ(·/R)`, `ψ ∈ C_c^∞(B_1)` of mass one (`PDE.harmonicKernelScaled`), in expectation, `R → ∞`, and the
  decay of Lemma 9.2 (`setIntegral_cell_expectation_eq`, `setIntegral_cell_expectation_eq_zero`); proved for every
  `t > 0`, the printed range.
- Filled gaps (steps the print uses without writing them out):
  - (9.9) in `L¹`, from Proposition E.1 (`exists_lintegral_greenGradient_le`);
  - the stationarity of `u` (`semigroupSolution_translate`), from the translation covariance of the Green function;
  - in (9.33): the `ψ_R`-averages of the `ℤ^d`-periodic `E[u(t, ·)]` tend to its cell mean, with rate `C/R`
    (`exists_abs_integral_mul_harmonicKernelScaled_sub_cell_le`, a Riemann sum), and the flux term
    `E ∫∫ ∇u · a∇ψ_R` is `O(1/R)` by the local `L²` bound of `∇u` (`exists_abs_integral_flux_harmonicKernelScaled_le`);
  - (9.32) for all s,t ≥ 1 (p. 358). The bound in
    `exists_abs_integral_expectation_exp_le` is `C t^{-1/2} exp(-s)`. For s ≥ 2 the
    periodization estimate of Exercise 3.24 (`periodizationError_le`) at `√(s/2)`
    applies after (9.33) and `abs_integral_expectation_mul_homogenizedHeatKernel_le`.
    For 1 ≤ s ≤ 2, use the pointwise bound of Lemma 9.2 and unit heat kernel mass.
    Step 4 uses the resulting polynomial bound `C t^{d/4} s^{-1/2-d/4}`
    (`exists_abs_integral_expectation_le`).
  - the null-set locality of the cell pieces (`exists_stronglyMeasurable_ae_eq_integral`, `exists_local_cellPiece`);
  - `∫ ∇_z P_r(t, y, z) dy = 0` in weak form (`ae_integral_gradY_localized_eq_zero`);
  - (9.31) in the inequality form `|Y| ≤ |E Y| + |Ṽ₀| + ∑_k |Ṽ_{k+1} - Ṽ_k|` (`osBound_of_telescope`);
  - positive scales for Lemma A.12 (`B₀ w_j` added; `exists_osBound_fluxPairing_sub`).
- Departure from the printed proof, proof erratum E-L97-r (p. 358). The first radius in
  `lemma_9_7_of` is `2√t`, since `√t` falls below the threshold of Lemma 9.3 when `1 ≤ t < 4`.
  The sequence `2^{k+1}√t` meets that threshold. See also E-L910-r for the analogous choice in
  Lemma 9.10.
- Differences of form (`exists_osBound_fluxPairing_sub`): cells of side `4r` with the colour classes of Lemma A.12
  in place of the `3^d` sublattices; the `L²` Poincaré inequality (1.43) after Cauchy–Schwarz in place of the `L¹`
  Poincaré inequality and Hölder.

## Section 9.1: inputs proved in the library supplied (`Ch09/Sec01/InputsSupplied.lean`)

- `QSH.lemma_9_2`: `lemma_9_2_of` with Proposition E.1 (`propositionE1_holds`) supplied. Status: composition, no step
  of the book.
- `QSH.lemma_9_3`: `lemma_9_3_of_duhamel` with Proposition E.1, `greenDuhamel` and
  `E8.greenHolderGain_of_E3 (propositionE3_balls_holds d Λ)` supplied. Status: composition, no step of the book.
- `QSH.lemma_9_4`: `lemma_9_4_of` with Proposition E.1 supplied. Status: composition, no step of the book.
- `QSH.estimate_9_32` supplies the equation for the solution and Proposition E.1 to
  `exists_abs_integral_expectation_exp_le`. Both the spatial pairing for each field and
  the resulting function of the coefficient field are integrable.
- `QSH.lemma_9_7`: `lemma_9_7_of` with `semigroupSolution_regular_of propositionE1_holds`, Proposition E.1 and
  Lemma 9.3 (`lemma_9_3`) supplied. Status: composition, no step of the book.
- `QSH.lemma_9_8`: `lemma_9_8_of` with Proposition E.1 and `semigroupSolution_regular_of` supplied. Status: composition, no step of the book.
- `QSH.lemma_9_5_of_inputs`: `lemma_9_5_of` with `semigroupSolution_regular_of`, Proposition E.1 and Lemma 9.2 supplied; input: Lemma 9.6 (proved, `lemma_9_6`; supplied in `lemma_9_5`, Theorem820Supplied).
  Status: composition, no step of the book.
- `QSH.homogenizationDataContinuous`: `homogenizationDataContinuous_statement`, from
  `homogenizationDataExists_continuous` (continuity conjunct of `HasContinuousPotentials`). Status: composition, no
  step of the book.
- `QSH.lemma_9_6_of_inputs`: `lemma_9_6_of` with Proposition E.1, `homogenizationDataContinuous` and the case
  `Λ = 1` (`heatKernelIsGreen`) supplied; input: Theorem 8.20 (proved, `theorem_8_20`; supplied in `lemma_9_6`,
  Theorem820Supplied). Status: composition, no step of the book.
- `QSH.lemma_9_10_of_inputs`: `lemma_9_10_of` with Proposition E.1, Lemmas 9.3, 9.4 and the quenched bound
  (`quenchedGreenGradient_9_10 propositionE1_holds`) supplied; input: Lemma 9.9 (proved, `lemma_9_9`; supplied in `lemma_9_10`, Theorem820Supplied). Status: composition, no step of
  the book.
- `QSH.theorem_9_1_of_inputs`: `theorem_9_1_of` with `semigroupSolution_regular_of`, Lemmas 9.2, 9.7, 9.8 supplied, Lemma 9.5 by
  `lemma_9_5_of_inputs` and Lemma 9.10 by `lemma_9_10_of_inputs`; inputs: Lemmas 9.6, 9.9 (proved, `lemma_9_6`, `lemma_9_9`; supplied in `theorem_9_1`, Theorem820Supplied). Status: composition,
  no step of the book.

## Section 9.2: statements of Theorem 9.12, Corollary 9.13, Lemmas 9.14-9.19 (`Ch09/Sec02/Statements.lean`)

- The elliptic Green function is defined by (8.49) for `d > 2` and (8.50) for `d = 2` from the parabolic Green function
  (`ellipticGreenOf`); `Ḡ` is the same formula with `P̄`. It is the repository's one definition of the elliptic Green function.
- Corollary 9.13 keeps the printed "for every `t ∈ [1, ∞)`", although `t` does not occur in (9.52).
  For `d = 2` the statement is restated by erratum C913-d2. With `G` and `Ḡ` normalized
  by (8.50), `G(x, y) − Ḡ(x − y)` contains the random constant `c(y) = ∫_0^∞ (((P − P̄)(t, ·, y)) ∗ Φ(1, ·))(0) dt`
  (`greenConstant2`), which does not depend on `x`. So the `d = 2` branch bounds `G(x, y) − Ḡ(x − y) + c(y)`. The
  `d > 2` branch is the printed one.
- (9.73): "`T, C ≥ C̄`" is read as both `T ≥ C̄` and `C ≥ C̄`, as its proof uses. Lemma 9.14 includes the
  differentiability of `t ↦ m(t, y)`, which "`∂_t m`" presupposes. Definition 9.16 takes `T ∈ [1, ∞]`.
- Lemma 9.19: `(∂_t − ∇·a∇)K` is paired with `P` in weak form (the correctors are only `H¹_loc`).
- Lemmas 9.15, 9.17 and 9.19 take the measurability of `(a, x) ↦ φ_{e_k}(a, x)` for every `k` as a filled hypothesis:
  it is used by Lemma A.4 in the proofs of 9.17 and 9.19 and
  for the measurability in `a` of the conclusions (integrands containing `φ_{e_k}(z)` through `K`). A plain hypothesis:
  `Corrector` is frozen and `IsGreenFunctionData` does not contain `φ`.
- (9.73): `induction_9_73_of` (`Ch09/Sec02/Induction973Of.lean`), printed step proved; inputs (the Duhamel formula (9.74),
  `duhamel_9_74_statement`; Lemmas 9.15, 9.17, 9.18, 9.19); `induction_9_73_of_lemma_9_15` takes Lemma 9.17 from `lemma_9_17_of`; (9.74) (`duhamel_9_74`), Lemmas 9.18 and 9.19 and Remark 4.28 (`remark_4_28_statement`) are supplied in `induction_9_73_of_lemma_9_15_and_estimate_4_147`, Lemma 9.15 and (4.147) in `induction_9_73_of_h427` (`Ch09/Sec02/Closure427Of.lean`; instantiated in `Ch09/Sec02/Closure427.lean`).
  Status: departure from the printed proof, erratum E-9.73-sum (σ ∈ (0, 1) only). As printed (pp. 388–390): `η = max 2 (M + 2)`, `t = t'/η`,
  `s = t' − t` for `t' ∈ (T, 2T]` (filled gap: the book's `ηt`, `t ∈ [η⁻¹T, T]`, covers `[T, 2T]`; `t' ⩽ T` by `S(T)`); (9.103) from
  (9.74); the split (9.75) (`abs_integral_split`; filled gap: the integrability of `(P − K)(t, ·, y)` and `(K − Q)P̄` by Lemma A.4); Lemma 9.18
  with `C₀` so that `C(s/t)^{1/2}s^{−δ} ⩽ ε log^{1/2} 2`; Lemma 9.17 (`η − 1 > M`); Lemma 9.15 integrated against `P̄(s, x − ·)` by
  Lemma A.4 and the Gaussian convolution (filled gap: the book says "already treated"); Lemma 9.19 with `t^{−1/2} = η^{1/2}(t + s)^{−1/2}`;
  the absorption with `C ⩾ C₀`. The sum of the four `O_σ` bounds: `σ ∈ [1, 2)` by the triangle inequality (`ε = 1/4`, as printed);
  `σ ∈ (0, 1)` by the `σ`-triangle inequality `AEOsBound.add_rpow` with `ε = ((1 − 4^{−σ})/2)^{1/σ}` (erratum E-9.73-sum).
  d = 2: the factor `log^{1/2}` is `dimLog`, monotone in `t`, and `log^{1/2} 2 ⩽ dimLog d (1 + t')` for
  the term of Lemma 9.18.
- Lemma 9.18: `lemma_9_18_of` (`Ch09/Sec02/Lemma918Of.lean`), printed step proved; inputs ((8.76) as `greenScale_8_76`, the
  form it takes for Section 9.2 data, derived from `theorem_8_20_statement` by `greenScale_8_76_of` (below); Lemma 9.15 with `(σ + 2)/2`; (9.70); Proposition E.1;
  `parabolicGreenFunction_unique_statement`; all but Lemma 9.15 and (9.70) supplied in `lemma_9_18_of_open_inputs`, those two in `lemma_9_18_of_h427` (`Ch09/Sec02/Closure427Of.lean`; instantiated in `Ch09/Sec02/Closure427.lean`)). As printed (pp. 379–381): `τ = d(2 + σ)/4`; on `{Y_τ(z) ⩽ √s}` (8.76) with
  `S(T, C, σ, α)` (9.79); on `{Y_τ(z) > √s}` `|P − K| ⩽ |P − Q| + |Q − K|`, the Nash–Aronson bounds, `1 ⩽ (Y_τ²/s)^{τ/(2σ)}` (9.80) and
  Lemma 9.15 with Lemma A.3 (9.81). The three terms are summed before one application of Lemma A.4 (`core_A4`), with no indicators
  (the pointwise inequality `pointwise_9_18` is split on `Y_τ(z) ⩽ √s`); for (9.81) the exponent is `q = τ/m`, `m = τ(2 − σ)/(σ(σ + 2))`,
  so that Lemma A.3 gives exactly `σ`. Filled gap: the Gaussian integral (`gauss_prod`), `log^{1/2}(1 + t)` (d = 2) absorbed by halving `δ`
  (`dimLog_le_rpow`), the measurability in `(a, z)`, the positive part of `Y_τ`. A library bridge (`Λ = 1`, no book step: Theorem 8.20
  assumes `1 < Λ`): `heatKernelIsGreen` (`Ch09/Sec02/HeatKernelGreen.lean`, the heat kernel is the Green function of `a = Id`)
  and `greenScale_8_76_one_proved` (the case `Λ = 1` of `greenScale_8_76`, no hypothesis); uniqueness is
  `parabolicGreenFunction_unique` (proved).
- Lemma 9.15: `Lemma915.lemma_9_15_of` (`Ch09/Sec02/Lemma915Local.lean`, `Lemma915ThreeLe.lean`, `Lemma915Two.lean`), printed step
  proved; inputs ((9.70) via Lemma 9.14, proved from (4.147) by `estimate_9_70_of_lemma_9_14` and `Lemma914.lemma_9_14_of_estimate_4_147`; (4.147) of Proposition 4.27 in the form of `proposition_4_27_h427`, for d = 2, as a
  hypothesis in that form; both supplied in `lemma_9_15_of_h427` (`Ch09/Sec02/Closure427Of.lean`; instantiated in `Ch09/Sec02/Closure427.lean`)). As printed (p. 376): the identity for `K − Q` (`twoScaleFirstMoment_sub`), the corrector
  term by Theorem 4.1 and Remark 3.19, then (9.70) for `∂_{x_k}Q` (`assemble`). Filled gaps: the corrector term is split into the
  local term `φ(x) − (φ ∗ Φ_{x,1})(x)` (Remark 3.19 at the centre `x`, `local_term`, continuous potentials), the change of scale
  (d ≥ 3: the large-scale limit at dyadic radii and two steps to `√t`; d = 2: (4.148) and (4.147)) and the change of centre ((4.133),
  (4.2)); Theorem 4.1 is applied to `φ_{e_k}/2` (slope in `B₁`); (4.147) at the centre `x` by stationarity from the centre `0`;
  the factor `1 + |x − y|/√t` absorbed by `exp(−(α' − α)|x − y|²/(4t))`, `α' = (α + Λ⁻¹)/2`; `Λ = 1`: constant potentials.
  The printed exponent `O_{2+δ}` (d > 2) is not needed (the statement has `σ < 2`).
- `greenScale_8_76_of : theorem_8_20_statement → (∀ d Λ, propositionE1_statement d Λ) → greenScale_8_76` and
  `lemma_9_18_of_8_20` (`Ch09/Sec02/GreenScale876Of.lean`): library bridge (no book step); inputs `theorem_8_20_statement` and
  Proposition E.1 (both proved: `theorem_8_20`, `propositionE1_holds`). `Λ = 1`: `greenScale_8_76_one_proved`; `Λ > 1`: the last conjunct (8.76) of Theorem 8.20 at
  `σ := τ`, with `CA` the constant of Proposition E.1 (`green_gaussian_bound`), homogenization data with continuous potentials
  (`homogenizationDataExists_continuous`), the Green family of the data and its semigroup property.
- `greenConvolution_8_19` (`Ch09/Sec02/GreenConvolutionStatement.lean`, a named input; proved, see Status below): (8.60) of Lemma 8.19
  (pp. 328–329) with the scale `X_σ` of Remark 8.14 (pp. 322–323), in the form it takes for the data of
  Section 9.2 (`IsGreenFunctionData`); the integrand, `lemma819Gamma` and `euclideanHeatKernel (s / β)` are those of
  `lemma_8_19_statement`, with `P, DyP` replaced by `G a, DyG a`; a lintegral on the left. A hypothesis of the Lemma 9.19
  files ((9.91), (9.98), (9.100)), derived from Lemma 8.19 (Theorem 8.7, Remark 8.14, Proposition E.1, uniqueness);
  `Λ = 1` by widening (filled gap (ii) of `exists_scale_8_19`). Only `s ≥ X(y)²` as printed; the regime `s < X(y)²` is
  filled in the Lemma 9.19 files.
  Status: proved from Proposition E.1: `greenConvolution_8_19_of : (∀ d, 2 ≤ d → ∀ Λ, 1 ≤ Λ → propositionE1_statement d Λ) →
  greenConvolution_8_19` (`Ch09/Sec02/GreenConvolutionOf.lean`). It is `lemma_8_19_of_grad` (the printed proof of Lemma 8.19,
  from the slice gradients only) at `α₁ = ½(β + Λ⁻¹)`, with `K` of Proposition E.1 ((E.7), (E.8)
  for every `G a` by uniqueness, `green_bounds_E1_ns`), the slice gradients of `IsGreenFamily`, and `X = X_σ` below. Of
  `IsParabolicGreenRegular`, which the statement's docstring names, only the slice gradients are used. The docstring's
  "`Λ = 1` (`a = Id`), `X ≡ 1`" is not followed: `Λ = 1` is done by widening.
  No DEVIATIONS row. The scale: `exists_scale_8_19` (`Ch09/Sec02/GreenConvolutionScale.lean`), the scale `X_σ` of Remark 8.14
  (pp. 322–323) from the lattice scales of Theorem 8.7 (`exists_lattice_parabolicLipschitzEstimateAbove theorem_8_7`,
  exponent `(σ + d)/2`), `remark_8_14` and `osBound_theorem820Scale` at `p = 1`, as in `theorem87Scale_of_one_lt`. It is
  jointly measurable, `≥ 1`, 1-Lipschitz, `X(y) ≤ O_σ(C₀)`, and (8.24) holds above it almost surely. Only the Theorem 8.7 component of
  Remark 8.14's maximum is used. Filled gaps: (i) `X = max 1 (latticeSupScale Y ·)`, which equals Remark 8.14's `X_σ` almost
  surely; (ii) `Λ = 1` by widening to `Λ = 2` (`lawHypotheses_map_widen`). This is a valid scale; the statement's docstring
  remark `X ≡ 1` would need (8.24) for the heat equation above scale 1, which is not in the library.
- `lemma_8_19_noScale_statement`, `greenConvolution_8_19_noScale` (`Ch09/Sec02/GreenConvolutionNoScaleStatement.lean`,
  a filled gap): (8.60) for every `t, s > 0`, without the scale, with `(t ∧ s)^{1/2}` in place of `t^{1/2}`; the
  hypotheses of `lemma_8_19_statement` minus `X`, `CL` and `ParabolicLipschitzEstimateAbove`. Source: the proof of Lemma 8.19,
  Steps 3-4 (pp. 330–332), with Lemma 8.2 and (E.8) in place of (8.52) for `R = r√s < √t` (the filled gap at `R < √t/4`; the same tool at radius `≤ √t`) (as in (8.67),
  Remark 8.18, (9.9)) and the balls `B_{√s/4}(z)` for `s < t`. `greenConvolution_8_19_noScale` is the named input (proved below)
  of Step 1 of Lemma 9.19 on `{t′ < X_σ(y)²}` only; on `{t′ ≥ X_σ(y)²}` Step 1 uses `greenConvolution_8_19`, Lemma 8.19 as printed.
  Status: proved from Proposition E.1 (filled gap; no DEVIATIONS row).
  `lemma_8_19_noScale_of : lemma_8_19_noScale_statement` and
  `greenConvolution_8_19_noScale_of : (∀ d Λ, propositionE1_statement d Λ) → greenConvolution_8_19_noScale`
  (`Ch09/Sec02/GreenConvolutionNoScaleOf.lean`), both from `lemma_8_19_noScale_core` (hypotheses: the Green function, the
  weak gradients of its time slices, (E.7), (E.8); the third clause of `IsParabolicGreenRegular` is not used, so the
  Section 9.2 form takes the slice gradients from `IsGreenFamily`, and (E.7), (E.8) at `α₁ = ½(β + Λ⁻¹)` from
  Proposition E.1 with uniqueness, `greenBounds_of_propositionE1`, `greenGradientEnergyBound_of_propositionE1`).
  Route: the printed proof of Lemma 8.19. Steps 1-2 as printed ((8.61)-(8.62), (8.63)). Step 3, (8.64)-(8.65): the three
  inequalities of (8.65) on the balls `B_ρ(z)`, `ρ = R ∧ √t` (`average_near_grad_noScale`), the third with Lemma 8.2
  and (E.8) at radius `ρ ≤ √t` (`green_slice_dy_radius`, `GreenConvolutionNoScaleSlice.lean`; `green_slice_dy_sqrt` is
  the case `ρ = √t`) in place of (8.52) (for `R < √t`; for `R ≥ √t` the print's Lemma E.4 step in the form of erratum
  E-8.65-cite, as in `green_slice_dy_sqrt`), as in (8.67), Remark 8.18, (9.9); `(t ∧ s)^{1/2} ≤ ρ`. Step 4, (8.66)-(8.67):
  `h` with `α' = ½(α + β)`, (8.63) on the balls `B_ρ(z)`, `ρ = (t ∧ s)^{1/2}/4` (the print's `B_{√t/4}(z)` for
  `s ≥ t`, `B_{√s/4}(z)` for `s < t`), Lemma 8.2 and (E.8) at radius `ρ`, `β₂ = ½(β + α₁)` for the print's `β'`
  (`average_far_grad_noScale`). The `P` terms by Nash–Aronson as printed (`noScale_near_green`, `lemma819_far_green`).
  The end of Steps 3 and 4 ((8.61) again, Hölder, the semigroup property) once for both branches and `p < ∞`, `p = ∞`
  (`GreenConvolutionNoScaleClose.lean`, from `lintegral_heatKernel_mul_le_holder_far`, `_sup_far`,
  `lintegral_average_le_heatKernel_far`); the two branches combined by the minimum in `Γ_p`.
- Theorem 9.12: `theorem_9_12_of` (`Ch09/Sec02/Theorem912Of.lean`), printed step proved. `theorem_9_12_of_inputs`
  (`Ch09/Sec02/MeasurableCorrectorsProof.lean`): `theorem_9_12_of` with `measurableCorrectors` (proved: for `1 < Λ`
  coordinate correctors with continuous, jointly measurable potentials; for `Λ = 1` the zero corrector) and uniqueness
  (`parabolicGreenFunction_unique`) supplied; inputs (9.73), Lemma 9.15, (9.66), (9.70), Proposition E.1 (all but Lemma 9.15 and (4.147) supplied in `theorem_9_12_of_lemma_9_15_and_estimate_4_147`, those two in `theorem_9_12_of_h427` (`Ch09/Sec02/Closure427Of.lean`; instantiated in `Ch09/Sec02/Closure427.lean`)). The proof is the end of
  the printed one (p. 390): base case `S(T₀, C)` (filled gap: the book cites Nash–Aronson (E.7) for `P` only; `K` is bounded
  by (9.70) for `Q` and Lemma 9.15 for `K − Q`), induction by (9.73) to `S(∞, C)`, then (9.62) with the triangle inequality, (9.66)
  and (9.71). The statement of Theorem 9.12 has no corrector; `measurableCorrectors` supplies `φ_{e_k}` with jointly measurable, a.s. continuous
  potentials (`theorem_9_12_of_correctors` takes them as a parameter).
- Lemma 9.17: `lemma_9_17_of : lemma_9_15_statement → lemma_9_17_statement` (`Ch09/Sec02/Lemma917Of.lean`),
  printed step proved; input Lemma 9.15 (supplied in `lemma_9_17_of_h427` (`Ch09/Sec02/Closure427Of.lean`; instantiated in `Ch09/Sec02/Closure427.lean`)). The proof is the
  printed one (pp. 377–379): (9.76) from `∫P = 1` and (9.60)-(9.61); Taylor's theorem for `P̄(s, · − x)` at
  `y`, its remainder bounded through `∇²P̄` (two mean value steps on `[0, 1]`, the same bound as the printed double
  integral); Lemmas 9.15 and A.4 (`osBound_integral`, `osBound_integral_of_lt_one`) with `S(T)`; `M` enlarged so that
  `C(t/s)^{1/2} ≤ 1/4`. Filled gap (not written in the book): the integrability of `(P − Q)(t, ·, y)` and of its first
  moments, and the joint measurability in `(a, z)` of `P`, `Q` and `K` needed by Lemma A.4.

## Section 9.2: the estimate (9.70) from Lemma 9.14 (`Ch09/Sec02/Estimates966970Of.lean`)

- `QSH.estimate_9_70_of_lemma_9_14 : lemma_9_14_statement → estimate_9_70_statement` (p. 375): printed step
  proved; input Lemma 9.14 (proved, `lemma_9_14`; (9.70) is `estimate_9_70`, `Ch09/Sec02/Closure427.lean`). The printed step: the product rule on `Q(t, x, y) = P̄(t, x − y) − m(t, y)·∇P̄(t, x − y)`, the bound
  (9.63) `|m| + t|∂ₜm| ≤ Ct^{1/2}`, and the Gaussian bounds of the derivatives of `P̄`.
- Filled gap: the derivative bounds on `P̄` (not written in the book) are the direct computation on the Gaussian, with the constant
  depending only on `(α, d, Λ)`, including the third spatial derivatives of `P̄` that `∇²Q` contains.

## Section 9.2: the estimate (9.66) from Lemma 9.14 (`Ch09/Sec02/Estimate966Of.lean`)

- `QSH.estimate_9_66_of_lemma_9_14 : lemma_9_14_statement → estimate_9_66_statement` (p. 373): printed step
  proved; input Lemma 9.14 (proved, `lemma_9_14`, `Ch09/Sec02/Closure427.lean`). The printed step: `P̄ − Q = m(t, y)·∇P̄(t, x − y)` (9.57) and, for `t ≥ 1`, the bound
  (9.65) on `|m|` times the Gaussian bound of `∇P̄`. `QSH.estimates_9_66_9_70_of_lemma_9_14` gives (9.66) and (9.70) together.
- Filled gap: the Gaussian bound `|∇P̄(t, z)| ≤ Kt^{−1/2−d/2}exp(−α|z|²/(4t))`, `K = K(α, d, Λ)` (direct computation, the helpers of
  `Estimates966970Of.lean` in `QSH.Estimate970`).
- Filled gap: (9.65) is stated for `t ≥ 1` while (9.66) is for every `t > 0`; for `t < 1` the deterministic (9.63) `|m| ≤ Ct^{1/2}`
  is used, with `t^{1/2} ≤ 2 dimLog d (1 + t)` (for `d = 2`, `t ≤ 4 log(1 + t)` on `(0, 1]`), a deterministic bound being
  `O_σ` (`osBound_of_le_const`).
- Filled gap: the measurability in `a` of `m(t, y)`, from `IsGreenFamily.measurable_green`.

## Section 9.2: Lemma 9.14 for `d > 2` (`Ch09/Sec02/Lemma914Moment.lean`, `Lemma914Derivative.lean`, `Lemma914Bound.lean`, `GreenGradientVersion.lean`)

- `QSH.Lemma914.estimate_9_63_of`: (9.63) from Proposition E.1, deterministic, for every `t > 0`.
  The proof tests the equation for `P(·, y, ·)` against `χ_R(x)(x − y)_k` and lets `R → ∞`
  ((9.67) in integrated form, `moment_sub_eq_flux`); `∂ₜm·e_k = Λ u_k(t, y)` with `u_k` the
  solution (9.2) with the datum `Λ⁻¹ a(·)e_k` (`hasDerivAt_greenMoment`).
- `QSH.Lemma914.estimate_9_64_of`: (9.64) from Proposition E.1 and Theorem 9.1.
- `QSH.Lemma914.estimate_9_65_three_le`: (9.65) for `d ≥ 3`, from Proposition E.1, Theorem 9.1
  and Lemma A.4 (`osBound_integral_lemmaA4`); `lemma_9_14_three_le_of` collects the three
  estimates at a dimension `d ≥ 3`. Printed steps proved; inputs (Proposition E.1, Theorem 9.1)
  proved (`propositionE1_holds`, `theorem_9_1`). The case `d = 2` is not covered here (it needs Lemma 9.6, (9.3) and (4.7) with
  `log^{1/2}`).
- Filled gap: the book applies Theorem 9.1 to the datum `a(·)e`. Point values of a coefficient
  field are not `F(B₁(x))`-measurable, so the datum is taken at the Lebesgue points of `a`
  (`momentDatum`: the limit superior of smooth averages over shrinking balls). It is a version of
  `a(·)e` for every coefficient field, stationary, jointly measurable and locally measurable.
- Filled gap: Theorem 9.1 needs `∇_yP` jointly measurable in `(a, t, x, y)`, which
  `IsGreenFamily` does not provide. `GreenGradientVersion.gradYVersion` (limits of mollified
  difference quotients of `P`) is such a version; it equals every weak `y`-gradient almost
  everywhere, and `P` is again a parabolic Green function with it. The statements do not change.

## Section 9.2: Lemma 9.14 for `d = 2`, the estimate (9.69) and (9.65) (`Ch09/Sec02/Lemma914TwoDimIdentity.lean`, `Lemma914TwoDimLimit.lean`, `Lemma914TwoDimKernel.lean`, `Lemma914TwoDimAssembly.lean`)

- `QSH.Lemma914.estimate_identity_9_69`: pp. 374–375, `∫ u(t, y)P̄(s, x − y) dy =
  u(t + s, x) + O_σ(Ct^{−δ(2−σ)−1/2−d/4})` for `t ≥ 1`, as printed. For `t ≥ 2`
  (`estimate_identity_9_69_two_le`): the semigroup property of (9.2), Lemma 9.6 at `(t/2, t/2)` and
  `(t/2, s + t/2)` and Lemma A.4 in `y`. Filled gap: Lemma 9.6 at time `t/2` needs `t ≥ 2`; for
  `t ∈ [1, 2)` the error is bounded by (9.8) (`abs_err969_le`). Printed step proved; inputs
  (Proposition E.1, Theorem 9.1, Lemma 9.6) proved.
- `QSH.Lemma914.bound_9_69_finite`: p. 375, the finite-`T` form, split at `1` as
  printed, by `abs_le_pieces_9_69` (change of variables, (9.8) on `[0, 1]`),
  `aeOsBound_tail_9_69` (Theorem 9.1 and Lemma A.4 on `∫_{T+s}^{T+s'} u`) and
  `aeOsBound_err_9_69` (Lemma A.4 on the errors over `(1, T]`).
- `QSH.Lemma914.estimate_9_69_of`: (9.69) with `∫_{1+s'}^{1+s}` as printed, with `e = Λ⁻¹e_k`:
  the case `c = 1` of `estimate_9_69_smul_of` (from `bound_9_69_finite` along `T = n + 3` and (9.3)
  in the limit form `correctorRepresentation_9_3_statement`, named input, proved: `QSH.correctorRepresentation_9_3`). Inputs
  (Proposition E.1, Theorem 9.1, Lemma 9.6, (9.3)) proved. Status ((9.3)/(9.69)): printed route; (9.3) as a
  limit in probability (a difference of form): "sending T → ∞" along an a.s. convergent subsequence (in
  measure ⇒ a.s. subsequence, `TendstoInMeasure.comp`, `TendstoInMeasure.exists_seq_tendsto_ae`),
  O_σ by Fatou (`aeOsBound_abs_of_tendsto`); DEVIATIONS row "(9.3), used in (9.69)", difference of form.
- `QSH.Lemma914.estimate_9_69_smul_of`: (9.69) for `e = (cΛ⁻¹)e_k`, `0 < c ≤ 1` (`estimate_9_65_two_of` takes `c = 1/2`,
  so that `e ∈ B₁` for every `Λ ≥ 1`), `φ_e ∗ (P̄(s') − P̄(s)) − c∫_{1+s'}^{1+s} u = O_σ(C)`. Filled
  gap (as for `semigroupSolution_b23_eq`): the `u_e` of (9.3) is `c·momentSolution` by linearity of (9.2) in the
  datum (`semigroupSolution_b23_smul_eq`). Inputs (Proposition E.1, Theorem 9.1, Lemma 9.6, (9.3)) proved.
- `QSH.Lemma914.estimate_9_65_bounded_time`: filled gap: the step "|m(1, x)| ⩽ C" (p. 374;
  `|m(1, y)|` for `d > 2`) in the form `t ∈ [1, T₀]`, from (9.63), every `d`.
- Filled gaps: "sending `T → ∞`" in an `O_σ` bound is Fatou's lemma (`aeOsBound_abs_of_tendsto`;
  the fixed-scale case is `osBound_abs_of_tendsto`). The `u_e` of (9.3) with `e = Λ⁻¹e_k` agrees with
  `momentSolution` for `t > 0` (`semigroupSolution_b23_eq`). The identity for `t ∈ [1, 2)` by (9.8).
- `QSH.Lemma914.homogenizedHeatKernel_one_remark428_hyps` (`Ch09/Sec02/Lemma914TwoDimKernel.lean`):
  filled gap, not printed: `f = P̄(1, ·)` satisfies the hypotheses of Remark 4.28 in the form of
  erratum E-4.28-f: `IsSobolevFamily 2 f g` for the classical derivatives `g`, `∫ f = 1`, (A1)
  `∀ i, g [i] ∈ L¹` and (A2) `∫ |z| f(z) dz < ∞` (all from `|∂^l P̄(1, x)| ≤ c(1 + |x|²)P̄(1, x)`,
  `|l| ≤ 2`, and the Gaussian bounds); `homogenizedMatrix_heatKernel_one_remark428_hyps` for `ā`.
- `QSH.Lemma914.homogenizedHeatKernel_one_class_le` (`Ch09/Sec02/Lemma914TwoDimKernel.lean`):
  filled gap (D5-unif; p. 374 applies Remark 4.28 to `f = P̄(1, ·)`, which
  depends on the law through `ā`, with a constant independent of the law): `P̄_A(1, ·)` with its
  classical derivatives lies in the bounded class of (4.169),
  `‖f‖_{H²} + ‖∇f‖_{L¹} + ∫ |z||f| ≤ M(d, Λ)`, for every symmetric `A` with `1 ≤ A ≤ Λ`.
- `QSH.Lemma914.estimate_9_65_two_of` (`Ch09/Sec02/Lemma914TwoDimAssembly.lean`): (9.65) for `d = 2`,
  p. 374, from (9.69) at `s = 1`, `s' = t - 1` (`estimate_9_69_smul_of`, `e = (2Λ)⁻¹e_k`),
  Remark 4.28 at `f = P̄(1, ·)` (`comparison_of_remark428`, with `P̄(r², ·) = f_r`,
  `homogenizedHeatKernel_sq_eq`) and (4.7) at a general centre (`Lemma915.scale_centre_two`, from
  (4.147) in the form of `proposition_4_27_h427`). Filled gaps: Remark 4.28 uniformly in the law through the bounded
  class (D5-unif, `homogenizedHeatKernel_one_class_le`); `e = (2Λ)⁻¹e_k`; the display at
  `s = 1` only, with `|m(2, x)| ≤ C√2` by (9.63); `t ≤ 3` by (9.63); `Λ = 1` by the zero corrector
  (`QSH.zeroCorrectorOne`, `Ch09/Sec02/MeasurableCorrectorsProof.lean`); (4.7) below its printed
  range `r ∈ [2, ∞)` (p. 124; the print applies it at `r = √s' ≥ 1`):
  `Lemma915.scale_centre_two` goes from scale `1` to `2` by the argument of (4.148) with (4.2)
  (pp. 181–182, `aeOsBound_abs_heatAverage_sub_log`) and from `2` to `√(t - 1)` by (4.147),
  the filled gap marked in `Lemma915Two`'s route table. Printed step proved; inputs (4.147) (`proposition_4_27_h427`), Proposition E.1, Theorem 9.1, Lemma 9.6, (9.3), Remark 4.28 (all proved).
- `QSH.Lemma914.lemma_9_14_of`: `lemma_9_14_statement` from Proposition E.1
  (`propositionE1_statement`), Theorem 9.1 (`theorem_9_1_statement`), Lemma 9.6
  (`lemma_9_6_statement`), (9.3) (`correctorRepresentation_9_3_statement`), Remark 4.28
  (`remark_4_28_statement`) and (4.147) (`h427`, as in `lemma_9_15_of`); `d > 2` by
  `lemma_9_14_three_le_of`. Printed steps proved; every input proved ((4.147) by `proposition_4_27_h427`; supplied in `lemma_9_14_of_h427` (`Ch09/Sec02/Closure427Of.lean`; instantiated in `Ch09/Sec02/Closure427.lean`)).
- `QSH.Lemma914.lemma_9_14_of_inputs` (`Ch09/Sec02/Lemma914Inputs.lean`): `lemma_9_14_of` with
  Proposition E.1 (`propositionE1_holds`) and (9.3) (`QSH.correctorRepresentation_9_3`) supplied; inputs: Theorem 9.1,
  Lemma 9.6, Remark 4.28 and (4.147) (Theorem 9.1, Lemma 9.6 supplied in `lemma_9_14_of_open_inputs`, Remark 4.28 in `lemma_9_14_of_estimate_4_147`, (4.147) in `lemma_9_14_of_h427`). Status: composition, no step of the book.

## Section 9.2: Proposition E.1 supplied (`Ch09/Sec02/InputsSupplied.lean`)

- `QSH.theorem_9_12_of_open_inputs`: `theorem_9_12_of_inputs` with Proposition E.1 supplied and (9.66), (9.70) from
  Lemma 9.14 (`estimate_9_66_of_lemma_9_14`, `estimate_9_70_of_lemma_9_14`); inputs: (9.73), Lemmas 9.15, 9.14 ((9.73) and Lemma 9.14 supplied in `theorem_9_12_of_remaining_inputs`, Lemma 9.15 in `theorem_9_12_of_h427`).
  Status: composition, no step of the book.
- `QSH.corollary_9_13_three_le_of_inputs`: `corollary_9_13_of_three_le` with Proposition E.1 supplied; input:
  Theorem 9.12 (proved, `theorem_9_12`). Status: composition, no step of the book.
- `QSH.corollary_9_13_of_three_le` (`Ch09/Sec02/Corollary913Of.lean`): Corollary 9.13 for `d > 2` (stated for `3 ≤ d`,
  `corollary_9_13_three_le_statement`) from Theorem 9.12 and Proposition E.1, with `parabolicGreenFunction_unique`.
  The book prints no proof (p. 370, "In view of (8.49) and (8.50), Theorem 9.12 implies"). Library filled gap:
  `G − Ḡ = ∫_0^∞ (P − P̄) dt` by (E.7) and the Gaussian bound of `P̄`; `t ∈ (0, 1]` deterministic with
  `∫_0^∞ t^{-1/2-d/2} exp(−αr²/(4t)) dt ≤ Cr^{1−d}` (`gaussTime_integral`); `t > 1` by Theorem 9.12 and Lemma A.4
  (`osBound_setIntegral_Ioi_one`, from `osBound_integral_lemmaA4`); the two added by `osBound_add_quasi`;
  `α = 1/(2Λ)`. Printed step proved; input Theorem 9.12 (proved, `theorem_9_12`).
- `QSH.corollary_9_13_of_inputs`: `corollary_9_13_of` (both `d = 2` and `d > 2`) with Proposition E.1 supplied; input:
  Theorem 9.12 (supplied in `corollary_9_13`, `Ch09/Sec02/Closure427.lean`). Status: composition, no step of the book.
- `QSH.lemma_9_18_of_inputs`: `lemma_9_18_of_8_20` with Proposition E.1 supplied; inputs: Theorem 8.20 (proved, `theorem_8_20`;
  supplied in `lemma_9_18_of_open_inputs`), Lemma 9.15, (9.70) (supplied in `lemma_9_18_of_h427`). Status: composition, no step of the book.

## Corollary 9.13 for `d = 2` from Theorem 9.12 (`Ch09/Sec02/Corollary913Two*.lean`, 789 lines)

- `QSH.corollary_9_13_two_of_unique` (`Corollary913Two.lean`, 288 lines): the erratum C913-d2 form, bounding
  `G − Ḡ + c(y)` (`greenConstant2`). A.s. `G − Ḡ + c = ∫_0^∞ (P − P̄)(t, x, y) dt`
  (`ellipticGreenOf_sub_add_greenConstant2`, `Corollary913TwoConst.lean`, 159 lines); small times by (E.7) through
  `green_sub_homogenized_bounds`; `t ≥ 1` by Theorem 9.12 and Lemma A.4 through `osBound_setIntegral_Ioi_one` (both in
  `Corollary913Of.lean`, shared with `d > 2`) with weight `log^{1/2}(1 + s) s^{-3/2} exp(−α r²/4s)`, integrated by
  `logGaussTime_integral` (`Corollary913TwoTime.lean`, 211 lines); the homogenized integrand at the pole in
  `Corollary913TwoBar.lean` (131 lines). `corollary_9_13_of` joins both dimensions. Status: proved from Theorem 9.12
  and Proposition E.1 (both proved; supplied in `corollary_9_13`, `Ch09/Sec02/Closure427.lean`).

## Chapter 9 from (4.147) (`Ch09/Sec02/Closure427Of.lean`)

- `QSH.lemma_9_14_of_h427`, `QSH.estimate_9_70_of_h427`, `QSH.lemma_9_15_of_h427`, `QSH.lemma_9_17_of_h427`,
  `QSH.lemma_9_18_of_h427`, `QSH.lemma_9_19_of_h427`, `QSH.induction_9_73_of_h427`, `QSH.theorem_9_12_of_h427`,
  `QSH.corollary_9_13_of_h427`: each proves the `X_statement` from the single hypothesis `h427`, (4.147) of
  Proposition 4.27 in the form of `Lemma914.lemma_9_14_of_estimate_4_147`, by composing the `_of_` theorems of Section 9.2
  (Corollary 9.13 through `corollary_9_13_of_inputs`). Status: compositions, no step of the book. (4.147) is supplied by
  `proposition_4_27_h427`; the instantiations are in `Ch09/Sec02/Closure427.lean` (section "Chapter 9: (4.147) supplied",
  below).

## Chapter 9: Theorem 8.20 supplied (`Ch09/Sec02/Theorem820Supplied.lean`)

Theorem 8.20 is proved (`QSH.theorem_8_20`, `Ch08/Sec06/Theorem820Proved.lean`).
- `QSH.lemma_9_9`: `lemma_9_9_of theorem_8_20`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_6`: `lemma_9_6_of_inputs theorem_8_20`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_5`: `lemma_9_5_of_inputs lemma_9_6`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_10`: `lemma_9_10_of_inputs lemma_9_9`. Status: proved (composition, no step of the book).
- `QSH.theorem_9_1`: `theorem_9_1_of_inputs lemma_9_6 lemma_9_9`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_18_of_open_inputs`: `lemma_9_18_of_inputs theorem_8_20`; inputs: Lemma 9.15, (9.70) (supplied in `lemma_9_18_of_h427`). Status:
  composition, no step of the book.
- `QSH.Lemma914.lemma_9_14_of_open_inputs`: `lemma_9_14_of_inputs theorem_9_1 lemma_9_6`; inputs: Remark 4.28, (4.147) (Remark 4.28 supplied in `lemma_9_14_of_estimate_4_147`, Remark428Supplied; (4.147) in `lemma_9_14_of_h427`).
  Status: composition, no step of the book.
- `QSH.Lemma919.lemma_9_19_of_proved_inputs`: `lemma_9_19_of_open_inputs theorem_9_1 lemma_9_6`; inputs: Remark 4.28,
  (9.84), (4.147) ((9.84) supplied in `lemma_9_19_of_remaining_inputs`, Remark 4.28 in `lemma_9_19_of_estimate_4_147`, (4.147) in `lemma_9_19_of_h427`). Status: composition, no step of the book.
- `QSH.Lemma919.lemma_9_19_of_remaining_inputs` (`Ch09/Sec02/DuhamelTwoScale.lean`):
  `lemma_9_19_of_proved_inputs` with (9.84) supplied (`duhamelTwoScale`); inputs: Remark 4.28, (4.147) (Remark 4.28 supplied in `lemma_9_19_of_estimate_4_147`, (4.147) in `lemma_9_19_of_h427`). Status:
  composition, no step of the book.

## Section 9.2: the Duhamel identity (9.84) (`Ch09/Sec02/Duhamel*.lean`)

The proof of (9.84) (`duhamelTwoScale_statement`; behind (9.74), pp. 376–377).
Filled gap (the print says only "by an integration by parts", p. 382, and calls the interval near t′ = t+s
"tricky"): d/dt′ of ∫W(t′)P(t+s−t′, x, ·) by the general pairing and Riemann sums on [t, t₂], the terminal limit by
the approximate identity (continuity of the φ_k), and integrability up to t+s by the ζ-split and the energy identity for ζu_k²,
in place of De Giorgi + Caccioppoli.
- `DuhamelWeights.lean` (D1): Gaussian-weighted `L²` bound of `∇_yP` (`exists_lintegral_gaussWeight_gradY_le`), from
  Proposition E.1 and the ball bounds of the gradient. Status: filled gap.
- `DuhamelPairing.lean`, `DuhamelClass.lean` (D2): the pairing `∫ W(t′) P(T − t′)` for the class (weak form of
  `∇ · a∇W`, the potentials `ClassPotentials`). Status: filled gap.
- `DuhamelRiemann.lean` (D3): `class_green_sub_eq_integral`, the identity on `[t₁, t₂]`, `t₂ < T`, by a Riemann-sum
  argument in time on the diagonal. Status: filled gap.
- `DuhamelTerminal.lean` (D4): `tendsto_class_green_terminal`, `∫ W(r) P(T − r, x, ·) → W(T, x)` as `r → T⁻` (the
  potentials continuous). Status: filled gap.
- `DuhamelInputs.lean` (D6): the correctors are a.s. admissible potentials; `∇_yP` replaced by its measurable version
  `gradYVersion` in the integrand. Status: filled gap.
- `DuhamelEnergy.lean`, `DuhamelSingular.lean` (D5): integrability of the time integrand up to `t′ = T`
  (`intervalIntegrable_duhamel_integrand`): near-terminal integrability by the energy identity for `ζu_k²`,
  in place of De Giorgi + Caccioppoli; ζ-split (a), (b) and the corrector test (iii) against `χ_R B_k P`, `R → ∞`.
  Status: filled gap.
- `DuhamelTwoScale.lean` (D7): `duhamelTwoScale : duhamelTwoScale_statement`, the identity on `[t, t₂]` (D3) and the
  limit `t₂ → T` (D4 and the continuity of the primitive of the integrable integrand, D5); Proposition E.1 by
  `propositionE1_holds`. Status: proved, filled gap.
- `Duhamel974.lean` (D8): `duhamel_9_74 : duhamel_9_74_statement`. Filled gap: (9.74) (pp. 376–377) is (9.84)
  for `W = K` (`Lemma919.duhamel_kernel` with `duhamelTwoScale`; `ā` symmetric and bounded, `m(·, y)` differentiable
  with `∂ₜm` bounded by (9.63), `Lemma914.estimate_9_63_of`) and the semigroup property
  (`Lemma918Bridges.green_semigroup_integrable`); `K(t, ·, y)P(s, x, ·)` integrable by the class bound and the Gaussian
  bound. Status: proved, filled gap through (9.84); D8 itself a composition.
- `QSH.induction_9_73_of_remaining_inputs`: `induction_9_73_of_lemma_9_15 duhamel_9_74` with Lemmas 9.18, 9.19 supplied
  (`lemma_9_18_of_open_inputs`, (9.70) from `Lemma914.lemma_9_14_of_open_inputs`; `lemma_9_19_of_remaining_inputs`);
  inputs: Lemma 9.15, Remark 4.28, (4.147) (Remark 4.28 supplied in Remark428Supplied, below; Lemma 9.15 and (4.147) in `induction_9_73_of_h427`). Status: composition, no step of the book.
- `QSH.theorem_9_12_of_remaining_inputs`: `theorem_9_12_of_open_inputs` with (9.73) and Lemma 9.14 supplied;
  inputs: Lemma 9.15, Remark 4.28, (4.147) (Remark 4.28 supplied in Remark428Supplied, below; Lemma 9.15 and (4.147) in `theorem_9_12_of_h427`). Status: composition, no step of the book.

## Chapter 9: Remark 4.28 supplied (`Ch09/Sec02/Remark428Supplied.lean`)

Remark 4.28 (`remark_4_28_statement`) is proved (`QSH.remark_4_28`, `Ch04/Sec06/Remark428.lean`; statement
erratum E-4.28-f and the filled gaps recorded with it).
- `QSH.Lemma914.lemma_9_14_of_estimate_4_147`: `lemma_9_14_of_open_inputs remark_4_28`; input: (4.147) (supplied in `lemma_9_14_of_h427`, below). Status:
  composition, no step of the book.
- `QSH.Lemma919.lemma_9_19_of_estimate_4_147`: `lemma_9_19_of_remaining_inputs remark_4_28`; input: (4.147) (supplied in `lemma_9_19_of_h427`, below).
  Status: composition, no step of the book.
- `QSH.induction_9_73_of_lemma_9_15_and_estimate_4_147`: `induction_9_73_of_remaining_inputs` with Remark 4.28 supplied
  (`remark_4_28`); inputs: Lemma 9.15, (4.147) (supplied in `induction_9_73_of_h427`, below). Status: composition, no step of the book.
- `QSH.theorem_9_12_of_lemma_9_15_and_estimate_4_147`: `theorem_9_12_of_remaining_inputs` with Remark 4.28 supplied
  (`remark_4_28`); inputs: Lemma 9.15, (4.147) (supplied in `theorem_9_12_of_h427`, below). Status: composition, no step of the book.

## Chapter 9: (4.147) supplied (`Ch09/Sec02/Closure427.lean`)

In dimension two, `QSH.proposition_4_27_h427` in `Ch04/Sec06/Proposition427.lean` supplies (4.147).
The proof uses the corrections E-4.27-S6, E-4.156 and E-4.154-scale from Proposition 4.27.
Its type agrees with the input `h427` of `Lemma914.lemma_9_14_of_estimate_4_147` for every
`Λ > 1` and `s ∈ (0, 2)`, with the constant chosen before the law. Each theorem below without
the suffix `_of_h427` applies the corresponding composition to `proposition_4_27_h427`.
Theorem 8.20 uses the printed proof of (6.13) and the flux-corrector family described in
the DEVIATIONS entry “Lemma 3.17, (3.85)-(3.86) as used downstream”.

- `QSH.lemma_9_14_of_h427`, `QSH.lemma_9_14`: `Lemma914.lemma_9_14_of_estimate_4_147 h427`. Status: proved (composition, no step of the book).
- `QSH.estimate_9_70_of_h427`, `QSH.estimate_9_70`: `estimate_9_70_of_lemma_9_14 (lemma_9_14_of_h427 h427)`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_15_of_h427`, `QSH.lemma_9_15`: `Lemma915.lemma_9_15_of (estimate_9_70_of_h427 h427) h427`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_17_of_h427`, `QSH.lemma_9_17`: `lemma_9_17_of (lemma_9_15_of_h427 h427)`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_18_of_h427`, `QSH.lemma_9_18`: `lemma_9_18_of_open_inputs (lemma_9_15_of_h427 h427) (estimate_9_70_of_h427 h427)`. Status: proved (composition, no step of the book).
- `QSH.lemma_9_19_of_h427`, `QSH.lemma_9_19`: `Lemma919.lemma_9_19_of_estimate_4_147 h427`. Status: proved (composition, no step of the book).
- `QSH.induction_9_73_of_h427`, `QSH.induction_9_73`: `induction_9_73_of_lemma_9_15_and_estimate_4_147 (lemma_9_15_of_h427 h427) h427`. Status: proved (composition, no step of the book).
- `QSH.theorem_9_12_of_h427`, `QSH.theorem_9_12`: `theorem_9_12_of_lemma_9_15_and_estimate_4_147 (lemma_9_15_of_h427 h427) h427`. Status: proved (composition, no step of the book).
- `QSH.corollary_9_13_of_h427`, `QSH.corollary_9_13`: `corollary_9_13_of_inputs (theorem_9_12_of_h427 h427)`; `corollary_9_13` is `corollary_9_13_of_h427 proposition_4_27_h427`. Status: proved (as corrected by erratum C913-d2)
  (composition, no step of the book).

## Appendix E: Lemma E.6 (`AppE/ReverseHolderImprovement.lean`)

- `QSH.lemma_E_6`: for `0 < p < q < r ≤ ∞` (exponents in `ℝ≥0∞`) and `A, a > 0` there is
  `C : ℝ≥0`, chosen before the dimension, the measure and the function, such that for every measure
  `μ` on `Vec n`, Borel `U`, Borel `S σ ⊆ U` (`σ ∈ (0, 1]`) and `f` in `L^p(U; μ) ∩ L^r(U; μ)` with
  (E.18) for all `1/2 ≤ σ' < σ ≤ 1`, `‖f‖_{L^r(S (2/3); μ)} ≤ C ‖f‖_{L^p(U; μ)}`. The conclusion is
  on `⅔U`, as printed (the display fraction is `2/3` in both the book and arXiv v2); Lemma C.6 gives
  the bound at `1/2` and is applied to `t ↦ ρ((2t + 1)/3)`, which carries `[1/2, 1)` onto
  `[2/3, 1)`.
- `QSH.reverseHolder_improvement` is the same statement on any measurable space; it does not use the
  measurability of `U` and of the sets `S σ`.
- Status: departure from the printed proof, erratum E.6-Young (`DEVIATIONS.md`): the printed Young step (p. 504)
  has the power `1/(1-h)` twice; the proof uses `1/h` and Lemma C.6 with exponent `a/h`.
- Proof: the book's, except for that power. Hölder's inequality `‖f‖_q ≤ ‖f‖_p^h ‖f‖_r^{1-h}` for
  `1/q = h/p + (1 - h)/r` is `eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` (Mathlib's generalized
  Hölder inequality for `‖f‖^h · ‖f‖^{1-h}`), and Young's inequality is the weighted
  arithmetic-geometric mean inequality (`mul_rpow_mul_rpow_le_half_add`), with the constant
  `h (2(1 - h))^{(1-h)/h} A^{1/h}` and exponent `a/h`.

## Appendix E: statements of Propositions E.1, E.3 and Lemmas E.5, E.7, E.8 (`AppE/Statements.lean`)

- The parabolic Green function is the predicate `QSH.IsParabolicGreenFunction a P DxP DyP`: `P` continuous and
  nonnegative on `(0, ∞) × ℝ^d × ℝ^d`; (E.1) and (E.2) as weak solutions in `H¹_par` on every bounded cylinder
  `B_R × [t₀, t₁]`, `0 < t₀` (`IsHalfSpaceParabolicSolution`), with initial value `δ_y` (resp. `δ_x`) as the limit
  `t → 0` against continuous functions of compact support (`HasInitialDirac`); (E.3); (E.4). The book's definite
  article is the library statement `parabolicGreenFunction_unique_statement` (not a numbered result).
- `propositionE3_statement`: `U` a bounded Lipschitz domain, as in (8.2), which defines `H¹_par(I × U)` for bounded
  `U`; `C(U, d, Λ)` is chosen before the interval `I`. Erratum E3-r: `r` ranges over
  `(0, diam U ∧ |I|^{1/2}]` (Euclidean diameter, `|I| = t₁ − t₀`), since the printed "every r > 0" fails for large `r`
  (`u = ψ = x₁`, `a = Id`). The ball case used by Lemma E.8 is `propositionE3_balls_statement`
  (`AppE/PropositionE3Balls.lean`, a named hypothesis, proved: `propositionE3_balls_holds`, `AppE/LemmaE8Holds.lean`): `C(d, Λ)` for every ball `B_R(y)`, `ψ` smooth and vanishing near
  the lateral boundary, the Hölder seminorm of `ψ` scaled by `R^β`, and `r ≤ 2R ∧ |I|^{1/2}`.
- Status: statement erratum E3-gamma (DEVIATIONS.md): in
  `propositionE3_statement` the exponent is `γ(U, d, Λ)`, chosen after `U` (the book: `γ(d, Λ)`), since in `d ≥ 3` a
  uniform exponent fails for Lipschitz domains (thin-cone complement). The ball case keeps one `γ` for every ball,
  `γ := γ(B₁)` (`E3Balls.balls_of_E3_pos`).
- `QSH.propositionE3_holds : propositionE3_statement d Λ` (`AppE/PropositionE3Holds.lean`). Proposition E.3,
  p. 501 (the printed proof is one sentence: "the parabolic De Giorgi-Nash-Moser
  theory"). Status: FILLED GAP (no printed steps; no departure from the printed proof; errata E3-r, E3-gamma on the statement). Route:
  `propositionE3_of` (`AppE/PropositionE3Of.lean`, oscillation decay from the weak Harnack inequality for the
  truncations, exterior density and the local `L^∞` bound) with `propositionE3Inputs_holds`: the exterior density of
  `U × (t₀, t₁)` (`exteriorDensity_of_isLipschitzDomain`, `AppE/PropositionE3Inputs.lean`); the De Giorgi `L^∞` bound
  through the Caccioppoli chain up to `∂U` and `t₀` (`localLinftyBound_holds`; `PropositionE3Lattice`, `LayerPoincare`,
  `PropositionE3DeGiorgi`, `Extension`, `Caccioppoli`, `Energy`, `Trace`, `Initial`, `Linfty`); the weak Harnack
  inequality of the library applied to `M - k - 1_Ω (u - k)₊`, a weak supersolution on cylinders crossing `∂U`
  (`PropositionE3Truncation`, `TruncationPar`, `Subsolution`, `TruncHarnack`) and `t₀` (`PropositionE3TruncInitial`:
  the slices of `(u - k)₊` vanish at `t₀`, a time cutoff after `t₀`), with `ψ ≤ k` at the top time by continuity
  (`E3.truncationWeakHarnack_holds`).
- `greenHolderGain_statement` (`AppE/GreenHolderGainStatement.lean`, named input; proved: `E8.greenHolderGain_of_E3 (propositionE3_balls_holds d Λ)`, supplied in `lemma_9_3`):
  a library statement, not a numbered result of the book. The interior Hölder gain of the parabolic Green function,
  `osc_{Q_ρ(s, y)} P(·, x, ·) ⩽ C (ρ/√s)^γ s^{-d/2} exp(−α|x − y|²/(4s))` for `ρ ∈ (0, √s/2]`, `γ(d, Λ)` before `α`,
  `C(α, d, Λ)` before `a` (the interior part of Proposition E.3 for `P(·, x, ·)` with (E.7)); used by row 9.16-t2
  (Lemma 9.3, Step 1, `s ∈ (t/2, t)`).
- `E8.greenHolderGain_of` (`AppE/GreenHolderGainOf.lean`, `AppE/GreenHolderGainApprox.lean`): `greenHolderGain_statement` from
  `propositionE3_balls_statement` and `cauchyDirichletBall_existence_statement`; `E8.greenHolderGain_of_E3` from
  the first alone (the second is `CauchyDirichlet.cauchyDirichletBall_existence`). Status: filled gap (the inequality
  is not printed), with the book's tool (p. 508, "by Lemma E.4 and Proposition E.3 ... uniformly bounded",
  on interior cylinders where `ψ = 0`): Proposition E.3 on balls for the approximants `u_δ` of Lemma E.8 at the pole `0`
  with the datum cut off in time (`uDelta_osc_le`), passed to the locally uniform limit `u` (`limit_osc_le`,
  `limit_gain`); `P(t, 0, x) = u(x, t)` by the duality (E.3) of two columns (p. 510,
  `IsGreenColumn.symm`); the supremum of `|u|` on `Q_{√s/2}(s, y)` by (E.30) at `α' = (α + Λ⁻¹)/2` and the shift of
  the Gaussian centre (`gauss_shift`); the pole `x` by translation of the field. No printed step changed; input
  `propositionE3_balls_statement`, proved (`propositionE3_balls_holds`).
- `isHalfSpaceParabolicSolution_of_classical` (`AppE/ClassicalParabolicSolution.lean`, library adapter with no printed
  proof): for a coefficient field equal to a constant `A` and `W` `C²` on `ℝ^d × (0, ∞)` with `∂ₜW = ∇·(A∇W)` pointwise,
  `IsHalfSpaceParabolicSolution a W (∇W)`; `parH1OfContDiffOnSet` (H¹_par on `B_R × I` for any measurable `I`), the weak
  identity by integration by parts (`integral_weakIntegrand_eq_zero_of_classical`). Used by `heatKernelIsGreen`.
- `QSH.E3Balls.propositionE3_balls_of_propositionE3 : propositionE3_statement d Λ → propositionE3_balls_statement d Λ`
  (library; Proposition E.3 has no printed proof): printed step proved; input `propositionE3_statement` proved (`propositionE3_holds`; composition `propositionE3_balls_holds`). For `d ⩾ 1` the parabolic scaling
  `(t, x) ↦ (R²t, y + Rx)` from `B₁` (`balls_of_E3_pos`); for `d = 0` directly (`balls_zero`).
- `QSH.greenBounds_of_propositionE1` (`AppE/GreenBoundsOfE1.lean`, library): printed step proved; input `propositionE1_statement` proved (`propositionE1_holds`). From
  `propositionE1_statement`, every parabolic Green function `G` of the field satisfies (E.7) and (E.8): `G = P` at every
  `t > 0` by `parabolicGreenFunction_unique`, and the spatial gradients agree almost everywhere on every bounded cylinder
  `B_R × [ε, T]` by the uniqueness of weak gradients (`ae_eq_grad_of_isHalfSpaceParabolicSolution`). (E.9) is not
  transferred (it needs the joint measurability of `DxG`).
- `QSH.CauchyDirichlet.lintegral_sq_le_initial` (`AppE/CauchyDirichletEnergy.lean`, library, for the existence input of
  Lemma E.8, Step 1, p. 508): the `L²` energy bound `∫_{B_R} u(·, t)² ≤ ∫_{B_R} u(·, 0)²` for a solution on
  `(0, T) × B_R` whose slices lie in `H¹₀(B_R)` for almost every time, from `lintegral_F_le_initial` (convex profiles `F`)
  with the quadratic profiles `F_M(s) = 2M(√(M² + s²) − M)`.
- `QSH.cauchyDirichletBall_existence_statement` (`AppE/CauchyDirichletBallStatement.lean`, library statement behind (E.34),
  p. 508; `1 ≤ d` assumed: at `d = 0` the `L²` membership on `[0, ∞)` forces `u = 0`), proved by
  `QSH.CauchyDirichlet.cauchyDirichletBall_existence` (`AppE/CauchyDirichletBall.lean`): Lions' construction on the tests of
  the ball (`AppE/CauchyDirichletMollified.lean`, `…MollifiedData.lean`, `…LocalBound.lean`, `…Representative.lean`,
  `…Assembly.lean`, `…Trace.lean`), the dissipation `2∫∫ a∇u·∇u ≤ ∫ u(·,0)²` (`integral_flux_grad_le_initial`,
  `…Dissipation.lean`), uniqueness (`ballSolution_unique`, `…Uniqueness.lean`), solutions on `[0, n + 1]` glued by `⌊t⌋₊`
  with the Poincaré inequality on the `H¹₀(B_R)` slices (`E7.poincare_H01_ball`). Library, no erratum, no deviation. The
  same chain with a flux or source term (`exists_domain_parH1_solution_of_flux`, `…Assembly.lean`;
  `exists_domain_parH1_solution_source(_initial)`, `…Source.lean`) is in the library, with no book step.
- Compactness inputs of the limit `δ → 0` in Lemma E.8 (p. 508; library filled gap, statements in
  `AppE/LemmaE8Interfaces.lean`): `localArzelaAscoli` (`AppE/LocalArzelaAscoliInterface.lean`, `AppE/LocalArzelaAscoli.lean`:
  Mathlib's Arzelà–Ascoli in the uniformity on the compacts of an open set with a compact exhaustion);
  `exists_subseq_weakly_tendsto_L2` (`AppE/WeakL2Compactness.lean`: sequential Banach–Alaoglu and Riesz);
  `weakL2Compactness` (`AppE/WeakL2CompactnessInterface.lean`, `…Glue.lean`, `…Slices.lean`, `…Assembly.lean`: weak `L²`
  limits of the gradients on cylinders identified as the weak gradient of the limit, glued over `B_{n+1} × [1/(n+2), n+2]`,
  slice gradients for a.e. `t > 0`, the equation in the limit by symmetry of `a` and `|a_ij| ≤ Λ`, energy below the
  `liminf`); `weakGradient_limit` (`AppE/WeakGradientLimit.lean`: from a.e. `t` to every `t`). The book's "and hence"
  (p. 508) is this chain. Consumer: `lemma_E_8_of`.
- `lemmaE5_statement`, `lemmaE7_statement`: the carriers `(-εr², 0]` and `[0, ∞)` include the end time, so that
  `u(0, ·)` is the weakly continuous representative.
- `lemmaE8_statement`: the memberships `u ∈ H¹_par((ε², ∞) × ℝ^d) ∩ H¹_par((0, ∞) × (ℝ^d \ B_ε(y)))` of (E.28) are read
  locally (on every `B_R(y) × [t₀, t₁]`, `ε² < t₀`, and every `(B_R(y) \ B̄_ε(y)) × (0, t₁]`), since (8.2) defines
  `H¹_par(I × U)` only for bounded `U`; the global reading fails for `d ≤ 2` (`‖Φ(t)‖²_{L²} = (8πt)^{-d/2}`).
- Difference of form: Lemma E.8 for `d = 0` is the separate case `QSH.lemma_E_8_zero` (`AppE/LemmaE8Zero.lean`): `u = 1`, `∇u = 0`,
  (E.28)-(E.33) by direct computation with `β = 1/2`, `C = 1` (filled gap). The print (statement pp. 507–508, proof
  pp. 508–509) works in `ℝ^d`, `d ≥ 1`; at `d = 0` every `Λ` is allowed.
- Lemma E.8 at the pole `0`, `d ⩾ 1` (`AppE/LemmaE8Assembly.lean`, `E8.exists_limit_with_column`): the limit of Step 1
  with every clause of `lemmaE8_statement`; (E.28) `limit_E28` (`LemmaE8Far.lean`), (E.31) `E31_every`
  (`LemmaE8E31.lean`; Step 3, pp. 508–509, one ball for `r < √t/8`, the covering above). Status: FILLED GAP
  (book silent): the gradient at every `t > 0` (`exists_slice_grad`, `exists_regrad`), see
  DEVIATIONS.md.
- Lemma E.8, Step 1, "by Proposition E.3, u_δ is continuous on [0, ∞) × ℝ^d" (p. 508),
  `E8.uDelta_continuous` (`AppE/LemmaE8Of.lean`): the continuous representative `HolderRep.holderRep u_δ` on
  `(0, ∞) × B_{1/δ}` only; every later step uses the interior. Status: filled gap (DEVIATIONS.md).
- Lemma E.8, Step 1, "by Lemma E.4 and Proposition E.3 … uniformly bounded in δ" (p. 508),
  `AppE/LemmaE8Bounds.lean`, `AppE/LemmaE8Region.lean`, `AppE/LemmaE8Far.lean`: Lemma E.4 is not needed; the energy
  bound uniform in `δ` is the first term of (E.35) (`uDelta_energy_le`, `uDelta_energy_le_far`), the sup and Hölder
  bounds come from Proposition E.3 (`uDelta_E3_bound`, `uDelta_E3_bound_far`). Same route with one cited lemma unused.
- Lemma E.8, Step 2, (E.30) (p. 508), `E8.uDelta_E30`, `E8.E30_limit` (`AppE/LemmaE8Step2.lean`). Status:
  difference of form (forced by propositionE3_balls_statement: smooth data supported in the ball), not an erratum. The print applies the interior L∞–L² estimate of E.3 to the
  limit `u` (ψ = cutoff·u); the Lean ball form admits only smooth data supported in the ball, so the same estimate is
  applied to `u_δ` (data vanishing on `Q_2r`), uniformly in `δ² ≤ ηt`, and passed to the pointwise limit.
- Lemma E.8, Step 4, (E.29) (p. 509), `AppE/LemmaE8Mass.lean`, `AppE/LemmaE8MassLimit.lean`
  (`uDelta_mass_identity`, `uDelta_mass_le`, `limit_mass_cutoff`, `limit_mass`): the test with `ζ_R²`. Status: filled
  gap: the book's interchange of the limit `δ → 0` with the test at `R = 1/δ`; here `R` is fixed while `δ → 0`, then
  `R → ∞`, and the flux is bounded by (E.35).
- Lemma E.8, small filled gaps, each marked in its docstring: `uDelta_bounds` (the library maximum principle assumes `1 ⩽ Λ`,
  which holds for every coefficient field when `d ⩾ 1`); `uDelta_E35` (Lemma E.7 for `δ ⩽ δ₀(d, Λ)`, the book's
  `δ ∈ (0, ½]`); `hasInitialDirac_of_gaussian` (`AppE/GaussianDirac.lean`: the initial value `δ_y` of (E.27) from (E.29)
  and (E.30), against continuous compactly supported tests; not proved separately in the print);
  `tendsto_integral_mul_of_gaussian` (`AppE/GaussianDirac.lean`: Step 5, the layer cake in discrete form over dyadic
  shells; (E.32) is not used since `f ∈ L¹`); the library `HolderRepresentative` (`AppE/HolderRepresentative.lean`: the
  continuous representative of a function with finite essential parabolic Hölder seminorm, by averages on cubes).
- Lemma E.8 at the pole `y` (`AppE/LemmaE8Pole.lean`): `E8.lemma_E_8_pos` (`d ⩾ 1`) applies
  `E8.exists_limit_with_column` to the translated field `T_y a = a(y + ·)` (0.9) and shifts the limit by `y`
  (the printed proof is written at a general pole, p. 508; every clause is translation invariant:
  `isHalfSpaceParabolicSolution_translate`, `hasInitialDirac_translate`, `parH1SpaceShift`, `normalizedLqNorm_translate`,
  `parabolicHolderNorm_translate_le`, `setAverage_translate`). Same route, no deviation.
  `E8.lemma_E_8_of`: `lemmaE8_statement d Λ` from `cauchyDirichletBall_existence_statement d Λ` and
  `propositionE3_balls_statement d Λ` (`d = 0`: `lemma_E_8_zero`). `E8.lemma_E_8_of_E3`: the same with
  `CauchyDirichlet.cauchyDirichletBall_existence`; Lemma E.8 holds unconditionally:
  `lemma_E_8_holds` (`AppE/LemmaE8Holds.lean`), from `propositionE3_holds`. Axioms: [propext, Classical.choice, Quot.sound].

## Appendix E: Proposition E.1 from Lemma E.8 (`AppE/GreenColumn.lean`, `AppE/PropositionE1{Columns,Green,Gradient,Pole*,Of}.lean`)

- `propositionE1_of : (∀ d Λ, lemmaE8_statement d Λ) → propositionE1_statement d Λ` (`AppE/PropositionE1Of.lean`),
  the proof of Proposition E.1 (pp. 509–510). Printed step proved; input `lemmaE8_statement` proved by
  `lemma_E_8_holds` (`AppE/LemmaE8Holds.lean`). Proposition E.1 for every `d, Λ`: `propositionE1_holds`
  (`AppE/PropositionE1Holds.lean`), the composition of the two. Axioms:
  [propext, Classical.choice, Quot.sound]. Constant `propositionE1Const d Λ C (K₁ K₂)`: `C(α)` for (E.7), `C(α')`,
  `α' = (α + Λ⁻¹)/2`, for (E.8)-(E.9), `K₁`, `K₂` the constants of the two applications of Lemma E.4. `d = 0` inside (no
  separate case).
- Step 1, same route:
  - `P(t, x, y) := u_y(x, t)` (p. 510): `PropositionE1.green`.
  - the duality (p. 510): `IsGreenColumn.symm` by `PDE.cauchyDuality` for two columns, the two limits along one
    `ε`; (E.3) `green_symm`.
  - "(E.2) is valid, and (E.3) and (E.4) follow by Lemma E.8" (p. 510): `isParabolicGreenFunction_green`.
- Step 2 (p. 510):
  - (E.7) = (E.30): `abs_green_le`. Same.
  - (E.8): `gradY_cylinder_le`. Filled gap: the averaging over the centres of the balls `B_{r/2}(c)` and the shift
    of the Gaussian centre.
  - (E.11): `tendsto_integral_green_mul`. Filled gap: (E.33) is for `f ∈ L¹`, (E.11) for `f ∈ L¹_loc`.
  - (E.9): `gradYX` (`∇_y∇ₓP`), `ae_hasWeakGradient_gradYX` (the `D2` clause), `gradYX_cylinder_le` (the bound). Status:
    printed route, filled gap. "wᵢ := ∂_{yᵢ}P(·, ·, y) still solves": the print differentiates the equation in
    the pole without argument (p. 510); here Lemma E.4 is applied to the difference quotients `wᵢʰ`
    (`poleQuot`, `isHalfSpaceParabolicSolution_poleQuot`), which solve exactly, on the printed cylinders
    (`lintegral_poleQuotGrad_le`), and the inequality (integrated over the pole, the form used for (E.9)) passes to the
    limit `h → 0` by weak compactness and lower semicontinuity (`exists_weakLimit_poleQuotGrad`, `exists_poleLimit`).
    The weak-limit identification: tests `φ(z) ψ(x, s)` (`integral_poleQuotGrad_mul`,
    `integral_differenceQuotient_green_mul`, `integral_green_mul_deriv`), then the slices for a countable family of
    tests in `z` (`ae_hasWeakGradient_of_forall_test`, `setIntegral_identity_of_dense`), the balls `B_N` glued
    (`hasWeakGradient_univ_repGrad`). "By (E.3) ... applying E.4 once more, after integrating in y": Lemma E.4 for
    `(x, s) ↦ P(s, x, z)` (`isHalfSpaceParabolicSolution_green_fst`, `lintegral_gradX_le_E4`). Radius bookkeeping:
    `B_r ⊂ B_{3r/2} ⊂ B_{2r}`, `(t - r², t) ⊂ (t - 3r²/2, t) ⊂ (t - 2r², t)`, then (E.7) for
    `s ∈ (t/2, t)` with the shift of the Gaussian centre (`green_sq_le`). No DEVIATIONS row.
- Filled gaps (no DEVIATIONS rows):
  - `H¹_par` on `ℝ^d × [ε, T]` ("since u, v ∈ H¹_par((t₁, t₂) × ℝ^d)", p. 510) rebuilt by Lemma E.4:
    `IsGreenColumn.columnParH1`, `IsGreenColumn.isCauchySolution`.
  - the continuity of `P` in `(t, x, y)` (p. 500) by the semigroup property and (E.30): `continuousOn_green`.
  - a jointly measurable gradient representative (Lemma E.8 gives one gradient per pole): `repGrad`,
    `isHalfSpaceParabolicSolution_congr`.
- Library helpers: `IsGreenColumn` (structure); `IsGreenColumn.semigroup` / `green_add` (the semigroup property of
  p. 500, stated in the book without proof, proved here from the duality); `repGrad`. Library alternative for
  (E.9), NOT the printed route and not used by `propositionE1_of`: `D2`, `D2_cylinder_le`
  (`AppE/PropositionE1Mixed.lean`), `ae_hasWeakGradient_D2` (`AppE/PropositionE1MixedGradient.lean`), by the
  semigroup representation `∇_y∇ₓP(t) = ∫ ∇ₓP(t/2) ⊗ ∇_yP(t/2)`.

## Appendix E: Lemma E.4 (`AppE/EnergyEstimate.lean`, `AppE/LemmaE4.lean`)

- **Lemma E.4, (E.13)** (p. 502), `QSH.lemma_E_4`. The statement is the book's, in
  integrated form between almost every two times `s ≤ t` (a full-measure set `T ⊆ (t₁, t₂)`), with
  `Λ/(1-ε)`; "`uψ = 0` on `(t₁, t₂) × ∂B_r`" reads as: for a.e. `t` the slice `uψ(·, t)` is in
  `H¹₀(B_r)` with gradient `ψ∇u + u∇ψ`; `ψ` is smooth on an open set containing `B̄_r × (t₁, t₂)`. This
  statement is `QSH.lemma_E_4_closedBall`; `QSH.lemma_E_4` is the open-cylinder form below.
- Reading `ε ∈ (0, ½]` (p. 502): the wider reading is taken (the printed proof, Young with `1/(1-ε)`,
  works at `ε = ½`).
- Route (the book's): testing with `uψ²` (E.14) is the energy identity `fluxEnergyIdentity` for the
  cutoff `θ ζ_δ ψ` (time cutoff `EnergyE4.exists_timeCutoff`); Young's inequality with `ε` and (0.6)
  is `EnergyE4.young_flux_lower`; the integration over `B_r` with `uψ = 0` on `∂B_r` is the limit
  `δ → 0`.
- Filled gap (the book computes "formally"): the cutoffs `θ ζ_δ`; the cross
  term `-2ζ_δψ²u ∇ζ_δ·a∇u` bounded by a second Young split with `κ > 0` (`EnergyE4.neg_cross_le`),
  `≤ Λκ² ζ_δ²ψ²|∇u|² + Λ/κ² (uψ)²|∇ζ_δ|²`; the limit `δ → 0` of the second part by the
  boundary-layer bound (`EnergyE4.tendsto_integral_sq_mul_layer`, from the Hardy-type bound
  `EnergyE4.hardy_test`, used only there); then `κ → 0`. No erratum, no deviation.
- The integrated form between almost every two times and the reading of "`uψ = 0` on `(t₁, t₂) × ∂B_r`" are readings;
  the class of `ψ` in `lemma_E_4_closedBall` (smooth on an open set containing `B̄_r × (t₁, t₂)`, the print has `C^∞` of
  the open cylinder) is a restriction that covers every use of Lemma E.4 in the book. The open-cylinder form below has
  no such restriction.
- Open-cylinder form: `lemma_E_4 : lemma_E_4_statement d Λ` takes ψ `C^∞` on the open cylinder as printed; the lateral
  condition is read as `uψ ∈ L²_loc((t₁, t₂); H¹₀(B_r))`, assumed as integrability of `|ψ∇u + u∇ψ|²`, `u²|∇ψ|²` and
  `u²ψ∂ₜψ` on `B_r × [s, t]` (the integrand `|∇u|²ψ²` follows from these and is not assumed)
  (readings: the print's zero lateral trace, pp. 302–303, and its integrals; time-local form). The proof is the private
  `energy_step` and `energy_main`; the closed-ball form is the corollary `lemma_E_4_closedBall` (the statement of the
  first item), used by six callers. Status: proved.

## Appendix E: Lemma E.5 (`AppE/LemmaE5Steps.lean`, `AppE/LemmaE5.lean`)

- **Lemma E.5, (E.15)** (pp. 503–504), `QSH.lemma_E_5`, the statement
  `lemmaE5_statement` (normalized norms; `V = B_r × (-εr², 0)`, `u ∈ H¹_par` on `B_r × (-εr², 0]`).
- Route (the book's, `d ≥ 1`): (E.17) from Lemma E.4 with the cutoff `η` and Young's `ε = 1/4`
  (`E5.energy_E17`); Hölder's and Sobolev's inequalities with `2_*` on each slice
  (`E5.holder_sobolev_slice`, Sobolev for `H¹₀(B_R)` in `E5.sobolev_H01`, from Mathlib's
  Gagliardo–Nirenberg–Sobolev inequality for `d ≥ 3` and `d = 2` and a one-dimensional bound for
  `d = 1`, with the Poincaré inequality for tests), integrated in time (`E5.E16_raw`); (E.16) with
  `p(d) = 4 - 4/2_*` and the factor `(σ - σ')⁻¹` in `L^p(·; |V|⁻¹dxdt)` (`E5.E16`); Lemma E.6
  (`E5.E6_step`); (E.15) by Lemma E.4 (`E5.E15_of_L2`).
- Errata: E5-1, Lemma E.6 on `U = (9/10)V` with the family
  `φ(σ)V`, `φ(σ) = 1/2 + (σ - 1/2)(4/5)`, conclusion on `(19/30)V`; E5-2, the cutoff bound
  `C₀ max(1, 1/ε)/(r²(σ - σ')²)` with the library cutoff's `C₀ = 1024 + 2B`. Filled gap: `q = 2` directly.
- Difference of form: `d = 0` is a separate case (`E5.lemma_E_5_zero`), by Lemma E.4 with `ψ = 1` and
  weak continuity at `t = 0`, with `C = 1`.
- The final step `t → 0` of (E.15) uses the weak continuity of `u` (`ParH1Function.weakCont`) with
  the test `1_K u(·, 0)`, `K` the closed ball of radius `r/2`.

## Appendix E: Lemma E.7 (`AppE/LemmaE7Steps.lean`, `AppE/LemmaE7Tools.lean`, `AppE/LemmaE7Early.lean`, `AppE/LemmaE7Late.lean`, `AppE/LemmaE7Every.lean`, `AppE/LemmaE7.lean`)

- **Lemma E.7** (pp. 504–507), `QSH.lemma_E_7`, the statement `lemmaE7_statement` (`AppE/Statements.lean`).
- Route (the book's): the weight ψ of (E.21) and the weighted energy inequality (E.23) from the initial time; (E.25) and (E.26) on
  `B_{1/δ}`; Lemma E.5 for (E.24); for `t ∈ (0, cδ⁻²)` the integration of (E.23) gives (E.22).
- Departure from the printed proof, erratum E7-1: for `t ⩾ cδ⁻²` the printed
  decay from (E.25) leaves a factor `δ^{−d}`; the Lean proof starts the Poincaré decay at `t₀ = cδ⁻²/2` from (E.22) itself
  (`E7.late_step`, `E7.E22_ae`). Marked in the docstrings of `late_step` and `QSH.lemma_E_7` and in DEVIATIONS.md.
- Difference of form: (E.25) is proved by the testing of Lemma E.4 itself from `t = 0`
  (`E7.E25_ball`), since the library's Lemma E.4 has no initial term. The time integration of (E.23) reaches the initial
  term by `s ↓ 0` along good times (`E7.E23_zero`, filled gap). `d = 0` is the separate case `QSH.E7.lemma_E_7_zero`.

## Section 7.1: Lemma 7.2 (`Ch07/Sec01/GoodLambda.lean`, `Ch07/Sec01/Lemma72.lean`)

- Norms are normalized (`PDE.eLpMeanNormOn`, the book's `L̲^p`). `f_{x,r} ∈ L^q(B_r(x))` is
  `MemLp f_{x,r} q` on `B_r(x)`, with `q ∈ (p, ∞]` in `ℝ≥0∞`.
- `QSH.lemma_7_2_ball`: for `p ∈ (2, ∞)`, `q ∈ (p, ∞]` and `A ≥ 1` there are `δ₀(p, q, A, d) > 0` and
  `C(p, q, A, d) < ∞` such that, for every `δ ∈ (0, δ₀]` and every `R > 0`, if `f ∈ L²(B_R)`,
  `g ∈ L^p(B_R)` and every ball `B_r(x)` with `r < R/2` and `B_{2r}(x) ⊆ B_R` carries some
  `f_{x,r}` with (7.6) and (7.7), then `f ∈ L^p(B_{R/2})` and (7.8) holds on `B_{R/2}` with the
  norms of `f` and `g` on `B_R`.
- Erratum E-a (statement): the book assumes (7.6) and (7.7) only for `x ∈ B_{1/2}` and `r ∈ (0, 1/4)` and concludes on
  `B_{1/2}`, but Steps 2 and 3 of its proof apply them at the stopping balls `B_{5 r_x}(x)` for
  every `x ∈ {|f| > λ} ∩ B_s` with `s ∈ [1/2, 1)`, centers that need not lie in `B_{1/2}`.
  `QSH.lemma_7_2` proves the conclusion under the printed hypotheses on `B_{1/4}` (with the norms of
  `f` and `g` on `B_{1/2}` on the right), as `lemma_7_2_ball` with `R = 1/2`. The proof of
  Proposition 7.3 supplies the hypotheses on every ball `B_{2r}(x) ⊆ B_1`, which is the form of
  `lemma_7_2_ball` with `R = 1`.
- Proof: the book's, through the good-λ inequality (7.10) (`QSH.cz_goodLambda`), with
  `G = ε⁻¹ g`, `η = εA + δ`, `E(x, r) = (‖f‖²_{L̲²(B_r(x))} + ‖G‖²_{L̲²(B_r(x))})^{1/2}` (route
  deviation, erratum E-b) and the printed
  `λ₀ = 8^d (t - s)^{-d/2} (‖f‖_{L̲²(B_t)} + ‖G‖_{L̲²(B_t)})`. Step 1 as printed: `r ↦ E(x, r)` is
  continuous (`QSH.continuousAt_scalarRms_ball`, the spheres are null), `E(x, r)² → f(x)² + G(x)²`
  on the set `G` of Lebesgue points (`QSH.ae_tendsto_scalarRms_ball`), and `E(x, ·) ≤ λ₀ < λ` on
  `[(t - s)/64, t - s)`, so the exit radius `r_x = sup{r : E(x, r) > λ}` (`QSH.exists_exit_radius`,
  `QSH.exists_cz_stopping_radius`) has `E(x, r_x) = λ` and `E(x, r) ≤ λ` for `r ∈ (r_x, t - s)` (7.11).
  Steps 2-4 at the printed radii: (7.12) on `B_{r_x}(x)`, the hypotheses at `5r_x` with
  `E(x, 10r_x) ≤ λ`, (7.15) on `B_{5r_x}(x)`, and Vitali (Lemma C.5) on `{B_{r_x}(x)}`.
  Departure from the printed proof, erratum E-b ((7.12)): the printed
  equality of (7.12) holds for the ℓ² combination of the two norms, and `E` is defined as such; the
  Lean (7.12) is `λ²|B| ≤ 2 (μ_f({|f| > λ/2} ∩ B) + μ_G({|G| > λ/2} ∩ B))` as printed
  (`QSH.volume_mul_sq_le_levelSets`), the thresholds of (7.10) and (7.15) are the printed `λ/2`, the
  constant of (7.10) is `2 · 5^d ≤ 2 · 8^d`, and (7.13) and (7.14) are as printed: since
  `‖f‖_{L̲²}, ‖G‖_{L̲²} ≤ E`, the hypotheses read `‖f_x‖ ≤ A(1 + ε)E(x, 10r_x)` and
  `‖f − f_x‖ ≤ (εA + δ)E(x, 10r_x)` (p. 280), and `E(x, 10r_x) ≤ λ` gives
  `2Aλ` and `(εA + δ)λ`. Erratum E-c / E-f (after (7.9)): the absorbed quantity is
  `Ψ = ∫_{B_s} f² (|f| ∧ m)^{p-2}` (`QSH.cz_step`), which the display after (7.9) writes as
  `‖f_m‖^p_{L^p(B_s)}`; Lemma C.6 and the monotone convergence theorem in `m` conclude. Differences
  of form: for `q = ∞` the hypothesis (7.6) at a finite exponent `q' ∈ (p, ∞)` follows from the
  monotonicity of normalized norms; the translated statement `QSH.lemma_7_2_ball_center`; the
  deterministic `LipschitzEstimateAbove` in the users of Lemma 7.2. Departure from the printed proof, erratum 7.2-N1 ((7.9)):
  the factor of (7.9) is `(t−s)^{−d(p−2)/2}`, not the printed `(t−s)^{−d/2}` (`QSH.lemma_7_2_measurable`, Lemma C.6 with
  `ξ = d(p−2)/2`); the statement is not affected. See DEVIATIONS.md.

## Section 7.1: Theorem 7.1, Proposition 7.3 and Lemma 7.6, statements (`Ch07/Sec01/Statements.lean`)

Deterministic forms, as in Chapter 6: a coefficient field `a` and a positive 2-Lipschitz scale function `ρ` above which the
Lipschitz estimate (3.17)-(3.18) holds at every centre with a constant `CL` (`LipschitzEstimateAbove a ρ CL`); the book's
scale is `ρ = ε X(·/ε)` for `a(·/ε)`. The scale `X` of Remark 3.13 is a function with the properties `IsLipschitzScale`
(constants `CX`, `CL` fixed before the law and before `p`); its existence is `lipschitzScale_exists_statement`, and
`theorem_7_1_statement` combines it with the deterministic parts. New objects: the coarsened maximal function `M_{ρ(·)}`
(`coarsenedMaximalFunction`), the variable mollification `ζ_ρ ∗ f` (`variableMollifierConv`), the normalized `L^q` norm of a
function with values in `[0, ∞]` (`normalizedLqNorm`), `1_{B_1}|G|²` (`indicatorSqNorm`), and the weak form of (7.3)
(`IsDivergenceFormSolution`).

- **`p ∈ (2, ∞)`** in (7.4), (7.5), Lemma 7.6 and Theorem 7.1 (the print: `[2, ∞)`). Departure from the printed proof, erratum E-f,
  marked in `lemma_7_6`, `theorem_7_1_maximal`, `theorem_7_1`; see DEVIATIONS.md.
  - (7.4) at `p = 2` is a **print error**: it does not hold with a constant independent of `ε`. Example (`d ≥ 2`): `a = I`,
    `X ≡ K` constant, `ρ = εK`, `F = ε^{-d/2} 1_{B_ε} e_1` and `u` the Newtonian solution of `-Δu = ∇·F`. Then
    `‖∇u‖_{L²(B_1)} ≤ C‖F‖_{L²} = C` and `‖ζ_ρ ∗ 1_{B_1}|F|²‖_{L¹} ≤ C`, while `∫_{B_ε}|∇u|² = κ_d > 0` by scaling, so
    `M_ρ(1_{B_1}|∇u|²)(x) ≥ c|x|^{-d}` for `2εK ≤ |x| < 1/2` and the left side of (7.4) is `≳ log(1/(εK))`. This is the
    weak-type endpoint of Lemma D.4. The same example breaks (7.29) of Theorem 7.7 at `p = 2`.
  - Lemma 7.6 at `p = 2`: the book's proof needs `p > 2` (Lemma 7.2); the example above does not contradict (7.18) (both
    sides are of order `log(1/ε)`), and whether it holds at `p = 2` is not decided here.
  - (7.5) at `p = 2` (so `q = 2`) follows from Fubini, `∫ ζ_ε ∗ f ≤ ∫ f`; it is not part of the statement, and is proved as a
    remark (`theorem_7_1_mollified_two`, with `C = |B_1|/|B_{1/2}| = 2^d`, for every `ε > 0` and every `∇u ∈ L²(B_1)`).
- **(7.5)** (departure from the printed proof, erratum E-g; marked in `theorem_7_1_mollified`, `theorem_7_1`; see
  DEVIATIONS.md): the Hölder step of the proof (p. 287) gives the factor `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}`, `1/m = 2/q − 2/p`, in
  front of both terms, and `X ≤ O_{sd/2}(C)` makes it `O_{s/2}(C)` (Lemma A.4): the square of the print's `O_s` factor
  `Y_{ε,s}`. The statement has this form (a random factor `Y_ε ≤ O_{s/2}(C)` on both terms). The printed form, with a
  deterministic `C` on `‖∇u^ε‖²_{L̲²(B_1)}`, is not proved; it is expected to fail on realizations where `X` is large (below
  the minimal scale, `ε`-scale averages of `|∇u|²` are controlled deterministically only by Meyers), but it is not disproved.
- The dependence of the constants on `Λ` and on the constant `CL` of the Lipschitz estimate is explicit (the print: `C(d, p)`);
  `Λ > 1` and `d ≥ 2` in the statements with the scale (the hypotheses of Theorem 3.3 in the library).
- (7.5): `ζ_ε ∗ |F|²` on `B_1` is read as `ζ_ε ∗ 1_{B_1}|F|²`, as in (7.4) and in the last display of the proof; the left side
  `ζ_ε ∗ 1_{B_1}|∇u|²` equals `ζ_ε ∗ |∇u|²` on `B_{1/2}` since `ε ≤ 1/2`.
- (7.18): the exponents are read as `L^{p/2}`, as in (7.4) and as the proof's `f, g ∈ L^p` needs.
- Proposition 7.3: the matrix norm is the operator norm, the conclusion is an inequality in `[0, ∞]` (the print's
  "`∇u ∈ L^p(B_{1/2})`" is its finiteness), and `W^{-1,p}` is the normalized norm of Definition B.4.
- Print errors in the proofs, harmless: (E1, p. 282) not an error: the print reads
  `½ Id ≤ a₀ ≤ 2Λ Id`, true for `δ₀ ≤ 1/2` and `Λ ≥ 1` (`a₀ ≤ (Λ + ½) Id`); (E2, p. 282) `‖F‖_{L^p} ≤ ‖∇·(a∇u)‖_{W^{-1,p}}` holds with a constant `C(d)` (Remark B.6); (E3,
  p. 282) the testing identity has the wrong sign on the `F` term (corrected in the freezing step); (E4) the proof of Lemma 7.6 applies Lemma 7.2 to `f`
  defined on `B_{1/2}` only (with radii up to `1/2`, so that `B_r(x) ⊄ B_1`), while Lemma 7.2 needs `f` on `B_1`: route
  deviation, erratum E-d, marked in `lemma_7_6`, see DEVIATIONS.md; replaced by the radii `≤ 1/8`
  on `B_{7/8}` and `lemma_7_2_ball_center` on balls `B_{1/4}(z)` with a cover of `B_{1/2}`. Not an erratum:
  the proof of Theorem 7.1 says "fix `s ∈ [1, 2)`" (p. 286) while the statement has `s ∈ (0, 2)`; the same argument proves
  every `s ∈ (0, 2)`, since nothing in it uses `s ≥ 1`.
- Routes: Proposition 7.3 and (7.17) by the book's (Lemma 7.2, and (3.7) after a change of variables), not through the
  Calderón-Zygmund or Schauder estimates of the elliptic regularity library.
- **Proposition 7.3** (`proposition_7_3`, `Ch07/Sec01/Proposition73.lean`): the book's route. If the `W̲^{-1,p}` norm is finite,
  Remark B.6 writes `∇·(a∇u) = ∇·H` with `‖H‖_{L̲^p(B_1)} ≤ C(d)‖∇·(a∇u)‖_{W̲^{-1,p}(B_1)}` (departure from the printed proof, erratum E2: the book prints the constant 1, Remark B.6 gives `C(U, d)`; see DEVIATIONS.md); on every `B_{2r}(x) ⊆ B_1` the
  frozen solution gives (7.6) with `q = ∞` by (7.17) and (7.7) with `δ` replaced by `3 · 2^d δ`; Lemma 7.2 (`lemma_7_2_ball`,
  `R = 1`) concludes, applied to the scalar functions `f = |∇u|`, `f_{x,r} = |∇u_{x,r}|`, `g = |H|` (the book: the vector
  fields; the hypotheses for the vector fields imply those for their lengths by `||ξ| - |η|| ≤ |ξ - η|`). `δ₀ = min(1/2, δ_L/(3 · 2^d))`, with `δ_L` the constant of Lemma 7.2.
- **Theorem 7.1, the coarsened maximal function against the variable mollification**
  (`exists_coarsenedMaximalFunction_le_mul_maximalFunction_variableMollifierConv`,
  `exists_normalizedLqNorm_coarsenedMaximalFunction_le`, `Ch07/Sec01/MaximalMollified.lean`): for a positive 2-Lipschitz `ρ`,
  `M_ρ f ≤ C(d) M(ζ_ρ ∗ f)` pointwise, and `‖M_ρ f‖_{L̲^q(B_1)} ≤ C ‖ζ_ρ ∗ f‖_{L̲^q(B_1)}` for `q > 1` and `f ≥ 0` vanishing outside
  `B_1`, by the covering of `B_r(x)` by balls `B_{ρ(y)/4}(y)` and Lemma D.4. `f` is assumed integrable (the mollification is a
  Bochner integral); in Theorem 7.1 `f = 1_{B_1}|F|²` with `F ∈ L²(B_1)`.
- **Lemma 7.6, Steps 1-2** (`Ch07/Sec01/Lemma76Setup.lean`): the function `f` with the radii `[ρ(x) ∧ 1/8, 1/8]` (erratum
  E-d), its measurability on `B_{7/8}`, (7.20) and (7.21). Filled gap (not an erratum): in (7.21) the print
  compares the radius `t` of `f(y)` with `t + 2r`, which need not lie in the range of `f(z)`; the proof uses `t + 4r` (for
  `t ≤ 1/16`, `r ≤ 1/64`) and the additive term `‖∇u‖_{L̲²(B_1)}` for the other radii.
- **Lemma 7.6, Step 5 and the uniform `L²` bound of `f`** (`Ch07/Sec01/Lemma76Approx.lean`): the book's route. The
  Sobolev–Poincaré inequality on balls with the printed exponent `2_* = 2d/(d+2)` for `d > 2`, `3/2` for `d = 2` (`1` for
  `d = 1`, outside the book; for `d = 2` the convex Sobolev–Poincaré inequality with exponent `3/2` into `L̲⁶`, then Hölder);
  (7.27) with the coarsened maximal function `M_ρ(1_{B_1}|∇w|^{2_*})` as printed, for every radius of `f(y)` when `ρ(y) ≤ 1`
  (radii `t ≤ ρ(y)` by the comparison of averages with the radius `ρ(y)`, factor `8^d`); then `M_ρ ≤ M` and the strong `(2/2_*)`
  estimate of Lemma D.4, as in the display after (7.27); Step 5 is the printed triangle inequality on the oscillations only
  (`f_{x,r}` as printed carries the additive term of `u`, which cancels in `f − f_{x,r}`), so (7.23) is stated for the oscillation
  parts `f_u − ‖∇u‖_{L̲²(B_1)}`, `f_v − ‖∇v‖_{L̲²(B_1)}` of any two `u, v ∈ H¹(B_1)`, pointwise and in `L̲²`, on balls where `ρ ≤ 1`
  (in Step 5, `ρ < 6r ≤ 3/4` on `B_r(x)`). The uniform bound (a filled gap: the book uses `f ∈ L²(B_1)` without
  comment) is `‖f‖_{L̲²(B_R(z))} ≤ C R^{-d/2} ‖∇u‖_{L̲²(B_1)}`, with no term in `F`, from the oscillation bound with the plain
  maximal function (there `ρ` is not bounded).
- **Lemma 7.6, Steps 3-4** (`Ch07/Sec01/Lemma76Replacement.lean`): the replacement `v_r = u + w` with `w ∈ H¹₀(B_{2r}(x))` and
  the energy bound (7.24) with constant `1`; (7.25) with `g = (M_ρ(1_{B_1}|F|²))^{1/2}`; `f_{x,r}` as printed (p. 285):
  the maximum over the radii of the oscillations of `v_r` plus the additive term `‖∇u‖_{L̲²(B_1)}` of `u`; (7.22), with the additive
  term bounded by `‖∇u‖_{L̲²(B_1)} ≤ inf f`; and the approximations `f_{x,r}` in the form of the hypotheses of Lemma 7.2
  (`exists_lemma76_approximation`, with no `δ`-term in (7.7)). Filled gap (not an
  erratum): in Step 4 the radii `t ≥ r` are compared with `B_{t+7r}(z)`: since `ρ(z) < 8r` for
  `z ∈ B_{2r}(x)`, this is the smallest radius `t + kr` that lies in the range of `f(z)` for every such `z` (the print's
  `t + 2r` need not).
- **The scale of Remark 3.13** (`lipschitzScale_exists`, `Ch07/Sec01/LipschitzScale.lean`): Theorem 3.3 gives the estimate at
  the origin above `X₀`; by stationarity and translation it holds for almost every `a` at every lattice centre `k ∈ ℤ^d` above
  `X₀(T_k a)`. The scale is the lattice infimum `X(x) = inf_k (3 + 2|x − k| + X₀(T_k a))`: a countable infimum, so jointly measurable,
  `≥ 1`, 2-Lipschitz (3.84), and `X(x) ≤ 3 + 2√d + X₀(T_{⌊x⌉} a)` gives the `O_s` bound at every `x`. At a centre `x`, a lattice point
  `k` with `X₀(T_k a) + 2|x − k| ≤ X(x)` carries the estimate by comparison of balls (`B_r(x) ⊆ B_{2r}(k)`, `B_{R/2}(k) ⊆ B_R(x)` for
  `r ≤ R/4`), with `CL = 4·2^d (C + 1)`. The book's `X_s(x) = 2 + inf_y(2|y − x| + X_s(y))` over all `y` is replaced by the lattice
  form, which is measurable and gives the same bounds.
- **Lemma 7.6, Step 6** (`lemma_7_6`, `Ch07/Sec01/Lemma76.lean`): Lemma 7.2 (`lemma_7_2_ball_center`, `q = ∞`) on every ball
  `B_{1/4}(z)`, `|z| ≤ 1/2`, with `f_{x,r} = f` when `ρ(x) ≥ 4r` ((7.21)) and the approximations of Steps 3-5 otherwise; a finite
  cover of `B_{1/2}` by balls `B_{1/8}(z)` (departure from the printed proof, erratum E-d, see DEVIATIONS.md); then (7.20) to return to
  `M_ρ(1_{B_1}|∇u|²)`. Differences of form: the deterministic form with `LipschitzEstimateAbove` in place of the
  random scale and Theorem 3.3 (also in Theorem 7.1), and the case `d = 1`, outside the book.
- **Theorem 7.1, the inputs of the stochastic link** (`Ch07/Sec01/Theorem71Link.lean`): the Lipschitz estimate above `ρ` for `a`
  gives it above `ερ(·/ε)` for `a(·/ε)` with the same constant (`LipschitzEstimateAbove.rescale`); the averaged form of Lemma A.4,
  `(∫ Z(x)^m dμ(x))^{1/m} ≤ O_σ(C(σ, m) θ)` when `Z(x) ≤ O_σ(θ)` at every `x` and `μ` is a probability measure
  (`exists_osBound_rpow_integral_rpow`); and with it the factor `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` of (7.5) is `O_{s/2}(C')`, `C'` depending
  only on `(s, m, d, CX)` (`exists_osBound_normalizedLqNorm_rescaledScale`).
- **Theorem 7.1, (7.4) and (7.5)** (`theorem_7_1_maximal`, `theorem_7_1_mollified`, `Ch07/Sec01/Theorem71Deterministic.lean`):
  (7.4) from Lemma 7.6 and the strong estimate `‖M_ρ(1_{B_1}|F|²)‖_{L̲^{p/2}(B_1)} ≤ C ‖ζ_ρ ∗ 1_{B_1}|F|²‖_{L̲^{p/2}(B_1)}`; (7.5) from the
  pointwise bound `ζ_ε ∗ f ≤ C M_ε f ≤ C (ρ/ε)^d M_ρ f` (`ε ≤ ρ`), Hölder on `B_{1/2}` with exponents `q/2`, `m`, `p/2`, Lemma 7.6, and
  `M_ρ ≤ M_ε` with the strong estimate at the constant scale `ε` for the right side.
- **Theorem 7.1, the printed form** (`theorem_7_1`, `Ch07/Sec01/Theorem71.lean`): `CX`, `CL` from `lipschitzScale_exists` at the
  exponent `s d/2`; (7.4) and (7.5) for `a(·/ε)` with `ρ = εX(·/ε)` from the deterministic forms and the rescaling; in (7.5)
  `Y_ε = C ‖X(·/ε)^d‖_{L̲^m(B_{1/2})}`, `m = pq/(2(p − q))`, which is `O_{s/2}(C')` by the averaged Lemma A.4 and finite for every `a`
  and `ε` (`X(a, ·)` is 2-Lipschitz), so the almost sure set is that of the Lipschitz estimate and does not depend on `ε`.
- **(7.17)** (`constantCoefficient_gradient_bound`, `constantCoefficient_gradient_bound_half`,
  `Ch07/Sec01/ConstantGradientBound.lean`): with `M Mᵀ = a₀`, the function `v ∘ M` is weakly harmonic and the pointwise bound
  (3.7) for `k = 1` applies on the ellipsoids `M B_{r/(2√Λ)}`, which cover `B_r(x)` inside `B_{2r}(x)`.
- **The freezing step of Proposition 7.3** (`exists_frozen_solution`, `Ch07/Sec01/Prop73Freeze.lean`): the book's route
  (pp. 282–283). Testing the two equations with `u − u_{x,r}` and subtracting gives the identity with `a` on the left (sign of
  the `F` term corrected, E3), bounded below by the ellipticity of `a`; Young's inequality gives
  `‖∇u − ∇u_{x,r}‖ ≤ δ‖∇u_{x,r}‖ + ‖F‖`; the triangle inequality and the reabsorption of `δ‖∇u_{x,r}‖` for `δ ≤ 1/2` give
  `‖∇u_{x,r}‖ ≤ 2(‖∇u‖ + ‖F‖)` and `‖∇u − ∇u_{x,r}‖ ≤ 2δ‖∇u‖ + 2‖F‖` (exported with the constants 4 and 3). The ellipticity of
  `a₀`, `(1 − δ) ≤ a₀ ≤ Λ + δ`, is used where the book uses it: for the existence of `u_{x,r}` (and in (7.17)).
- **The coarsened maximal function** (`Ch07/Sec01/CoarsenedMaximal.lean`): lower semicontinuity for an upper semicontinuous
  scale, `M_0 = M`, monotonicity and the volume comparison `M_ε f ≤ (ρ/ε)^d M_ρ f` for `ε ≤ ρ`, and `ζ_ε ∗ f ≤ C(d) M_ε f`.

## Section 7.2: Theorem 7.7 and Lemmas 7.8 and 7.15, statements (`Ch07/Sec02/Statements.lean`)

- **Form.** As in Section 7.1 the statements are deterministic: a coefficient field `a`, a positive 2-Lipschitz scale `ρ`,
  the interior Lipschitz estimate above `ρ` (`LipschitzEstimateAbove`, Theorem 3.3) and its boundary version for zero
  Dirichlet data at every boundary point (`BoundaryLipschitzEstimateAbove`, (3.114) of Theorem 3.26 with `g = 0`). The
  domain of Lemma 7.15 and Theorem 7.7 is a bounded `C^{1,γ}` domain, as printed (see the restatement below); the global form
  `theorem_7_7_global_statement` is on a bounded Lipschitz domain. `C^{1,γ}` enters the proofs through the boundary estimate.
- **Lemma 7.15 and Theorem 7.7 restated.**
  Lemma 7.15 (7.37) (p. 291) and Theorem 7.7 (7.29) (pp. 287–288) correspond to the pair (statement,
  `lemma715Domain_exists_statement`): `lemma_7_15_statement`, `theorem_7_7_maximal_statement` and `theorem_7_7_statement` hold
  for every auxiliary set `Ũ` of the proof (`IsLemma715Domain`, p. 291), with constants depending on `Ũ`, and the
  printed dependence `C(s, p, U, d, Λ)` is recovered with `Ũ` chosen by `lemma715Domain_exists_statement`
  (`exists_isLemma715Domain`). A proof of a statement alone says nothing about a given `U` until an admissible `Ũ` is
  exhibited. The print asserts the choice of `Ũ` without proof; its existence (with `Ũ ⊆ B_{7/8} ∩ U`) is proved
  (`lemma715Domain_exists`); `exists_boundaryLipschitzScale_pair_of_one_le`
  constructs the simultaneous scale by controlling the components of `Ũ` and taking the
  maximum with the scale on `U`. `Ũ` is an open set with `C^{1,γ}` boundary (`IsCkAlphaOpenSet`,
  `AppB/DefinitionB1.lean`), not necessarily connected (E4); the boundary Lipschitz estimate on `∂Ũ` is a
  hypothesis, and the scale of Theorem 7.7 controls it (E3); the hypothesis on `∂U` is kept.
  DEVIATIONS.md row "Lemma 7.15 and Theorem 7.7 (statements)".
- **Uniformity in the center.** Theorem 3.26 uses `exists_boundaryChartDataAt_uniform`
  and the corresponding uniform estimates `lemma_3_29_uniform`, `lemma_3_31_uniform`
  and `lemma_3_32_uniform`. The formulation of Lemma 3.31 keeps the boundary value
  and upper scale restrictions and allows unbounded domains. The null-boundary argument
  is local. The uniform constant is chosen before the boundary point.
- **The random scale (D1).** The print takes the scale `X` of Remark 3.13, which controls the interior estimates only. The
  proof of Lemma 7.15 uses Theorem 3.26, whose random variable is another one, and for `a(·/ε)` the boundary scale at
  `z ∈ ∂U` depends on `ε` through the translate of `a` by `z/ε`. The printed form `theorem_7_7_statement` is stated with a
  scale `X_ε` controlling both (`IsBoundaryLipschitzScale`), for every `ε ∈ (0, 1/2]` and almost every `a` (the printed
  order). Its existence `boundaryLipschitzScale_exists_statement` is not a statement of the book. It is proved from
  Theorem 3.26 at every boundary point with one constant, `theorem_3_26_uniform_statement`, proved as `theorem_3_26_uniform`
  (`boundaryLipschitzScale_exists_of_uniform`; at fixed `d`, `Λ`: `boundaryLipschitzScaleAt_of_theorem326UniformAt`;
  `Ch07/Sec02/BoundaryLipschitzScale.lean`). Theorem 3.26 (Section 3.5) is
  `QSH.theorem_3_26`. Filled gap (no printed statement or proof; no DEVIATIONS row): the print states Theorem 3.26 at the boundary point `0` with `C(s, γ, U, d, Λ)` (pp. 106–107), and
  the proof of Lemma 7.15, Step 2 uses it at every boundary point ("using this time Theorem 3.26",
  p. 293). `theorem_3_26_uniform_statement` (`theorem326UniformAt`, `Ch03/Sec05/Theorem326Uniform.lean`)
  gives, for `d ≥ 2`, `Λ ≥ 1` (the scale keeps `1 < Λ`), `s ∈ (0, d)`, `γ ∈ (0, 1]` and a
  bounded `C^{1,γ}` domain `U`, one `C > 0` such that the conclusion of Theorem 3.26 holds at `0` for every
  translate `U − z`, `z ∈ ∂U`; only the constant is uniform, the random variable may depend on `z` and on the
  law. At `z = 0` it gives `theorem_3_26_statement` (`theorem_3_26_of_uniform`). The scale, for fixed `ε`: for
  each lattice point `k = ⌊ε⁻¹z⌉`, `z ∈ ∂U`, one such boundary point `z_k` and the variable `X_k` of Theorem 3.26
  at `z_k` for the translated law (`lawHypotheses_map_translate`) at the exponent `(s + d)/2`, translated back
  (`boundaryHalfEstimateAt_of_translate`); the comparison of balls of Remark 3.13 (pp. 97–98) between `z_k`
  and the boundary points `z` with `|z − z_k| ≤ 2ε√d`, the volume ratios from the boundary density of `U`
  (`BoundaryHalfEstimateAt.of_nearby`); the lattice supremum scale of Remark 8.14 of `Y(k) = (4X_k + 9√d)/(2d)`
  (`latticeSupScale`, `remark_8_14`), `O_s` at every point (an infimum over the boundary points is not `O_s(C)`
  uniformly away from `∂U`); and the maximum with the interior scale of Remark 3.13 (`lipschitzScale_exists`).
  With it, `theorem_7_16_random_of_uniform` gives the random form of Theorem 7.16 from `theorem_7_16_statement`,
  `section_7_3_stochastic_input_statement` and `theorem_3_26_uniform_statement`.
- **(7.29) at `p = 2`.** Stated for `p ∈ (2, ∞)`: the example of (7.4) at `p = 2` (Section 7.1) with `U = B_2` (so that
  `B_1 ∩ ∂U = ∅`) gives a left side `≥ c log(1/(εK))` with a bounded right side.
- **E1, (7.33): erratum of the statement.** The exponent of `|U|` reads `-(p-2)/p` (pp. 288–289). Dilation of `U = B_t` with
  `f = 1`, `g = 0` gives `|B_t|^{(p-2)/(2p)} ≤ C`, which fails as `t → ∞`; the exponent is `-(p-2)/(2p)`, which the proof gives.
  Stated in the normalized form `‖f‖_{L̲^p(U)} ≤ C(‖g‖_{L̲^p(U)} + ‖f‖_{L̲²(U)})`.
- **E2 (p. 289).** The last displays drop the `g`-part of `λ₀` (7.34); Young's inequality bounds it. Harmless.
- **E3, Step 2 of Lemma 7.15 (p. 293): gap.** Lemma 7.8 is global on `Ũ`: its hypotheses are needed at every `x ∈ Ũ` and
  every `r < 8 diam Ũ`. The text checks them at `x ∈ B_{1/2}` only and draws the local conclusion of Lemma 7.2. Near the
  artificial boundary `∂Ũ \ ∂U`, inside `U`, `u_1 ∈ H¹₀(Ũ)` vanishes, and (7.31) needs the boundary Lipschitz estimate on
  `∂Ũ`, which no hypothesis on `∂U` gives.
- **E4, the choice of `Ũ` (p. 292): gap.** `Ũ` is a `C^{1,γ}` domain, hence connected (Definition B.1), with
  `B_{3/4} ∩ U ⊆ Ũ ⊆ B_1 ∩ U`. For a horseshoe-shaped `U` (`d = 2`: two strips `{|x_1 ∓ 1/2| < 1/8, -1 < x_2 < 2}` joined by a
  bridge in `{2 < x_2 < 3}`, smoothed), `B_1 ∩ U` has two components and `B_{3/4} ∩ U` meets both, so no such `Ũ` exists. A
  finite union of disjoint `C^{1,γ}` domains would do, since Lemma 7.8 does not need connectedness.
- **E5, "completely analogous to Theorem 7.1" (p. 293): gap.** The step from (7.37) to (7.29) as in Theorem 7.1 compares
  `M_ρ(1_V h)` with `ζ_ρ ∗ 1_V h` in `L̲^{p/2}(V)` on `V = B_1 ∩ U`. For `U = B_2 \ closedBall(e_1/2, 1/2)` the cap `V` has a
  cusp at `e_1` with `|V ∩ B_R(e_1)| ≈ R^{d+1}`, and the comparison fails for `p ∈ (2, 2 + 2/d)` (ratio `ρ^{-(d+1-dp/2)}`)
  and at `p = 2 + 2/d` (ratio `≈ log(1/ρ)`). Whether (7.29) itself holds on such a cusped cap is not verified (a margin
  argument on `B_t ∩ U` with `∂U` transversal to `∂B_t` is plausible).
  - **Resolution, erratum 7.7-loc (departure from the printed proof of the proof).** The
    printed "completely analogous" step on `B_1 ∩ U` fails for the tangent crescent, but (7.29) as printed holds: the
    route passes through `Ũ` of the proof of Lemma 7.15. `lemma_7_15_tilde_of_h01InterBallMulHypothesis`
    (`Ch07/Sec02/Lemma715.lean`) is the printed proof of Lemma 7.15 stopped before its last step, with the term
    `‖M_ρ(1_Ũ|F|²)‖_{L̲^{p/2}(Ũ)}`; (7.37) follows by `1_Ũ ≤ 1_{B_1 ∩ U}` (`lemma_7_15_of_h01InterBallMulHypothesis`).
    `theorem_7_7_maximal_of_h01InterBallMulHypothesis` (`Ch07/Sec02/Theorem77Maximal.lean`) adds the comparison of
    `M_ρ` with `ζ_ρ ∗` on `Ũ` (Lipschitz boundary), `ζ_ρ ∗ 1_Ũ|F|² ≤ ζ_ρ ∗ 1_{B_1 ∩ U}|F|²` and the volume ratio of
    `Ũ ⊆ B_1 ∩ U`. Both use `h01InterBallMulHypothesis_holds` in `BoundaryCutoff.lean`. DEVIATIONS.md row
    "Theorem 7.7, (7.29) (proof)".
- **Route.** The global form `theorem_7_7_global_statement` (not numbered in the book; what (7.56)-(7.57) of Section 7.3 use)
  is proved by the book's Step 2 with `Ũ = U`, `u_1 = u`, where E3, E4 and E5 do not arise; on a bounded Lipschitz `U`
  the comparison of `M_ρ` with `ζ_ρ ∗` holds by the lower density bound. The local forms (`lemma_7_15_statement`,
  `theorem_7_7_maximal_statement`, `theorem_7_7_statement`) are those of the restatement above, which meets E3 and E4.
- **Proofs.** Lemma 7.8 (`lemma_7_8`, `Ch07/Sec02/Lemma78.lean`) by the book's route: the good-λ inequality (7.35) for the
  Lebesgue measure on `U` with (7.30) (`Ch07/Sec02/GoodLambdaDomain.lean`) as in the proof of Lemma 7.2: the exit radius `r_x` with
  `E(x, r_x) = λ` by the continuity of `r ↦ E(x, r)` on `B_r(x) ∩ U` (`QSH.continuousAt_scalarRms_ball_inter`,
  `QSH.exists_cz_stopping_radius_domain`), `λ₀ = 8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})`, the bound of (7.34) with `R = diam U`,
  the radii `r_x, 5r_x, 10r_x` with (7.30) for `|B_{5r_x}(x) ∩ U| ≤ C_U³ |B_{r_x}(x) ∩ U|`, Vitali, the
  layer cake and the absorption of `Ψ = ∫_U f² (|f| ∧ m)^{p-2}` (erratum E-f, as E-c in Lemma 7.2; the print absorbs
  `‖f_m‖^p_{L^p(U)}`), the ℓ² combination `E` and the printed thresholds `λ/2` (departure from the printed proof, erratum E-b); its constants depend on `(d, p, q, A, C_U)` only. For the global form: bounded Lipschitz
  domains satisfy (7.30), with the lower bound `|B_r(x) ∩ U| ≥ c min(r, R₀)^d` on `closure U` (`Ch07/Sec02/RelativeDoubling.lean`); the
  comparison of `M_ρ(1_U h)` with `ζ_ρ ∗ 1_U h` in `L̲^q(U)`, `q > 1` (`Ch07/Sec02/MaximalMollifiedDomain.lean`); the replacement
  `v_r` on `B_R(x) ∩ U`, by the Dirichlet solution of Section 6.3, and (7.25) on `U` (`Ch07/Sec02/GlobalReplacement.lean`); the
  Lipschitz estimate for the zero extension at every centre of `U`, interior or at the nearest boundary point with the reabsorption
  of (7.38) (Remark 3.28; `Ch07/Sec02/BoundaryNear.lean`); the function `f(x) = sup_{r ≥ ρ(x)} r⁻¹ ‖w - (w)_{B_r(x)}‖_{L̲²(B_r(x))}` of
  Step 2 for `w = 1_U u` (all radii above the scale, no additive term), its measurability and `L²(U)` membership, and (7.38) on
  `U` by Lemma C.8 at a boundary point of `B_{2r}(x)`, with the reabsorption as printed (p. 292): the triangle inequality
  `‖w‖_{L̲²(B)} ≤ ‖w - (w)_B‖_{L̲²(B)} + |(w)_B|`, Hölder's inequality on `{w ≠ 0} ⊆ B ∩ U` with `|B ∩ U| ≤ (1 - c)|B|`, and the
  reabsorption, `‖w‖_{L̲²(B)} ≤ (1 - (1 - c)^{1/2})⁻¹ ‖w - (w)_B‖_{L̲²(B)}` for `w = 0` off `U` and `|B \ U| ≥ c|B|` (the print's
  display of `{u = 0}` is garbled; `scalarRms_le_of_volume_inter_le`, `Ch07/Sec02/GlobalSetup.lean`); the bound `‖f‖_{L̲²(U)} ≤ C(d)‖∇u‖_{L̲²(U)}` uniform in the scale, by Sobolev-Poincaré with `2_*` on
  every ball and the strong maximal bound, and the pointwise bound (7.23) of `f_u - f_v` (`Ch07/Sec02/GlobalFBound.lean`); the
  approximations `f_{x,r}` with (7.31)-(7.32) in the form of Lemma 7.8: `f_{x,r} = f` when `ρ(x) ≥ 4r`, otherwise `f` of `u + w` with
  the replacement `w` of (7.25) on `U`, Step 4 on `U` with the interior and boundary Lipschitz estimates
  (`Ch07/Sec02/GlobalApprox.lean`). With these, (7.37) on `U` (`lemma_7_15_global`) by Lemma 7.8 on `U` for `f` of `1_U u` and
  `G = (M_ρ(1_U|F|²))^{1/2}`, the `L̲²` bound of `f` and (7.38); and the global form `theorem_7_7_global`
  (`Ch07/Sec02/TheoremGlobal.lean`).
- **Other deviations.** Lemma 7.8 on any bounded open `U` with (7.30) (connectedness not needed; a stronger statement), with
  its hypotheses at radii up to `8 D` for a bound `D ≥ diam U`; the boundary estimate at radii `r ∈ [ρ(z), R]`, `R ≥ ρ(z)`
  (the print: `r ∈ [εX, R/2]`, `R ≥ 2εX`; equivalent up to the constant by the boundary doubling); the Dirichlet condition
  `u = 0` on `V ∩ ∂U` as `VanishesOnFrontierWithin` (the zero extension has the zero extension of the gradient as weak
  gradient in `V`).
- **Construction of `Ũ` (proof of Lemma 7.15), pieces.** Filled gap: the book selects `Ũ` without construction
  (p. 291). `Ũ` is an open set with `C^{1,γ}` boundary
  (see DEVIATIONS.md, "Lemma 7.15 and Theorem 7.7 (statements)"). These modules are pieces of that construction.
  Together they prove `lemma715Domain_exists_statement`; they do not prove Lemma 7.15.
  - The chart cover (`Ch07/Sec02/C1GammaChartCover.lean`): finitely many `C^{1,γ}` chart balls with one `L` and one `M`
    cover a compact part of `∂U`, with the half balls and a smooth partition of unity (`exists_c1GammaChartBall`,
    `exists_c1GammaChartBalls`, `exists_c1GammaChartCover`). Choices in the filled gap: chart neighbourhoods are Euclidean
    balls; the bound on `Dg` comes from continuity on a small ball; `B̄_1` is generalised to any compact `B`.
  - The defining function (`Ch07/Sec02/DefiningFunction.lean`): the defining function `ρ = ∑_j ζ_j ρ_j − ζ₀` from the charts and
    the partition of unity (`DefiningData.rho`); (a) `C^{1,γ}` near every point and `C¹`; (b) the signs on `U ∩ O`, `O \
    Ū` and `∂U`; (c) `|∇ρ| ≥ 1` on `∂U ∩ O`, with the chart independence of the normal direction
    (`exists_pos_smul_of_neg_imp`); (d) the collar `V` with `|∇ρ| > 1/2` and `δ₁` by compactness (`exists_collar`).
    Form: the collar is an open `V`, not the thickening `K₀`; `δ₁ ≤ 1/136` is imposed downstream.
  - The mollified defining function (`Ch07/Sec02/MollifiedDefining.lean`, `exists_mollified_rho`): a `C^∞` `ρ_ε` with `|ρ_ε − ρ| ≤ τ` and
    `|∇ρ_ε − ∇ρ| ≤ τ` on all of `ℝ^d` (mollification, `ContDiffBump.dist_normed_convolution_le`, the derivative of the
    convolution), and in every interval a level `s` with `|{ρ_ε = −s}| = 0` (`Measure.countable_meas_level_set_pos`).
    No extension of `ρ` by a cutoff is needed: `ρ` is already global, `C¹` and compactly supported
    (`hasCompactSupport_rho`). Form: the mollifier is a `ContDiffBump` of `Vec d` (sup-norm support).
  - The push-in map (`Ch07/Sec02/PushIn.lean`): the push-in map `G = ρ + χ(ρ_ε − ρ + s)`, which moves the boundary from `{ρ
    = 0}` to the smooth level set `{ρ_ε = −s}` in the annulus `25/32 ≤ |x| ≤ 13/16`, with `|∇G| > 1/4` and the required
    signs. Form: the cutoff derivative bound `A ≥ |∇χ|` comes from compactness, so `τ ≤ min(δ₁/8, 1/(8(1 + 4A)))`
    and `s ∈ (2τ, 3τ)`; the boundary piece is `{ρ_ε = −s}`
    (equal to `{G = 0}` where `κ₂ ≤ |x|`); two auxiliary `Metric.ball` neighbourhoods (any open neighbourhood works).
  - The transversal sphere (`Ch07/Sec02/TransversalSphere.lean`, `exists_transversal_sphere`):
    - a centre `c ∈ B_{1/64}` off the null images `Θ±(S)` of the normal maps;
    - the sphere `∂B_r(c)` is then nowhere tangent to `S`;
    - the angle bound `|n(p)·(p − c)| ≤ (1 − 2θ₀) r` on `S ∩ ∂B_r(c)` by compactness.
    `S` and `n` are abstract (compact, null, `n` differentiable on `S`); the `η₀` neighbourhood is a thickening in the
    sup metric.
    The compactness neighbourhood of `T` uses Euclidean balls (`exists_euclidean_nhds_forall_lt_of_isCompact`).
  - The smooth maximum (`Ch07/Sec02/SmoothMax.lean`): the smooth absolute value `|·| ∗ φ` and the smooth maximum `smax_η`,
    with its gradient formula, a lower bound and its sign facts. These are stated for two numbers
    or two functions; the instantiation with `G`, `ψ` is part of the assembly below.
  - The level sets (`Ch07/Sec02/LevelSetC1Gamma.lean`): near a point with `∇H ≠ 0`, `{H < 0}` is a one-sided `C^{1,γ}`
    chart of Definition B.1 (implicit function theorem; the normalisation `Q = ±1` and a coordinate axis), and
    `isCkAlphaOpenSet_of_levelSets`.
  - The assembly (`Ch07/Sec02/UtildeDomain.lean`): the components of a bounded open set with `C^{1,γ}` boundary are
    finitely many `C^{1,γ}` domains at positive distance (`isCkAlphaDomain_component`, `finite_components`,
    `exists_gap`), and `isUtildeDomain_of_level`: for `Ũ = {H < 0}`, the conclusions on `Ũ` follow from the properties
    of the smooth maximum `H`. Form: `IsC1GammaOpenSet` repeats `IsCkAlphaOpenSet 1 γ`,
    and `IsUtildeDomain` is stronger than `IsLemma715Domain`; the bridge is in `UtildeDomainMain.lean`.
  - The existence (`Ch07/Sec02/UtildeDomainMain.lean`, `lemma715Domain_exists : lemma715Domain_exists_statement`):
    `Ũ = {H < 0}`, `H = smax_η(G, ψ)`, `ψ = |x − c|² − (27/32)²`, with `G` of the push-in map and `c`, `θ₀` of the
    transversal sphere; the angle near
    `T = S ∩ ∂B_{27/32}(c)` by compactness (`exists_eps`); the properties of `H` (`mem_of_Hfun_neg`,
    `norm_lt_of_Hfun_neg`, `Hfun_neg_iff`, `gradient_Hfun_ne_zero`, `exists_chart`); the components by the assembly; for `d = 0`,
    `Ũ = U`. Form: `η = min(1/32, ε₀)` with `ε₀` from the angle neighbourhood (`δ₁` is not used); `Ũ = {H < 0}` rather
    than `{x ∈ U ∩ B_1 : H < 0}` (the two sets are equal); `Metric.ball` (a cube) only as an auxiliary convex
    neighbourhood in `exists_isCkAlphaOn_Hfun`.
  - Hölder calculus (`Ch07/Sec02/HolderCalculus.lean`, namespace `QSH.HolderCalculus`): Hölder bounds for sums, products,
    compositions and quotients, and `IsCkAlphaOn 1 γ` in terms of `fderiv`. This is a library module; no book step is
    involved.

## Section 7.3: Theorem 7.16, Proposition 7.17 and Lemma 7.18, statements (`Ch07/Sec03/Statements.lean`)

- **Form.** As in Sections 6.2-7.2 the main statements are deterministic: correctors and flux correctors as data
  (`CorrectorData a aBar`), and for Theorem 7.16 a positive 2-Lipschitz scale `ρ ≥ ε` (the book's `ε X(·/ε)`, `X ≥ 1`)
  above which the interior and boundary Lipschitz estimates hold for `a(·/ε)`, the hypotheses of
  `theorem_7_7_global_statement`. The book's random variables are explicit functions of the corrector data
  (`lpDirichletTwoScaleY`, `lpBoundaryLayerZ`), and the printed forms with the bounds (7.39), (7.42) and (7.47) are the
  `_random_statement`s. The rows are proved only by the printed forms; the deterministic forms are library steps.
- **Exponents.** `p'` with `1/p' = 1/2 - 1/p + 1/q` (`lpTwoScaleExponent`), so that the corrector norms are taken at the
  Hölder exponent `pq/(q-p)` of `L^q × L^{pq/(q-p)} ⊆ L^p`. `α ≤ 1` (the library norm `sobolevOnePlusNorm`, as in
  Lemma 6.13) in the main statements; for `α > 1` (the print: `α ∈ (0, ∞)`) `lemma_7_18_random_gt_one_statement`
  (`Ch07/Sec03/Lemma718AlphaGtOne.lean`, the norm (B.3) `sobolevNormWeak`) follows from
  `lemma_7_18_random_statement` (`lemma_7_18_random_gt_one_of`)
  by the reduction to `α = 1` (the print's own reduction in Theorem 6.11, p. 264).
  The deterministic Lemma 7.18 and Theorem 7.16 also allow `q = ∞`.
- **Proposition 7.17 (printed form correct).** The deterministic form needs `ε^α (1 + X_{ε,p'})`, as (6.24): the
  term `(a^ε - ā)∇(u - ζ_ε ∗ u)` carries no corrector factor, and a laminate with period `ℓε` (`a = (3/2 + ½ sin(2πx₁/(ℓε))) I`,
  `u` oscillating at the same period) gives a left side `≥ c ℓ^α ε^α` against `ε^α X ≲ ε^α ℓ`. The printed (7.42)-(7.44)
  need no correction: `Z` is existential, and `C(1 + X)` satisfies (7.42) since a constant is `O_s(C|log ε|^{1/2})` and
  `O_{2+δ}(C)` for `C` large. `B_2` is the ball of the supremum norm of `Vec d`, a larger set than the Euclidean ball (as in
  `theorem_7_7_statement`). The statement also asserts that `w^ε` has a weak gradient (the print takes `w^ε ∈ H¹_loc` for
  granted).
- **E2 (p. 295), print slip.** The proof of Proposition 7.17 bounds `‖ζ_ε ∗ ∇u - ∇u‖_{L^p(B_2)}` by
  `C ε^α ‖∇u‖_{W^{α,p}}` and then by `‖u‖_{W^{1+α,q}}`; `W^{α,q}` does not embed in `W^{α,p}` for fractional `α`. Read
  `W^{α,q}`: Lemma 6.8 with the exponent `q` and Hölder on a bounded set give the same conclusion.
- **Lemma 7.18 on `U`.** The left side is `‖ζ_ε ∗ 1_U |∇T_ε|²‖^{1/2}_{L^{p/2}(U)}`, at most the print's
  `‖ζ_ε ∗ |∇T_ε|²‖^{1/2}_{L^{p/2}(U)}` of (7.48), and it is what the proof of Theorem 7.16 uses ((7.57) has
  `ζ ∗ 1_U |a^ε ∇T_ε|²`). It uses `∇T_ε` in `U` only, so the layer norms are those of the inner layer of Section 6.3. The
  passage (7.58) from the scale `ε X(·/ε)` to the scale `ε` (p. 299, "from the properties of `X`") holds with norms on
  `U`: a Lipschitz domain has interior density, `∫_U ζ_ε(z - y) dz ≥ c₀(U, d)` for `y ∈ U`, which with Fubini bounds
  `ζ_ρ ∗ 1_U h` and `M_ρ(1_U h)` on `U` by the maximal function of `1_U · ζ_ε ∗ 1_U h` for `ρ ≥ ε`.
- **E5 ((7.47), `d = 2`, `α ≤ 1/q`), minor.** The proof's (7.51) gives `R(ε)^β = ε^β |log ε|^{β/2}`, not `ε^β`. Since the
  binding constraint is then the strict `β < 1/p + α - 1/q`, running the proof with some `β' ∈ (β, 1/p + α - 1/q)` absorbs
  the logarithm, so (7.47) holds as printed. Where (7.46) allows `β ≤ 1/p - 1/q`, the exponent fed to Lemma 6.14 is
  `≤ 0` and the trivial bound replaces it; the deterministic form takes `γ ∈ [0, 1/q]`. For `d > 2` the random form runs
  Lemma 6.14 at the printed exponent `β − 1/p + 1/q` (p. 297), clamped at `0`; the slack `β'` is used only for `d = 2`
  (`exists_lpBoundaryLayer_rate` (private), `Ch07/Sec03/RandomForms.lean`).
- **E4 ((7.39), `d = 2`, `α = 1/p`), the case `α = 1/p`.** The statement puts `α = 1/p` in the first line
  (`ε^α |log ε|^{1/2}`): the proof's term `ε^α X_{ε,p'}` is
  of that order there, larger than the second line's `ε^{1/p} |log ε|^{1/(2p)}`.
- **`p ∈ (2, ∞)` in Theorem 7.16.** The print has `p ∈ [2, ∞)`. The proof applies Theorem 7.7,
  which fails at `p = 2` (`theorem_7_7_maximal_statement`), and Proposition 7.17 and Lemma 7.18, which the print
  states for `p ∈ (2, ∞)`; whether (7.41) itself holds at `p = 2` is not decided here.
- **Theorem 7.16, the printed form.** One choice of correctors for every `ε` (as in Section 6.3); the interior and boundary
  estimates above the scale `ε X_ε(·/ε)` are hypotheses at each `ε`, their almost sure validity being part of
  `IsBoundaryLipschitzScale`. `Y_ε` does not depend on the scale. `1 < Λ` as in Theorem 7.7. The domain is a bounded
  `C^{1,γ}` domain, entering through the boundary scale only, whose existence (`boundaryLipschitzScale_exists_statement`)
  is proved from Theorem 3.26 with one constant at every boundary point (`boundaryLipschitzScale_exists_of_uniform`;
  entry "The random scale (D1)" in Section 7.2).
- **The stochastic input.** `section_7_3_stochastic_input_statement` is not a statement of the book: Section 7.3 uses
  (6.25) (p. 295, "as explained in Remark 6.5") on a neighbourhood of `U` and (6.47) on the layer of `U` at the exponent
  `p'`, for the same correctors, while the Section 6.3 input gives one choice of correctors per set. It bounds
  `X_{ε,p}(V)` on a bounded `V` and the corrector, flux and corrector-gradient layer norms of `U` for one choice of
  correctors; `section_6_3_stochastic_input_statement` is its case `V = U`. Its proof is that of the Section 6.3 input.
- **The random forms at fixed `d` and `Λ`** (`Ch07/Sec03/RandomForms.lean`): `section73StochasticInputAt`,
  `proposition717RandomAt`, `lemma718RandomAt` and `theorem716RandomAt` are the bodies of the four statements at fixed
  `d` and `Λ` (token-identical), and each statement is `∀ d Λ, 2 ≤ d → 1 ≤ Λ → <form> d Λ` (`1 < Λ` for Theorem 7.16;
  `..._iff_forall`, `Iff.rfl`). The implications `proposition717RandomAt_of_section73StochasticInputAt` (`2 ≤ d`,
  `1 ≤ Λ`), `lemma718RandomAt_of_section73StochasticInputAt` (`2 ≤ d`) and
  `theorem716RandomAt_of_section73StochasticInputAt` (`2 ≤ d`, `1 < Λ`) take the input at that `d` and `Λ` and the
  deterministic statement as a hypothesis, and for Theorem 7.16 also the scale
  `boundaryLipschitzScale_exists_statement`; their proofs are the proofs of the printed forms, which use the
  input once at one `d`. `proposition_7_17_random_of`, `lemma_7_18_random_of` and `theorem_7_16_random_of`
  are these implications at every `d` and `Λ`. The differences of form of the printed forms
  (DEVIATIONS.md, the rows of `Ch07/Sec03/RandomForms.lean`) are steps of the implications.
- **The stochastic input of Section 7.3 for `d ≥ 3`, and the random forms by dimension**
  (`Ch07/Sec03/Section73InputThreeLe.lean`): `section73StochasticInputAt_of_three_le` proves
  `section73StochasticInputAt d Λ` for `d ≥ 3`, `Λ ≥ 1`, by the route of `section63StochasticInputAt_of_three_le`
  (entry "The stochastic input of Section 6.3 for `d ≥ 3`" in Section 6.4), with `δ` and the correctors of
  `exists_stationaryCorrectorFields`: the majorant of `X_{ε,p}(V)` ((6.25)) on the bounded set `V`, the layer
  majorants of `U` ((6.46)-(6.47)) unchanged; no new mathematics. With the implications above, the random forms of
  Proposition 7.17 and Lemma 7.18 are proved for `d ≥ 3`: `proposition717RandomAt_of_three_le`,
  `lemma718RandomAt_of_three_le` (`proposition717RandomAt d Λ`, `lemma718RandomAt d Λ` for `d ≥ 3`, `Λ ≥ 1`).
  `theorem716RandomAt_of_three_le` (`theorem716RandomAt d Λ` for `d ≥ 3`, `Λ > 1`) takes
  `boundaryLipschitzScale_exists_statement` as an explicit hypothesis (not a statement of the book; proved from
  `theorem_3_26_uniform_statement` as in Section 7.2). The combination
  `theorem_7_16_random_of_uniform` then requires the deterministic estimate and stochastic input.
  `section63StochasticInputAt_of_section73StochasticInputAt` is the case `V = U`.
- **Assembly in all dimensions.** `section_7_3_stochastic_input` gives
  `proposition_7_17_random`, `lemma_7_18_random` and `lemma_7_18_random_gt_one`.
  Together with `boundaryLipschitzScale_exists_of_uniform_of_one_le` this gives
  `theorem_7_16_random_of_one_le` in the range `p > 2`.
- **The planar stochastic input of Section 7.3** (`Ch07/Sec03/Section73InputTwo.lean`).
  For `Λ ≥ 1`, `section73StochasticInputAt_two_of` uses (4.7) and (6.16) with the same correctors,
  the (6.25) bound on the bounded set `V`, and the layer bounds on `U`. Theorem 4.1 supplies (4.7)
  via `theorem_4_1_oscillation_sqrtLog`. The second input is `proposition_6_2_oscillation_sqrtLog`.
  This gives the conditional `proposition_7_17_random_d2_of` and `lemma_7_18_random_d2_of`.
  Theorem `theorem_7_16_random_d2_of` also takes the boundary scale and `Λ > 1`.
  For `α > 1`, `lemma718RandomGtOneAt_of_three_le` and `lemma718RandomGtOneAt_two_of` in
  `Ch07/Sec03/Lemma718AlphaGtOneByDimension.lean` apply the order-one reduction in each dimension.
- **Other deviations.** `aBar` is a hypothesis of the deterministic forms (as in `theorem_6_11_statement`); the norms of
  Proposition 7.17 and Lemma 7.18 are unnormalized, that of Theorem 7.16 normalized (as in Theorem 7.7); the domain of
  Lemma 7.18, unnamed in the print, is a bounded Lipschitz domain; corrector norms are in the lattice form (6.23).
- **Proofs.** The step after (7.57) ("it is easy to see from the properties of `X`"), from the scale `ρ ≥ ε` to the
  scale `ε` on `U` (`exists_scaleComparison_of_isLipschitzDomain`, `Ch07/Sec03/ScaleComparison.lean`): only `ρ ≥ ε` is used,
  with the interior density of the Lipschitz domain `U` against the mollifier and Lemma D.4. Lemma 6.9 in `L^{p/2}` form after a
  second mollification (`exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le`,
  `exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le`, `Ch07/Sec03/LocalTwoScaleBounds.lean`): the norms
  `‖ζ_ε ∗ (1_L |f ζ_ε ∗ g|²)‖_{L^{p/2}}` and `‖ζ_ε ∗ (1_L |f ∇(ζ_ε ∗ g)|²)‖_{L^{p/2}}` bounded with the lattice norm of `f` at
  the exponent `qp/(q-p)`, by the print's route: Lemma 6.9 on `B_{κε}(z) ∩ L` at every centre `z` (`κ = 2` for 7.17, `κ = 1`
  for 7.18), Hölder's inequality over the centres and Jensen's inequality for the local norms (Fubini over the centres);
  difference of form: the integral over the centres of the local lattice norms is compared with the lattice norm `X_{ε,p'}`
  of the statements (`DEVIATIONS.md`). With these,
  `proposition_7_17` (`Ch07/Sec03/Proposition717.lean`: the pointwise bound of `F^ε`, Young's inequality for the mollifier and Lemma 6.8
  at the exponent `q` for the first term (print slip E2: `W^{α,q}` for the printed `W^{α,p}`; form: steps (7.45), (6.25) and
  `Z` of the deterministic statement, `DEVIATIONS.md`), the second-mollification bound for the corrector term) and `lemma_7_18`
  (`Ch07/Sec03/Lemma718.lean`: (7.50) squared on the inner layer, the second-mollification bounds on the layer, the layer norms at `p'`
  and Lemma 6.14 with `β = γ`; `q = ∞` included). Theorem 7.16 (`theorem_7_16_of_proposition_7_17_lemma_7_18`,
  `Ch07/Sec03/Theorem716.lean`; `theorem_7_16`, `Theorem716Final.lean`) by the book's proof, with (7.58)-(7.60) a departure from the printed proof,
  erratum 7.16-(7.58)-(7.59) (`exists_maximal_le_t716` (private): (7.58'), (7.59'), (7.60') in the printed grouping
  with the energy terms
  `‖F^ε‖²_{L̲²(U)}`, `‖∇T^ε‖²_{L̲²(U)}` kept, then all terms to the scale `ε`; see DEVIATIONS.md); two points the print leaves tacit:
  `F^ε ∈ L²(U + B_1)` (needed for Theorem 7.7 and for the mollification on `U`) follows from (6.35) at the exponent `q` when the right
  side of (7.41) is finite, and Proposition 7.17 is applied with `V = U` (its corrector norm on `U + B_1` is at most the one on `U + B_2`
  in `Y_ε`).
  Differences of form (DEVIATIONS.md): Theorem 7.7 cited in its global deterministic form, as
  quoted on p. 298; Proposition 7.17 applied on `V = U` in place of the printed `B_2`.

## Section 10.1: Definition 10.2 (`Ch10/Sec01/VariationalRepresentation.lean`)

- Definition 10.2: `QSH.VariationallyRepresents F φ`, with the convexity of `(p, q) ↦ F(p, q)` on
  `ℝ^d × ℝ^d`.
- The quadratic form (10.7) is `QSH.linearRepresentative a`, for a constant matrix `a` (the book's
  `a(x)` at a fixed `x`), with `s` and `m` the symmetric and antisymmetric parts of `a`
  (`symmetricPart`, `antisymmetricPart`). For `a` with `ξ·aξ > 0` for `ξ ≠ 0`, the identity
  `A(p, q) - p·q = ½ (a p - q)·s⁻¹(a p - q)` (`linearRepresentative_sub_dot`, the computation
  before (10.7)) gives (10.10) and (10.11), and with the convexity of nonnegative quadratic forms
  (`convexOn_dotProduct_mulVec`), `variationallyRepresents_linearRepresentative`.

## Section 8.1: Lemma 8.1 (`Ch08/Sec01/ParabolicSolutions.lean`, `Ch08/Sec01/FluxEnergy.lean`, `Ch08/Sec01/ParabolicCutoff.lean`, `Ch08/Sec01/CaccioppoliSlice.lean`, `Ch08/Sec01/CaccioppoliEnergy.lean`, `Ch08/Sec01/Lemma81.lean`)

- Space-time points are written `(x, t)`, space first, as in the parabolic part of the elliptic
  regularity library. `Q_r = I_r × B_r` is `parabolicCylinder d r = B_r ×ˢ (-r², 0]`.
- `H¹_par(Q_{2r})` of (8.2) is `PDE.ParH1Function (B_{2r}) (I_{2r})` of the elliptic regularity
  library: a function of `L²(I; H¹(U))` given by its representative which is weakly continuous in
  time, every time slice being in `L²_loc(U)`. Every function of `H¹_par` has such a representative
  (`H¹_par ⊆ C(Ī; L²(U))`); for a weak solution, `∂ₜu ∈ L²(I; H⁻¹(U))` follows from the equation.
- The right-hand side `u* ∈ L²(I_{2r}; H⁻¹(B_{2r}))` is written `u* = ∇·F` with
  `F ∈ L²(Q_{2r}; ℝ^d)`; every element of `L²(I; H⁻¹(U))` for a bounded `U` has this form (Riesz
  representation in `H¹₀(U)`). The weak formulation (8.6) is `IsParabolicSolution a U I u F`:
  `∫ (-u ∂ₜφ + (a∇u + F) · ∇φ) = 0` for every `C¹` test function `φ` with compact support in
  `U × (I₋, I₊)`, which is the book's formulation tested against `L²(I; H¹₀(U))`. The norm
  `‖u*‖_{L̲²(I; H̲⁻¹(U))}` is `timeNegativeSobolevNorm I U F`, the volume-normalized `L²` norm in time
  (in `[0, ∞]`, a lower integral) of the normalized `H⁻¹(U)` norm `negativeSobolevOneNorm 2 U 0 F(·, t)`
  of (0.29).
- `QSH.lemma_8_1` (for `d ≥ 1`, `Λ ≥ 1`): (8.8) as printed; and (8.9) as corrected by erratum
  8.1-(8.9): for every `s ∈ I_r`,
  `‖u(s, ·)‖_{L̲²(B_r)} ≤ C r ‖∇u‖_{L̲²(Q_{2r})} + C ‖u‖_{L̲²(Q_{2r})} + C r ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}`,
  the normalized form of `sup_s ‖u(s)‖_{L²(B_r)} ≤ C ‖∇u‖_{L²(Q_{2r})} + C r⁻¹ ‖u‖_{L²(Q_{2r})} + C ‖u*‖`.
  The printed (8.9), without the `‖u‖` term, fails for `u = 1`, `u* = 0` (left side `1`, right side
  `0`); its proof (p. 305) drops, in the step "we get", the terms
  `C r⁻² ∫_{Q_{2r}} u²` of the estimate it repeats (the term `∫ η_r |∂ₜη_r| u²` carries `η_r`, not
  `η_r²`, and cannot be absorbed). The time slice is that of the weakly continuous representative,
  for which the book's supremum over `s ∈ I_r` is the bound at every `s`.
- The stronger slice bound `‖u(s, ·)‖_{L̲²(B_r)} ≤ C ‖u‖_{L̲²(Q_{2r})} + C r ‖u*‖` (the right side
  estimated as for (8.8), without the step "differently") is kept as the library lemma
  `QSH.parabolicCaccioppoli_slice_le`; it is not the book's (8.9) and the book does not use (8.9).
- Proof: the book's. The energy identity for `η_r² u` (`fluxEnergyIdentity`, for any equation
  `∂ₜu = ∇·G` with square-integrable flux) is obtained from the library's abstract energy identity
  (`PDE.Parabolic.Energy.Data.energy_identity`), whose hypotheses follow from the weak slice identity
  `fluxWeakSlice` (the library's Lemma 5.5, proved there for `G = a∇u`, with the same proof for any
  `G`). The cutoff is `η_r(x, t) = θ(t) ζ(x)` with `θ` the smooth transition from `t = -3r²` to
  `t = -r²` and `ζ` the library's ball cutoff of `B_r` in `B_{3r/2}` (`parabolicCutoff`). The pairing
  with `u*` at each time is bounded by `|B_{2r}| ‖u*(t)‖_{H̲⁻¹} ‖η_r² u(t)‖_{H̲¹}`
  (`abs_integral_pairing_le_of_h10`) and Young's inequality (`slicePairing_le`); the cross term
  `2 η_r u ∇η_r · a∇u` by Young's inequality; then absorption (`parabolicCaccioppoli_energy`) and
  normalization.
- Proof of (8.9): the book's steps with the dropped terms kept. The test function `η_r² u 1_{t<τ}`
  at every `τ ∈ (-3r², 0]` (the energy identity on `(-3r², τ]`); the right-hand side of the weak
  formulation estimated from below "differently": `η_r² ∇u · a∇u ≥ 0`, `|a∇u| ≤ Λ|∇u|` and Young's
  inequality give `∇u · a∇(η_r² u) ≥ -C |∇u|² - (32 r²)⁻¹ η_r² u²` (`parabolic_flux_lower_grad`,
  `parabolicCaccioppoli_identity_grad`), and `(32 r²)⁻¹ ∫_{Q_{2r}} η_r² u² ≤ (3/32) sup_t ∫ η_r² u²(t)`;
  the time-derivative term `C r⁻² ∫ u²` and the pairing term as for (8.8) are kept; then the
  supremum over `τ` (`parabolicCaccioppoli_energy_step` at each `τ`, the Fubini bound
  `setIntegral_prod_Ioc_le`) and the absorption (`parabolicCaccioppoli_energy_sup`) and normalization.
  Young's inequality is applied pointwise, which gives the printed integral bound
  `C ‖∇η_r ∇u‖ ‖u η_r‖ ≤ C ‖∇u‖² + (16 r²)⁻¹ ∫ η_r² u²` after integration.
- Lemma 8.1 on translated and taller cylinders (`Ch08/Sec03/InteriorParabolicCaccioppoli.lean`). Filled gap: the book
  states Lemma 8.1 only on the backward cylinders `Q_r(t, x)` (pp. 303–304) and leaves other cylinders to the reader.
  - `parabolicCaccioppoli_energy_cylinderAt`: Lemma 8.1 for `u − c` on `Q_{2r}(x, t)` inside `U × I`, by restriction, the
    parabolic affine map to radius `1/2`, `H⁻¹ ≤ L²` for `∇·F`, and the change of variables back.
  - `parabolicCaccioppoli_energy_cylinderIoc`: the same on `B_r(x) × (t₁, t₂]` with `r² ≤ t₂ − t₁ ≤ 2r²`, right side on
    `B_{2r}(x) × (t₁ − 3r², t₂]`, from two backward cylinders. `C = 2C₀(d, Λ)`.
  Form: (8.8) and (8.9) combined into one inequality for each `s`. It applies when the solution's time set contains `t₂`;
  for the truncated cylinders with top `t = 0` of the `Ioo` statement, only `t₂ < 0` is covered.

## Section 8.1: Lemma 8.2 (`Ch08/Sec01/Lemma82.lean`, `Ch08/Sec01/TimeMollification*.lean`, `Ch08/Sec01/SliceGradientEstimate.lean`)

- As printed (DEVIATIONS rows "Lemma 8.2" and
  "Lemma 8.2, step 1"). The proof is the printed proof (pp. 306–307). It does not use the library slice estimate
  `PDE.Parabolic.slice_estimate`. Step 1 is a marked difference of form: the book obtains `∂ₜu ∈ H¹_par` from difference quotients in time, details left to
  the reader (p. 306); here time derivatives are handled by backward mollification in time,
  `κ ⋆ₜ u (x, t) = ∫ κ(s) u(x, t − s) ds` with `κ` supported in `[0, ε]` (`timeMollify`), which only uses
  `u` on the cylinder; `κ' ⋆ₜ u` is the weak time derivative, an energy function and a solution, and
  `κ ⋆ₜ ∇u` is differentiable in time with derivative `κ' ⋆ₜ ∇u` (`timeMollify_hasDerivAt_ae`).
- `lemma_8_2_of_weakTimeDerivative`: for a solution in `Q_r` with zero right-hand side whose weak time
  derivative (`IsWeakTimeDerivative`) is in `H¹_par` and solves the same equation, and with the time
  derivative of a representative of `∇u` given by a representative of `∇∂ₜu`, for almost every
  `t ∈ (−(3r/4)², 0]`, the normalized `L²(B_{3r/4})` norm of `∇u(·, t)` is at most `C` times the
  normalized `L²(Q_r)` norm of `∇u`, with `C` depending only on `d` and `Λ`. It rescales to the unit
  cylinder and follows the printed steps there (`slice_estimate_unit`):
  (8.11) for `∂ₜu` on translated cylinders by Lemma 8.1 (`caccioppoli_sliceCyl`); (8.12) by the time
  integration of `d/dt ∫_{B_ρ} |∇u|²` (`slice_energy_time_bound`); the test with `η∂ₜu`, `η = ζ²`,
  Cauchy-Schwarz, (8.11) with `Q_{4s}` and Young (`dt_test_bound`, `dt_local_bound`); the covering with
  overlap `N(d)` (`exists_cylinder_cover`), `ε = 1/(2N(d))` and Lemma C.6 (`covering_step`,
  `iteration_bound_lemma_C_6`), combined with (8.11) and (8.12) (`slice_local_bound`); the covering for
  (8.10).
  Print slip: in "using again (8.11)" (pp. 306–307), `⨍_{Q_{2s}} |∇∂ₜu|²` is bounded by
  `⨍_{Q_{4s}} |∂ₜu|²`, not `⨍_{Q_{2s}}`; the covering works unchanged with `Q_{4s}(t_j, z_j) ⊂ Q_{4σr}`.
- `timeMollify_isWeakTimeDerivative`: the weak time derivative of `κ ⋆ₜ u` is `κ' ⋆ₜ u`;
  `timeMollify_slice_limit`: a bound on the time slices of `κ_ε ⋆ₜ F` uniform in `ε` passes to `F`
  for almost every time. `exists_timeMollify_parH1` and `timeMollify_isParabolicSolution`: `κ ⋆ₜ u` is an
  energy function and a solution on a smaller cylinder.
- `lemma_8_2`: for a solution in `Q_{2R}`, for almost every `t ∈ (−R², 0]`, the normalized `L²(B_R)` norm of
  `∇u(·, t)` is at most `C(d, Λ)` times the normalized `L²(Q_{2R})` norm of `∇u`. The book's supremum
  over `t` becomes an essential supremum, since `∇u` is defined up to null sets of `Q_{2R}`. The proof
  applies `lemma_8_2_of_weakTimeDerivative` to `ρ_ε ⋆ₜ u` on `Q_{r_ε}`, `r_ε² = 4R² − ε`, bounds its
  energy by that of `u` (Jensen, `integral_euclideanSq_grad_mollify_le`), and lets `ε → 0`.

## Section 8.2: Theorem 8.3 and Lemmas 8.4-8.6, statements (`Ch08/Sec02/Statements.lean`)

- **Form.** Theorem 8.3 is the parabolic analogue of Theorem 2.18 (p. 307), built with the infinite-volume correctors. As in
  Section 6.3 the lemmas and (8.21) are deterministic, with correctors as data (`IsCoordinateCorrectorFamily`) and the quantity
  `E(ε)` explicit (`cauchyDirichletCorrectorError`); the printed (8.13) is `theorem_8_3_random_statement`, and
  `section_8_2_stochastic_input_statement` is its input from Lemma 3.17 ((3.85), p. 314). The parabolic spaces: `H¹_par` with
  the norm (8.3) (`parH1Norm`), `H¹_par,⊔` as `H¹₀` slices with zero weak initial trace (`IsParabolicDirichletZero`), `W^{1,p}_par`
  with `∂ₜf = ∇·G` and the norm (8.5) (`IsParabolicW1pData`, `parabolicSobolevNorm`), the residual norm in `L²(I; H⁻¹(U))` as an
  infimum over representing fields (`parabolicResidualNorm`).
- **E1, print error: the corrector in (8.14).** With `φ^ε` of (6.17), Lemmas 8.4-8.6 fail: for a layered field, `α(x₁)(1 + φ') ≡ 2`,
  the correctors are `φ_{e₁} = (x₁ - 1/(2ε))₊` and `φ_{e_j} = 0`, so `E(ε) = 0` on `□₀`, while `εφ^ε ≡ -κ ≠ 0` on `□₀`; for
  `f(x, t) = x₁` (then `u = f`) the expansion gives `w - u = -κη`, whose `L̲²(I × U)` norm tends to `κ` as `r → 0`, and the right
  sides of (8.18) and (8.20) tend to `0`. The expansion (8.14) is stated with the corrector of mean zero on `□₀`
  (`cubeNormalizedCorrector`). Theorem 8.3 is not affected.
- **E2, the norm in (8.19).** Apply `necas_triadicCube_zero` to the corrector with
  zero cube average. In `Ch08/Sec02/CorrectorErrorNecas.lean`,
  `scalarRms_lemma84Corrector_le_printed` bounds the oscillation by the negative
  Sobolev norm of the gradient. The term in `cauchyDirichletCorrectorErrorPrinted`
  therefore controls the one in the auxiliary oscillation estimate. In Lemma 8.6,
  Step 1 uses `negativeSobolevOneNorm_lemma86Grad_le_printed` and
  `timeVectorNegativeSobolevNorm_lemma86Grad_le_printed` directly. Step 2 uses E7 below.
- **(8.16), the interior bounds** (`CaloricInteriorBounds.lean`, `CaloricInteriorGrad.lean`). [53, Thm 9 §2.3] (bound by `u`)
  applied to the caloric `∂_j u` + Jensen gives the printed bound by `‖∇u‖` (gap in the print); the cited theorem is proved by
  the Sec 8.3 cutoff/heat-kernel representation (`caloricUnitCommutatorIntegral`).
- **E3, print slip ((8.16)).** The right side should be `‖f‖_{H¹_par(I × U)}`, not `‖∇f‖_{L²(I × U)}`: for `f = t - t₀`, `∇f = 0` while
  `∇u ≢ 0`. The proofs of Lemmas 8.4 and 8.6 use the corrected form. No statement changes.
- **E4 ((8.17)).** The global Meyers exponent depends on `U` (erratum E-1.62-delta0: (1.62) cites
  Theorem C.7, which gives `δ₀(U, d, Λ)`): the deterministic forms carry `δ ≤ δ₀(U, d, Λ)`, and in (8.13) `β`
  depends on `U`, as in `theorem_2_18`. The book cites (8.17) ([7, Prop. B.2]); it is used only for the constant-coefficient solution
  `u` (Lemmas 8.4 and 8.6, pp. 311 and 314).
- **`U ⊆ □₀`** instead of the print's `U ⊆ B_{1/2}` (stronger, with the same proof; as Theorem 2.18).
- **E5 (Hölder step of Lemmas 8.4 and 8.6, pp. 311 and 314).** The set is `{η ≠ 1}`, not `{η = 1}`.
- **The constant of the Hölder step.** The printed `C(δ, d, Λ)` of Lemmas 8.4 and 8.6 must depend on `U`
  (and `I`) through `|{η ≠ 1}| ≤ |I||U \ U_{2r}| + 4r²|U|`; difference of form (DEVIATIONS.md).
- **E6 (flux identity of Lemma 8.6, p. 313).** The term is `(1 - η)(a^ε - ā)∇u`.
- **E7 (Lemma 8.6, the `L²` bound of `w^ε - u`, p. 313).** `‖w^ε - u‖_{L²} ≤ C‖∇w^ε - ∇u‖_{L²(I; H⁻¹(U))}` does not hold with `C`
  independent of `r` (for `g ∈ H¹₀(U)`, `‖∇g‖_{H⁻¹(U)} ≤ √d‖g - (g)_U‖`, which is `O(r^{1/2})` for a cutoff); the proof bounds the
  term directly. Departure from the printed proof, erratum E7: `w^ε - u = ∑_k (η∂_{x_k}u) εφ̃^ε_k` (`parabolicTwoScaleExpansion_sub`) and
  `‖∑_k ψ_k Φ_k‖_{L̲²} ≤ ∑_k ‖ψ_k‖_{L^∞} ‖Φ_k‖_{L̲²}` (`spaceTimeMeanLpNorm_sum_mul_le`, erratum E7 in its docstring),
  with (8.19) on `U`: `‖w^ε - u‖_{L̲²(I × U)} ≤ M |U|⁻¹ E(ε)` (`ofReal_scalarRms_lemma86_le`, the same erratum),
  `Ch08/Sec02/Lemma86.lean`.
- **Lemma 8.5, proof** (`Ch08/Sec02/Lemma85.lean`, `Ch08/Sec02/Lemma85Boundary.lean`). `lemma_8_5 : meyers_8_17_statement →
  lemma_8_5_statement`, proved given (8.17) as Lemma 8.4 (`lemma_8_5_of_inputs` with `expansion_parabolicDirichletZero`, the
  membership `u - w^ε ∈ H¹_par,⊔` of p. 312, a filled gap). Steps in the printed order (p. 312): the energy chain
  (`lemma85_energy_le`; `∫_I⟨∂ₜz, z⟩ ≥ 0` by E9), step 4 through the `L²` representative of the residual (difference of form,
  DEVIATIONS row "Lemma 8.5, step 4"), the Poincaré step (`lemma85_poincare_step`; constant `C(U)`, DEVIATIONS row
  "Lemma 8.5"), the time derivative as printed (`lemma85_time_derivative_le`, step 6 as printed:
  `‖∂ₜz‖ ≤ ‖a^ε∇z‖_{L̲²} + ‖(∂ₜ - ∇·a^ε∇)w^ε‖`, constant 1 on the residual; Filled gap: the triangle inequality of the
  residual norm `parabolicResidualNorm_add_le` and `res(z) = res(w^ε)` by the equation of `u^ε`, `parabolicResidualNorm_sub_eq`,
  `Ch08/Sec02/ResidualTriangle.lean`), the combination (`exists_parH1Norm_sub_le_residual`) and the appeal to Lemma 8.4.
- **Lemma 8.6, proof** (`Ch08/Sec02/Lemma86.lean`). `lemma_8_6_of_inputs : meyers_8_17_statement → lemma_8_6_statement`, as
  `lemma_8_4_of_inputs`: multipliers `ψ_k = η∂_{x_k}u` with (8.16) (`exists_lemma84_multipliers_slices`); step 1
  (`timeVectorNegativeSobolevNorm_lemma86Grad_le`, pp. 312–313); step 2 by E7; the fluxes (pp. 313–314): identity
  `ae_flux_sub_eq_lemma86` (E6), terms 1-2 (`negativeSobolevOneNorm_lemma86Flux_le`), term 3 by Hölder with `|{η ≠ 1}| ≤ Cr` (E5)
  and (8.17) (`timeMeanL2_lemma84Term4_le`); `‖∇u‖_{L̲²}` by the energy estimate (E3). All multiplier bounds are taken at the
  largest power `r^{-2-(2+d)/2}` (`r < 1`).
- **The expansion as an `H¹_par` function** (`Ch08/Sec02/Expansion.lean`). Lemmas 8.4-8.6 take `w ∈ H¹_par(I × U)` equal almost
  everywhere to (8.14); the print uses `w^ε` as such a function without comment (p. 308). Filled gap: `expansion_exists`
  (`expansion_exists_statement`), with `w = u + ∑_k ψ_k Φ_k`, the multipliers `ψ_k = η∂_{x_k}u` of (8.16)
  (`exists_lemma84_multipliers_slices`) and `Φ_k = εφ̃^ε_{e_k}`: the gradient by the product rule with a `C¹` factor
  (`HasWeakGradient.mul_contDiff_one`), the weak continuity in time by dominated convergence.
- **Theorem 8.3, proof of (8.21)** (`Ch08/Sec02/Theorem83.lean`, p. 314). `theorem_8_3_of_meyers : meyers_8_17_statement →
  theorem_8_3_statement`, proved given (8.17), through `theorem_8_3_of_inputs` with `expansion_exists`. As printed: "we deduce from
  Lemmas 8.5 and 8.6", by the triangle inequality through `w^ε` with the cutoff of (8.15) (`exists_cauchyDirichletCutoff`, `K = K₀`),
  `δ₀` the smaller of the two exponents, `‖∇g‖_{L̲²(I; H̲⁻¹(U))} ≤ d|U|^{1/d}‖∇g‖_{L̲²}` and `|(a^ε∇g)_i| ≤ dΛ|∇g|` for the parts
  `∇(u^ε - w^ε)` (`timeVectorNegativeSobolevNorm_sub_le`), and `r^{-2-(2+d)/2} ≤ r^{-3-(2+d)/2}` (`r < 1`). The time norm is a
  lower integral (the `H̲⁻¹(U)` norms of slices are not known to be measurable); its triangle inequality with one measurable
  summand is `timeMeanL2_add_le_of_aemeasurable`. The passage from (8.21) to (8.13) (p. 314) is `theorem_8_3_random_of`.
- **E9, minor.** Lemma 8.5's chain drops a sign; the first and third bounds of Lemma 8.4 are not sharp; the energy argument uses
  `∫_I⟨∂ₜz, z⟩ = ½‖z(t₁)‖² ≥ 0` for `z ∈ H¹_par,⊔`, not said.
- **E10.** The `1 + X` correction of (6.24) does not recur: the term `(1 - η)(a^ε - ā)∇u` is bounded separately by `r^{δ/(4+2δ)}`.
- **E11.** Not an erratum; the regime εX_s > 1 is filled by (3.86), the volume ratio and the Poincaré
  inequality on □_{1/ε} (`section_8_2_stochastic_input_two_regimes`, used by `theorem_8_3_random_of`).
- **(8.17), pieces of the cited proof** (the book cites [7, Prop. B.2] and prints no proof, p. 309; the proof is for
  constant coefficients). Filled gaps, no printed step replaced.
  - The interior reverse Hölder inequality (`Ch08/Sec02/GlobalMeyersReverseHolder.lean`,
    `parabolicInteriorReverseHolder`): on `Q_r` inside `Q_{4r}`, `⨍_{Q_r}|∇v|² ≤ θ⨍_{Q_{4r}}|∇v|² + C_θ(...)` with the
    `2_*` term, `(⨍|G|)²` and `⨍|F|²`, `C_θ = C(θ, Λ, d)`. Giaquinta–Struwe: the Caccioppoli inequality at `r` and `2r`
    with the constant of the slice Sobolev–Poincaré inequality, the integrated slice inequality and the interpolation.
  - The energy inequality with Dirichlet zero data and a cutoff (`parabolicDirichletZeroCutoffEnergy`,
    `Ch08/Sec02/GlobalMeyersEnergyAssembly.lean`, with `SteklovAverage.lean`, `GlobalMeyersEnergy.lean`,
    `GlobalMeyersEnergySteklov.lean`, `GlobalMeyersEnergyLimit.lean`, `GlobalMeyersEnergyIntegrated.lean`): the weak
    equation tested with the Steklov average in time of the cut-off solution, then the limit of the averages. Form: a
    general flux `∂ₜv = ∇·G`, `G ∈ L²` (used with `G = ā∇v + F`); the Steklov average on all of `ℝ` with the zero
    extension.
  - The reverse Hölder inequality on every backward cylinder (`parabolicBackwardReverseHolder`,
    `Ch08/Sec02/GlobalMeyersBackwardReverseHolder.lean`): for `Q_{2r}(x, s)`, `s < t₁`, some `ρ ∈ [2r, 4r]` with
    `⨍_{Q_ρ}|∇v|₀² ≤ θ⨍_{Q_{4ρ}}|∇v|₀² + C_θ((⨍_{Q_{4ρ}}|∇v|₀^{2_*})^{2/2_*} + ⨍_{Q_{4ρ}}|F|₀²)` for the zero extensions;
    the interior, initial (`ρ = 2r`, `B_{8r} ⊆ U`) and lateral (`ρ = 4r`, exterior density at the scale `16r`) cases, the
    flux term by Jensen (`sq_setAverage_zeroExt_flux_le`). Filled gap.
  - The global Gehring step (`globalParabolicGehring`, `Ch08/Sec02/GlobalMeyersGehring.lean`): the route of Theorem C.7
    (p. 309). The extensions are cut at `c < t₁` (`cutZeroExt`), since the backward cylinders need a top below `t₁`;
    `C_r(x, t) ∩ {τ ≤ s} ⊆ Q_ρ(x, s)` and `Q_{4ρ}(x, s) ⊆ C_{17r}(x, t)` with `s = min(t + r², c)`, volume ratios at most
    `M = 2·17^{d+2}` (`cylinderComparisonConstant`); then `parabolicGehring_of_absorb` with `L = 17`, `q = 2_*`,
    `θ = θ₀²/M²`, `K = max 1 √(M³C_θ)`, and `c ↑ t₁` by monotone convergence. Result:
    `∫_{U×I}|∇v|^{2+ε} ≤ C∫_{U×I}|F|^{2+ε}`, `ε ∈ (0, δ]`, with `δ, C` depending on `d, Λ` and the density `a` of `U`.
    Filled gap.
  - (8.17) itself (`meyers_8_17 : meyers_8_17_statement`, `Ch08/Sec02/GlobalMeyersEstimate.lean`): `v = u - f`
    (`subParH1`) solves `∂ₜv = ∇·(ā∇v + F)`, `F = ā∇f - G`; the Gehring step with the exterior density of the bounded
    Lipschitz `U` (`exists_exterior_density_of_not_subset`), then `|∇u| ≤ |∇v| + |∇f|` and
    `|F| ≤ (|Λ| + 1)(|∇f| + |G|)`; `C = C_G^{1/(2+δ)}(|Λ| + 1) + 1`. Filled gap; no departure from the printed proof.
- **Theorem 8.3 and Lemmas 8.4–8.6.** `PrintedCorrectorError.lean` proves
  `lemma_8_4_printed`, `lemma_8_5_printed`, `lemma_8_6_printed` and
  `theorem_8_3_printed` with the printed error. The proof of (8.21) uses
  (8.19) and the triangle inequality. Lemma 8.5, Step 6 follows the print.
  The auxiliary versions `lemma_8_4`, `lemma_8_5_holds`, `lemma_8_6` and `theorem_8_3`
  use `meyers_8_17` in `Ch08/Sec02/Theorem83Proved.lean`. The random (8.13) is
  `theorem_8_3_random`.
  Consequences in the same module, each a reduction of the library applied to `theorem_8_3_random`: `theorem_8_7`,
  `remark_8_8`, `theorem_8_12_per_k_holds` (per-`k` form), `caloricGrowthSpace_dimension` (random half of (8.39)),
  `caloricA1Classification`, `theorem_8_20_of_scaleInputs` (Theorem 8.20 given `Theorem820ScaleInputs`).

## Section 8.3: Theorem 8.7 and Remark 8.8, statements (`Ch08/Sec03/Statements.lean`)

- **Theorem 8.7** (`theorem_8_7_statement`, p. 314): (8.22)-(8.24) in the random form of `theorem_3_3` (almost every
  coefficient field, a real scale `X ≥ 1` with `X ≤ O_s(C)`, the same `C` in (8.22) and (8.24), `Λ > 1`, `d ≥ 2`). The solution
  `u` is taken on the open time interval `(-R², 0)`: stronger than the print (an element of `H¹_par(Q_R)` restricts to it), it
  matches the use of (8.24) on the backward cylinders of Section 8.5, and its restriction to every smaller cylinder is again of
  this form. No printed proof (p. 316: "The proof of Theorem 8.7 requires the following parabolic version of Lemma 3.4"); the
  route is the proof of Theorem 3.3 transposed, as the book indicates: Theorem 8.3 in place of Proposition 3.2, Lemma 8.9
  (`lemma_8_9_halfCylinder`) in place of Lemma 3.4.
- **The tools of that route** (library statements, not book results): the caloric approximation
  `section_8_3_caloric_approximation_statement` (the parabolic Proposition 3.2, p. 74, the hypothesis of
  `lemma_8_9_halfCylinder` at scale `R`, exponent `α(d, Λ)` before `s` as in (3.11)-(3.13)); the interior parabolic Meyers
  estimate `interior_parabolic_meyers_statement`, in the form (3.14) (p. 74), used only where Theorem C.1 is used in the
  proof of Theorem 3.3; the existence for the Cauchy–Dirichlet problem with a constant matrix
  `cauchy_dirichlet_existence_statement` (Lions' theorem for `u - f`). The first two take `u` on `(-R², 0)`, as Theorem 8.7.
- `cauchy_dirichlet_existence` (`Ch08/Sec03/CauchyDirichletExistence.lean`, with `CauchyDirichletSource.lean`): proved given the
  source Lions lemma, the named hypothesis `exists_domain_parH1_solution_source` (the statement of
  `exists_domain_parH1_solution` with a source `F`); that hypothesis is discharged by
  `exists_domain_parH1_solution_source_holds` (`Ch08/Sec04/CauchyDirichletFieldSource.lean`:
  `CauchyDirichlet.exists_domain_parH1_solution_source` with the source extended by zero to the slab, `isSlabFlux_indicator`;
  filled gap, the print presupposes the solution). Filled gap: no printed proof (the analogue of the elliptic Dirichlet problem
  in the proof of Theorem 3.3). `w = f - u` solves `∂ₜw = ∇·(A∇w + G - A∇f)` with zero data; `u = f - w`.
- `interior_parabolic_meyers_divergence_statement` (`Ch08/Sec03/InteriorParabolicMeyers.lean`). The parabolic form of Theorem C.1 for a right side `∇·F` (as `theorem_C_1_divergence`,
  p. 473): for `d ≥ 1`, `Λ ≥ 1` there are `δ(d, Λ) ∈ (0, 1)` and `C(d, Λ)` with
  `‖∇u‖_{L̲^{(2+δ)∧p}(Q_{r/2})} ≤ C (‖∇u‖_{L̲²(Q_r)} + ‖F‖_{L̲^{(2+δ)∧p}(Q_r)})`, for `u` a weak solution on `B_r × (−r², 0)`.
  Not in the book (filled gap: the book proves Theorem 8.7 only as "the proof of Theorem 3.3", p. 316). It is the C.1-type
  input from which the (3.14) form `interior_parabolic_meyers_statement` is derived (Caccioppoli and translated
  cylinders).
- **Remark 8.8** (`remark_8_8_statement`, p. 315): (8.24) and (8.25) under the one scale `X_s` of Theorem 8.7, as printed
  ("for every `R ⩾ X_s`"); (8.25) for every weak solution `u ∈ H¹_par(Q_R)`, with the supremum over `t ∈ (-r²/4, 0)` an
  essential supremum, as in `lemma_8_2`. The deterministic step of the proof (p. 315: Lemmas 8.1 and 8.2, (8.24) at `2r`,
  the Poincaré inequality) is `remark_8_8_of_estimate_statement`, with `C(C₀, d, Λ)`.
- **(8.26)** (`equation_8_26_statement`, p. 315) as printed, the square inside the time average. **(8.27)**
  (`equation_8_27_statement`, p. 315) for every `ϕ ∈ C¹_c(B_R)` with `|∇ϕ| ≤ K R^{-(d+1)}`, `K` explicit (the
  normalization `∫ϕ = 1` is not used by (8.27)), and the print's right side read with the normalized norm, which is what its
  proof gives.
- **Theorem 8.7 / Remark 8.8: proved given the caloric approximation** (`Ch08/Sec03/Theorem87.lean`).
  `theorem_8_7_of_caloric : section_8_3_caloric_approximation_statement → theorem_8_7_statement` follows the route of
  `theorem_3_3` (pp. 76 and 316): the caloric approximation at every `ρ ∈ [X, R/2]` (for the restriction of `u` to
  `B_ρ × (-ρ², 0)`) is the hypothesis of `lemma_8_9_halfCylinder` with exponent `α(d - s)` and constant `max C 1`; the scale is
  `2X` (`O_s(2C)`). `remark_8_8_of_theorem_8_7 : theorem_8_7_statement → remark_8_8_statement` is Theorem 8.7 followed by
  `remark_8_8_of_estimate` (pp. 315–316), for a solution on `(-R², 0]` through its restriction to `(-R², 0)`. Reduction: the
  caloric approximation is a hypothesis.

## Section 8.3: Theorem 8.7 and Remark 8.8 from Theorem 8.3 (`Ch08/Sec03/Theorem87Assembled.lean`)

`theorem_8_7_of_theorem_8_3 (h83 : theorem_8_3_random_statement) (hsrc : ∀ d, exists_domain_parH1_solution_source d) :
theorem_8_7_statement` and `remark_8_8_of_theorem_8_3` (same hypotheses, `remark_8_8_statement`). The two inputs:
Theorem 8.3 in its random form (8.13), and the source form of the Lions existence lemma on a domain.
Both inputs are supplied in the proof of `theorem_8_7`.
The second is discharged by `exists_domain_parH1_solution_source_holds`: `theorem_8_7_of_theorem_8_3_only` and
`remark_8_8_of_theorem_8_3_only` (`Ch08/Sec04/CauchyDirichletFieldSource.lean`) are conditional on
`theorem_8_3_random_statement` only.
The book gives no proof of Theorem 8.7 beyond p. 316 ("The proof of Theorem 8.7 requires the following parabolic version of
Lemma 3.4"); the route is the proof of Theorem 3.3 (p. 76) with the parabolic Proposition 3.2 (the caloric approximation, the
proof on p. 74 transposed) in place of Proposition 3.2. The chain:

- **Theorem 8.7 and Remark 8.8 from the caloric approximation** (`Theorem87.lean`): see the section above.
  Filled gap (pp. 76 and 316): the route of `theorem_3_3` with `lemma_8_9_halfCylinder`, scale `2X`.
- **The caloric approximation** (`section_8_3_caloric_approximation_of h83 hM hCD`,
  `CaloricApproximation.lean`, `CaloricScaleReduction.lean`): the proof of Proposition 3.2 (p. 74) with Theorem 8.3 in
  place of Theorem 2.18. The filled gaps:
  - Filled gap (pp. 74 and 316), steps 1-3 (`caloric_scale_reduction`): the solution is extended to the top time, dilated to
    the unit scale (`ParabolicDilation.lean`, a library tool) and the mean `(u)_{Q_R}` is subtracted; the data norm has three
    terms: `∇f` by (3.14), the flux by `|aξ| ≤ Λ|ξ|`, and `f` by the interior `L^{2+4/d}` bound, with `δ = min δ_M (4/d)`.
  - Filled gap (pp. 74 and 316), the interior `L^{2+4/d}` bound (`interior_parabolic_lp_bound`, `InteriorParabolicLpBound.lean`):
    the parabolic Sobolev embedding in place of the Sobolev–Poincaré step of the library's elliptic `proposition_3_2`
    (the print bounds only `∇u`, p. 74).
  - Filled gap (p. 308), step 4 (`section_8_3_caloric_approximation_of_scale_reduction`): the random scale `X_σ^{1/s} ∨ 2`
    (the print: `∨ 1`) since Theorem 8.3 needs `ε = R⁻¹ ≤ 1/2`, and the rate exponent `α = min β 1 / 2` ((8.13) is linear
    in the rate). Not an erratum; no DEVIATIONS row.
  - Filled gap (p. 74), the homogenized solution carried back to `Q_{R/2}` (`exists_dilate_back_solution`).
- **(3.14), the interior parabolic Meyers estimate** (`interior_parabolic_meyers : interior_parabolic_meyers_statement`,
  `InteriorParabolicMeyersForm.lean`, from `interior_parabolic_meyers_divergence` in
  `InteriorParabolicMeyersProof.lean`, `InteriorReverseHolder.lean`, `LocalParabolicGehring.lean`,
  `LocalParabolicGehringIntegration.lean`, `ParabolicTimeShift.lean`). Filled gap (pp. 74 and 316): the form (3.14) by a
  cover of `Q_{R/2}` by translated cylinders, the divergence form on each and the Caccioppoli inequality (Lemma 8.1); the
  divergence form is the parabolic Theorem C.1 (route of Lemma C.4, Appendix C).
- **The Cauchy–Dirichlet problem with a constant matrix** (`cauchy_dirichlet_existence hsrc`,
  `CauchyDirichletExistence.lean`, `CauchyDirichletSource.lean`): see the section above. Filled gap (the existence
  presupposed by Theorem 8.3, p. 308): `w = f - u` with zero data, from the named hypothesis
  `exists_domain_parH1_solution_source`.

## Section 8.3 and Lemma 8.9

- `scalarRms_sub_average_parabolicCylinder_le` in `Ch08/Sec03/CylinderOscillation.lean` bounds
  the normalized oscillation on `Q_r` by the oscillation on `Q_t` times
  `((t/r)^(d+2))^(1/2)` for `0 < r ≤ t`. The proof uses the volume ratio of the backward
  cylinders and the minimizing property of the mean in `L²`.
- For the constant identity coefficient, the given weak caloric function on
  `B_1 × (-1, 0]` equals the continuous heat-kernel commutator integral
  on the inner cylinder `B_(1/2) × (-1/4, 0]` almost everywhere
  (`ae_eq_caloricUnitCommutatorIntegral_cylinder`). The spatial equality holds
  almost everywhere on `B_(1/2)` at every prescribed time in `[-1/4, 0]`,
  including the terminal slice (`ae_eq_caloricUnitCommutatorIntegral_spatial`).
  The cutoff support separates the differentiated kernels from the pole.
  The representative is `C¹` on the open cutoff neighborhood
  (`contDiffOn_caloricUnitCommutatorIntegral`). Its first space-time Fréchet
  derivative is the integral of the differentiated commutator kernel
  (`hasFDerivAt_caloricUnitCommutatorIntegral`). A dimension-dependent constant
  times the unit-cylinder `L¹` norm of the datum bounds the derivative
  (`exists_norm_fderiv_caloricUnitCommutatorIntegral_le`). These are
  first-derivative estimates for the identity coefficient in the proof of (8.30).
  `exists_affine_ae_caloric_identity_estimate` (`Ch08/Sec03/CaloricAffineEstimate.lean`)
  gives the case `k = 1` of (8.33) for the identity coefficient on every `Q_r`: one
  affine function `c + L x` and, for every `s ≤ r/2`, the bound `C (s/r)²` times the
  normalized `L²(Q_r)` norm, almost everywhere on `Q_s`. Spatially affine functions
  are the caloric polynomials of parabolic degree at most one. Parabolic rescaling
  reduces to the unit cylinder, where the terminal spatial tangent of the commutator
  representative gives the estimate with the unit-cylinder `L¹` norm. Higher orders: see
  (8.30) at every order and Lemma 8.11 for every `k` below.
- Constant matrices (`Ch08/Sec03/CaloricAffineConstantEstimate.lean`,
  `exists_affine_ae_caloric_const_estimate`): for a symmetric `A` with `1 ≤ A ≤ Λ`, the
  case `k = 1` of (8.33) holds on every `Q_s` with `s ≤ r/(2√Λ)`, with a constant
  depending on `d` and `Λ`. The proof writes `A = M Mᵀ` and pulls the solution back by
  `(y, t) ↦ (M y, t)` to a weak solution of the heat equation, then applies the identity case.
  Only small ratios `s/r` are covered. This is all that Lemma 8.11 for `k = 1` uses.
- (8.30) at every order on a cylinder `Q_ρ(x₀, t₀)` (`Ch08/Sec03/CaloricInteriorAllOrder.lean`,
  `exists_caloric_cylinder_representative_smooth`). Filled gap: the book cites (8.30) (pp. 316–317) from
  [53, Sect. 2.3.3.c] without proof. The proof is the cited one (Evans, Theorems 8 and 9: representation by the cutoff
  heat-kernel integral, smoothness, the unit-scale bound, scaling) after the change of variables `A = M Mᵀ` to the heat
  equation (as in `exists_caloric_cylinder_representative`, Section 8.2). The unit bound is
  `exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le`. The chain rule for the affine map `Ψ`
  (`iteratedFDeriv_comp_affine`, `abs_iteratedFDeriv_comp_affine_le`) costs `ρ⁻¹` per spatial and `ρ⁻²` per time direction.
  Differences of form:
  - the hypothesis is on `B_{√Λρ}(x₀) × (t₀ − ρ², t₀]`;
  - the smooth representative lives on `B_{9ρ/16}(x₀) × (t₀ − 5ρ²/16, t₀ + ρ²/16)` and equals `w` almost everywhere on
    `Q_{ρ/2}(x₀, t₀)`;
  - the right side is the unnormalized `∫|w|` times `ρ^{−(d+2+k+2l)}`, which is the power `R^{−(k+2l)}` of (8.30) after
    normalization with `R = √Λ ρ`;
  - the constant is indexed by the order `m`; `C(k + 2l, d, Λ)` is the maximum over `m ≤ k + 2l`;
  - the derivatives are `iteratedFDeriv` along `spaceTimeBasis`, with no symmetry used.
  The printed `Q_R → Q_{R/2}` form is a separate gluing step.
- The affine improvement step (`Ch08/Sec03/CaloricAffineImprovement.lean`): weak caloric
  functions of a constant matrix stay caloric after subtracting a spatial affine function
  (`isParabolicWeakSolution_subAffineParH1`). The affine approximation comes with the slope
  bound `|q| ≤ C r⁻¹ ‖w‖_{L̲²(Q_r)}` (`exists_affine_caloric_cylinder_le`). The improvement step
  `exists_caloric_affine_improvement` is the parabolic form of `exists_affine_improvement` of
  Lemma 3.4, with `d + 2` in the volume exponents.
- Lemma 8.11 for `k = 1` (`lemma_8_11_one`, `Ch08/Sec03/Lemma89.lean`) is proved for `α > 0`. Its
  flatness is `caloricAffineFlatness`, the infimum over the spatial affine functions, which
  are the caloric polynomials of parabolic degree at most one (`t` has degree two). The
  approximating `w_r` lives on `Q_{r/2}`, as in (8.34). The book allows `α = 0`; Lemma 8.9
  does not need it. Lemma 8.11 for every `k`: see below.
- Lemma 8.11 for every `k` (`Ch08/Sec03/Lemma811.lean`), given the subtraction step
  (`caloricPolys_subWeakSolution_statement`) and (8.33) for `k` (`caloricPolyApproximation_statement`)
  as hypotheses. For `α > 0` (`lemma_8_11`) the proof is the printed proof of Lemma 3.6 on parabolic
  cylinders. For `α = 0` (`lemma_8_11_zero`, `K ≥ 1`) it is a departure from the printed proof, erratum 8.11-α0: the printed `θ = (C_k 2^{2+d/2})^{−2/α}` is undefined at
  `α = 0`. The same improvement step is taken at `θ = ¼`, and its factor goes into the oscillation
  term through `inf_{p ∈ Ā_k} ‖u − p‖_{L̲²(Q_r)} ≤ ‖u − (u)_{Q_r}‖_{L̲²(Q_r)}` and `K ≥ 1`.
- Lemma 8.11 for every `k` without hypotheses (`Ch08/Sec03/Lemma811Assembly.lean`).
  - `caloricPolyUnitEstimate` proves `caloricPolyUnitEstimate_statement` by the hint of Exercise 8.10 (p. 318):
    the parabolic Taylor polynomial (`exists_caloricTaylorPolynomial`) of the smooth representative
    `v = caloricUnitCommutatorIntegral w`, (8.30) for `v` (`exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le` and the bridge
    `exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral`), and Taylor's remainder; `v = w` almost everywhere on
    `Q_{1/2}`.
  - Filled gap (p. 318): the hint takes the Taylor polynomial of the caloric `w`. Here `w` is a weak solution, so
    the heat equation is needed for `v` pointwise on the cutoff neighbourhood (`caloricUnitCommutatorIntegral_caloric`). It
    follows from the kernel: each piece `∂_lΦ` is caloric away from the pole (`heatKernelDeriv_eq_prod`).
  - (8.33) for every `k`, as printed: `caloricPolyApproximation_unconditional`, through `caloricPolyApproximation_of_unit`
    (the reduction to `r = 1` and `A = 1`, `Ch08/Sec03/CaloricPolynomialEstimate.lean`).
  - Lemma 8.11 for every `k`: `lemma_8_11_unconditional` (`α > 0`, by `lemma_8_11_of_833`, the printed proof of Lemma 3.6),
    and `lemma_8_11_zero_unconditional` (`α = 0`, `K ≥ 1`, by `lemma_8_11_zero'`). The latter is a departure from the printed proof,
    erratum 8.11-α0; see DEVIATIONS.md.
  - Not differences of form: the unit estimate has `∫_{Q_1}|w|` for the heat
    equation at `r = 1`; the Taylor polynomial is that of the smooth representative.
  - Filled gap (p. 318, Exercise 8.10), `CaloricPolynomialEstimate.lean`: the hint is applied to the heat
    equation on the unit cylinder; (8.33) for `ā` on `Q_r` follows by the parabolic dilation and `x = My`, `MMᵀ = ā`
    (p. 309), which gives `s ≤ r/(2√Λ)` (`caloricPolyApproximation_small`); for `s ∈ (r/(2√Λ), r/2]`,
    `|w − p| ≤ |w| + |p|` with (8.30) at order zero and the equivalence of norms on the polynomials of parabolic
    degree at most `k` (`caloricPolyApproximation_of_small`).
- Lemma 8.9 (`lemma_8_9`) is proved for every `α > 0` (the book has `α ∈ (0, 1]`), `K ≥ 1`,
  `X ≥ 1` and `R ≥ 2X`. The hypothesis holds for `r ∈ [X, R/2]` with `w` a weak solution on
  `Q_r`, and the conclusion (8.29) holds for `r ∈ [X, R]`, with normalized norms and averages
  over `Q_r`. The proof is that of Lemma 3.4 (`lemma_3_4_aux` mirrored as `lemma_8_9_aux`),
  with the generic iteration lemmas of `Ch03/Sec02/Lemma34.lean` reused.

## Section 8.4: Theorem 8.12, statements (`Ch08/Sec04/Statements.lean`)

- **`Ā_k(Q_∞)`, (8.31).** The `ā`-caloric polynomials of parabolic degree at most `k`, `caloricPolys (homogenizedMatrix P) k`
  of `Ch08/Sec03/CaloricPolynomials.lean`: the polynomial side of (8.31) is the definition.
- **`A(Q_R)`, `A_k(Q_∞)` (p. 319).** `IsCaloricCylinder a R u`: `u` agrees almost everywhere on `Q_R` with a weak solution
  `w ∈ H¹_par(Q_R)` of `∂ₜw - ∇·(a∇w) = 0` (`IsParabolicSolution` with `F = 0`), as `IsSolutionBall`. `caloricGrowthSpace a k`:
  `u ∈ A(Q_R)` for every `R > 0` and `r^{-(k+1)} ‖u‖_{L̲²(Q_r)} → 0`, with normalized norms. Print slip: read literally,
  `A(Q_∞)` with `w ∈ H¹_par(Q_∞)` gives `A_k(Q_∞) = {0}` (a caloric `w ∈ L²(Q_∞)` has `‖w(t, ·)‖_{L²}` nonincreasing, so it
  vanishes), against (8.39); the statement uses `H¹_par,loc(Q_∞)`, as in Section 8.3 (p. 317).
- **Theorem 8.12 per `k`.** `parabolicStatementI`, `parabolicStatementII`, `parabolicStatementIII` are `(i)_k`, `(ii)_k`,
  `(iii)_k` with an exponent, a constant and a random scale depending on `k`, word for word the library's `StatementI`–`III` of
  Theorem 3.8 with balls replaced by parabolic cylinders, as the printed proof says (p. 320).
- **Theorem 8.12 as printed.** `theorem_8_12_statement`: one `δ(s, d, Λ) ∈ (0, ½]` and one scale `X_s ≤ O_s(C_X)` for every `k`,
  on one event of full probability for all `k`, with constants `C k`. Erratum E-T38c-enlarge, extended to Theorem 8.12: the print has `C(k, d, Λ)`; the
  constants are chosen after `s`, because the printed proof of Theorem 8.12 is that of Theorem 3.8 (p. 320), which takes
  them from `r₀ := H ∨ X_s` (3.43) and the prefactor `H^{d/2}`, with `H` depending on `s, k, d, Λ` (p. 83). One scale for
  every `k` is proved, `theorem_8_12` (`Ch08/Sec04/Theorem812UniformScale.lean`), as `theorem_3_8_uniform` for
  Theorem 3.8.
- **(8.39) (p. 320).** `caloricPolys_finrank_statement`: `finrank (span (caloricPolys A k)) = (d + k choose d)` for every
  matrix `A`. `caloricGrowthSpace_dimension_statement`: almost surely, for every `k`, a family of `(d + k choose d)` elements
  of `A_k(Q_∞)`, independent modulo almost-everywhere equality on `Q_∞`, spanning `A_k(Q_∞)` modulo that equality.
- **(8.39), deterministic half, proof** (`Ch08/Sec04/Dimension.lean`, `caloricPolys_finrank`). Filled gap: the print
  gives no proof (p. 320; the elliptic count of Theorem 3.8 is cited, p. 94). The proof:
  - `P ↦ P(·, 0)` is a bijection from the `A`-caloric polynomials of parabolic degree `≤ k` onto the spatial polynomials of
    degree `≤ k` (`timeZeroRestriction_bijective`);
  - injectivity: `(m + 1)c_{m+1} = L c_m` for the time coefficients (`eq_zero_of_heat_of_coeff_zero`);
  - surjectivity: the inverse `∑_m tᵐ Lᵐ q / m!`, with `L^{k+1} q = 0` by degree (`caloricLift`);
  - stars and bars for the monomials (`card_exponents_le`).
  It holds for every matrix `A`, as in the statement.
- **(8.39), random half, proof** (module `Ch08/Sec06/CaloricDimensionRandom.lean`,
  `QSH.caloricGrowthSpace_dimension_of_8_3 (h83 : theorem_8_3_random_statement) (d) (Λ) :
  caloricGrowthSpace_dimension_statement d Λ`). The printed route (p. 320): the proof of (3.42) of Theorem 3.8
  (p. 94) with cylinders. By induction on `k`, modulo almost-everywhere equality on `Q_∞` (`classSpanQ`):
  - `u ↦ p_k`, the part of parabolic weight `k` of the polynomial `p` of `(i)_k`, is well defined and linear
    (`exists_caloricDegreeMap`), with kernel `A_{k−1}` (`caloricDegreeRel_zero_iff`), onto the weight-`k` parts of
    `Ā_k` by `(ii)_k` (`ae_caloricDegreeRel_surjective`);
  - `A_0(Q_∞)` is the constants by Theorem 8.7 (`ae_caloricGrowthSpace_zero_const`, `caloric_base_zero`);
  - so `dim A_k(Q_∞) = dim Ā_k = (d + k choose d)` (`ae_finrank_classSpanQ_caloricGrowthSpace`).
  `(i)_k`, `(ii)_k` come from `theorem_8_12_per_k_of_8_3` and Theorem 8.7 from `theorem_8_7_of_theorem_8_3_only`.
  `QSH.ae_caloricGrowthSpace_span_of_independent_of_8_3`: almost surely, any `(d + k choose d)` elements of
  `A_k(Q_∞)` independent modulo almost-everywhere equality on `Q_∞`, indexed by any finite type, span it.
- **(8.31), the inclusion `A_k(Q_∞) ⊆ Ā_k` for a constant matrix, proof** (`Ch08/Sec04/CaloricGrowth.lean`,
  `exists_caloricPoly_ae_of_mem_caloricGrowthSpace`). Filled gap: the print gives no proof of (8.31)
  (Exercise 8.10, p. 318). The route is the exercise's hint: (8.33) on `Q_R` at every order
  (`caloricPolyApproximation_unconditional`), `R → ∞` with the growth condition at a fixed `Q_s`, the limit of the
  approximating polynomials in the finite-dimensional space of polynomials of degree `≤ k`, and one polynomial on all of
  `Q_∞` (polynomials equal almost everywhere on an open set are equal, as for (8.32), p. 318). Form: equality almost
  everywhere; `1 ≤ Λ` as a hypothesis (needed by (8.33)); only the inclusion `⊆`.
- **The parabolic (3.7) for caloric polynomials, proof** (`Ch08/Sec04/CaloricPointwise.lean`,
  `caloricPoly_pointwise_bound`). Filled gap: the proof of Theorem 8.12 is that of Theorem 3.8 with cylinders (p. 320),
  which applies (3.7) to `p ∈ Ā_k` (p. 77). Here the parabolic (3.7) is the library's (8.30), cited
  (`exists_caloric_cylinder_representative_smooth`, pp. 316–317). An `A`-caloric polynomial is a weak solution, (8.30)
  is applied on `Q_{R/(2√Λ)}(q)` at each `q ∈ Q_{R/2}` (cylinder covering), the smooth representative equals `p`, and
  `L¹ ≤ L²`. The constant is indexed by the order of the derivative, a finite family in `(order, d, Λ)`.
- **The parabolic (3.27), proof** (`Ch08/Sec04/CaloricPartsBound.lean`, `scalarRms_parabolicPart_le_of_caloric`,
  `caloric_equation_3_27`). As printed (p. 77): the homogeneous part `(π_m − π_{m−1})p` is read as the part of parabolic
  weight `m` (`parabolicPart`), whose coefficients are derivatives at the origin, bounded by the parabolic (3.7). Proved at the
  centre `y = 0`, the only centre used in (3.47)-(3.49); another centre needs a translation.
- **The growth of `A_k(Q_∞)` in the proof of (3.48), proof** (`Ch08/Sec04/CaloricGrowthSpaceGrowth.lean`,
  `caloricGrowthSpace_growth`). Filled gap: the print states it without proof (p. 93). The proof: `φ` is close to its
  polynomial from `(i)_k` above the scale, and that polynomial grows like `(s/r)^k` by (3.27). Only `(i)_k` is used. It holds
  for `r₀ ≤ r ≤ s`, the range used on p. 93.
- **The near-minimizer `φ_r` in the proof of (3.48)** (`Ch08/Sec04/Implication348.lean`, `caloric_implication_348`). Form:
  the print takes `φ_r ∈ A_k` achieving the infimum in (3.73) (p. 92). The Lean takes `φ_r` within a factor `2` of the bound of
  (3.73) (`exists_lt_of_ciInf_lt`), since attainment in `A_k(Q_∞)` is not proved here; the constant of `(iii')_k` changes by
  that factor. The minimizers `p_j ∈ Ā_{k+1}` in (3.47) are exact, as printed (`exists_caloricFlatness_eq`, `Ā_{k+1}` is
  finite-dimensional). Filled gap.
- **(3.56)-(3.60), Steps 1-2 of the proof of (3.47)** (`Ch08/Sec04/GrowthIteration.lean`, `caloric_equation_3_60`). As
  printed (pp. 87–88), with cylinders: exact minimizers `p_j` of `E_{k+1}(r_j)`, (3.56) from the parabolic (3.51) and (3.55),
  (3.57) by summing and reabsorbing, (3.58), Step 2 with the split `p_j = π_k p_j + (p_j − π_k p_j)`, (3.59), (3.60).
  Parabolic reading: `|∇^{k+1} p|` is the part of parabolic weight `k+1` in `L̲²(Q_1)`, `π_k p` the sum of the parts of
  weight `≤ k`. Form: the constant of (3.56) is `C₅θ^{−(k+1)}` (the library's form of (3.51)); sums are `tsum` with their
  summability among the conclusions. The middle norm of Step 2 is read on `Q_{r_j}`; the printed `B_{r_{j+1}}`
  (p. 88) is a misprint.
- **Step 3 of the proof of (3.47)** (`Ch08/Sec04/Implication347.lean`, `caloric_347_step3`, `caloric_347_omega_bounds`).
  As printed (pp. 88–91), with cylinders: `Ê_k(r_m)`, the sums `ω_h(m)` and `ω(m)`, (3.61)/(3.64), (3.65), (3.66), (3.67),
  (3.68), the reabsorption for `h ≤ k − 1`, (3.69), (3.70), and the limit `q` of `(π_k − π_{k−1})p_m` (3.71). Notes on the
  print (not differences): the three conclusions are stated as limits (what Step 4 uses), not with the
  printed rates; the product in (3.67) is bounded by `∏(1 + x_i) ≤ exp(∑ x_i)`, so the smallness of `r₀` used there is
  not needed; `δ < 1`. `π_k p` is the evaluation of the truncation `parabolicTruncPoly`, an element of `Ā_k`. (3.70) is
  used with (3.67) at base `0`, i.e. (3.68), the bound the print uses in Step 4. The print's `ω(m) := Σ_{h≤k} ω_h(k)` (p. 89) is a misprint, read as `ω_h(m)`.
- **Step 4 of the proof of (3.47), and (3.47)** (`Ch08/Sec04/Implication347.lean`, `caloric_implication_347`). As printed
  (pp. 91–92), with cylinders: `φ_q` from `(ii)_k`, `r_j^{−k}‖u − φ_q‖ → 0` by the triangle inequality with (3.70), (3.71),
  (3.68), (3.69), so `u − φ_q ∈ A_{k−1}`; `q̃` from `(i)_{k−1}`; `p = q + q̃` and the triangle inequality with (3.27).
  Filled gap: the print reads `u − φ_q ∈ A_{k−1}` off the radii `r_j`; the passage to all radii
  (`tendsto_scalarRms_of_tendsto_geometric`) uses the volume factor between `θ r_j ≤ r ≤ r_j`. Statement: `k ≥ 1`; `(i)_{k−1}`,
  `(ii)_k`, the parabolic (3.51) at the degree `k+1`, (3.55) and (3.59) are hypotheses above one scale `r₀`, in the form of
  `caloric_implication_348`; the constant is `C₂C₂₇ + C₁(1 + C₂₇)`.
- **(3.49)** (`Ch08/Sec04/Implication349.lean`, `caloric_implication_349`). As printed (pp. 93–94), with cylinders: `ψ` from
  `(iii')_{k+1}` (3.74), `p_ψ` from `(i)_{k+1}`, `ψ̃` from `(ii)_{k+1}` for `(π_{k+1} − π_k)p_ψ` (the part of parabolic
  weight `k+1`), the growth (3.75) by homogeneity and (3.27), `φ := ψ − ψ̃ ∈ A_k` from
  `‖φ‖ ≤ ‖ψ − p_ψ‖ + ‖ψ̃ − (π_{k+1} − π_k)p_ψ‖ + ‖π_k p_ψ‖`, and the estimate by (3.74), (3.75) and the triangle inequality.
  The growth of `φ` is written with the finite constants `Σ_m ‖P_m‖_{L̲²(Q_1)}`, `‖q‖_{L̲²(Q_1)}` and a factor `r^{−1}`;
  only the decay is used (p. 94). Note on the print (not a difference): in (3.75) the print's factor `2`
  (from `Cr^{−δ} ≤ 1`) is `1 + C₂` (from `r^{−δ} ≤ 1`, `r₀ ≥ 1`); filled gap:
  `‖p_ψ‖_{L̲²(Q_R)} ≤ C‖u‖_{L̲²(Q_R)}` is (3.74) at `r = R` with `(i)_{k+1}` and `C₁r₀^{−δ} ≤ 1/2` (the choice of `H`,
  p. 85). Hypotheses above one scale `r₀ ≥ 1`, one `δ ∈ (0, 2]`; the constant is `C₃ + 2(1 + C₂)C₂₇(1 + C₃)`, `C₂₇` that of
  (3.27) at the degree `k+1`.
- **The induction on `k`** (`Ch08/Sec04/Theorem812.lean`, `parabolic_statements_all`, `theorem_8_12_per_k`). As printed
  (p. 84): the case `k = 0`, then for each `k` (3.46) gives `(ii)_{k+1}` (`parabolicStatementII_succ`), (3.47) gives
  `(i)_{k+1}` (`parabolicStatementI_succ`), (3.48) gives `(iii')_{k+1}` from `(i)_{k+1}` and `(ii)_{k+1}`
  (`parabolicStatementIIIPrime_of`), and (3.49) gives `(iii)_k` from the statements for `k+1` (`parabolicStatementIII_of`).
  Each random scale is the maximum of the input scales and a constant `H` for the smallness conditions (`r₀ := H ∨ X_s`,
  (3.43)); the exponent is the minimum of the input exponents. Per-`k` form. Inputs taken as named hypotheses:
  the case `k = 0` (`ParabolicBase`, Theorem 8.7), the parabolic (3.50) and (3.52) above a random scale
  (`ParabolicEquation350`, `ParabolicEquation352`, the forms of `equation_3_50`, `equation_3_52`), and the deterministic
  (3.46) (`CaloricImplication346`).
- **The case `k = 0` above a random scale** (`Ch08/Sec04/Theorem812Inputs.lean`, `parabolicBase_of_theorem_8_7`). As
  printed (p. 84, Theorem 8.7 in place of Theorem 3.3): (8.24) above `X_s` (`theorem_8_7_statement`, a hypothesis) is
  `ParabolicLipschitzEstimateFrom a (X_s a) C`, and `caloric_base_zero_above` at `r₀ = X_s a` gives `(i)_0`, `(ii)_0`
  and `(iii')_0`.
- **The parabolic (3.50) above a random scale** (`Ch08/Sec04/Theorem812Inputs.lean`,
  `parabolicEquation350_of_caloric_approximation`, `caloricApproximationHyp_of_approximation`). As printed (pp. 84–85,
  "Proposition 3.2 and Lemma 3.6 yield"), with cylinders: the caloric approximation
  (`section_8_3_caloric_approximation_statement`, the parabolic Proposition 3.2, a hypothesis) gives (8.34) for
  `v ∈ A(Q_r)` on `[X_s, r]` (the restriction of `v` to `B_{r'} × (−r'², 0)` is a weak solution), and Lemma 8.11
  (`lemma_8_11_unconditional`, `α := δ`, in place of Lemma 3.6) gives (3.50) for `δ ≤ ½ ∧ α₀(d − s)`, with
  `‖v − (v)_{Q_r}‖ ≤ ‖v‖`.
- **The parabolic (3.52) above a random scale** (`Ch08/Sec04/Theorem812Equation352.lean`,
  `parabolicEquation352_of_scale_reduction`). As printed (p. 85, "by Theorem 2.18, after appropriate rescaling"), with
  cylinders: Theorem 8.3 (`theorem_8_3_random_statement`, a hypothesis) with `δ = 1`, `U = B_{1/2}`, `I = (−1/4, 0)`,
  `σ = (s + d)/2`, `ε = (2R)⁻¹`; the heterogeneous solution with data `f = q((2R)·, (2R)²·)` (the printed "solution of the
  Dirichlet problem", existence `cauchy_dirichlet_existence_field_statement`, a hypothesis) and the homogenized
  solution `f` itself. Filled gap: the random scale `X_σ^{1/s} ∨ 2` and the exponent `γ = (β ∧ 1)(d − s)/2`, as in the
  caloric approximation.
- **The rescaling of (3.52)** (`Ch08/Sec04/Equation352Rescaling.lean`, `caloric_352_scale_reduction`). Filled gap ("after
  appropriate rescaling", p. 85): for `q ∈ Ā_k` the data `f = q((2R)·, (2R)²·)` on `B_{1/2} × (−1/4, 0)` is `−g`,
  `g = −q((2R)·, (2R)²·) ∈ Ā_k`, a weak solution of `∂ₜf = ∇·(A∇f)`; its `W̲^{1,3}_par` norm is bounded by the
  parabolic (3.7) at the scale `1` (`caloricPoly_pointwise_bound`) and `‖q‖_{L̲²(Q_{2R})} ≤ 2^k C₂₇ ‖q‖_{L̲²(Q_R)}` ((3.27) and
  the homogeneity of the parts, `caloricPoly_scalarRms_two_mul_le`); a solution with the field `a(2R·)` is extended to the
  top time and dilated back to `A(Q_R)` with the same normalized `L²` distance.
- **Existence for the Cauchy–Dirichlet problem with a coefficient field** (`Ch08/Sec04/Equation352Rescaling.lean`,
  `cauchy_dirichlet_existence_field_of_zero_source`). Filled gap (the print takes "the solution of the Dirichlet problem"
  as given, p. 85): `u = f + w`, `w ∈ H¹_par,⊔` the solution with source `a(R·)∇f − G` of the zero-data problem
  `cauchy_dirichlet_zero_source_field_statement` (a named hypothesis,
  discharged by `cauchy_dirichlet_zero_source_field`, `Ch08/Sec04/CauchyDirichletFieldSource.lean`:
  `CauchyDirichlet.exists_domain_parH1_solution_source` for the field `a(R·)` with zero initial value and the
  source `F` extended by zero to the slab (`isSlabFlux_indicator`), `H¹_par,⊔` by `isParabolicDirichletZero_of_icc`,
  restricted from `[t₀, t₁]` to `(t₀, t₁)`; filled gap, the print presupposes the solution, p. 85). Unconditional forms:
  `cauchy_dirichlet_existence_field_holds` and, for a constant matrix, `cauchy_dirichlet_existence_holds` (the input of the
  caloric approximation).
  The constant-matrix `cauchy_dirichlet_existence_statement` is its case `a = A`,
  `R = 1` (`cauchy_dirichlet_existence_of_field`, `Ch08/Sec04/Theorem812Assembly.lean`).
- **Theorem 8.12 for every `k`, per-`k` form** (`Ch08/Sec04/Theorem812Assembly.lean`, `theorem_8_12_per_k_conditional`):
  `theorem_8_12_per_k` with its inputs discharged (`parabolicBase_of_theorem_8_7`, `parabolicEquation350_of_caloric_approximation`
  with `section_8_3_caloric_approximation_of`, `parabolicEquation352_of_theorem_8_3`, `caloricImplication346_holds`).
  The interior parabolic Meyers estimate is `interior_parabolic_meyers`. Conditional on
  `theorem_8_7_statement`, `theorem_8_3_random_statement` and `cauchy_dirichlet_zero_source_field_statement`. The printed
  form `theorem_8_12_statement` (one scale for every `k`) is proved separately, `theorem_8_12`.
  Without the third input: `theorem_8_12_per_k_of_8_7_8_3` (`Ch08/Sec04/CauchyDirichletFieldSource.lean`), conditional on
  `theorem_8_7_statement` and `theorem_8_3_random_statement` only.
  Conditional on Theorem 8.3 (random) only: `theorem_8_12_per_k_of_8_3` (same module), from
  `theorem_8_12_per_k_of_8_7_8_3` and `theorem_8_7_of_theorem_8_3_only`; the one-scale form is `theorem_8_12`.
- `Λ > 1`, `d ≥ 2`, and scales real valued with `X ≥ 1`, as in `theorem_3_8`.


## Section 8.4: Theorem 8.12 with one exponent and one random scale (`Ch08/Sec04/Theorem812UniformScale.lean`)

- Lean: `QSH.theorem_8_12 : theorem_8_12_statement d Λ s` (pp. 319–320): one exponent `δ(s, d, Λ) ∈ (0, ½]` and one
  random scale `X_s ≤ O_s(C(s, d, Λ))` for every `k`, `(i)_k`, `(ii)_k`, `(iii)_k` on one event of full probability; no
  hypothesis (from `theorem_8_3_random`, `interior_parabolic_meyers` and `cauchy_dirichlet_zero_source_field`).
- Route: the printed one, that of Theorem 3.8 with parabolic cylinders (p. 320), as `theorem_3_8_uniform`. `X_s` is
  the maximum of the scales of Theorem 8.7 (the base case), of the parabolic (3.50) at the exponent `δ` (Lemma 8.11 in
  place of Lemma 3.6) and of the parabolic (3.52); none depends on `k`. `δ = γ ∧ δ₀`, `δ₀ = ½ ∧ α₀(d − s)` as (3.44),
  `γ` the exponent of (3.52), fixed before the induction. Above `r₀ = H(k) ∨ X_s` (3.43) the implications (3.46)-(3.49)
  run by induction on `k` in their deterministic forms (`caloricImplication346_holds`, `caloric_implication_347`,
  `caloric_implication_348`, `caloric_implication_349`); the thresholds `H(k)` and the constants are chosen before the
  law. Below `H(k)` the constants are enlarged (`enlarge_poly_cyl`, `enlarge_iii_cyl`).
- Status: departure from the printed proof, erratum E-T38c-enlarge (p. 83), extended to Theorem 8.12 (DEVIATIONS rows
  E-T38c-enlarge and Theorem 8.12): with cylinders `|Q_r| ∝ r^{d+2}`, the factors are `H^{(d+2)/2+k}` for `(i)_k`,
  `(ii)_k` and `H^{(d+2)/2+k+1}` for `(iii)_k`; the constants are `C(s, k, d, Λ)`.
- (8.39) is `caloricPolys_finrank` (deterministic half) and `caloricGrowthSpace_dimension` (random half), as above.

## Section 8.5: Theorems 8.15, 8.16, Lemma 8.19 and Remark 8.14, statements (`Ch08/Sec05/Statements.lean`)

The statements (pp. 320–332) carry the almost sure `BddAbove` in Remark 8.14, `MemLp` with every normalized norm, and
erratum 8.5-a.

- **Form.** As in Sections 6.3, 7.1 and 8.2, the main statements are deterministic. The parabolic Green function is the
  predicate `IsParabolicGreenFunction a P DxP DyP` of Appendix E (`AppE/Statements.lean`), with the regularity used in the
  proofs (`IsParabolicGreenRegular`: gradients at every time, the mixed derivative `DDP`). The bounds of Proposition E.1
  are explicit hypotheses with an exponent `α₁` and a constant `K`: (8.47)/(E.7) `NashAronsonUpperBound`, (E.8)
  `GreenGradientEnergyBound`, and for Theorem 8.16 Nash's Hölder estimate `NashHolderOscillation`. The random scale
  `X_σ(x)` of Remark 8.14 is replaced by a scale `X ≥ 1` above which (8.24) of Theorem 8.7 holds at every centre
  (`ParabolicLipschitzEstimateAbove`), or (3.17) of Theorem 3.3 for Theorem 8.16 (`LipschitzEstimateAbove`). The printed
  random (8.54) is `theorem_8_15_random_statement`. The construction of `X_σ` in Remark 8.14 is `remark_8_14_statement`
  (`latticeSupScale`). The layer-cake step (8.61)-(8.62) of Lemma 8.19, used again in Sections 8.6 and 9.1, is
  `heatKernel_layerCake_statement`.
- **Norms.** The normalized norm `‖f‖_{L̲²(U)}` is `setMeanLpNorm` (in `[0, ∞]`), always stated together with `MemLp`. The
  pointwise norms are `euclideanNorm` and the Frobenius norm `matFrobeniusNorm`.
- **The elliptic Green function** is `ellipticGreenOf P` of Section 9.2 (`Ch09/Sec02/Statements.lean`), the formulas
  (8.49)-(8.50). The statement uses this definition, not a predicate on `G`.
- **Erratum 8.5-a ((8.56)).** The print reads `‖∇_y G(·, y)‖_{L̲²(B_r(y))}`. The statement is (8.55) with `x` and `y`
  exchanged, `‖∇_x G(·, x)‖_{L̲²(B_r(y))} ≤ C|y − x|^{1−d}`, which is what "by symmetry" proves. It is not rewritten as
  `∇_y G(x, ·)`, because `G` of (8.50) is not symmetric in `d = 2`. In (8.57) the print's `B_r(y) × B_{r'}(y)` is read
  as `B_r(x) × B_{r'}(y)`.
- **Theorem 8.15, joint measurability.** `DxP` is jointly measurable in `(x', y', τ)` and `DDP t` in `(x', y')` for every `t`
  (`Measurable`, not a.e.: (8.53) is at a single time). The printed proof of (8.53) uses Tonelli on products (p. 326);
  `IsParabolicGreenRegular` fixes both only section-wise, and a modification on a product-non-measurable set with null sections
  keeps every hypothesis. A completion of the formalized object, not an erratum; the Green function of Proposition E.1 has Borel
  versions (E.1 bridge).
- **Theorem 8.16, `H¹_loc` away from the pole.** The printed "solution" is (0.38), `A(U) ⊂ H¹_loc(U)` (p. xxxvi). The
  weak gradient and weak divergence of the library are `L¹_loc` notions, so the statement adds the `H¹_loc` half:
  `∇_x G(·, y)` is in `L²` of every ball `B_R(x)` with `R < |x − y|`, and `∇_y ∂_{x_i} G(x, ·)` in `L²` of every ball
  `B_R(y')` with `R < |y' − x|` (for almost every `x`). No erratum. The Green function of Proposition E.1 satisfies it
  through the identification `∇G = ∫ ∇_x P dt` (p. 324).
- **Proof of (8.61)-(8.62)** (`Ch08/Sec05/HeatKernelLayerCake.lean`, `heatKernel_layerCake`): as
  printed (Lemma 8.19, Step 1, pp. 329–330). The steps are the layer cake, the change of variables
  `λ = exp(−βr²/4)`, Fubini, and the bound of the integral over `r ∈ [0, 1]` by the one over `[1, 2]`. The constants are
  `C(β, d)` and `C'(β, d) = (1 + e^β)C`.
- **Theorem 8.16 for `G = ellipticGreenOf P`, `d ≥ 3`** (`theorem_8_16_ellipticGreenOf`, `Ch08/Sec05/Theorem816Green.lean`):
  `theorem_8_16` with `DG = ∫_0^∞ ∇ₓP dt` (`greenGradOf`) and `DDG = ∫_0^∞ ∇_y∇ₓP dt` (`greenMixedOf`), p. 324; the `DG`
  and `DDG` clauses and the joint measurability from the bridges. This intermediate theorem assumes the joint
  measurability of `∇ₓP`, `∇_y∇ₓP` (Proposition E.1), `MixedTimeSq`, `MixedTimeWeighted` and (E.8). `d = 2` ((8.50)):
  `theorem_8_16_ellipticGreenOf_two` below.
- **Theorem 8.16 for `G = ellipticGreenOf P`, `d = 2`, part 1: the time bound of `DG`** (`Ch08/Sec05/GreenEllipticBridgeTwo.lean`):
  Filled gap. `NashHolderOscillationPar` (oscillation of `P(·, ·, y)` on
  `backwardCylinder x₀ t r`, `4r² ≤ t`), from `greenHolderGain_statement` and (E.3) with `γ = γ₀/2`
  (`nashHolderOscillationPar_of_holderGain`, for one `P`). Lemma 8.2 + Lemma 8.1 on cylinders of a
  fixed radius give `‖∇ₓP(t)‖_{L̲²(B_ρ)} ≲ t^{-γ-d/2}` (`green_slice_holder`, exact time by the exact-time step), hence
  `GreenGradientTimeSq` for `d ≥ 2` (`greenGradientTimeSq_of_holder`, weight `t^{1/2} + t^{1+γ}`). The weak divergence
  of `a DG` (`hasWeakDivergence_greenGradOf`) holds for every `d ≥ 1`. The Caccioppoli step on `B × (t/2, t)` is
  taken on cylinders of the fixed radius `4ρ`, `ρ = 1`, `t ⩾ 64` (`green_ball_ae_holder` docstring): the same decay
  `t^{-γ-d/2}`.
- **Theorem 8.16 for `G = ellipticGreenOf P`, `d = 2`, part 2: `G = ∫_0^∞ (P - c) dt`, the weak gradient and the assembly**
  (`Ch08/Sec05/GreenEllipticBridgeTwoGrad.lean`, `theorem_8_16_ellipticGreenOf_two` in `Ch08/Sec05/Theorem816Green.lean`).
  Filled gap: the print works with the oscillation of `G` (p. 327) and
  does not form `DG = ∫_0^∞ ∇ₓP dt` for `d = 2`. The renormalization `c(t, y) = ∫ P(t, z, y) Φ(1, -z) dz` of (8.50)
  (`greenRenorm`); `P - c = ∫ (P(t, x, y) - P(t, z, y)) Φ(1, -z) dz` (`green_sub_greenRenorm_eq`, by (E.4)), bounded by
  `NashHolderOscillation` at the radius `|z - x| + 1` and (8.47) by `≲ e^{|x|} t^{-γ'-d/2}`, `γ' = min(γ, 1/2)`, and by a
  constant for `t ≤ 1` on `|x - y| ≥ δ` (`abs_green_sub_greenRenorm_le_envelope`); so `G = ∫_0^∞ (P - c) dt` absolutely
  (`ellipticGreenOf_eq_integral_two`). The weak gradient of `G(·, y)` on `ℝ^d \ {y}` is `DG(·, y)`
  (`hasWeakGradient_ellipticGreenOf_two`: Fubini dominated by the envelope, `∫ c(t, y) ∂_iφ = 0`, the weak gradient of each
  slice), and the `DG` clause (`greenGradOf_theorem_8_16_clause_two`). `theorem_8_16_ellipticGreenOf_two`: `theorem_8_16`
  with this clause and the `DDG` clause and joint measurability as for `d ≥ 3`, with the same constant.
  The planar reduction uses `NashHolderOscillationPar P γp Kp` for the oscillation of `P`
  on backward cylinders (p. 327), with `γp` and `Kp` fixed before the constant.
  The estimate follows from `greenHolderGain_statement` and (E.3) through
  `nashHolderOscillationPar_of_holderGain`. See `theorem_8_16_ellipticGreenOf_two'`
  below for the resulting proof with (E.8).
- **Theorem 8.16, the printed random form** (`theorem_8_16_random : theorem_8_16_random_statement`,
  `Ch08/Sec05/Theorem816Random.lean`; statement `Ch08/Sec05/Statements.lean`). pp. 324–325: for `s ∈ (0, d)` the bounds
  (8.55)-(8.57) hold whenever `½|x − y| > X_s(x)` (resp. `X_s(x) ∨ X_s(y) < ¼|x − y|`). The proof is the print's
  ("Theorem 3.3 + (8.59)"): the random scale is that of Theorem 3.3 (`lipschitzScale_exists`, `Λ > 1`, a jointly measurable
  `X ≥ 1` with `X ≤ O_s(C)`), and `theorem_8_16` applies almost surely with `LipschitzEstimateAbove a X CL`.
- **Theorem 8.16 for `G = ellipticGreenOf P` with (E.8) and the `d = 2` Hölder input discharged**
  (`theorem_8_16_ellipticGreenOf'`, `d ≥ 3`; `theorem_8_16_ellipticGreenOf_two'`, `d = 2`, every `Λ ≥ 1`;
  `Ch08/Sec05/Theorem816GreenClosed.lean`). The conclusions of the two
  entries above, same constant, with (E.8) (`GreenGradientEnergyBound`) from `greenGradientEnergyBound_of_propositionE1
  propositionE1_holds` at `α₂ = (2Λ)⁻¹` (pp. 500–501) and, for `d = 2`, `NashHolderOscillationPar` from
  `nashHolderOscillationPar_two_of_pos` (`Ch08/Sec06/Theorem820Proved.lean`, every `Λ > 0`; `nashHolderOscillationPar_two`
  is its case `Λ > 1`), with `γp`, `Kp` fixed by `Λ` before the constant. Remaining named inputs: the joint measurability of
  `∇ₓP` and `∇_y∇ₓP`, `MixedTimeSq` and `MixedTimeWeighted`. These forms only show that `theorem_8_16` applies to
  `DG = greenGradOf DxP`, `DDG = greenMixedOf DDP`; `theorem_8_16_statement` does not need them.
- **Lemmas 8.1 and 8.2 at a general centre** (`Ch08/Sec05/CentredCaccioppoli.lean`, `lemma_8_1_at`, `lemma_8_2_at`).
  Filled gap: the book applies Lemmas 8.1 and 8.2 on `Q_r(t, x)` (p. 303 and Section 8.5) without comment. The
  proof translates the solution and the coefficient field (`a(x₀ + ·)`), applies `lemma_8_1`/`lemma_8_2`, and translates
  back; the normalized norms and `‖u*‖_{L²(H⁻¹)}` are invariant, and the constants are those of Lemmas 8.1 and 8.2. Form:
  norms on `backwardCylinder` (`Ioo` in time; a null set from `Ioc`); the slice bound of Lemma 8.2 for almost every `t`, as
  in `lemma_8_2`.

- **(8.51) and (8.52), proof** (`Ch08/Sec05/Theorem815Slice.lean`, `theorem_8_15_first_second`, the first two conjuncts
  of `theorem_8_15_statement`).
  - Small radii `r ∈ [X(x), √t/8]` (`green_slice_small`): the printed route, Theorem 8.7 with Remark 8.8 at the centre
    `(t + δ, x)`, Lemma 8.2 at `r` and Lemma 8.1 at `2r` (at a general centre).
  - The slice at the exact time `t` (`green_slice_le_of_ae`, `Ch08/Sec05/ExactTimeSlice.lean`): filled gap 8.5-c
    (i), not an erratum. Lemma 8.2 bounds almost every slice;
    the bound at `t` follows by the lower semicontinuity of the `L²` norm under weak convergence, with `P` continuous in
    time.
  - Large radii `r ∈ [√t/8, √t]` (`green_slice_large`, `Ch08/Sec05/GreenSliceLargeRadius.lean`): departure from the
    printed proof, erratum 8.5-c (ii) (the display covers only `r ≤ ½√(t − s)`, p. 325, while (8.51) claims `r ∈ [X(x), √t]`,
    p. 324). Replacement: cover `B_r(x)` by `(16d + 1)^d` balls `B_{√t/8}(x_i)` and apply Lemmas 8.2, 8.1
    and (8.47) on each; deterministic, no scale. See DEVIATIONS.md.
  - (8.52): by (E.3) and the uniqueness of weak gradients.
  - Form: `α₁ > α` in place of `α' = ½(α + Λ⁻¹)`, the shift absorbed by `α(1 + ε)² ≤ α₁`; the (8.51) range is
    split at `√t/8`.
  - Slice gradients only: `theorem_8_15_first_second_of_grad`, `theorem_8_15_first_second_of_centred_of_grad`
    (`Theorem815Slice.lean`) take the weak gradients of every slice in `x` and in `y` in place of
    `IsParabolicGreenRegular`; clause 3 of `IsParabolicGreenRegular` unused (the forms with `IsParabolicGreenRegular` are
    corollaries).

## Section 8.5: (8.58)-(8.59), the elliptic Green function (`Ch08/Sec05/GreenOscillation.lean`)

- (8.58), upper bound for `d > 2`: `ellipticGreenOf_le_of_two_lt`, from `G = ∫_0^∞ P dt` and (8.47).
- The limit (8.50) for `d = 2`: `tendsto_ellipticGreenOf_two`. Filled gap (convergence of (8.50)), by Nash's
  Hölder estimate at radius `t^{1/4}` and (8.47) outside that ball.
- The display (p. 327): `ellipticGreenOf_two_sub_le_of_ball`, `ellipticGreenOf_two_osc_ball_le`.
- (8.59): `ellipticGreenOf_osc_annulus_le`, on the annuli `r ≤ |x - y| ≤ M r`. For `d = 2`, the printed covering
  (p. 327) joins two points of the annulus by a chain of at most `3(⌊16M⌋ + 1)` balls `B_{r/2}` (a radial
  segment and at most two arcs; `ellipticGreenOf_two_sub_le_of_annulus`). Filled gap: the book does not construct
  the chain.
- The lower bound of (8.58) needs the Nash–Aronson lower bound, which is not among the data of Section 8.5; it is not
  used in the proof of Theorem 8.16 and is not stated.

## Section 8.5: Lemma 8.19, proof, Steps 2-4 in part (`Ch08/Sec05/Lemma819Tools.lean`, `Ch08/Sec05/Lemma819Near.lean`, `Ch08/Sec05/Lemma819Far.lean`)

- **Step 2, (8.63)** (`heatKernel_ratio_le`, `Lemma819Tools.lean`): as printed, with the printed constant
  (p. 330). Form: the second chain reads `y` for the printed `x` (p. 330).
- **Step 3, (8.64)-(8.65)** (`lemma819_eq865` in `Lemma819Tools.lean`; `lemma819_eq865_green`,
  `lintegral_heatKernel_mul_le_of_average_bound`, `lemma819_near` in `Lemma819Near.lean`): the layer cake (8.61),
  Hölder in the balls and in `r`, (8.65) inserted, (8.62) back, the semigroup property (pp. 330–331). Form: (8.65)
  for `q ∈ (0, 2]`; the tail weight `/4` implies the `/8` of `Γ_p`; the prefactor `((t+s)/t)^{d/(2p)}` on the left.
- **Erratum 8.5-e (Lemma 8.19, (8.65), third inequality, p. 331).** For `R ≤ √t` the print uses (8.52)
  at the centres `z ∈ B_R(y)` on `B_R(z)`, which needs `X(z) ≤ R`; only `X(z) ≤ X(y) + R ≤ 2R` holds. Replacement: if
  `2R ≤ √t`, (8.52) at `z` on `B_{2R}(z)` and the factor `2^{d/2}`; if `R ≤ √t < 2R`, the bound on `B_{√t}(z)` of the
  case `√t ≤ R` (no scale), with the same factor. Only the constant changes. Lean: `normalizedLqNorm_two_ball_min_le`
  (`Ch08/Sec05/Lemma819Tools.lean`).
- **Lemma 8.19, (8.65), case `√t ≤ R` (p. 331).** "The Caccioppoli estimate (Lemma E.4) after integration
  in time, together with (E.8)": (E.8) bounds `∇_x P(·, ·, x)` on the cylinders `Q_{√t/4}(t + δ, w)`; the slice at time
  `t` on `B_{√t/8}(w)` is Lemma 8.2 (`lemma_8_2_at`), whose proof is Lemma 8.1, i.e. Lemma E.4 with a cylinder cutoff
  integrated in time, and the exact time step (8.5-c (i)); `C(d)` balls cover `B_{√t}(z)`, and
  `α < α₁` compares the Gaussian factors at their centres. The slice step is marked `Filled gap:`; it is not an
  erratum. Lean: `green_slice_dy_sqrt` (`Ch08/Sec05/Lemma819Near.lean`), with the symmetry (E.3).
- **Lemma 8.19, (8.65), the time slice (erratum E-8.65-cite).** The print justifies the slice bound in (8.65) by
  Lemma E.4 integrated in time and (E.8), which give only cylinder norms. The slice is obtained from Lemma 8.2 with
  (E.8) and the exact-time step. Lean: `exists_green_slice_quarter_le` in `Ch08/Sec06/Lemma822GradientBound.lean`,
  through `green_slice_le_of_ae_of_weakGradient` (`Ch08/Sec05/GreenSliceLargeRadius.lean`), the lemma shared with the
  filled gap 8.5-c (i). Citation erratum; see DEVIATIONS.
- **Step 4, the `B_{r√t}(x)` branch, the `P` term** (`Lemma819Far.lean`: `heatKernel_mul_eq_far`,
  `lintegral_heatKernel_mul_le_holder_far`, `_sup_far`, `lemma819_far_green`): the factorization, Hölder (8.66) for
  `p < ∞` and `p = ∞`, and the closing step, as printed (pp. 331–332). Form: the tail weight `/8`; for
  `p = ∞`, Hölder with `L¹ × L^∞` and `Γ_∞` without prefactor; the constant `(β/α)^{d/2}` folded into `h`. Not written:
  the `∇_y P` term, (8.67) (p. 332; erratum 8.19-g for `t > 4s`).
- **Theorem 8.15, (8.53) and the assembly (`Ch08/Sec05/Theorem815Mixed.lean`, `Ch08/Sec05/Theorem815.lean`,
  `Ch08/Sec05/SolutionSlice.lean`).** (8.53) is `Theorem815.theorem_8_15_mixed_of_parts` (deterministic, the constant
  chosen first), proved at one field by `Theorem815Mixed.mixed_bound`.
  - Route: `∂_{x_i}P(·, x', ·)` solves the equation (`IsParabolicGreenRegular`); the slice bound in `y` for a general
    solution (`SolutionSliceBound`, proved by `SolutionSlice.solutionSliceBound`); Tonelli (`avg_prod`, `avg_swap`);
    (8.51) at each time of the cylinder (`bracket_le`); the sum over rows (`frob_sq`).
  - **Erratum 8.5-c (ii) applied to (8.53)** (departure from the printed proof, erratum 8.5-c (ii); pp. 325–326 vs p. 324): the
    printed display covers only `r ⩽ ½√(t − s)`, while (8.53) claims `r ∈ [X(x), √t]`. For `√τ < r ≤ √t` the ball
    `B_r(x)` is covered by `(16(d+1))^d` balls of radius `√t/8` and the large-radius bound of 8.5-c (ii)
    (`GreenSliceLargeBound`) is used at the time `τ` (`bracket_le`); the same replacement gives the radii
    `r' ∈ [√t/8, √t]` of the slice bound in `y` (`SolutionSlice.solution_slice_large`). The exact-time slice is the filled gap
    8.5-c (i), with the weak continuity in time of `H¹_par` (`SolutionSlice.solution_slice_le_of_ae`).
  - The joint measurability of `∇ₓP` and `∇ₓ∇_yP` (exchange of integrals, p. 326, and the `MemLp` part) is
    the pair of hypotheses of `theorem_8_15_statement` right after `IsParabolicGreenRegular`;
    `GreenDerivMeasurable` is their conjunction.
  - Theorem 8.15, (8.51)-(8.53) with one constant: `Theorem815.theorem_8_15_of_parts`, and
    `theorem_8_15_of_first_second` from `Theorem815FirstSecond` and `GreenSliceLargeBound` only.
  - **Final names.** `theorem_8_15 : theorem_8_15_statement` (`Ch08/Sec05/Theorem815Proved.lean`), with
    `Theorem815FirstSecond` discharged by `theorem_8_15_first_second` (`theorem815FirstSecond_holds`) and
    `GreenSliceLargeBound` by `green_slice_large` with `lemma_8_1_at`, `lemma_8_2_at` and `ε = min(1, (α₁ − α)/(3α))`
    (`greenSliceLargeBound_holds`). (8.54): `theorem_8_15_random : theorem_8_15_random_statement` (same module), i.e.
    `theorem_8_15_random_of_scale` (`Ch08/Sec05/Theorem815Random.lean`: the two events of Remark 8.18 bounded
    separately and the `O_σ` bounds added, `osBound_add_le_sum`) with the scale `theorem87Scale_holds`
    (`Ch08/Sec05/Theorem815RandomScale.lean`).
  - **The scale of (8.54)** (Remark 8.14 with Theorem 8.7, pp. 314 and 322–323). For `1 < Λ`
    (`theorem87Scale_of_one_lt`): Theorem 8.7 (`theorem_8_7`) at every centre above the lattice supremum
    (`exists_lattice_parabolicLipschitzEstimateAbove`), Remark 8.14 (`remark_8_14`) for its finiteness, and the power
    rule for `X^{d/2}`, index `σd/2` (`osBound_theorem820Scale`). Filled gap: the hypothesis asks for a real scale `≥ 1`
    everywhere, jointly measurable, with `OsBound`; `X = max 1 (latticeSupScale Y)` equals the scale of Remark 8.14
    almost surely. Filled gap, `Λ = 1` (the print fixes `Λ ⩾ 1`, p. xvii; `theorem_8_7_statement` is stated
    for `1 < Λ`): a field with `Λ = 1` is a field with `Λ = 2` (`coefficientFieldWiden`, the same matrix field); the
    law is carried over (`lawHypotheses_map_widen`) and the scale for `Λ = 2` is pulled back. Neither changes the
    printed route.

## Remark 8.14, proof (`Ch08/Sec05/Remark814.lean`)

`remark_8_14 : remark_8_14_statement`, by the printed argument (pp. 322–323).

- **Route.**
  1. The 1-Lipschitz bound and `X(z) ≥ 2d Y(z)` are read off the supremum (`abs_latticeSupScale_sub_le`,
     `le_latticeSupScale_latticeShift`). Boundedness of `2d Y(z) − |x − z|` does not depend on `x`, so the junk value `0`
     of `⨆` is taken at every `x` or at none.
  2. The dyadic bound `(2dY − r)₊ ≤ ∑_k 2^k r 1{2dY > 2^k r} ≤ C r^{−(d−σ)/(2σ)} Y^{(σ+d)/(2σ)}` for `r ≥ ½`
     (`max_sub_le_dyadic`), then `(1 + |x − z|)^{(d−σ)/(2σ)} (2dY(z) − |x − z|)₊ ≤ O_σ(C)` (`osBound_supWeightTerm`).
     Filled gap: the case `|x − z| < ½`, which the print leaves out, is bounded by `(3/2)^{(d−σ)/(2σ)} 2d Y(z)`, and
     the two cases are combined with the maximum rule of `O_σ` (`osBound_max`).
  3. The supremum is at most the `ℓ^q` norm, with the weights `(1 + |x − z|)^{−2d}` and Lemma A.4 for the series
     (`osBound_tsum_nat`, on an enumeration of `ℤ^d`), then the power `1/q` (`remark814_key`). The sum of the weights is
     bounded uniformly in `x` by a product of one-dimensional sums (`tsum_latticeDecayWeight_le`).
  4. The almost sure finiteness of the supremum (first conclusion) is step 3 at `x = 0`. `X ≥ 1` when `Y ≥ 1` uses the
     nearest lattice point (`|x − z| ≤ √d ≤ d`).
- **Erratum 8.5-b (`q`, p. 323).** The print takes `q = (d − σ)/(4dσ)`. The next display needs
  `q (d − σ)/(2σ) = 2d`, so `q = 4dσ/(d − σ)` (`remark814Exponent`), the reciprocal of the printed value. Lemma A.4 is then used with the exponent
  `σ/q = (d − σ)/(4d) < 1`, with its constant `C_s` (`averageConstant`).
- Not part of `remark_8_14_statement`: the closing sentence (p. 323) that Theorems 3.8, 8.12, Lemma 3.17 and
  Proposition 6.2 hold with the new `X_σ`. Its users apply `2dY(z) ≥ Y(z)` and the monotonicity of the scales in `σ`.
- **Erratum 8.16-r ((8.57)).** The printed range lets `r = r' = ½|x − y|`; the balls then touch at `(x + y)/2` and, for
  `a = I`, `|∇_x∇_y G(x', y')| ≈ |x' − y'|^{-d}` makes the double integral diverge (each dyadic scale near the contact point
  adds a fixed amount; for `r + r' → |x − y|` the norm grows like a logarithm). The statement uses radii up to `¼|x − y|`,
  with `max(X(x), X(y)) < ¼|x − y|`; the printed proof pattern (pp. 325–326) is unchanged. (8.55)/(8.56) keep `½`.
- **Theorem 8.16, joint measurability.** `DG` and `DDG` are jointly a.e.-strongly measurable (product measure); the
  section-wise clauses do not give measurability on products. The bridge lemmas supply both for the Green function of
  Proposition E.1.
- **Erratum 8.19-g (Lemma 8.19, (8.67), second line, p. 332): departure from the printed proof, erratum 8.19-g.** The print bounds
  `sup_{w ∈ B_{√t/4}(z)} Φ(s/β', y − w)` by `C Φ(s/α', y − z)` for every `z ∈ B_R(x)`; with `|z − y| = √t/8` and `w = y` the
  ratio is `C e^{α't/(256 s)}`, unbounded in `t/s`. Replacement: for `t ≤ 4s` the printed
  line (`Ch08/Sec05/Lemma819FarGrad.lean`, `average_green_grad_fg`); for `t > 4s`, `h^q` is split at `N = B_{√t/4}(y)`. Away
  from `y`: balls of radius `ε√t/4`, `|y − z| ≤ (1 + ε)|y − w|`, and the printed energy bound on each ball. Near `y`: (8.52) at
  the centre `y` on `B_{r√s}(y)`, summed by the layer cake (8.61) at `y`, and the near mass reaches `B_{r√t}(x)` only if
  `|x − y|² ≤ (1 + θ)r²t + c_θ t`; `t + s ≍ t`. (8.60) is unchanged. Lean: `Ch08/Sec05/Lemma819FarAnnuli.lean`,
  `Ch08/Sec05/Lemma819FarLarge.lean` (`lemma819_far_grad_large_finite`, `lemma819_far_grad_large_top`).
- **Lemma 8.19 from the slice gradients only.** `lemma_8_19_of_grad` (`Ch08/Sec05/Lemma819.lean`, with the `_of_grad`
  forms of its helpers): the body of `lemma_8_19_statement` with the weak gradients of every slice in `x` and in `y` in
  place of `IsParabolicGreenRegular`; clause 3 of `IsParabolicGreenRegular` unused; `lemma_8_19` is its corollary.

## Section 8.6: Theorem 8.20, Corollary 8.21 and Lemmas 8.22-8.25, statements (`Ch08/Sec06/Statements.lean`)

- **Form.** The four lemmas are deterministic. The minimal scale `X_σ(y)` enters only through the bounds that hold
  above it, which are hypotheses:
  - (3.94) `CorrectorOscillationAbove`;
  - (3.85) and Proposition 6.2 `CorrectorL2Above`, `FluxCorrectorL2Above`;
  - (8.52) `GreenGradientDecayAbove`.
  
  The exponent `θ` stands for the book's `β(d − σ)`. Theorem 8.20 (with (8.76)) and Corollary 8.21 are in their printed
  random form. The two properties of the Green function that the section uses are explicit hypotheses:
  - the semigroup property `HasGreenSemigroupProperty`;
  - the Nash–Aronson bound (8.47) `IsNashAronsonBounded`.
- **Definitions.**
  - `homogenizedHeatKernel` (8.45) is imported from `Ch09/Sec01/Statements.lean`.
  - `G` is `ellipticGreenOf (Pg a)` (`Ch09/Sec02/Statements.lean`).
  - `Ḡ(x − y)` is `homogenizedEllipticGreen ā (x − y)`, which is `ellipticGreenOf` for `P̄` at the pole `0`.
  - Their existence is stated: `HasEllipticGreenOf` and `HasHomogenizedEllipticGreen`.
  - Defined here: the two-scale expansions (8.68) and (8.73) and their gradients; `Q` of (8.77), `v` of (8.79), `w` of
    (8.85); `F` and `f` of Lemma 8.24.
- **One `Y`.** `corollary_8_21_statement` states the conclusions of Theorem 8.20 and of Corollary 8.21 under the one random
  scale `Y` of Theorem 8.20 (the pattern of Remark 8.8).
- **Erratum E3 ((8.74) in `d = 2`).** With `G` of (8.50), `G − Ḡ` is, in `x`, a constant `c(y)` that is not small. For
  `a ≡ Id` it is `∫_0^∞ (Φ(t+1, 0) − Φ(t+1, y)) dt > 0`. In `d = 2`, (8.74) is stated for `G(x, y) − c(y) − Ḡ(x − y)` with
  `∃ c`; for `d ≥ 3`, `c = 0` as printed. This erratum has the same source as 8.5-a.
- **The constants.** The printed list is "δ(d, Λ)". The printed proof chooses `δ` after `σ`, so the statement chooses
  `δ'` after `σ` (a correction of the dependence list).
- **Existence.** Every integral, average and `L²` norm with a default value comes with its existence:
  - `HasHeatAverage` for the heat averages of the correctors;
  - `Integrable` for the Duhamel integrands of `Q` and `v`;
  - `MemLp` with every `L̲²` bound.
- **The facts on `P̄`** (`Ch08/Sec06/HomogenizedHeatKernel.lean`): filled gap (direct computation). The print states
  (8.45)-(8.46) without proof ("Note that", p. 321). In the proof of Lemma 8.24 it asserts the display
  `max_{k ≤ 3} t^k|∇^kP̄|² exp(α|x|²/2t) ≤ C t^{−d} exp(−(Λ⁻¹ − α)|x|²/4t)` with "C(α, d, Λ)" (p. 338). The
  module's parts:
  - the calculus of `Ch09/HomogenizedKernel.lean`;
  - the third derivatives `∂_i∂_j∂_kP̄`;
  - the coordinate bounds `t^{k/2}|∂^kP̄| ≤ C t^{−d/2} exp(−α'|x|²/4t)` at `α' = (Λ⁻¹ + α)/2`, then squared.

  The constants depend on `(α, d, Λ)` only and are chosen before the matrix (`∃ C, ∀ A, …`). Their source is the
  explicit constant `(4π)^{−d/2} m!/ε^m`, `ε = (Λ⁻¹ − α)/4`, of the Gaussian absorption. Form: `|∇^kP̄|` is stated per coordinate (equivalent up to `d^{k/2}`), and the display at `x` stands
  for the print's `x − y`.
- **Lemma 8.22, (E.8).** (E.8) of Proposition E.1 for every `α' ∈ (0, Λ⁻¹)` is an explicit hypothesis
  (`GreenGradientEnergyBound`, constant `CE α'`), as in `lemma_8_19_statement`; the printed proof uses it through (8.65) and
  erratum 8.5-e. A completion of the encoded hypotheses of the printed `P` (Proposition E.1), not an erratum.

## Lemma 8.24, the identity (8.83) (`Ch08/Sec06/Lemma824HeatAverage.lean`, `Ch08/Sec06/Lemma824Identity.lean`)

`lemma824_weak_identity` is the first conjunct of `lemma_8_24_statement` after its `HasHeatAverage` hypothesis
(integrability and vanishing of the weak form of (8.83) for every `C¹` test function compactly supported in
`ℝ^d × (1, ∞)`), for `ā` symmetric with `det ā ≠ 0`.

- **Route (as printed: "a computation very similar to the one in the proof of Lemma 6.7").**
  - `greenFieldSum_eq`: pointwise, `a∇H + F = ∑_k (∂_kP̄ āe_k + ∂_kP̄ (a(e_k + ∇φ_{e_k}) − āe_k) + S̃_{e_k}∇∂_kP̄)`,
    the algebra of Lemma 6.7 (`greenField_algebra`).
  - `hasWeakDivergence_greenFieldSum`: at each fixed `t`, the divergence of this field is `∑_k āe_k · ∇∂_kP̄`.
    The middle term and the last term cancel, by the flux corrector identity (6.6) for `S̃ = S − (S)_{B_√t(y)}` and by
    the skew-symmetry of `S`, as in Lemma 6.7 with `ε = 1`.
  - `hasDerivAt_greenTwoScaleExpansion`: `∂ₜH = ∂ₜP̄ + f` with `∂ₜP̄ = ∑ ā_ij ∂_i∂_jP̄` (8.46).
  - Assembly (`lemma824_weak_identity`), with Fubini. In space, at each time, the weak divergence is tested against the
    slice of `ψ`. In time, at each point, `∫ ∂ₜ(Hψ) dt = 0`. The two `∑ ā_ij ∂_i∂_jP̄ ψ` terms cancel.
- **Filled gaps.**
  - The time derivative of the heat average `t ↦ (φ_{e_k} ∗ Φ(t, ·))(y)`, which the definition of `f` uses
    (`hasDerivAt_heatKernelConvolution_of_hasHeatAverage`). It follows from differentiation under the integral with the
    domination `|∂ₜΦ(τ, ·)| ≤ 2^d (24 + d) t⁻¹ Φ(2t, ·)` for `τ ∈ (t/2, 3t/2)` (`abs_heatKernelTimeDeriv_le`), and it
    uses the existence of the heat averages at every `t > 0`.
  - Continuity in `t` of that derivative and of `(S)_{B_√t(y)}` (`continuousAt_heatAverageTimeDeriv`,
    `continuousAt_ballMean_sqrt`).
  - The explicit form of `f` (`greenSourceExplicit`, `greenExpansionSource_eq`).
  - Integrability of every term: each is `L¹_loc` in `x` times a function continuous on `{t > 0}` multiplied by a
    derivative of the test function (`integrable_fst_mul_posTime`).
- The identity argument gives (8.83). The assembly `lemma_8_24` in
  `Ch08/Sec06/Lemma824.lean` also supplies integrability of `S` on `B_√t(y)`,
  the two `MemLp 2` claims for `F` and `f` on the cylinders `B_R × (T₀, T₁)`,
  and the bound (8.84). See `Lemma824Integral.lean` and `Lemma824Bound.lean`.

## Section 8.6: the inputs and Lemma 8.23, proofs (`Ch08/Sec06/GreenInputs.lean`, `Ch08/Sec06/Lemma823.lean`)

- **Section 8.6, the inputs on `P`, `P̄` and the Gaussians** (`Ch08/Sec06/GreenInputs.lean`). Filled gap:
  the proofs of Lemmas 8.22-8.25 use these facts without comment. The Gaussian envelope as a multiple of the heat
  kernel, its mass and convolution (`integral_gaussianDecay_mul`, p. 336); the bounds of `P̄`; the mass one of `P`
  ((E.4)); Duhamel's formula for `Q` of (8.77) (p. 335), with the zero mass and the Gaussian bound of `P̄(s, ·
  − y) − P(s, ·, y)` (`exists_abs_homogenizedHeatKernel_sub_green_le`). The constants depend on `α, d, Λ` and the
  Aronson constant and are chosen before `ā`.
- **Lemma 8.23, proof** (`Ch08/Sec06/Lemma823.lean`, `lemma_8_23`): as printed (pp. 336–337), in three steps.
  - (8.82) from (3.94) of Remark 3.19. Filled gap: the print cites Remark 3.19 only; the oscillation bound on the balls
    `B_{(n+1)√s}(y)` gives the linear growth in `|z − y|/√s`, and the heat average is compared with the ball average.
  - The integrand of (8.79), by (8.82), the Gaussian bound of `∂_kP̄` and (E.7). Filled gap: the factor
    `1 + |z − y|/√s` is absorbed by an exponent `γ` between `α` and `β = (α + Λ⁻¹)/2`.
  - The semigroup property of the Gaussian gives (8.81).

  The constant depends on `(d, Λ, θ, α, C_A, K)`. Form: (8.82) is used at the time `t` of the statement; private copies
  (`…_g5`) of four facts of `GreenInputs.lean`.
- **Lemma 8.22, (8.65) at the time `t − s` (erratum E-8.65-cite).** `lemma_8_22` (`Ch08/Sec06/Lemma822GradientBound.lean`)
  is the printed proof from (8.65) (`abs_greenInitialValueApprox_sub_green_le_of_gradientBound`, `Ch08/Sec06/Lemma822.lean`)
  and (8.65) on the balls `B_{r√s}(y)`, `r ≥ 1`, in `L¹` (`exists_gradientBound_865`). The case split is that of erratum
  8.5-e: (8.52) for `2R ≤ √(t − s)`; for `√(t − s) < 2R` the slice bound on balls of radius `√(t − s)/4` at every
  centre. The print justifies that slice bound by Lemma E.4 integrated in time and (E.8), which give only cylinder
  norms; the slice is obtained from Lemma 8.2 with (E.8) and the exact-time step. Citation erratum; see DEVIATIONS.
- **Theorem 8.20, the exposure of `Y_σ`.** `∃ θ > 0` (chosen with `C₀`, before the law), `Y_σ ≥ 1` and `Y_σ^{1/(1+θ)}`
  1-Lipschitz for the Euclidean norm, from the printed definition `Y_σ := X_{(σ+d)/2}^{1+θ}` (p. 341) and Remark 8.14.
  A filled gap for the exposure used by Lemma 9.9 Step 2, not an erratum.

## Theorem 8.20, the random scale and (8.76) (`Ch08/Sec06/Theorem820Random.lean`)

- **`theorem_8_20_of_inputs : Theorem820Inputs → theorem_8_20_statement`.**
  - Proved here: the scale `Y_σ = X_{(σ+d)/2}^p` (`theorem820Scale`) and (8.76).
  - Inputs: (8.70) (`Theorem820PointwiseAbove`, Steps 1-2) and (8.71) (`Theorem820GradientAbove`,
    Step 3, which needs Theorem 8.12). Both hold above the scale, for a lattice family
    `Y(z) ≤ O_{((σ+d)/2+d)/2}(C₀)` with `Y ≥ 1`.
- **Route (pp. 334, 340–341).**
  - `X_{(σ+d)/2}` is `latticeSupScale` of Remark 8.14.
  - `Y_σ = O_{(σ+d)/(2p)}` follows from Remark 8.14 and the power rule `OsBound.rpow`. Then `(σ+d)/(2p) ⩾ σ` gives
    `O_σ` by `OsBound.mono_exponent`.
  - The print has `p = 1 + θ`, with `θ ⩽ (d−σ)/(2σ)`. Its last inequality is printed `⩽`; the inequality used, and
    true, is `⩾`. The print's `θ` is named `κ`, and the power is a parameter `p` with `1 ⩽ p`, `pσ ⩽ (σ+d)/2`.
  - (8.76) comes from the `|P − P̄|` part of (8.70), by the symmetry (E.3) of `P` and the evenness of `P̄(t, ·)` and of
    the Gaussian (`abs_sub_homogenizedHeatKernel_le_of_min_le`).
  - Joint measurability of `Y_σ`: a countable supremum.
  - Continuity in `y`: Remark 8.14, `X` is 1-Lipschitz for every realization.
  - `X ⩾ 0` off the null set where the supremum is infinite.
- **Departure from the printed proof (erratum 8.20-s).** The print says
  "√t ⩾ Y_σ(y) implies √s ⩾ X_{(σ+d)/2}(y)" with `s = t^{1−θ}` (p. 341). From `√t ⩾ X^{1+θ}` it only
  follows that `√s ⩾ X^{1−θ²}` (`X = 2`, `θ = ½`, `t = 8`: `√s ≈ 1.68 < 2`). Fix: `p = 1/(1−θ)` with
  `θ ⩽ (d−σ)/(4σ) ∧ ½`, so `pσ ⩽ (1 + 2θ)σ ⩽ (σ+d)/2`; the reduction is stated for a power `1 < p` with
  `pσ ⩽ (σ+d)/2` (DEVIATIONS.md, Theorem 8.20).
- **The frozen statement.** The exposure exponent is `θ := p − 1` (`= θ/(1−θ)` for the print's `θ`).
  The scale is `Y_σ := max 1 (X^p)`: `Y_σ ⩾ 1` for every realization; `Y_σ^{1/p} = max 1 X` is 1-Lipschitz
  (`abs_max_one_theorem820Scale_rpow_sub_le`); `Y_σ = X^p` almost surely (Remark 8.14), so `O_σ` is unchanged; and
  `Y_σ ⩾ X^p`, so (8.70) and (8.71), which hold above `X^p`, hold above `Y_σ` (filled gaps).

## Corollary 8.21, (8.74) (`Ch08/Sec06/Corollary821.lean`, `Ch08/Sec06/Corollary821Two.lean`)

- **(8.74) above the scale, for one coefficient field: departure from the printed proof, erratum 8.21-small**.
  - The print: "(8.74) is immediately obtained from (8.70) by integration in time" (p. 345). (8.70) holds only
    for `√t ⩾ Y_σ(y)`; below, only (8.47) is available, and its contribution has no factor `|x − y|^{−δ'}` when
    `|x − y|` is close to `Y_σ(y)`.
  - The replacement (no statement change, `Y` and `δ` of `corollary_8_21_statement` are existential): the scale is
    `ρ^q`, `ρ = max(1, Y₂₀)` at `σ′ = (σ + d)/2`, `q = σ′/σ`, and `δ := δ₂₀/2`.
    - `setIntegral_gaussianDecay_Ioc_le_of_rpow_le`: for `R ⩾ ρ^q`, the times `t ⩽ ρ²` contribute at most
      `(4/α)^{d/2}Γ(d/2) R^{−2(1−1/q)} R^{2−d}`. This uses `t^{−d/2}e^{−αR²/4t} ⩽ ρ²t^{−1}·t^{−d/2}e^{−αR²/4t}` and the
      Gamma integral.
    - `ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le` (`d > 2`): `|G − Ḡ| ⩽ C′R^{−δ′}R^{2−d}`, with
      `δ′ = min(2β, 2(1 − 1/q))`.
    - `ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le` (`d = 2`, with erratum E3): the same
      bound for `G − c(y) − Ḡ`.
- **The inputs of (8.50) in `d = 2` (`Corollary821Two.lean`).** The print says "The convergence of this limit is a
  consequence of Nash's Hölder estimate" (p. 322).
  - Existence of `Ḡ` for `d = 2`: filled gap, by the mean value theorem for `P̄(t, ·)` (the Lipschitz bound of the explicit
    kernel, in the role of the Hölder estimate).
  - Existence of `G(x, y)` for `d = 2`: by the E3 decomposition (route of erratum E3), not by Nash's Hölder estimate.
  - The heat averages of `P(t, ·, y)` are bounded by `sup Φ(1, ·)` (mass one, (E.4)) and measurable in `t` (continuity).
  - `Ḡ(w)` exists by the mean value theorem for `P̄(t, ·)` and the first moment of `Φ(1, ·)`.
  - The limit defining `c(y)` exists by the mean value theorem and (8.70) at every point above the scale.
- The random assembly `corollary_8_21` is in `Ch08/Sec06/Theorem820Proved.lean`
  with corrections 8.21-small and E3. The result `corollary_8_21_of_one_le` includes `Λ = 1`.

## Corollary 8.21, (8.75) (`Ch08/Sec06/Corollary821GreenBar.lean`, `EllipticStepThree.lean`, `Corollary821StepThree.lean`)

- **The print.** "Alternatively, we can obtain (8.75) from (8.74) by repeating the argument of Step 2 in the proof of
  Theorem 8.20 above, using the (elliptic) C^{1,1} regularity estimate. The details are left to the reader."
  (p. 345). Print slip: the `C^{1,1}` argument is Step 3 of that proof (pp. 343–345); Step 2 is the
  semigroup step.
- **Route: filled gap, the elliptic repetition of Step 3.**
  - Time is removed, `P(t, ·, y)` becomes `u = G(·, y) − c(y)` on `B_{R/2}(x)` with `R = |x − y|`, Theorem 8.12
    (`k = 1`) becomes Theorem 3.8 (iii)₁, (8.70) becomes (8.74), and the Gaussian factor becomes `R^{2−d}`.
  - The elliptic (8.93) is applied to the constant-shifted solution `u − Ḡ(x − y)`. Its right side
    `‖u − Ḡ(x − y)‖_{L̲²(B_{R/2}(x))}` is bounded by (8.74) and the oscillation of `Ḡ` on `B_{R/2}(x)`. In `d = 2`,
    `G(·, y)` has no `R^{2−d}` bound, so this form, not the literal transcription of (8.92), is used.
  - Small radii `r ⩽ R^{1−δ₁}` (Step 3 proper), in `Corollary821StepThree.lean`:
    - the slope `ξ` against `∇Ḡ(x − y)` (`norm_sub_le_of_correctedAffine_ball`);
    - the corrector gradients by Caccioppoli (`vectorRms_corrector_grad_le`);
    - the heat averages at the variable scale `|z − y|²` of `∇F` against the ball average, from (8.82)
      (`abs_setAverage_sub_heatKernelConvolution_le`, `ae_abs_corrector_sub_heatKernelConvolution_le`), and their
      measurability;
    - the comparison of `∇F` with `ξ + ∇φ_ξ` (`vectorRms_sub_twoScaleGrad_le`).
  - The bounds on `Ḡ` used in place of (8.92) (`Corollary821GreenBar.lean`, filled gap): `|∇Ḡ(w)| ⩽ C|w|^{1−d}`,
    `|∇²Ḡ(w)| ⩽ C|w|^{−d}`, and the mean value and second-order bounds on segments (`homogenizedEllipticGreen_segment_bounds`).
  - Large radii `r ∈ [R^{1−δ₁}, R/2]` (the printed last step, p. 345: "the desired estimate follows from the
    Caccioppoli inequality, (8.70) and Lemma 8.24"): Caccioppoli with a right-hand side for `G − F̃` on `B_{2r}(x)`,
    with an elliptic analogue of Lemma 8.24 for `F̃`, (8.74) and (8.82). `Ch08/Sec06/Corollary821LargeRadius.lean`
    (`d > 2`, one coefficient field, filled gap): Caccioppoli for `G − F̃` on balls `B_{R/16}(z)`, `|z − x| < 9R/16`,
    covering `B_r(x)` (`vectorRms_grad_sub_frozen_ball_le`, `vectorRms_ball_le_of_small_balls`); on each
    ball `|G − F̃|` by (8.74) and the oscillation of `φ` at `y` (Remark 3.19, (3.94)), `‖𝐅‖` by the flux correctors at `y`
    (Proposition 6.2, (6.13)), frozen constants `m_k = (φ_{e_k})_{B_R(y)}`, `c_k = (S_{e_k})_{B_{2R}(y)}`
    (`vectorRms_grad_sub_frozen_smallBall_le`); the frozen against the statement's heat averages by (8.82)
    (`vectorRms_grad_sub_ellipticTwoScale_large_le`: `C (R/r)^{d/2} (R^{−δ} + R^{−θ}) R^{1−d}`). Small radii above a second
    scale `X_y ⩽ R/2` at `y` (`vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales`).
  - The combination of small and large radii (`Ch08/Sec06/Corollary821Combination.lean`,
    `vectorRms_grad_sub_ellipticTwoScale_le`, `d > 2`, one coefficient field, filled gap; the split of p. 345 at
    `r = R^{1−δ₁}`): small radii by `…_small_le_of_scales` with the `C^{1,1}` estimate (Theorem 3.8 (iii)₁) for
    `G(·, y) − Ḡ(x − y)` on `B_{3R/4−√d}(z)` at a lattice centre `z`, `|x − z| ⩽ √d`, moved to `x`
    (`scalarRms_sub_le_of_shift`), and first-order Liouville for the element of `A₁`; large radii by
    `…_large_le` with `(R/r)^{d/2} ⩽ R^{δ₁d/2}`. Both regimes use the same scale `X(y) ⩽ R^{1−θ′} ⩽ R/2` at `y` for
    (3.94) and (6.13). Exponent `corollary821Exponent = min(θ′, δ−θ′, θ(1−θ′), δ₁, min(δ, θ) − δ₁d/2)`,
    positive under the condition `δ₁ d/2 < min(δ, θ)` (`corollary821Exponent_pos`).
- **The equation of `G(·, y)` off `y`** (`d ≥ 3`; `Ch08/Sec06/Corollary821GreenEquation.lean`,
  `greenGradient_equation_of_nashAronson`). Filled gap: the print uses that `G(·, y)` solves
  `−∇·(a∇G) = 0` in `ℝ^d \ {y}` with `∇G = DG` without comment. The proof is the Theorem 8.16 bridge
  (`hasWeakGradient_ellipticGreenOf`, `greenGradientTimeSq_of_energyBound`), repeated with the weak gradient of
  `P(t, ·, y)` in place of `IsParabolicGreenRegular` and the (8.51) slice bound at `r = √t` (erratum 8.5-c (ii),
  `green_slice_large_of_grad`) in place of (E.8): `GreenGradientTimeSq`, `DG = ∫_0^∞ ∇ₓP dt` a.e. (uniqueness of weak
  gradients), `∇·(a DG) = 0` off `y`.
- **The equation of `G(·, y)` off `y` for `d = 2`** (`Corollary821GreenEquation.lean`,
  `greenGradient_equation_of_holder_two`; filled gap, the `d = 2` route
  of Theorem 8.16): the time bound `GreenGradientTimeSq` from (E.8) and the oscillation on cylinders
  `NashHolderOscillationPar` (`greenGradientTimeSq_of_holder_of_weakGradient`), and `DG = ∫_0^∞ ∇ₓP dt` from
  `hasWeakGradient_ellipticGreenOf_two_of_weakGradient`, with the spatial oscillation `NashHolderOscillation` read off
  the oscillation on cylinders and (8.47) (`nashHolderOscillation_of_par`, filled gap). The Section 8.5 lemmas take
  only the weak gradients of the slices `P(t, ·, y)` (`_of_weakGradient` versions of `green_slice_sqrt_energy`,
  `lintegral_greenDxP_sq_poleAnnulus_le`, `green_slice_holder`, `lintegral_greenDxP_sq_poleAnnulus_le_holder`,
  `greenGradientTimeSq_of_holder`, `hasWeakGradient_ellipticGreenOf_two`; the statements with
  `IsParabolicGreenRegular` are their corollaries).
- **The random assembly** (`Ch08/Sec06/Corollary821Assembly.lean`, `corollary_8_21_of_gradientInputs`): departure
  from the printed proof, erratum 8.21-small. `corollary_8_21_statement` from `theorem_8_20_statement` and the named input
  `Corollary821GradientInputs` ((8.75) above a random field `Y_g`), with `δ = δ₂₀/2`,
  `Y = max(Y₂₀,(σ+d)/2^{(σ+d)/(2σ)}, Y_g)` and (8.74) at `α₀ = (2Λ)⁻¹`.
- **The random layer** (`Ch08/Sec06/Corollary821Random.lean`, `corollary821GradientInputs_of_scaleInputs`, filled gap
  of p. 345, the random layer of Theorem 8.20 repeated): `Corollary821GradientInputs` from
  `theorem_8_20_statement`, the named input `Theorem820ScaleInputs` and the named case `d = 2`
  (`Corollary821GradientInputsTwo`). For `d > 2`: the deterministic combination at `K₀` first
  (`vectorRms_grad_sub_ellipticTwoScale_le_uniform`; `…_small_le_of_scales_uniform` in `Corollary821StepThree.lean`,
  a quantifier reorder, `K₀` depends only on `d`) above `Y_g = max(R₀, X^p, 4 Y₂₀^q)`:
  - `X = latticeSupScale Y′`, `Y′ = max(Y_l, X₁₁ ∘ latticeShift)`;
  - `X₁₁` is the `C^{1,1}` scale of `theorem_3_8_iii_one_at`, with `X₁₁(round w) ⩽ X(w)`;
  - first-order Liouville from `firstOrderLiouville_printed` + `exists_harmonicA1_of_mem_solutionGrowthSpace`;
  - the equation of `G(·, y)` and `DG ∈ L²` off `y`;
  - (8.74) at every `w` with `|w − y| ⩾ R/4` (`Y₂₀` at `σ′ = (σ+d)/2`, `q = σ′/σ`);
  - `p = 1/(1−θ′)`, `θ′ = min(δ₇₄/2, (d−σ)/(2d))`, `pσ ⩽ σ′`, `δ₁ = min(δ₇₄, θ)/d`.
  `δ_g`, `C₀g` are chosen before `CA`. `corollary_8_21_of_scaleInputs`: `corollary_8_21_statement` from the same inputs.
- **The random layer for `d = 2`** (`Corollary821Random.lean`, `corollary821GradientInputsTwo_of_holder`): route
  deviation, erratum E3 (and 8.21-small). The `d > 2` proof with three replacements:
  - the combination `vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le`, applied to `u = G(·, y) − c(y)`,
    `c(y) = ellipticGreenConstantTwo`, which has the weak gradient `DG(·, y)` (erratum E3);
  - (8.74) up to `c(y)` (`ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le`);
  - the equation of `G(·, y)` by `greenGradient_equation_of_holder_two`, with (E.8) at `α₀ = (2Λ)⁻¹` from
    `greenGradientEnergyBound_of_propositionE1`.
  Named inputs: `propositionE1_statement 2 Λ` and `NashHolderOscillationPar` for every parabolic
  Green function, with `γ_p, K_p` depending only on `Λ` (`greenHolderGain_statement` with (E.3),
  `nashHolderOscillationPar_of_holderGain`). `corollary_8_21_of_scaleInputs_holder`: `corollary_8_21_statement` from
  `theorem_8_20_statement`, `Theorem820ScaleInputs` and these two inputs, without `Corollary821GradientInputsTwo`.
- Status: (8.75) proved for `d > 2` from `theorem_8_20_statement` and `Theorem820ScaleInputs`; for `d = 2` also from
  Proposition E.1 (`d = 2`) and `NashHolderOscillationPar` (`corollary821GradientInputsTwo_of_holder`).
- **Corollary 8.21 given Proposition E.1** (`Ch08/Sec06/Theorem820ScaleInputsProved.lean`), with
  `theorem_8_20_of_E1` and `theorem820ScaleInputs_of`:
  `QSH.corollary_8_21_of_E1 : (∀ d Λ, propositionE1_statement d Λ) → Corollary821GradientInputsTwo →
  corollary_8_21_statement` (`corollary_8_21_of_scaleInputs`; the statement covers every `d ⩾ 2`, so the named case
  `d = 2` stays a hypothesis of this form) and `QSH.corollary_8_21_of_E1_holder : (∀ d Λ, propositionE1_statement d Λ)
  → [NashHolderOscillationPar in d = 2, as in corollary_8_21_of_scaleInputs_holder] → corollary_8_21_statement`.
  These compositions inherit the corrections 8.21-small and E3. The proof below supplies
  `propositionE1_statement` and `NashHolderOscillationPar` from `propositionE1_holds`
  and `nashHolderOscillationPar_two`.
- **Corollary 8.21 proved** (`Ch08/Sec06/Theorem820Proved.lean`): `QSH.nashHolderOscillationPar_two`
  gives the `d = 2` input of `corollary_8_21_of_E1_holder` for every `Λ > 1`: `greenHolderGain_statement 2 Λ`
  (proved as `E8.greenHolderGain_of_E3 (propositionE3_balls_holds 2 Λ)`) at `α = (2Λ)⁻¹ ∈ (0, Λ⁻¹)` with exponent `γ`,
  through `nashHolderOscillationPar_of_holderGain`, gives `γ_p = γ/2` and `K_p = max (C α) 0`, depending only on `Λ`.
  `QSH.corollary_8_21 : corollary_8_21_statement` is `corollary_8_21_of_E1_holder propositionE1_holds
  nashHolderOscillationPar_two`. No open input; compositions only; it inherits the errata 8.21-small and
  E3.

## Corollary 8.21, (8.75), large radii: `Ḡ` away from the pole and the elliptic Lemma 8.24 (`Ch08/Sec06/Corollary821RegimeLIdentity.lean`, `Corollary821RegimeLGreen.lean`, `Corollary821RegimeLBall.lean`)

- **The print.** The last step of Step 3 (p. 345: "the desired estimate follows from the Caccioppoli
  inequality, (8.70) and Lemma 8.24"), repeated in the elliptic form for (8.75) (p. 345: "The details are
  left to the reader"). Lemma 8.24 is pp. 337–338. Both pieces below are filled gaps.
- **`Ḡ` away from the pole** (`d > 2`; the print uses `Ḡ` only through (8.49), p. 322):
  - closed form `Ḡ(w) = (4π)^{−d/2} (det ā)^{−1/2} Γ(d/2 − 1) (4/(w·ā⁻¹w))^{d/2−1}` for `w ≠ 0`
    (`regL_homogenizedEllipticGreen_eq_closedForm`), from `Ḡ = ∫_0^∞ P̄(t, ·) dt` and the Gamma integral;
  - `Ḡ` is `C^∞` near every `w ≠ 0` (`regL_contDiffAt_homogenizedEllipticGreen`, the case `d > 2` of
    `regL_contDiffAt_homogenizedEllipticGreen_of_two_le` below);
  - `∑_{i,j} ā_{ij} ∂_i∂_jḠ(w) = 0` for `w ≠ 0`, `d ⩾ 2` (`regL_sum_hessian_homogenizedEllipticGreen_eq_zero_of_two_le`;
    `regL_sum_hessian_homogenizedEllipticGreen_eq_zero` is its case `d > 2`): differentiation under the time integral,
    the heat equation of `P̄` and `P̄(t, w) → 0` as `t → 0⁺` and `t → ∞`.
- **`Ḡ` away from the pole for `d ⩾ 2`, including `d = 2`** (filled gap): there is no closed form of `Ḡ` at
  `d = 2` (logarithmic), but its gradient has one for every `d ⩾ 2`:
  `∂_kḠ(w) = −½ (4π)^{−d/2} (det ā)^{−1/2} Γ(d/2) (ā⁻¹w)_k (4/(w·ā⁻¹w))^{d/2}` for `w ≠ 0`
  (`regL_coordinateDerivative_homogenizedEllipticGreen_eq_closedForm`), from `∂_kḠ = ∫_0^∞ ∂_kP̄ dt`
  (`coordinateDerivative_homogenizedEllipticGreen_of_two_le`), `∂_kP̄ = −P̄ (ā⁻¹w)_k/(2t)` and the Gamma integral with
  `β = 1`. Since `Ḡ` is differentiable off `0` with this smooth derivative, `Ḡ` is `C^∞` on `{w ≠ 0}`
  (`regL_contDiffOn_homogenizedEllipticGreen`, `regL_contDiffAt_homogenizedEllipticGreen_of_two_le`).
- **The elliptic Lemma 8.24** (`Corollary821RegimeLIdentity.lean`): for a smooth `v`, potentials `φ_k` with weak
  gradients `Dφ_k` and skew fields `S_k` whose rows have the weak divergences `(a(e_k + Dφ_k))_i − (ā e_k)_i`, the
  expansion `v + ∑_k φ_k ∂_k v` has the weak gradient `∇v + ∑_k (∂_k v ∇φ_k + φ_k ∇∂_k v)` and
  `∇ · (a∇F̂ + 𝐅) = ∑_{i,j} ā_{ij} ∂_i∂_j v` with `𝐅_i = ∑_{j,k} ∂_j∂_k v (S_{k,ij} − a_{ij} φ_k)`
  (`regL_hasWeakGradient_twoScale_smooth`, `regL_hasWeakDivergence_frozen`). The computation is that of the proof of
  Lemma 6.7 (`hasWeakDivergence_twoScale_explicit`) at `ε = 1`; `regL_hasWeakDivergence_twoScale_smooth` is called
  "the identity of Lemma 6.7 at `ε = 1`", and "the elliptic Lemma 8.24" names only the ball statements below.
- **On `B_{R/2}(x)`, `R = |x − y|`** (`Corollary821RegimeLBall.lean`): with `v = χ Ḡ(· − y)` for a smooth cutoff `χ`
  equal to `1` on `B_{R/2}(x)` and `0` where `|z − x| ⩾ 3R/4` (so `v` is smooth on `ℝ^d`), the frozen expansion
  `F̃ = Ḡ(· − y) + ∑_k (φ_{e_k} − m_k) ∂_kḠ(· − y)` satisfies `∇ · (a∇F̃ + 𝐅) = 0` weakly on `B_{R/2}(x)`, with
  `S_k = S_{e_k} − c_k` for constants `m_k` and skew constant matrices `c_k`
  (`regL_frozenExpansion_ball_of_two_le`, `regL_frozenExpansion_ball_correctorData_of_two_le` for `d ⩾ 2`; the
  statements without `_of_two_le` are their cases `d > 2`).
- Status: the two pieces above hold for every `d ⩾ 2`. The Caccioppoli step for `G − F̃` and the
  bounds on `𝐅` (`Corollary821LargeRadius.lean`) and the combination hold for `d ⩾ 2` (`_of_two_le` versions; the `d > 2`
  statements are their cases; for `d = 2` the combination is applied to `G(·, y) − c(y)`, erratum E3); the random layer at
  `d = 2` is `corollary821GradientInputsTwo_of_holder` (see the section on (8.75) above).

## Section 10.1: Proposition 10.3 (`Ch10/Sec01/GeneralCoefficients.lean`, `Ch10/Sec01/Proposition103.lean`)

- The set Ω of (10.2) is `QSH.GeneralCoefficientField d Λ`: fields `a : ℝ^d → ℝ^{d×d}` with a.e.
  strongly measurable entries and `|ξ|² ≤ ξ·a(x)ξ`, `|a(x)ξ| ≤ Λ|ξ|` for every `x` and `ξ`.
- `u ∈ H¹(U)` is `QSH.H1 U u G` (gradient `G`). The right-hand side `u* ∈ H⁻¹(U)` is given by its
  values `u*(φ, ∇φ)` on the pairs with `QSH.H01 U φ ∇φ`, and `-∇·g = u*` is `IsNegDivergenceOn U g u*`:
  `∫_U ∇φ·g = u*(φ, ∇φ)` for every such pair. No linearity or continuity of `u*` is assumed.
- The functional of (10.12) is `GeneralCoefficientField.representativeDefect a U G g` and the set
  whose infimum is taken is `representativeDefectSet a U G u*` (over `g ∈ L²(U; ℝ^d)` with
  `-∇·g = u*`). Since a general map `u*` need not be of the form `-∇·g`, the formal statement
  `proposition_10_3` has, on its right-hand side, that this set is nonempty and has infimum `0`;
  `proposition_10_3_of_nonempty` is the printed equivalence for `u*` in the range of `-∇·` on `L²(U)`
  (every `u* ∈ H⁻¹(U)` on a bounded domain), and `proposition_10_3_attained` is the last sentence
  (the infimum is attained at `g = a∇u`). The proof is the printed one (p. 396): the direct method gives a `g`
  realizing the infimum in (10.12) (`exists_representativeDefect_eq_sInf`: a minimizing sequence is Cauchy in `L²(U)` by
  the uniform convexity of `g ↦ ∫ ½ (a∇u - g)·s⁻¹(a∇u - g)`, and its limit is admissible and realizes the infimum), then
  (10.10) makes the integrand vanish a.e. at it and (10.11) gives `g = a∇u` a.e.

## Section 10.2: Lemmas 10.5, 10.7, 10.9 and 10.10 (`Ch10/Sec02/`)

- Lemmas 10.5, 10.7, 10.9, 10.10 and 10.12 are proved on sets: `U` bounded, open and nonempty with
  `L²_sol,0(U)^⊥ ⊆ L²_pot(U)` (`IsL2HodgeSet U`, `Ch10/Sec02/HodgeSet.lean`), the closedness of `∇H¹(U)` in
  `L²(U)` of (0.33)-(0.36) in the direction the printed proofs use (pp. 399, 405; a hypothesis
  that states the printed premise). Lemma 10.13 needs open sets only
  (`lemma_10_13_of_isOpen`). The closedness of `∇H¹₀(U)` holds on every bounded set
  (`isClosed_hilbertPotentialZeroTrace_of_isBounded`, `isL2Pot0On_of_forall_isL2SolOn_of_isBounded`,
  `hasPotentialZeroTraceClosureRealization_of_isBounded`, `Ch10/Sec02/BoundedZeroTrace.lean`). Every bounded
  Lipschitz domain is such a set (`isL2HodgeSet_of_isLipschitzDomain`, module `Ch10/Sec02/LipschitzHodge.lean`):
  for `d ≥ 2` by the coercive estimate `h1CoerciveEstimate_of_isLipschitzDomain`, from the `L²` Poincaré
  inequality on bounded Lipschitz domains (`exists_poincare_sq_of_isLipschitzDomain`, Proposition B.11 at
  `s = 2d/(d+2)`; filled gap) and the library's `hodgeConverseCriterion_of_h1CoerciveEstimate`;
  for `d ≤ 1` a bounded Lipschitz domain is convex (`convex_of_isPreconnected_vec_one`, filled gap). The
  rows cite the `…_of_isLipschitzDomain` forms, one line each from the set statements (module
  `Ch10/Sec02/LipschitzHodge.lean`; Lemma 10.5: `Ch10/Sec02/Lemma105.lean`).
  The bounded open convex domains `Homogenization.Book.Ch02.Domain` of the coarse-graining library (Armstrong
  and Kuusi), which include the cubes of Section 10.3, are such sets as well (`isL2HodgeSet_of_domain`, by
  the library's `hodgeConverseCriterion_of_isOpenBoundedConvexDomain`); the statements on a domain `D` keep
  their form and are corollaries of the set statements. A field `a` of `Ω` has a measurable representative,
  elliptic in the form of the library (constants `1` and `max(Λ², 1)`) and equal to `a` a.e. on `U`
  (`GeneralCoefficientField.exists_cgEllipticRepresentativeOn`; on a domain: `toCGCoeffOn`), and the block
  pairing of the library is the bilinear form of (10.7) (`blockVecDot_blockMatrixField`).
- The spaces (0.33)–(0.36) are those of the library (`IsL2PotOn`, `IsL2SolOn`, `IsL2Pot0On`,
  `IsL2Sol0On`); `S(U)` (10.19) is `IsResponseField`, `μ(U, p, q)` (10.15) is `doubleMu`,
  `μ*(U, q*, p*)` (10.16) is `doubleMuStar`, `J(U, X, X*)` (10.20) is `doubleJ` for `X = (p, q)` and
  `X* = (q*, p*)` as in (10.21), and `S(·, U, X, X*)` is `IsResponseMaximizer` (`Ch10/Sec02/Quantities.lean`).
  On a domain of the library they are the library's doubled response space, doubled `μ` and doubled
  response functional (`isResponseField_iff`, `doubleMu_eq`, `doubleJ_eq`).
- Lemma 10.5 and Exercise 10.6: `lemma_10_5`, for a general field `a` equal a.e. on the domain to a
  symmetric field `b` (equivalently, `a` symmetric a.e. there): `μ(U, p, q)` and `μ*(U, q, p)` both equal
  `μ(U, p) + μ*(U, q)` (`dirichletEnergy b U p + dualEnergy b U q`). First equality
  (`doubleMu_eq_add_of_ae_eq`), by the printed route: (10.18) splits `A(p, q) = A(p, 0) + A(0, q)`; the
  minimizer `h(·, U, q)` of the Neumann part (`exists_neumannPart_minimizer`, `Lemma105Neumann.lean`,
  the library's Hilbert minimization) and its first variation; `L²_sol,0(U)^⊥ = ∇H¹(U)`
  (`hodgeConverseCriterion_of_isOpenBoundedConvexDomain`), `h = a∇u`; the Neumann problem (2.2), (2.16)
  at `p = 0` (`isDefectMaximizer_of_setIntegral_dot_eq`) and (2.19) (`dualityDefect_eq`). Dimension `0`
  is computed directly (`doubleMu_eq_of_dim_zero`). Second equality (Exercise 10.6, "similar",
  `doubleMuStar_eq_add_of_ae_eq`), by the mirror of the printed route (`doubleMuStar_eq_of_neZero`):
  (10.16) splits; the first part is `μ*(U, q)` by (2.1); the maximizer `g` of
  `sup_{g ∈ L²_sol(U)} ⨍(p·g − ½ g·a⁻¹g)` (`exists_dirichletPart_maximizer`, `Lemma105Dirichlet.lean`,
  the library's Hilbert minimization on `{0} × L²_sol`) and its first variation;
  `L²_sol(U)^⊥ = ∇H¹₀(U)` (`isL2Pot0On_of_forall_isL2SolOn`), `g = a(p + ∇v)`; the Dirichlet problem
  (1.12) (`isDirichletMinimizer_iff_solvesDirichletProblem`) and its first variation
  (`average_dirichletPart_eq_of_isDirichletMinimizer`). Dimension `0` is computed directly
  (`doubleMuStar_eq_of_dim_zero`).
- Lemma 10.5 on a set with `∇H¹(U)` closed in `L²` (`IsL2HodgeSet`): the step "u satisfies (2.16) for
  p = 0, and is therefore the maximizer in the definition of μ*(U, q)" and (2.19) (p. 399) are the
  calculation of Step 1 of the proof of Lemma 2.2 (p. 43; `defectTrialEnergy_eq_of_setIntegral_dot_eq`
  at `p = 0`), run with the Neumann equation tested on all of `H¹(U)`. No existence result of Chapter 2 is
  needed, so the convex hypotheses of `exists_isDualMaximizer` and `lemma_2_1` do not enter.
- Lemma 10.7: `lemma_10_7` (`J(U, X, X*) = μ(U, X) + μ*(U, X*) − X·X*`), (10.23)
  (`doubleMuStar_eq_doubleJ`: `μ*(U, X*) = J(U, 0, X*)`), and `μ(U, X) = ½ X·A(U)X`,
  `μ*(U, X*) = ½ X*·A*(U)⁻¹X*` (`doubleMu_eq_half_coarseMatrix`, `doubleMuStar_eq_half_coarseStarInv`).
  The maximizer of (10.16) and the minimizer of (10.15) are `IsMuStarMaximizer` and `IsMuMinimizer`;
  their difference is `S(·, U, X, X*)` (`lemma_10_7_maximizer`), and a maximizer of (10.16) exists
  (`exists_isMuStarMaximizer`). The proof follows the printed route: (10.24); (10.25); the maximizer
  `S*` of (10.24) by uniform concavity on the closed subspace `L²_pot(U) × L²_sol(U)` (Lax–Milgram on
  an orthogonal complement, with the Hodge converse on convex domains); its first variation with
  (10.25) gives `S* ∈ S(U)`, hence (10.23); the minimizer `S₀` of (10.26) and the identity (10.27)
  (`responseValue_sub_minimizer_eq`, private), from which (10.22) and the second statement follow by
  comparison with (10.23) and (10.20). `doubleMuStar_eq_half_coarseStarInv` is a corollary of (10.23)
  and Lemma 10.10; it lives in `Ch10/Sec02/Lemma1010.lean`, which imports `Lemma107.lean`.
- Lemma 10.9: `A(U)` and `A*(U)` are `IsSolutionOn (fun x => a x) U` and
  `IsSolutionOn (fun x => (a x)ᵀ) U` (tested on `H¹₀(U)`), and (10.37) is stated with a.e. equalities,
  the elements of `S(U)` being fields up to null sets.
- Lemma 10.10: the matrices `A(U)`, `A*(U)` and `A*(U)⁻¹` are 2×2 block matrices of `d×d` matrices
  (`coarseMatrix`, `coarseStar`, `coarseStarInv`). The identities (10.42) and (10.43) are printed for
  every `X`, `X*`; they hold for `X* = 0` and `X = 0` respectively (as (2.13) and (2.14) in Lemma 2.2),
  since in general the average of `S(·, U, X, X*)` is `A*(U)⁻¹X* - X`.
- Lemma 10.10, (10.41): as in Lemma 2.2 Step 2 (pp. 43–44). `J` is quadratic (`doubleJ_add_smul`);
  by (2.6), i.e. Lemma 10.7, `μ = J(·, 0)` and `μ* = J(0, ·)` (`doubleMu_eq_doubleJ`,
  `doubleMuStar_eq_doubleJ`) are quadratic, and `A(U)`, `A*(U)⁻¹` are defined as the symmetric matrices
  with `μ(U, X) = ½X·A(U)X` and `μ*(U, X*) = ½X*·A*(U)⁻¹X*`: their polarizations (`polarBlockMat`,
  `doubleMu_eq_half_coarseMatrix`, `doubleMuStar_eq_half_coarseStarInv`); `A*(U)` is the inverse of
  `A*(U)⁻¹`. (10.41) (`lemma_10_10_quadratic`) is then (2.6). The matrices equal those of the
  coarse-graining library (`coarseMatrix_eq_coarseBlockMatrix`,
  `coarseStarInv_eq_coarseStarredBlockMatrixInv`, `coarseStar_eq_coarseStarredBlockMatrix`), from
  which their positive definiteness is taken (`lemma_10_10_posDef`). Lemma 10.7 precedes Lemma 10.10
  in the import order.
- Lemma 10.10, (10.45) and (10.46): as in Lemma 2.2 Step 1 (p. 43). (10.45)
  (`lemma_10_10_firstVariation`): `S + tT ∈ S(U)` (`isResponseField_add_smul`) is a competitor, its value
  is that of `S` plus `t ⨍(−T·AS − X·AT + X*·T) − ½t² ⨍T·AT`, so the linear coefficient vanishes. The
  converse and (10.46) are `isResponseMaximizer_iff_firstVariation` and
  `lemma_10_10_quadraticResponse`; uniqueness up to null sets (`isResponseMaximizer_unique`) is (10.46)
  with `T` a second maximizer and the coercivity `|p|² + |q|² ≤ C X·A(x)X`. Linearity (2.18):
  `isResponseMaximizer_add_smul`; (2.19) `J = ⨍½S·AS`: `doubleJ_eq_half_average`; `J` quadratic:
  `doubleJ_add_smul`. Existence of the maximizer is taken from the coarse-graining library (filled gap).
- Lemma 10.10, (10.40): `lemma_10_10_bounds`, with `C = 1 + 2Λ² + 2 max(Λ, 1)` and the matrices compared
  as quadratic forms on `ℝ^{2d}`. As in Lemma 2.2 Step 3: `J ≥ 0` at `X* = A*(U)X` gives
  `A*(U) ≤ A(U)` (`lemma_10_10_star_le`); the affine competitor `(p, q)` in `μ(U, X)` (Lemma 1.1) and
  `μ(U, X) = ½X·A(U)X` give the upper bound (`lemma_10_10_le`); for `S = S(·, U, 0, X*)`,
  `⨍S·AS = ⨍X*·S` ((10.45) with `T = S`), Young's inequality and (2.19) give
  `X*·A*(U)⁻¹X* ≤ C|X*|²`, hence the lower bound of `A*(U)` (`lemma_10_10_lower`).
- (10.40), positive definiteness and A*A*⁻¹ = Id on sets: Lemma 2.2 Step 3 transposed (p. 44),
  in place of the library's `Domain`-typed `blockCoarseMatrixTheory`; the library equalities stay for `D`
  only.
- Lemma 10.10, (10.44): `lemma_10_10_subadditive`, for a domain partitioned, up to a null set, into
  finitely many pairwise disjoint domains of the library (bounded open convex sets, which include the
  cubes of Section 10.3) in place of the book's Lipschitz subdomains. The maximizer of `U` restricts
  to an element of `S(Uᵢ)` (`IsResponseField.restrict`): `L²_pot` and `L²_sol` restrict to subdomains,
  and `L²_pot,0` and `L²_sol,0` extend by zero (`IsL2PotOn.restrict`, `IsL2SolOn.restrict`,
  `IsL2Pot0On.indicator`, `IsL2Sol0On.indicator`).
- Lemma 10.10, (10.42)–(10.43): `lemma_10_10_fluxAverage` (at `X* = 0`, tested against constant
  `Y = (p', q')`: `-⨍_U Y·A S = Y·A(U)X`) and `lemma_10_10_average` (at `X = 0`, componentwise:
  `⨍_U S = A*(U)⁻¹X*`). For general `(X, X*)`, `lemma_10_10_average_fst_general`,
  `lemma_10_10_average_snd_general` and `lemma_10_10_fluxAverage_general` give `A*(U)⁻¹X* − X` and
  `A(U)X − X*`, proved by perturbing `X*`, resp. `X`, by `t` times a constant. (10.43) at `X = 0` is
  proved as (2.14) (`average_dot_eq_of_isResponseMaximizer_zero`): (2.18)-(2.19) and (10.41) give
  `⨍S(0, X*)·AS(0, E) = E·A*(U)⁻¹X*`, and (10.45) for `S(0, E)` tested with `S(0, X*)` gives
  `⨍E·S(0, X*)`. Erratum 10.42-10.43: the printed identities are
  stated for every `X, X*`; they hold at `X* = 0` and `X = 0`. (10.42) at `X* = 0` is proved as (2.13)
  (p. 44), from (1.49) and Lemma 2.1: `S(·, U, X, 0) = −S₀` for the minimizer `S₀` of
  `μ(U, X)` (`isResponseMaximizer_zero_sub_of_isMuMinimizer`: Lemma 10.7, second statement, with the
  maximizer `0` of `μ*(U, 0)`, then uniqueness), and (1.49) `⨍_U Y·AS₀ = Y·A(U)X`
  (`average_pairing_eq_of_isMuMinimizer`: polarization `Y·A(U)X = ⨍S₀(Y)·AS₀(X)`
  (`blockVecDot_coarseMatrix_eq_average`) and the first variation of `S₀(X)` tested with `S₀(Y) − Y`,
  as in Step 1 of the proof of Proposition 1.10).
- Lemma 10.13: `lemma_10_13`, for the same partitions as (10.44), with weights `|Uᵢ|/|U|`; it is
  (10.46) applied on each cell to the restriction of the maximizer of `U`.
- Lemma 10.12, (10.50). The comparison matrix can have an independent ellipticity bound `K`.
  The proof of `lemma_10_12_comparison` uses `relaxEllipticity` to view the same field at
  `max Λ K` and applies `lemma_10_12_of_isLipschitzDomain`. The field, both coarse matrices
  and the objective remain unchanged. The convex form `lemma_10_12` uses `|·|` for the Frobenius norm of `2d×2d` matrices
  (`blockFrobeniusDist`) and the supremum over the open unit ball of `ℝ^{2d}` (`blockUnitBall`). The
  proof is that of Lemma 2.7 (p. 47): the minimization of `X* ↦ J(U, X, X*)` at `A*(U)X`
  (`doubleJ_eq_completedSquare`) and, for `A(U)`, the minimization of `X ↦ J(U, X, X*)` at
  `A(U)⁻¹X*` (`doubleJ_eq_completedSquare_left`), both with `X* = ĀX`
  (`blockFrobeniusDist_add_le_of_doubleJ_le`).

## Section 10.3: the random setting and Definition 10.15 (`Ch10/Sec03/`)

- The random setting is that of Chapter 0 for the set `Ω` of (10.2) (`Ch10/Sec03/Setting.lean`): the
  σ-algebra is generated by the test integrals `a ↦ ∫ u a_{ij}` (`GeneralCoefficientField.testIntegral`),
  `F(U)` by the tests supported in `U` (`generalLocalSigma`), and the law satisfies (0.10)–(0.11)
  (`GeneralLawHypotheses`). `blockJ` is `J(U, X, X*)` of (10.20), `effectiveBlockMatrix` is `Ā` of
  (10.47) (the entrywise limit of `E[A(□_n)]`) and `blockSubadditivityDefect` is `τ_n` of (10.51).
- Definition 10.15: `averagedBlockMatrix`, `Ā_U = E[A*⁻¹(U)]⁻¹`. The book prints `E[A⁻¹(U)]⁻¹`; the
  star is lost, since `Ā_U⁻¹X* = E ⨍_U S(·, U, 0, X*)` by (10.43) is the expectation of `A*⁻¹(U)X*`.
- Measurability (`Ch10/Sec03/DoubleMuMeasurability.lean`): `μ(U, X)`, `μ*(U, X*)`, the entries of
  `A(U)` and `A*(U)⁻¹`, and `J(U, X, X*)` are `F(U)`-measurable. The proof writes `μ` as an infimum
  over a countable dense family of smooth competitors on a representative of the field built from
  test integrals; `μ*` is `μ` for the swapped field, `J = μ + μ* − X·X*`, the entries of `A(U)` come
  by polarization and those of `A*(U)⁻¹` by reflection.
- Bounds (`Ch10/Sec03/CubeBounds.lean`): the entries of `A(U)` and `A*(U)⁻¹` and `J(U, X, X*)` on the
  unit ball are bounded by `1 + 2Λ² + 2 max(Λ, 1)`. `Ch10/Sec03/JComparison.lean` compares
  `J(U, X, X*)` with the supremum of `J(U, X', ĀX')^{1/2}` over the unit ball, the step of the proof of
  Theorem 10.11 that reduces to the diagonal `X* = ĀX`.
- Stationarity (`Ch10/Sec03/Translation.lean`): `T_y` moves the domain, `J(U, X, X*)(T_y a) = J(y + U, X, X*)(a)`,
  and under the law the quantities on lattice translates of a cube have the same law (`identDistrib_blockJ_cube`).
- (10.47)–(10.48) (`Ch10/Sec03/ExpectedSubadditivity.lean`): `E[J(□_n, X, X*)]` decreases by (10.44) and stationarity,
  `E[A(□_n)]` decreases in the Loewner order and converges to the symmetric matrix `Ā` (`effectiveBlockMatrix_holds`);
  `τ_n ≥ 0` and `τ_n` is bounded by the decrease of the expected quadratic forms on a basis.
- (10.52) (`Ch10/Sec03/AveragedBlockMatrix.lean`): `Ā_U` is symmetric and bounded, and `Ā_U⁻¹X* = E ⨍_U S(·, U, 0, X*)`.

## Section 10.4: Proposition 10.19 and Theorem 10.20, statements (`Ch10/Sec04/Statements.lean`)

- **Erratum (10.62), p. 412-413: the sign of `S(X, X*)`.** The book defines `S(X, X*) := X − Ā⁻¹X*`
  (p. 412). By (10.41) the averages of the maximizer are `⨍_U S(·, U, X, X*) = A*(U)⁻¹X* − X` and
  `⨍_U AS(·, U, X, X*) = X* − A(U)X` (`lemma_10_10_average_fst_general`, `lemma_10_10_average_snd_general`,
  `lemma_10_10_fluxAverage_general`), whose limits are `Ā⁻¹X* − X` and `X* − ĀX = Ā(Ā⁻¹X* − X)`; with the
  printed sign (10.62) cannot hold. The corrected constant `S(X, X*) := Ā⁻¹X* − X` (`QSH.effectiveMeanVec`)
  has the sign of (2.66) (`ā⁻¹q − p`) and gives `∇u_{e,n} ≈ e` in (10.66) from (10.63)–(10.65).
- **Erratum (10.62), p. 413: unsquared norms.** (10.62) is printed with squared `Ĥ⁻¹(□_m)` norms, but its
  right side `C 3^{m−mα(d−s)} + O₁(C 3^{m−ms})` has the scaling of the norms themselves (the `Ĥ̲⁻¹(□_m)`
  norm of a bounded field is of order `3^m`), as in (2.66), the model the book cites, and as used in
  (10.66). The statement bounds the unsquared norms.
- Lean: `QSH.proposition_10_19_statement` in the form of `QSH.theorem_2_17`: `d ≥ 2`, `α ∈ (0, 1/d]`
  chosen before `s`, and one random variable `Y ≤ O₁(C 3^{m−ms})` for every `X, X* ∈ B₁`, every field and
  every maximizer (the `Ĥ⁻¹` norm of a maximizer is not known to be measurable). The field
  `AS(·, □_m, X, X*)` is `A(x)S(x)` with `A(x)` the block matrix of (10.19) (`blockMatrixField`), and the
  norm of an `ℝ^{2d}`-valued field is the sum of the norms of its two blocks (`hatNegativeBlockNorm`).
- Proof of Proposition 10.19 (`QSH.proposition_10_19`, `Ch10/Sec04/Proposition1019.lean`): the book's
  "see the proof of Theorem 2.17", in block form. The entrywise rate of the coarse matrices
  `|A(□_n) − Ā| + |A*(□_n)⁻¹ − Ā⁻¹| ≤ C 3^{−nα(d−s)} + O₁(C 3^{−ns})` comes from Theorem 10.11 by polarization of
  `J` (`coarseMatrix_entrywise_rate`, `EntrywiseRate.lean`) and replaces Theorem 2.4. The deterministic bound
  (2.67) is `blockHat_responseMaximizer_le` (`MaximizerHatBound.lean`): the block Proposition 1.10 for
  `S(·, □_m, Y, 0)` (block multiscale Poincaré inequality, cell averages of Lemma 10.10 for `S` and `AS`
  (`FluxCellAverages.lean`), the defect bound through (10.41)), the block (2.18)
  `S(·, X, X*) = S(·, X, 0) + S(·, Ā⁻¹X*, X*) − S(·, Ā⁻¹X*, 0)` by linearity of the maximizer
  (`responseMaximizer_ae_eq_split`; the last two maximizers are taken at `k⁻¹(Ā⁻¹X*, X*)` with `k = C + 1`, since
  `Ā⁻¹X*` need not lie in `B₁`), and the block (2.19) `3^{−m}‖S(·, Ā⁻¹X*, X*)‖_{Ĥ̲⁻¹} ≤ C J(□_m, Ā⁻¹X*, X*)^{1/2}`
  with `J(□_m, Ā⁻¹X*, X*) ≤ ½ |A(□_m) − Ā| + ½ |A*(□_m)⁻¹ − Ā⁻¹|` by (10.41) (`hatNegativeBlockNorm_zero_le`,
  `blockJ_le_of_blockMatVecMul_effective`). The block coarse deviation `E₁₀(m)` (`CoarseDeviation.lean`) replaces
  (1.39); its bound follows the printed order: Lemma A.4, Lemma A.3 with `s = 2`, `s' = d`, Lemma A.4 over the
  scales, the square (2.69) (`blockCoarseDeviation_le_os`), (2.23)-(2.24) of Remark 2.6 with `r = d/2`
  (`le_add_rpow_mul_os`; departure from the printed proof, erratum 2-23-E1: the middle step of (2.23) drops a factor `2^{r−1}`;
  Young on `V` and `ε ≤ ρ^{1−r}ε` for `ρ ≤ 1`, the conclusion as printed), then (2.65) (`sqrt_blockCoarseDeviation_le_os`). The exponents are
  `ρ = 3^{−mβ(d−s)}`, `β = min(α₀/(2d), 1/d²)` and `α = min(α₀/8, β/2)` with `α₀` of Theorem 10.11.
- Lean: `QSH.theorem_10_20_statement` in the form of `QSH.theorem_2_18_of_isLipschitzDomain`: a bounded
  Lipschitz domain `U ⊆ □_0` instead of `U ⊆ B₁` (equivalent up to constants by the scaling `x ↦ x/2`,
  `ε ↦ ε/2`), `β` chosen after `U` and `δ` (the book: `β(δ, d, Λ)`), the solutions given as hypotheses,
  the estimate for almost every field with `X ≥ 0`, `X ≤ O₁(C)`, the normalized `Ĥ̲⁻¹(U)` norms (which
  dominate the `H̲⁻¹(U)` norms of the print). The matrix `ā` is quantified as every matrix represented by
  `½ (p, q)·Ā(p, q)` in the sense of Definition 10.2 (the conclusion of Lemma 10.17,
  `lemma_10_17_statement`); it exists (`lemma_10_17_holds`) and is unique.

- Proof of Theorem 10.20 (`QSH.theorem_10_20`, `Ch10/Sec04/Theorem1020.lean`): the book's "the proof of
  Theorem 1.17 makes no use of the symmetry". The two-scale estimate of Theorem 1.17 is restated for a
  `GeneralCoefficientField`, a constant matrix with `|ξ|² ≤ ξ·Aξ`, `|Aξ| ≤ Λ|ξ|` and correctors given as data
  (`exists_twoScale_estimate_general_of_isLipschitzDomain`, `Ch10/Sec04/Theorem117General.lean`,
  `LipschitzTwoScaleGeneral.lean`), with the Meyers estimate and the multipliers applied to the symmetric part
  of `ā` (`∇·ā∇u = ∇·(sym ā)∇u`, `SymmetricPart.lean`) and the energy estimate for nonsymmetric fields
  (`lemma_C_8_energy_general`, `Energy.lean`). The correctors `φ_{e,n}` of (10.63)–(10.70) come from the
  maximizers of `J(□_{n+1}, X_e/K, 0)`, `X_e = −(e, āe)`, by Lemma 10.9 and Proposition 10.19 on `□_{n+1}` (`exists_correctors`,
  `Correctors.lean`, `CorrectorAlgebra.lean`), as printed: `u_{e,n}` on `□_{n+1}` with mean zero on `□_n`, (10.69) in `Ĥ⁻¹(□_{n+1})`,
  and (10.70) by Lemma 1.13 on `□_{n+1}`, `‖·‖_{L̲²(□_n)} ≤ 3^{d/2}‖·‖_{L̲²(□_{n+1})}` and `(φ_{e,n})_{□_n} = 0`
  (`scalarRms_le_of_lemma_1_13_succ`). In `E'(ε)` the correctors are used on `□_m`, `m = m(ε)`; the `H̲⁻¹(□_m)` norm of the flux error is
  at most `3^d` times its `Ĥ̲⁻¹(□_{m+1})` norm, since a test function of `□_m` is one of `□_{m+1}`
  (`negativeSobolevOneNorm_two_zero_le_hat_of_subset`). Their deviation `E'(ε)` is bounded by
  `C (3^{−2mα(d−s)} + (3^{−m} Y_m)²)` with `Y_m ≤ O₁(C 3^{m−ms})` (`TwoScaleDeviation.lean`), and the rate follows
  by the bookkeeping of Theorem 2.18 (`DirichletBound.lean`): as the book's "the fact that `E(m) ≤ C(d, Λ)`" in (2.73),
  the same correctors have `E'(ε) ≤ C(d, Λ)` (the maximizer and its flux are bounded by `C J(□_{m+1}, X_e/K, 0)^{1/2} ≤ C` in
  `L̲²(□_{m+1})`, so `‖Dφ‖_{Ĥ⁻¹(□_{m+1})}`, the flux error and, by Lemma 1.13, `‖φ‖_{L̲²(□_m)}` are at most `C 3^m`, and
  `ε 3^m ≤ 3`; `hatNegativeBlockNorm_responseMaximizer_le_const`, `exists_correctors`,
  `exists_generalTwoScaleDeviation_le`), and the squared estimate of Theorem 1.17 is made linear in `E'(ε)^{1/2}` with
  it (`dirichlet_bound_general_real`, `exists_dirichlet_bound_general`). The field is relaxed to `Λ' = max(Λ, C₁₇)` (`relaxEllipticity`) so
  that `|āξ| ≤ Λ'|ξ|`. As recorded above, `β` is chosen after `U`: it comes from the Meyers exponent of `U`.
  The `L²` estimate inherited from Theorem 1.17 uses the negative norm of the gradient.
  Extend the difference by zero to the unit cube and apply Lemma 1.13 (p. 35).
  `twoScale_rms_and_gradient_le` supplies this step in Theorems 1.17, 2.18 and 10.20.
  Proposition 11.14 uses the same zero extension lemma from `Ch01/Sec04/Lemma113Domain.lean`.

## Theorem 7.7 at exponent two

A smooth concentration example also explains the restriction in (7.29).
Use the identity field, the law concentrated on it, `U = B₂` and the auxiliary
ball `B_{7/8}`. At the atom the physical coarsening radii lie between `ε` and
`Kε`. Choose a smooth bump supported in `B₁` with unit gradient energy.
For `uε(x) = ε^{1−d/2} ψ(x/ε)` and `Fε = −∇uε`, the flux vanishes and the
total energy equals one. The mollified forcing energy is supported in
`B_{(K+1)ε}` and bounded by `Cε^{−d}`. Its integral stays bounded.
On the annulus `(K+2)ε < |x| < 1/4` a ball of radius `2|x|` sees the full energy,
so the maximal energy is at least `c|x|^{−d}`. Its integral diverges logarithmically.
This paper argument concerns the printed endpoint. The formal results use `p > 2`.

## Theorem 7.16 at exponent two

The theorem retains `2 < p < ∞`. For `p = 2` and `0 < α < 1/2` choose
`2 < p′ < min(q, 1/α)`. The rate is unchanged and Hölder on the normalized
domain gives the estimate for the same maximal energy, scale and corrector data.
See `Theorem716TwoEndpoint.lean`.

A separate paper argument rules out the universal printed endpoint for `d ≥ 3`
and `α ≥ 1/2`, and for `d = 2` and `α > 1/2`. Take the Dirac law at a smooth
periodic diagonal coefficient with first entry `A(x₁)` nonconstant and the
remaining entries one. Take smooth data equal to `x₁` near a smooth bounded
domain containing the origin with a flat bottom patch normal to `e_d`.
The estimate and the energy bound for the affine competitor would give
bounded mean gradient energy on large balls for the entire corrected coordinate
`v`. Poincaré and telescoping means then give linear growth. By Theorem 3.8
and periodicity, `v(y) = b⋅y + b₁χ(y₁) + c`, where `χ` is the nonconstant
periodic corrector for the first direction. On each bottom cell the trace
of the error divided by `ε`, modulo constants including the heat mean in (6.17),
is `(1−b₁)y₁ − b₁χ(y₁) − ∑_{j=2}^{d−1} bⱼ yⱼ`. Its variance is positive for
every fixed `b`. The trace inequality gives energy at least `c(b)ε^d` per cell.
The Dirac law bounds the coarsening scale by `Kε`. At heights `t` between a
large multiple of `ε` and a fixed small height, averaging over balls of radius
comparable to `t` yields maximal energy at least `c ε/t`. Its integral is at least
`c ε log(1/ε)`, contradicting the corresponding squared rates in (7.41).
This argument is outside Lean. It leaves `d = 2` and `α = 1/2` unresolved.

## Unit ellipticity in Chapter 8

`ParabolicRegularityEndpoint.lean` and `Theorem816Endpoint.lean` transport the
bounds to the same coefficient field at a larger admissible parameter.
For the Green function expansion at `Λ = 1`, `UnitGreen.lean` and `GreenEndpoint.lean`
use the identity coefficient and trivial correctors. The homogenized and original
kernels agree and the expansion error vanishes.

## Section 10.2: Lemma 10.8, the periodic route (`Ch10/Sec02/Periodic*.lean`)

- The book takes the mean-zero periodic solutions of (10.28)–(10.29) on a cube containing `U`. The cube is the cell
  `□_{n+1}` itself, of side `R`; periodic functions are described by their Fourier coefficients
  `cellCoeff R f k = ⨍_Q e^{-2πi k·x/R} f(x) dx`, transferred from Mathlib's Hilbert basis of `L²` of the unit torus
  (`cellCoeff_parseval`, `exists_memLp_cellCoeff_eq`, `ae_eq_of_cellCoeff_eq`). Weak derivatives are the multipliers
  `2πi k_l/R` (`cellCoeff_weakGradient`, `H1_of_cellCoeff_multiplier`), which replaces a periodic Sobolev space.
- `periodicHodge` gives `h`, the skew `T` and the mean with (10.30) and the weak form of (10.28); the periodic dual
  norm is the weighted `ℓ²` norm `periodicNegNorm`, and the bounds of `h`, `T` and the mean by it are (10.32), (10.34).
  `isL2Sol0On_skew` shows that `∇·T` is solenoidal with zero normal flux, on Fourier coefficients.
- The periodic dual norm of the cut-off field is bounded by its `Ĥ⁻¹(□_{n+1})` norm by testing with the periodic Riesz
  representer (`periodicNegNormSq_cutoff_le`); the harmonic part `h` is weakly harmonic where the cutoff equals one and
  the Caccioppoli inequality bounds its gradient (`lemma108_gradient_energy_le`). The book omits (10.33) ("very
  similar"); it is Lemma 1.13 for `u − (u)_U` (`lemma_1_13_first`). The energy identity for the test pair
  `(∇(η²(u − ū)), ∑_j ∂_j(η²T_ij))` gives `lemma_10_8_scale`, the statement on triadic cubes used in Section 10.3.
- For general `U` use `lemma_10_8`. The modules `Lemma108Local` and `Lemma108Dilation`
  apply the same periodic decomposition on translated cubes after rescaling.
  Cutoff tests pass from the cube to `U` in `Lemma108Physical`. Cover the compact set
  `closure V` by finitely many interior cubes in `Lemma108Domain`. The constant is chosen
  before the coefficient field and response pair. No boundary regularity of `V` is needed.

- Lemma 10.14 (`Ch10/Sec03/Lemma1014.lean`): one variance, as in the statement; the averages of `S` are
  `A*(□_m)⁻¹X* − X` by (10.43), and the proof is that of Lemma 2.13 (comparison with the subcube averages by Lemma 10.13,
  independence of opposite corner subcubes, then (2.40) as printed: the triangle inequality for `var^{1/2}` gives
  `σ_{n+1} ≤ θσ_n + (2Cτ_n)^{1/2}` with `θ = (1 − 2·9⁻ᵈ)^{1/2}` (`sqrt_pairVariance_succ_le`, `n ≥ 1`), iterated from
  `σ_1 ≤ C` (`le_of_sqrt_recursion`) and squared with Cauchy-Schwarz (`sq_sum_le_geom`); `3^{-κ} = θ`).
- Lemma 10.16 (`Ch10/Sec03/Lemma1016.lean`), with `X* = Ā_n X` as printed. The `Ĥ⁻¹` estimate of `S(·, □_{n+1})` used in its
  proof (`hatNegativeEstimate_holds`, the analogue of Lemma 2.15) bounds the lower integral `∫⁻` of the squared `Ĥ⁻¹` norm,
  through a measurable integrable majorant, so that no measurable choice of the maximizers is needed. `J(□_n, X, Ā_nX)`
  is bounded by `⨍_{□_n}|S|²`, Lemma 10.8 on `□_{n+1}` and the comparison of `S(□_n)` with `S(□_{n+1})` by `τ_n`
  (`Lemma1016Pieces.lean`).
- The iteration after Lemma 10.16 (`expected_blockJ_decay_of_lemma_10_16`): `F_n = Σ_α ½ e_α·(E[A(□_n)] − Ā_n)e_α`
  decreases by at least `cτ_n` and the recursion gives `F_n ≤ C θ^n`. The passage to the limit matrix is the printed one
  (p. 61, transposed; `ExpectedDecay.lean`): `τ_n ≤ c⁻¹F_n`; (2.44) for `E[A*(□_n)⁻¹]`
  (`blockVecDot_meanVec_sub_le`) gives `|Ā_mX − Ā_nX|² ≤ Cθ^n` for `m ≥ n`, so `Ā_n` converges to a matrix `Ã`; (2.46)
  and (2.56) give (2.63) for `Ã`; Lemma 10.12 at every sample (the field in `Ω(max(Λ, C))`, the supremum over `B₁` by
  the trace), in expectation, gives `|E[A(□_n)] − Ã| ≤ Cθ^{n/2}`, so `Ã = Ā` by (10.47).
- Theorem 10.11 (`theorem_10_11`), (10.49) with `α = α₀/(2d + α₀)` independent of `s`. Lemma A.7 applies to the bounded,
  stationary, `F(□_n)`-measurable and subadditive `J(□_n, e_α, Āe_α)`; the comparison of `J(□_n, X, X*)` with `J(X, X*)`
  goes through the trace `Σ_α J(□_n, e_α, Āe_α)`, which bounds `sup_{X ∈ B₁} J(□_n, X, ĀX)`, and the tangent bound
  `√W ≤ t + (W − t²)/(2t)`. Since `Ā` is only known to lie between `C⁻¹` and `C`, the comparison is applied with the
  ellipticity constant `max(Λ, C)` (`relaxEllipticity`).
- Lemma 10.17 (`lemma_10_17_holds`). (10.55) is printed as `|aξ| ≤ Λ|ξ|`; the proved bound is `|aξ| ≤ C(d, Λ)|ξ|`. The printed step "the bounds
  (10.55) follow from (10.48)" gives neither bound (`a = sI`); the upper bound is the one (10.48) gives, `C(d, Λ) = 2K`, and
  the lower bound `|ξ|² ≤ ξ·aξ` keeps the printed constant 1 by the energy form of (10.10) with a parameter `η`
  (`doubleMu_ge_dot_add`), passed to `Ā` by (10.47), then `η → 0`.
  Erratum E-10.17 (statement: printed `Λ`, proved `C(d, Λ)`; route: lower bound by the energy form of (10.10));
  `DEVIATIONS.md`. (10.60) is the book's argument: the
  solution of the Dirichlet problem with affine data `p*·x` (`exists_affineDirichlet_solution`, by Lax–Milgram for the
  field, which need not be symmetric) gives the pair `(∇u, a∇u)` in (10.16), and Proposition 10.3 gives
  `μ*(□_n, q*, p*) ≥ q*·p*`. The limit `E[A*(□_n)⁻¹] → Ā⁻¹` is Theorem 10.11.

## Appendix B: Proposition B.13 (`AppB/PropositionB13.lean`)

`fractionalSeminormOn_congr_restrict` transfers the estimate to every representative
that is a.e. strongly measurable on `U`. For B.14 use a single linear choice of
measurable representatives before the extension. This gives
`proposition_B_14_fractional` with the norm (B.3) at orders between zero and one.

- Stated: `proposition_B_13_statement`, the print (p. 469) with the statement erratum E-B.13-bdd: `U` is
  a **bounded** Lipschitz domain (DEVIATIONS.md). As printed the bound fails on `ℝ^d` and on half-spaces off the critical
  line: `u_λ = u(·/λ)` multiplies the ratio of the two seminorms by `λ^{α − β − d(1/p − 1/q)} → ∞`.
- Print slip: the constant is printed `C(α, β, p, q, k, U, d)`; there is no `k` in the statement, and `C` is chosen after
  `α, β, p, q, U, d`.
- `u ∈ W^{α,p}(U)` is read as `u` measurable (the bound is trivial when `[u]_{W^{α,p}(U)} = ∞`, and both seminorms are
  invariant under constants); `[·]_{W^{β,q}(U)}` is `fractionalSeminormOn` ((B.2), essential supremum at `q = ∞`);
  `q ∈ [1, ∞]` is `q : ℝ≥0∞`, with `1/q` as `q⁻¹.toReal`.
- Proved: Filled gap (cited result): the print gives no proof of Proposition B.13; it cites [1, Theorem 7.58] and the
  extension theorem, Proposition B.14 (p. 469). For `q ≤ p` the library proves it directly, by Hölder's
  inequality on `U × U` for bounded `U`; no printed step is replaced. The case `q ≤ p` on every
  bounded measurable `U` (`proposition_B_13_of_le`), by Hölder's inequality on `U × U`,
  and from it the statement for `q ≤ p` (`proposition_B_13_of_le_statement`). For `q > p` subtract a constant using fractional
  Poincaré and extend by `exists_fractionalLinearExtension_of_isLipschitzDomain`. Apply
  the whole-space estimate for finite `q` or the Morrey estimate for `q = ∞`.
  `proposition_B_13` in `PropositionB13Proof.lean` combines these cases.

## Appendix B, Proposition B.14 at integer orders

No printed proof (p. 469, citation [124, Chap. VI, Theorem 5]).
The argument is reconstructed without comparison with that source.
`SteinLipschitz.exists_integerExtension_allOrders` uses one linear operator
for every integer order up to the prescribed order. Signed samples at mollified
depth reproduce polynomials. Interior Poincaré estimates and summation of the
local derivative estimates control the norm. Taylor matching, density by
inward translation and gluing in finitely many charts give the global map.
`proposition_B_14_k` specializes it to the requested order.

## Appendix B, Proposition B.14 at real orders

`IsWαp` and `wαpNorm` use (B.1) at integers and (B.3) at every other order.
For `α = m + β` with `0 < β < 1`, use the same extension at orders `m` and
`m+1`. Interior approximations at scale `t` give an error for the derivative
family of order `m` and a bound for the derivatives of order `m+1`.
Translation estimates and integration in `t` give the fractional seminorm.
The linear map is fixed before choosing representatives of the function and
derivative family. `proposition_B_14` combines this estimate with the integer
case. The strict fractional case also has the direct construction recorded
under B.13.

## Appendix B: Proposition B.15, the case used by Lemma 6.14 (`AppB/TraceStatements.lean`)

- Stated: the `L^p(∂V)` part of (B.10), `‖Tr f‖_{L^p(∂V)} ≤ C ‖f‖_{W^{α,p}}`, for `p ∈ (1, ∞)`, `α ∈ (1/p, 1]` and continuous
  `f`, whose trace is its restriction to `∂V` (`proposition_B_15_lp_uniform_statement`). The Besov seminorm part of (B.10)
  is stated in `AppB/PropositionB15Statement.lean` (below); `α ∈ (1, 1 + 1/p)` is not stated (statement restriction
  S-B15-α≤1, one row for both parts; the `L^p` part alone is meaningful for every `α > 1/p`). Lemma 6.14 gets every
  `f ∈ W^{α,p}` from it through `ζ_r ∗ f` and (6.31).
- The measure on `∂V` is the Hausdorff measure `μH[d-1]` of the supremum distance of `Vec d`, equal to the surface measure
  up to a factor `C(d)` on Lipschitz graphs.
- The constant depends only on `d, α, p` and the chart data (`IsLipschitzChartCover J L V`: `J` charts, Lipschitz constant
  `L`; Definition B.1's charts made quantitative, without connectedness or a chart size). Charts may be small, because the
  bound sums over a cover by unit cubes with bounded overlap along each global graph. This is what lets the bound apply with
  one constant to the parallel sets `{x ∈ U : dist(x, ∂U) > t}` in Step 1 of Lemma 6.14 (Section 6.3 above).
- The right side is the `W^{α,p}` norm on the two-sided neighborhood `∂V + B_1`; for a bounded Lipschitz domain the form
  with the norm on `ℝ^d` follows (`proposition_B_15_lp_statement`).
- Proved: `proposition_B_15_lp_uniform` (`AppB/PropositionB15.lean`) and `proposition_B_15_lp` (`Ch06/Sec03/Lemma614.lean`).
  Along one Lipschitz graph `x' ↦ Qᵀ(x', γ(x'))` (`AppB/TraceGraph.lean`): `f(z)` is the limit of its averages on the cubes
  `z + 2^{-k}□₀` (continuity), the telescoping sum of the differences of averages is bounded by the Poincaré inequality on
  cubes, and Tonelli with the projection bound sums the terms in `L^p(dx')` (a geometric series since `α > 1/p`); then
  `μH[d−1]` on `∂V ∩ N_j` is compared with the graph parametrization (Lipschitz image) and the charts are summed.

## Appendix B: Definition B.7, the Besov space `B^{p,p}_α(∂U)` (`AppB/BesovBoundary.lean`)

- Defined: `besovSeminorm α p Γ v` (`[v]^p = (1 − α) ∫_Γ ∫_Γ |v(x) − v(y)|^p / |x − y|^{d−1+αp} dσ dσ`, the `1/p` root
  taken), `besovNorm` (`‖v‖_{L^p(Γ)} + [v]`) and `IsBesov` (`v ∈ L^p(Γ)` and `[v] < ∞`), for a set `Γ`, applied to
  `Γ = ∂U = frontier U`; "`U` Lipschitz domain", `α ∈ (0, 1)` and `p ≥ 1` are hypotheses of the statements.
- Erratum E-B7-pinf (p. 467): the print's `p ∈ [1, ∞]` has no formula at `p = ∞` (B.3's ess-sup clause is not
  carried over); `p ∈ [1, ∞)`, no `p = ∞` case; the value at `p = ⊤` is junk (every statement assumes `p ≠ ⊤`).
- Difference of form: `σ = μH[d − 1]` of `Vec d` (supremum distance), within `d^{s/2}` of the Euclidean Hausdorff measure on
  every set (`s = d − 1`), so the norms change by `C(d, p)` at most; `|x − y|` in the kernel is Euclidean.
- Junk ranges: for `α ≥ 1`, `ofReal (1 − α) = 0` and the seminorm is `0`. The sentence "This is a Banach space" is not
  formalized.

## Appendix B: Proposition B.15, (B.10) with the Besov norm (`AppB/PropositionB15Statement.lean`)

- Statement (target): `proposition_B_15_statement`, (B.10) with the norm on `U`, for a bounded Lipschitz domain `U`,
  `p ∈ (1, ∞)`, `α ∈ (1/p, 1]` and continuous `f`: `besovNorm (α − 1/p) p (frontier U) f ≤
  C (‖f‖_{L^p(U)} + sobolevSeminorm α p U f Df)`. Library form: `proposition_B_15_rd_statement`, the norm on `ℝ^d` on the
  right (follows from the target). Both are proved in `TraceAssemblyOne.lean`.
- No printed proof (citations [82] and [94]). The argument is reconstructed without
  comparison with those sources. Use interior cone cubes in each boundary chart,
  telescope the averages over dyadic scales and sum the near and far pairs.
  The surface measure estimate needs only the upper bound of order `d−1`.
  `TraceAssembly.lean` treats fractional orders and `TraceAssemblyOne.lean` uses
  the gradient at order one.
- Erratum E-B15-range (p. 470): the printed `α ∈ (0, ∞)`, `α > 1/p` is corrected to `α ∈ (1/p, 1 + 1/p)` (for
  `α ≥ 1 + 1/p` the target index is `≥ 1`, outside Definition B.7). Statement restriction S-B15-α≤1: `α ∈ (1/p, 1]`; the
  range `α ∈ (1, 1 + 1/p)` is not formalized (every use in the book has `α ≤ 1`). `α ≤ 1` is an explicit hypothesis.
- Difference of form: the estimate (B.10) for continuous functions, whose trace is their restriction; the operator Tr by
  density is treated separately at order one for B.16. At `α = 1` the norm is `‖f‖_{L^p} + ‖|∇f|‖_{L^p}` instead of the sum of (B.1) (within `C(d)`).

## Appendix B, Proposition B.16 (B.11)

pp. 470–471 cites [80] and [55] for the Lipschitz result. The proof here
is a reconstruction without comparison with those sources. The range is
`3/2 < p < 3`. Work in the graph of the weak derivative. Equality of graph
elements expresses almost everywhere equality of the functions and their
weak derivatives.

- `TraceLiftAssembly.lean` constructs a bounded linear right inverse by local
  lifts in flattened charts and a finite partition of unity. The trace is the
  limit of restrictions of smooth approximants. Comparison of surface norms
  gives Definition B.7, including the factor `1−α`. Zero trace is equivalent to
  membership in the closed zero-boundary graph. `TraceDirichletLift.lean`
  expresses prescribed trace by subtracting a lift.
- For a vector right hand side, first solve in the Hilbert space at `p = 2`.
  A comparison harmonic on the intersection with a ball has an energy error
  controlled by the local data. No boundary regularity of this intersection
  is assumed. In a Lipschitz chart, compare with an inward translate to bound
  the energy in a thin boundary strip. Off that strip, use submean estimates
  and exterior Poincaré. Summing the layers yields the comparison bound for
  every exponent below three.
- For `2 < p < 3` choose an intermediate exponent between `p` and three
  and apply Lemma 7.2 on the charts. A finite cover and the energy bound
  give the full gradient estimate. The trace kernel comparison upgrades
  the zero boundary condition to exponent `p`. For `3/2 < p < 2` use
  `DirichletDual.lean` at the conjugate exponent and duality for the gradient
  projection. Both branches include uniqueness.
- `DirichletDivergence.lean` and `DirichletFunctional.lean` pass from (B.4)
  to a vector field by the divergence representation of Remark B.6.
  `DirichletAffine.lean` subtracts the gradient of the lift. The equation in
  `PropositionB16.lean` is `∫_U ∇u·∇φ = f(φ)` for all smooth compactly
  supported tests. Convert the graph bound to the unnormalized norm of (B.1)
  with the same constant for all `g` and `f`.

## Appendix B: Propositions B.14 and B.18, the cases used by the dual problem (`AppB/W2p.lean`, `AppB/H2Statements.lean`)

- `W^{2,p}(U)` (Definition B.2, `k = 2`): `IsW2p U p u Du D2u`, with `D2u k = ∇(∂_k u)`; the norm `w2pNorm` counts each mixed
  derivative twice (for `(j, k)` and `(k, j)`), so it is within a factor `2` of (B.1).
- Proposition B.18 as printed is for `-Δ` (`proposition_B_18_statement`). In (6.77) it is used for `-∇·ā∇`, and the print leaves
  the dependence of `C` on the operator implicit (pp. 271, 471). `proposition_B_18_matrix_statement` states it
  for `-∇·A∇` with one `C(U, d, Λ)` for every symmetric `A` with ellipticity `[1, Λ]`: `ā` depends on the law and the constants
  are chosen before the law. The print's `u ∈ H¹(U)`, `u = 0` on `∂U` is `H01 U u Du` (no trace on `H¹` is used), the equation is
  weak, and `d ≥ 2`.
- For bounded Lipschitz `U`, `1 < p < ∞` and `d ≥ 2`, the integer orders of
  Proposition B.14 include `k = 0`. The proof `proposition_B_14_k` in
  `AppB/SteinLipschitzExtension.lean` gives `proposition_B_14_k_statement`
  from `AppB/PropositionB14K.lean`. The extension is linear on all functions
  and `wkpNorm` is equivalent to (B.1) up to `k!`.
- The auxiliary compactly supported extension in `proposition_B_14_H2_statement`
  treats `α = 2`, `p = 2` on bounded convex or `C^{1,1}` domains, as required by (6.78). `Ext` is linear on all functions, and `Ext u`, its weak gradient and its weak second derivatives vanish
  outside a fixed ball (not printed; it holds for the construction, a cutoff equal to `1` near `Ū`, and the fractional embedding
  of the dual regularity step needs it for `Ext ψ` and each `∂_k Ext ψ`). For the general extension theorem on bounded Lipschitz domains,
  `proposition_B_14` in `AppB/PropositionB14.lean` covers all real orders
  `α ≥ 0`, including the higher fractional orders. It uses the norm of
  Definition B.2 at integer orders and Definition B.3 otherwise.
- Proofs, `C^{1,1}` case first (Grisvard 2.4.2.5's route). Basic facts on `W^{2,p}` (`AppB/W2pBasic.lean`); for the `H¹₀` problem
  `-∇·(b∇ψ) = h` with a symmetric field `b` of ellipticity `[1, Λ]` on a bounded `U`: uniqueness, `‖ψ‖_{H¹(U)} ≤ C(U, d) ‖h‖_{L²(U)}`,
  and the localized equation for `ζψ` (`AppB/H2Energy.lean`). Difference quotients in `H¹` (`AppB/DifferenceQuotientH1.lean`):
  `‖D_h^k u‖_{L²(V)} ≤ ‖∂_k u‖_{L²(U)}` when `V + t e_k ⊆ U` for `|t| ≤ |h|`, by duality with test functions (dense in `L²` of an open
  set); and the converse, bounded quotients give a weak derivative in `L²` with the same bound, by the Riesz representation of the
  limit functional. The interior estimate (Lemma B.17's role) for a symmetric elliptic field with Lipschitz entries
  (`AppB/InteriorH2.lean`), by difference quotients of the equation tested with `ζ² D_s^k u`. The half-ball estimate with zero data on
  the flat part (`AppB/HalfBallH2.lean`, `AppB/HalfBallH2Normal.lean`): tangential quotients keep the boundary condition and bound
  every second derivative with a tangential direction; the normal one comes from the equation, divided by `B_ii ≥ 1`. The flattening
  `Φ(x) = Qx − γ((Qx)')e_i` of a `C^{1,1}` chart, measure preserving (`AppB/C11Flattening.lean`): weak gradients and the divergence
  form equation (a Piola transform) are transported, and so are `H¹₀` and the ellipticity and Lipschitz bounds of the flattened
  coefficient (`AppB/C11FlatteningH01.lean`) and `W^{2,2}` in both directions (`AppB/C11FlatteningH2.lean`), the last with the product
  rule for a Lipschitz factor, from Mathlib's Rademacher theorem and integration by parts (`AppB/LipschitzProduct.lean`). A finite
  cover of `∂U` by `C^{1,1}` chart balls with common constants, an interior piece and a smooth partition of unity
  (`AppB/C11ChartCover.lean`). The matrix form on bounded `C^{1,1}` domains (`proposition_B_18_matrix_c11`,
  `AppB/PropositionB18C11.lean`): local `H²` bounds near every point of `Ū`, interior by the ball estimate and at a boundary point by
  flattening a cutoff `ηψ` of the solution in a chart (the flattened coefficient scaled to coercivity 1) and the half-ball estimate
  (`AppB/C11LocalH2.lean`); then a finite subcover of `Ū`, the second derivatives patched on overlaps (being a weak derivative is
  local, by a smooth partition of unity of the support of the test function) and the energy bound of the `H¹₀` problem. The a-priori
  bound is localized, not the solution (`ζ_jψ` would solve an equation with the extra term `ψA∇ζ_j`). The constant depends on
  `U`, `d` and `Λ` only. For B.14: the reflection `−3u(x', −x_i) + 4u(x', −x_i/2)` across a coordinate plane, in `H²` of the ball
  with constant 15 (`AppB/HalfSpaceReflectionH2.lean`). B.14 on bounded `C^{1,1}` domains (`proposition_B_14_H2_c11`,
  `AppB/ExtensionH2C11.lean`): `Ext u = ζ₀u + Σ_j η_j · E((ζ_j u) ∘ Ψ_j) ∘ Φ_j`, linear in `u`, with `E` the reflection, `Φ_j` the
  flattening of a chart and `η_j = 1` on the support of the partition function `ζ_j`; the chart sets are preimages of Euclidean balls
  centred on the flat boundary (the reflection needs a Euclidean ball, while the chart balls of the cover are sup-norm cubes), each
  chart with its own constants. The hypothesis `2 ≤ d` is not needed.
- `dual_regularity_convexOrC11_statement`: the regularity (6.78) on bounded convex or `C^{1,1}` domains, from B.18 (matrix form),
  B.14 and the fractional embedding `H¹ ⊆ W^{3/4, p₁}`; with `proposition_6_19_of_dual_regularity` and
  `theorem_6_17_of_dual_regularity` it gives Proposition 6.19 and Theorem 6.17.
- **Convex domains, pieces of the cited proofs** (the book cites Grisvard 3.1.2.1 for B.18 and Stein VI.5
  for B.14, p. 471).
  - The smooth convex approximation (`AppB/SmoothConvexApprox.lean`, `exists_smoothConvexDomain_approx`). Filled gap (proof of the cited Grisvard
    3.1.2.1 approximation). A bounded convex open `U` is the increasing union of smooth convex domains
    `U_m = {G_m < 1}`, with closures in `U`, exhausting its compact subsets. Here `G_m` is the mollified gauge
    `+ 2η_m + |x − c|²/(m + 1)`. The shift `2η_m` gives `closure U_m ⊆ U` and monotonicity without Jensen's inequality.
    The `C^∞` convex charts come from the implicit function theorem (`isSmoothConvexDomain_of_sublevel`), with Lipschitz
    bounds on every derivative (`IsSmoothConvexDomain`, which gives `IsCkAlphaDomain k 1` and `IsConvexOrC11Domain`).
  - Kadlec's identity, one chart (`AppB/KadlecIdentity.lean`, `kadlec_identity_chart`, `kadlec_identity_chart_nonneg`). Filled gap
    (Grisvard 3.1.2.1, with flat-chart integrals in place of surface measure): for `u ∈ C³` with
    `u = 0` on the graph of a `C²` function `γ` and `ζ ∈ C¹_c`, on `Ω_γ = {t > γ(y)}`,
    `∫ ζ((Δu)² − |∇²u|²) + ∇ζ·V = ∫ ζ(y, γ(y)) (∂ₜu)² tr(P∇²γ) dy` with `V = ∇uΔu − ∇²u∇u` and
    `P = (1 + |∇γ|²)I − ∇γ⊗∇γ`; for convex `γ` and `ζ ≥ 0` it is `≥ 0`. Steps: `∇·V = (Δu)² − |∇²u|²`; the
    divergence theorem on `Ω_γ` by the shear `(y, s) ↦ (y, s + γ(y))`, Fubini and the fundamental theorem of calculus
    (`kadlec_flat_divergence`); `u = 0` on the graph differentiated twice (`kadlec_boundary_algebra`); the sign of
    `tr(PH)` for `H ≥ 0` (`trace_P_mul_nonneg`).
  - Kadlec's identity, the charts of a smooth convex domain and the partition of unity (`AppB/KadlecIdentitySign.lean`,
    `integral_sum_sq_hess_le_of_isSmoothConvexDomain`). Filled gap: for a bounded
    `IsSmoothConvexDomain U` and `φ ∈ C³` with `φ = 0` on `∂U`, `∫_U |∇²φ|² ≤ ∫_U (Δφ)²`, the integral form of
    `KadlecIdentitySign U` below. Steps: `div V = (Δφ)² − |∇²φ|²`; box charts at the boundary points from the convex charts above (`exists_kadlecChartBox`); the
    one-chart identity moved by the orthogonal chart map (`integral_div_kadlecFieldVec_chart_nonneg`); a partition of
    unity with an interior piece, `div V = ∑_o div(ζ_o V)` on `U` (the `∇ζ_o` terms cancel). Form: `C³` in place of
    "smooth up to the boundary"; in flat coordinates `φ ∘ M` is replaced by `φ ∘ M − φ ∘ M(·, γ(·))`, equal on the box
    and zero on the whole graph. The sign follows from `kadlecIdentitySign_of_isSmoothConvexDomain`
    in `AppB/KadlecInequalitySmoothConvex.lean` without the `MemLp` hypothesis of Kadlec's inequality below.
    The approximation follows from `hasKadlecApproximation_of_isSmoothConvexDomain`.
  - The distance to a convex set (`AppB/ConvexDistance.lean`). Filled gap (Stein's radial operator with `δ = dist(·, U)`
    on convex `U`, in place of Stein's regularized distance):
    - the nearest point `P` is firmly nonexpansive, so `P` and `I − P` are 1-Lipschitz;
    - `∇δ = (x − Px)/δ` outside `Ū`, with `|∇δ(x) − ∇δ(y)| ≤ (2/δ(x))|x − y|`, so `δ ∈ C¹` there;
    - the weak second derivatives satisfy `|∂_j∂_kδ| ≤ 2/δ` entrywise (form: entrywise rather than a matrix norm).
  - Kadlec's inequality (`AppB/KadlecInequality.lean`, `kadlec_inequality_of_identitySign`):
    `∑_{j,k} ‖∂_j∂_k u‖²_{L²(U)} ≤ ‖Δu‖²_{L²(U)}` for `u ∈ H² ∩ H¹₀(U)`, with the following two hypotheses in this intermediate step.
    - `KadlecIdentitySign U`: the sign of the boundary identity above for `C³` functions vanishing on `∂U`;
    - `HasKadlecApproximation U`: the approximation of `u` by such functions with Hessians converging in `L²(U)`,
      proved in `hasKadlecApproximation_of_isSmoothConvexDomain`.
    Proved: the passage to the limit (`kadlecHessL2Sq_le_of_tendsto`). Form: `C³` in place of `C^∞`; squared norms in
    `ℝ≥0∞`. The final inequality is
    `kadlecInequality_of_isSmoothConvexDomain` in `AppB/KadlecApproximation.lean`.
  - Proposition B.18 on convex domains (`AppB/PropositionB18Convex.lean`, `proposition_B_18_convex_of_kadlec`, `proposition_B_18_of_kadlec`,
    `exists_isW2p_hessian_le_of_kadlec`): Proposition B.18 on bounded convex domains, **conditional on Kadlec's inequality
    on bounded smooth convex domains** (hypothesis `KadlecInequality`). Filled gap / cited proof
    (p. 471 cites Grisvard 3.1.2.1): approximation from inside by the smooth convex
    `U_m` above, `u_m ∈ H²(U_m)` from the `C^{1,1}` case, Kadlec on `U_m`, and the passage to `U`. The limit is taken by
    `H¹` convergence and Lemma B.17 on `u − u_m` rather than by a uniform `H²` bound and weak compactness.
    The proof of `proposition_B_18` supplies the hypothesis from Kadlec's identity and inequality above, with the two bridges `H01 → IsW01p` and `eLpNorm` → integral.
  - The matrix form on convex domains (`AppB/PropositionB18ConvexMatrix.lean`, `proposition_B_18_matrix_convex_of_kadlec`,
    `proposition_B_18_matrix_of_kadlec`): Proposition B.18 for `-∇·A∇` (the matrix form above) on bounded
    convex domains, **conditional on Kadlec's inequality on bounded smooth convex domains**, by the
    change of variables `x ↦ A^{1/2}x`: the Laplacian case
    on the convex `A^{-1/2}U`, then back on `U`; the Jacobians cancel and the entries of `A^{-1/2}` are at most `1`.
    With `proposition_B_18_matrix_c11` this gives `proposition_B_18_matrix_statement` under the same hypothesis.
    The hypothesis is discharged by `kadlecInequality_of_isSmoothConvexDomain`: `proposition_B_18_matrix`
    (`Ch06/Sec04/DualRegularityConvex.lean`).
    Constant `C₁ + d⁴`, with `C₁(U, d)` from the energy bound. Form: an entrywise bound `d²` in place of the operator
    norm.
  - Stein's extension on convex domains (`AppB/SteinExtensionConvex.lean` through `AppB/SteinExtensionConvexH2.lean`).
    Filled gap (pp. 469–470 cite Stein VI.5; the radial form with `δ = dist(·, U)`): Stein's operator on a
    bounded convex `U` with `B_r(a) ⊆ U ⊆ B_{R₀}(a)`, `S u = u` on `U` and `θ (2 A_1 u - A_2 u)` outside `Ū`, linear on all
    functions (`exists_steinExtension`); for `u ∈ C²` with `u`, `Du`, `D²u` bounded, `θ W ∈ H²(ℝ^d)` with the `L²` bounds by
    `∫_U (u² + ‖Du‖² + ‖D²u‖²)` (`exists_steinExt_isW2p`). Form: `‖Du‖`, `‖D²u‖` operator norms in that bound
    (`steinH2Energy`).
  - Proposition B.14 on convex domains (`AppB/SteinExtensionConvexDensity.lean`, `AppB/PropositionB14Convex.lean`). Filled
    gap (same citation): step 1, the density of smooth compactly supported functions in `H²(U)` by dilation about `a`, a
    cutoff and mollification (`exists_contDiff_w2pNorm_sub_lt_of_convex`); step 2, the closure: the operator norms are at
    most the coordinate norms of `w2pNorm` (`steinH2Energy_le_w2pNorm_sq`), the derivatives of `θ W[φ_n]` are Cauchy in
    `L²(ℝ^d)`, `θ W[φ_n] → S u` in `L²(ℝ^d)` (`exists_eLpNorm_steinPre_le`), and the limits are the weak derivatives of
    `Ext u`, cut to a ball outside of which `Ext u = 0`. This gives the convex case `proposition_B_14_H2_convex` and, with
    `proposition_B_14_H2_c11`, `proposition_B_14_H2 : proposition_B_14_H2_statement`.

## Appendix B: Definition B.1 (`AppB/DefinitionB1.lean`)

- `QSH.IsCkAlphaDomain` uses the standard one-sided orthogonal chart convention for
  open connected domains. The graph is `C^{k,α}` on an open set of horizontal coordinates.
  The source uses `0 < α ≤ 1`. The local boundary graph follows from the chart as
  `QSH.IsCkAlphaDomain.exists_frontier_inter_eq`. The converse from a boundary graph alone
  remains unformalized.
- `QSH.IsLipschitzDomain` is the case `k = 0` and `α = 1`. The local `C^{0,1}` condition
  is equivalent to a Lipschitz bound on the chart set (`QSH.isCkAlphaOn_zero_one_iff`).

## Appendix B: Definition B.2, Theorems B.8–B.10 and Proposition B.11 for first-order spaces (`AppB/SobolevSpaces.lean`, `AppB/TheoremB8.lean`, `AppB/TheoremB9.lean`, `AppB/PropositionB11.lean`, `AppB/ConvexMorreySmooth.lean`, `AppB/ConvexMorrey.lean`, `AppB/TheoremB10.lean`)

- Definition B.2, the case `k = 1`: `QSH.IsW1p U p u g` (`u` and `g` in `L^p(U)`, `∇u = g` weakly in
  `U` in the sense of `HasWeakGradient`), the norm (B.1) `QSH.w1pNorm U p u g =
  ‖u‖_{L^p(U)} + ∑ᵢ ‖gᵢ‖_{L^p(U)}` with values in `[0, ∞]`, and `QSH.IsW01p U p u g`, the closure of
  the test functions `IsSpatialTest U` for this norm. The spaces for every `k`, the rescaled norm
  and `W^{k,p}_loc(U)`: see the next section.
- Norms: the volume-normalized norm `‖f‖_{L̲^q(U)}` of the book is `PDE.eLpMeanNormOn U q f` of the
  elliptic regularity library (the `L^q` norm for the normalized restricted volume); `|∇v|` is the
  Euclidean norm. In (B.7) and (B.8) the norms of `v - w` and `∇v` are the normalized ones: this
  is the reading in which both sides scale in the same way, as the factor `r^k` requires. The balls
  `B_r(z)` of Theorems B.9 and B.10 have any center.
- Theorem B.8: `QSH.theorem_B_8_one`, the case `k = 1`, with `C(p, d)`; the range `p ∈ [1, d)` is
  empty unless `d ≥ 2`. Proof: the Gagliardo–Nirenberg–Sobolev inequality of the elliptic regularity
  library, `PDE.exists_sobolev_constant`, and `|∇v| ≤ ∑ᵢ |∂ᵢ v|`.
- Theorem B.9: `QSH.theorem_B_9_one`, the case `k = 1`: the infimum is over `w ∈ ℝ = P₀`; the
  second conjunct is the statement for `W^{1,p}_0(B_r(z))` with `w = 0`. Proof: the Sobolev–Poincaré
  inequality on bounded convex domains `PDE.exists_convexSobolevPoincare_constant` with
  `w = (v)_{B_r(z)}`, and the zero-boundary inequality of `PDE.exists_sobolev_constant` rescaled
  with `|B_r(z)| ≤ (2r)^d`.
- Theorem B.10: `QSH.theorem_B_10_one`, the case `k = 1`, for `d ≥ 1` (the book's standing
  assumption is `d ≥ 2`; for `d = 0` the zero-boundary statement fails, since every function on the
  point `ℝ⁰` is a limit of test functions) and `p ∈ (d, ∞]` as an element of `[0, ∞]`. The three
  conjuncts are (B.8), (B.8) with `w = 0` on `W^{1,p}_0(B_r(z))`, and (B.9). Proof: Morrey's
  inequality for `C¹` functions on bounded convex sets (Gilbarg–Trudinger, Lemma 7.16), copied
  with its Apache 2.0 header from `SuperdiffusionCLT/Section7/Prereq/Morrey.lean` of
  scottnarmstrong/SuperdiffusionCLT (`QSH.ConvexMorrey`), passed to `W^{1,p}` on bounded convex
  domains with the smooth approximants `PDE.W1pFunction.convexApproxSmoothW1p`
  (`QSH.ae_abs_sub_integralAverage_le_of_convex`); for `W^{1,p}_0(B_r(z))`, each test function is
  bounded by its oscillation on `B_{2r}(z)` and the bound passes to the limit; (B.9) covers `ℝ^d`
  by the balls `B_{√d}(z)`, `z ∈ ℤ^d`. The exponent `p = ∞` is reduced to `p = d + 1`.
- Proposition B.11: `QSH.proposition_B_11_convex`, the case `α = 1` for a bounded open convex `U`
  (the book: a bounded Lipschitz domain, and for `α < 1` a cube), with unnormalized norms and
  `C(p, U, d)`. Proof: `PDE.exists_convexSobolevPoincare_constant` and the passage between
  normalized and unnormalized norms. Bounded Lipschitz domains (Definition B.1) and the fractional
  case (Definition B.3) are not done.

## Appendix B: Definition B.2 for every `k`, Theorems B.8, B.9 and B.10 for every `k` (`AppB/SobolevSpacesK.lean`, `AppB/TheoremB8K.lean`, `AppB/PolynomialCorrection.lean`, `AppB/TheoremB9K.lean`, `AppB/TheoremB10K.lean`)

- Definition B.2 (p. 465): `QSH.IsWkp U p k u g`, `u ∈ W^{k,p}(U)` given with its weak
  derivatives `g l = ∂_{l₁} ⋯ ∂_{l_m} u` along the lists `l` of coordinates, `|l| ≤ k` (each `g l`
  in `L^p(U)`, `g (i :: l) = ∂_i (g l)` weakly in `U`, `g [] = u`); the norm (B.1) `QSH.wkpNorm`,
  summed over lists, so a multi-index `β` is counted `|β|!/β!` times (a norm equivalent to the
  printed one up to `C(k, d)`); the rescaled norm `QSH.wkpNormRescaled`; `QSH.IsW0kp`, the closure
  of `IsSpatialTest U` for (B.1), the derivatives of a test being `QSH.listDerivative`;
  `QSH.IsWkpLoc`; `|∇^k u|` as `QSH.kGradNorm k g = (Σ_{|l| = k} |g l|²)^{1/2}`. The case `k = 1`
  is `IsW1p` and `w1pNorm` (`QSH.isWkp_one_iff`, `QSH.wkpNorm_one`), the case `k = 2` gives `IsW2p`
  (`QSH.IsWkp.isW2p`).
- Theorem B.8 (p. 468): `QSH.theorem_B_8`, every `k ≥ 1`, `p ∈ [1, d/k)`, `C(k, p, d)`,
  with the norm `wkpNorm`. Filled gap (p. 465, cited from [96]): induction on `k` from
  `theorem_B_8_one`; every `g l`, `|l| ≤ k - 1`, is in `W^{1,p}(ℝ^d)`, hence in `L^{p₁}`,
  `p₁ = dp/(d - p)`, so the family is in `W^{k-1,p₁}(ℝ^d)` with norm `≤ 2C ‖v‖_{W^{k,p}}`
  (`QSH.IsWkp.lift_exponent`), and `(k - 1) p₁ < d`, `dp₁/(d - (k - 1)p₁) = dp/(d - kp)`
  (`QSH.appB_sobolev_exponent_step`).
- Theorem B.9 (p. 468): `QSH.theorem_B_9`, every `k ≥ 1`, `p ∈ [1, d/k)`, on the balls
  `B_r(z)`; the infimum runs over the polynomials `P` of total degree `≤ k - 1` (`MvPolynomial`),
  the norms of `v - P` and `|∇^k v|` are the normalized ones (the lost underlines, read from the
  factor `r^k`); the second conjunct is the `W^{k,p}_0(B_r(z))` statement with `w = 0`. Filled gap
  (p. 465, cited from [96]): induction on `k` from `theorem_B_9_one`, with `p₁ = dp/(d - p)`.
  For (B.7), the weak derivatives along permuted lists agree (`QSH.IsWkp.ae_eq_of_perm`), so there
  is a polynomial of degree `≤ k - 1` whose derivatives of order `k - 1` are the averages of those
  of `v` (`QSH.IsWkp.exists_polynomial_correction`, built from `QSH.topPolynomial`); the
  Sobolev–Poincaré inequality with the average (`QSH.exists_mean_poincare_one`) bounds those of
  `v - P` in `L̲^{p₁}` by `C r ‖∇^k v‖_{L̲^p}`, and `v - P ∈ W^{k-1,p₁}(B_r(z))`
  (`QSH.appB_poincare_step`). For `W^{k,p}_0`, every `∂^l v`, `|l| ≤ k - 1`, is in `W^{1,p}_0(B_r(z))`
  (`QSH.IsW0kp.isW01p`), so the zero-boundary `k = 1` inequality applies, and
  `v ∈ W^{k-1,p₁}_0(B_r(z))` (`QSH.IsW0kp.lift_exponent`, `QSH.appB_zero_step`).
- Theorem B.10 (p. 468): `QSH.theorem_B_10`, every `k ≥ 1`, `d ≥ 1`, `p ∈ [1, ∞]` (an
  element of `[0, ∞]`) with `d < kp`, `C(k, p, d)`. The three conjuncts are (B.8) on the balls
  `B_r(z)` (infimum over the polynomials of total degree `≤ k - 1`, `L^∞` norm of `v - P`,
  normalized norm of `|∇^k v|`), (B.8) with `w = 0` on `W^{k,p}_0(B_r(z))`, and (B.9) with the norm
  `wkpNorm`. Filled gap (p. 465, cited from [96]): induction on `k` from `theorem_B_10_one`.
  - A Morrey exponent is `d < p`, or `d = p = 1`. For it, `‖f - (f)_{B_r}‖_{L^∞(B_r)} ≤ C r
    ‖∇f‖_{L̲^p(B_r)}` on `W^{1,p}(B_r(z))` (`QSH.exists_morrey_average`) and `‖f‖_{L^∞(B_r)} ≤ C r
    ‖∇f‖_{L̲^p(B_r)}` on `W^{1,p}_0(B_r(z))` (`QSH.exists_morrey_zero`). For `d = p = 1` (allowed
    when `k ≥ 2`; `theorem_B_10_one` needs `d < p` and Theorem B.9 needs `p < d`) these are the
    fundamental theorem of calculus on a line (`QSH.ofReal_abs_sub_le_lintegral_fderiv_one`),
    passed to `W^{1,1}` by the smooth convex approximants (`QSH.ae_abs_sub_integralAverage_le_one`)
    and to `W^{1,1}_0` along the approximating test functions
    (`QSH.eLpNorm_top_le_of_isW01p_of_test`).
  - One step from order `k + 1` at `p` to order `k` at `q` with `1 ≤ q`, `d < kq`: for a Morrey
    exponent `q = ∞`, subtracting the polynomial of degree `≤ k` whose derivatives of order `k` are
    the averages of those of `v` (`QSH.morrey_step`; zero-boundary: `QSH.morrey_zero_step`, no
    polynomial); otherwise `p ≤ d`, the exponent is lowered to `p' = p` if `p < d` and to
    `p' = d - 1/2` if `p = d ≥ 2` (`QSH.exists_lower_exponent`, Hölder on the ball), and
    `q = dp'/(d - p')` by `QSH.appB_poincare_step`, `QSH.appB_zero_step`, `QSH.IsW0kp.lift_exponent`
    (`QSH.exists_ball_step`, `QSH.exists_ball_zero_step`). The inductions are
    `QSH.theorem_B_10_ball` and `QSH.theorem_B_10_zero`.
  - (B.9): `L^d(ℝ^d)` is not contained in `L^{p'}(ℝ^d)` for `p' < d`, so the case `p = d` is done
    locally: on the balls `B = B_{√d}(z)`, `‖v‖_{L^∞(B)} ≤ C Σ_{|l| ≤ k} ‖∂^l v‖_{L̲^p(B)}`
    (`QSH.wkpMeanNorm`) by the same induction (`QSH.exists_morrey_local`, `QSH.lift_exponent_local`,
    `QSH.exists_eLpNorm_top_le_wkpMeanNorm_ball`); these balls, `z ∈ ℤ^d`, cover `ℝ^d` and have
    volume at least `1` (`QSH.eLpNorm_top_le_wkpNorm_univ`).

## Appendix B: Proposition B.11 on bounded Lipschitz domains for `H¹` functions (`AppB/StarShapedRiesz.lean`, `AppB/RieszPotentialBound.lean`, `AppB/StarShapedSobolevPoincare.lean`, `AppB/LipschitzStarShapedCover.lean`, `AppB/SobolevPoincareGluing.lean`, `AppB/LipschitzSobolevPoincare.lean`)

- Lean: `QSH.exists_sobolevPoincare_H1_of_isLipschitzDomain`: for `d ≥ 2`, `1 ≤ s < 2`, `s < d` and
  a bounded Lipschitz domain `U`, `‖u − (u)_U‖_{L̲^{s*}(U)} ≤ C(U, s, d) ‖∇u‖_{L̲²(U)}` for
  `u ∈ H¹(U)`, `s* = ds/(d − s)`: the exponents used in the proof of Lemma 1.16. The book cites
  Proposition B.11 from the literature and gives no proof; the proof here has four steps.
- Star-shaped pieces: on an open bounded `V` of diameter at most `D` with a convex open `S` such
  that every segment from `V` to `S` lies in `V`, `|u(x) − (u)_S| ≤ D^d/(d|S|) ∫_V |x − y|^{1−d}
  |∇u(y)| dy` for a.e. `x` (`ae_abs_sub_integralAverage_le_riesz_of_starShaped`), from the convex
  case of the elliptic regularity library on the convex sets `conv(B_ρ(x) ∪ S) ⊆ V`.
- The Riesz potential of order one maps `L²(V)` to `L^t(V)` for `2 ≤ t` and `1/2 − 1/d < 1/t`,
  with a constant `C(d, t, D)` (`lintegral_rieszPotential_rpow_le`), by the three-factor Hölder
  proof of Young's inequality; hence `‖u − (u)_S‖_{L^t(V)} ≤ C(d, t, D)|S|^{-1} ‖∇u‖_{L²(V)}`
  (`exists_lintegral_sub_integralAverage_rpow_le_of_starShaped`).
- A bounded Lipschitz domain is a finite union of such pieces, any two joined by a chain of pieces
  with consecutive pieces intersecting (`exists_finite_starShaped_cover`): near a boundary point the
  intersection of `U` with a box of the chart is star-shaped with respect to a ball above the graph
  (`exists_starShaped_nhds_of_mem_frontier`); the chain property follows from the connectedness of
  `U`.
- Gluing: bounds `‖u − c_j‖_{L^p(V_j)} ≤ M` on such a chained cover give
  `‖u − (u)_U‖_{L^p(U)} ≤ C M` (`exists_eLpNorm_sub_integralAverage_le_of_chain`). The exponent
  `s* < 2` is reached from `max(s*, 2)` by Hölder on `U`.

## Appendix B: Definition B.3 on sets `U`, Proposition B.11 and Remark B.12 (`AppB/DefinitionB3.lean`, `AppB/PropositionB11Statement.lean`, `AppB/RemarkB12One.lean`, `AppB/FracNearIncrements.lean`, `AppB/FracTwoSet.lean`, `AppB/FracCapacity.lean`, `AppB/FracSobolevUniform.lean`, `AppB/FracPoincareUniform.lean`, `AppB/CubeFoldExtension.lean`, `AppB/RemarkB12Cube.lean`, `AppB/PropositionB11Proof.lean`)

- Definition B.3 (pp. 465–466): the norm (B.3) `QSH.fractionalSobolevNormOn k α p U g`, the rescaled
  norm `QSH.fractionalSobolevNormOnRescaled` (normalized `L̲^p`, unnormalized seminorm with `|U|^{−1/p}`, as the
  dimensions force), `QSH.IsWkαp`, `QSH.IsW0αp`, `QSH.IsWαpLoc` (bounded open `V` with `V̄ ⊆ U`, as printed);
  the seminorm (B.2) is `fractionalSeminormOn`; multi-indices as lists of coordinates (as for Definition B.2).
- Definition B.3, status 'defined': each printed definitional clause
  (pp. 465–466) is defined: (B.2) with the factor `1 − α` and its `p = ∞` form `fractionalSeminormOn`
  (`Ch06/Sec02/Statements.lean`), `W^{k+α,p}(U)` `IsWkαp`, (B.3) (p. 466)
  `fractionalSobolevNormOn`, the rescaled norm `fractionalSobolevNormOnRescaled`, `W^{α,p}_0(U)`
  `IsW0αp`, `W^{α,p}_loc(U)` `IsWαpLoc`; `H^α(U)` is the case `p = 2`; the
  integer orders are Definition B.2. Not formalized (cited facts): the stated facts after (B.3), the Banach property
  and the density of smooth functions ([97]) and the limits as `α → 1` and `α → 0` ([96, Chap. 10]).
- Proposition B.11 (p. 469): `QSH.proposition_B_11_one_statement` (`α = 1`, bounded Lipschitz `U`),
  `QSH.proposition_B_11_cube_statement` (`α ∈ (0, 1)`, `U = cube z s`), `QSH.proposition_B_11_statement` (both).
  No printed proof (pp. 468–469 cite [96, Sect. 6.3.4 / 10.2.2]; not available). (i) is proved as
  `QSH.proposition_B_11_one` (`AppB/GraphSlabPoincare.lean`); standard argument, reconstructed, not compared with
  [96]; no deviation row. Proof: a Lipschitz shear `y ↦ y + γ(y′) e_i` preserves volume and carries `W^{1,p}`
  with `|DSᵀ| ≤ (2(1 + dL²))^{1/2}` (`AppB/LipschitzShear.lean`); a graph slab (the preimage under the chart
  rotation of a sheared cube) then carries the convex Sobolev–Poincaré inequality
  (`QSH.hasSobolevPoincare_graphSlab`); the cover: compactness of `Ū`, boundary neighbourhoods on which `U`
  coincides with a graph slab (`QSH.exists_graphSlab_nhds_of_mem_frontier`, the chart function extended by
  McShane), interior cubes, chain from connectedness (`QSH.exists_finite_graphSlab_cover`); gluing of the local
  inequalities along the chain at the exponent `p*`. (ii) is proved as `QSH.proposition_B_11_cube`: Remark B.12 on
  cubes (`QSH.remark_B_12_cube`) at fixed `α, p`, with `C = C₀/(d − αp)^{1−1/p}`. The printed proposition is
  `QSH.proposition_B_11` (`AppB/PropositionB11Proof.lean`): (i) and (ii) cover every printed case (`α = 1` on bounded
  Lipschitz `U`, `α ∈ (0, 1)` on cubes).
- Remark B.12 (p. 469): `QSH.remark_B_12_statement`, "has the form" read as one `C₀ = C(d, p)`
  uniform in `α`, the centre and the size. The case `α = 1` (balls and cubes): `QSH.remark_B_12_one`. No
  printed proof (p. 469 cite [96, Sect. 10.2.3]; not available). Proof here: the Sobolev–Poincaré
  inequality on bounded convex domains of the elliptic regularity library with its constant
  `C(d) γ_p D |U|^{−1/d}` in unnormalized norms (`QSH.exists_convexSobolevPoincare_explicit`,
  `γ_p = p(d − 1)/(d − p)`), and `D|U|^{−1/d} = 2|B₁|^{−1/d}` on balls, `= √d` on cubes
  (`QSH.two_mul_mul_volume_ball_rpow`, `QSH.sqrt_mul_mul_volume_cube_rpow`); for fixed `p < d` the factor
  `(d − p)^{1−1/p}` goes into `C₀`; standard argument, reconstructed, not compared with [96]; no deviation row.
  The case `α < 1` (cubes): `QSH.remark_B_12_cube`; the full remark: `QSH.remark_B_12` (`AppB/RemarkB12Cube.lean`).
  Proof here: standard argument, reconstructed, not compared with [96]; no deviation row. The
  α-uniform fractional Sobolev inequality on `ℝ^d` (`QSH.fractionalSobolev_uniform`, `AppB/FracSobolevUniform.lean`)
  from the near-increment lemma (`AppB/FracNearIncrements.lean`), the two-set lemma (`AppB/FracTwoSet.lean`) and the
  isocapacitary inequality (`AppB/FracCapacity.lean`); the uniform `L^p` Poincaré inequality on cubes
  (`QSH.eLpNorm_sub_setAverage_cube_rpow_le_uniform`, `AppB/FracPoincareUniform.lean`); the folding extension
  (`AppB/CubeFoldExtension.lean`) and a cutoff (`QSH.lintegral_min_rpow_mul_incrementKernel_le`, Lemma 9, both parts by
  polar coordinates: the inner part `|h| < s/2` by the exact identity `QSH.lintegral_ball_rpow_mul_incrementKernel_eq`,
  in place of dyadic shells); a general cube is
  translated to centre `0` after a measurable representative is taken on the cube. Readings (module docstrings):
  R1 `J_U = gagliardoIntegral`, `[w]^p = (1 − α) J_U(w)`; R2 the kernel is `0` at `h = 0`; R3 ranges, Lemma 3 with
  `αp ≤ d`; R4 constants are named functions of `(d, p)`; R5 the kernel bound on `B_ρ` a.e.; R6 Lemma 1 keeps
  "Φ measurable" (`AppB/FracNearIncrements.lean`); R7 Lemma 3 (c) without division; R8 the sets `F`, `G`, `G − h`; R9 Lemma 4 for any countable
  disjoint family; R10 `μ ≤ m·2^{i−1}` as `2μ ≤ m·2^i`; R11 Lemma 7 with `αp ≤ d` and measurable `u`; R12 the mixed
  cutoff terms by the full bound of Lemma 9. The hypothesis `[u]_{W^{α,p}(Q)} < ∞` of `remark_B_12_statement` is
  not used by the proof.

## Appendix B: Definition B.4, generic (`AppB/DefinitionB4.lean`, `AppB/DefinitionB4Agreement.lean`)

- Definition B.4 (pp. 466–467): `QSH.negativeSobolevNormOn α p U h`, the supremum of `|h g|` over the tests
  `g` of `U` with `QSH.sobolevTestNormOn α p.conjExponent U g ≤ 1`; `QSH.IsWnegαp` (finite norm); the function
  form `QSH.negativeSobolevNormOnFun` (pairing `∫_U u g`); `QSH.pairingFunctional_exists` and
  `QSH.negativeSobolevNormOn_eq_fun` (the two forms agree for `u ∈ L¹_loc(U)`). Readings:
  - R1. The test norm is the frozen Definition B.3 norm for every order: (B.1) `wkpNorm` if `α ∈ ℕ`, (B.3)
    `fractionalSobolevNormOn ⌊α⌋ (α − ⌊α⌋)` otherwise, of the classical derivatives along lists.
  - R2. `p' = p.conjExponent` (`1 + (p − 1)⁻¹`): `1' = ∞`, `∞' = 1`, as printed.
  - R3. A distribution is a linear functional on the tests of `U` (`PDE.WeakTestFunction U`), with no continuity
    asked. A functional of finite norm (B.4) is continuous for the `C^k`
    seminorms on compacts (the test norm of `g` supported in `K` is at most `C(K, α, p, d)` times the sup of its
    derivatives of order `≤ ⌊α⌋ + 1`), so `W^{−α,p}(U)` is the printed set; only infinite-norm functionals differ.
  - R4. "sup ∫_U uv" is the supremum of `|⟨u, v⟩|` (the test set is symmetric).
  - R5. Unnormalized, as printed in (B.4): `∫_U` and the norm (B.3); the normalized norm (0.29) is not defined.
  - R6. The function form pairs by the Bochner integral; the statements carry what they need (`L¹_loc` in
    `pairingFunctional_exists`, the representation of `h` in `negativeSobolevNormOn_eq_fun`; the agreements `_ball`
    and `_univ` need no hypothesis on `u`).
  - R7. Multi-indices are lists (each `β` counted `|β|!/β!` times), as in Definitions B.2-B.3; this makes the
    agreements below exact.
  - R8. `α` is not restricted in the definitions; the statements assume what they need.
  - "Banach space" (p. 467) and Remarks B.5-B.6 are not stated here. (The module docstring of
    `AppB/DefinitionB4.lean` numbers its readings R1-R7, with R7 the Banach line; R7-R8 here are lists and `α`.)
- Agreement with the other variants (proved; where needed `p ∈ (1, ∞)`, `p' = p/(p − 1)`,
  `QSH.conjExponent_ofReal_eq_div`): `QSH.sobolevTestNormOn_eq_sobolevNormOn` (the test norm of Remark D.6, every
  `α`, `q` and `U`),
  `QSH.negativeSobolevNormOnFun_ball` (`negativeSobolevNormBall`, `U = B₁`), and on `ℝ^d` at `α = m + β`,
  `β ∈ (0, 1)` (`QSH.sobolevTestNormOn_univ`, `QSH.fractionalSeminormOn_univ`):
  `QSH.negativeSobolevNormOnFun_univ` (`negativeFractionalSobolevNorm`), `QSH.negativeSobolevNormOn_distrib`
  (`negativeFractionalSobolevNormDistrib`, `u = ∑_{l ∈ S} ∂^l f_l`), `QSH.negativeSobolevNormOn_deriv`
  (`negativeFractionalSobolevNormDeriv`, `∂^l u`; the sign `(−1)^{|l|}` does not change `|h g|`).
- The scaling law from `B₁` to `B_R` (`negativeSobolevNormOnFun_scaling_statement`, not a book statement) is
  proved in `AppB/DefinitionB4Scaling.lean`. The comparisons with the normalized norms of Theorem C.7
  and Lemma 3.22 and the other normalized variants (`negativeSobolevTwoNorm`, `negativeSobolevOneNorm`, ...) are
  not stated.

## Section 1.4: Lemma 1.16 and Proposition 1.15 (`Ch01/Sec04/`, `AppB/NegativeSobolevTwo.lean`)

- Definition B.4 for the order `2`, normalized as in (0.29): `QSH.negativeSobolevTwoNorm q U f` is the
  supremum of `|⨍_U f ψ|` over the test functions `ψ` of `U` with `sobolevTwoTestNorm q' U ψ ≤ 1`,
  where `q' = q.conjExponent` is the Hölder conjugate in `[1, ∞]` (so `q = 1` has `q' = ∞`) and
  `sobolevTwoTestNorm` is the normalized norm (B.1) of order `2`, the multi-indices `e_i + e_j` of
  order two written as the pairs `i ≤ j`. The conventions are those of `negativeSobolevOneNorm`
  (Appendix C); `vectorNegativeSobolevOneNorm` is the sum of the norms of the components, and
  `IsL2Sol U g` is `g ∈ L²_sol(U)` of (0.34).
- Lemma 1.16: `QSH.lemma_1_16_of_isLipschitzDomain`, for `d ≥ 2` (the book's standing assumption)
  and a bounded Lipschitz domain `U`, with the normalized norms and `C(U, q, d)`; for a fixed `U` they
  are comparable to the unnormalized norms of the statement. `QSH.lemma_1_16` is the same statement
  on bounded open convex domains. Both come from `QSH.lemma_1_16_of_sobolevPoincare`, the book's
  proof for any bounded open `U` on which the Sobolev–Poincaré inequality (Proposition B.11) holds
  for the exponents `s ∈ [1, 2)` of the proof. On bounded Lipschitz domains this inequality is
  `QSH.exists_sobolevPoincare_H1_of_isLipschitzDomain` (Appendix B below); the book cites it.
  `QSH.lemma_1_16_quantitative` gives `C = C(q, d, κ) D` on domains of diameter at most `D` with
  `|U| ≥ κ D^d`, the form used on `□_m`. Proof: the book's, with Morrey's inequality for the test
  functions (Theorem B.10), the Sobolev–Poincaré inequality (Proposition B.11), the extension of the
  `H^{-1}` pairing to `H¹₀(U)` (Appendix C) and `φ u ∈ H¹₀(U)` (elliptic regularity library).
- Proposition 1.15: `QSH.proposition_1_15`, for `d ≥ 2`, with the right side
  `C (3^{-2m} + E(m))^{1/2}`. The book prints `C 3^{-2m} + C E(m)` in (1.53). The proof it indicates
  (Proposition 1.10, Lemma 1.13 and Lemma 1.16) gives the square root of that quantity: (1.40)
  bounds `‖a∇v - āp‖_{Ĥ̲^{-1}(□_m)}` and `‖∇v - p‖_{Ĥ̲^{-1}(□_m)}` by `3^m (C 3^{-2m} + C E(m))^{1/2}`,
  (1.45) bounds `‖v - ℓ_p‖_{L̲²(□_m)}` by the latter, and Lemma 1.16 on `□_m` has the constant `C 3^m`
  and is linear in these norms. Theorem 1.17 uses `E′(ε)^{1/2}`, in line with this form (erratum
  E-1.53, DEVIATIONS.md). The
  minimizer is `v = ℓ_p + u` with gradient `p + g`, as in Proposition 1.10.

The printed bound (1.53) fails even for $q=1$. Fix $d\ge2$ and $\Lambda=3$, and let
$L=3^{2n}$, $\ell=3^n$, $\varepsilon=L^{-1}$, and $\sigma=\ell/L$. In the large cube, take
$a(x)=(2+\varepsilon b(x_1))I$. On each triadic interval of length $\ell$, the function $b$
is the sign of the displacement from its center. Reverse that sign on intervals whose center
is negative. The affine function with slope $p=e_2/2$ is the Dirichlet minimizer since its
flux has zero divergence. This pattern on the large cube occurs with positive probability
under the stationary law that assigns $2+\varepsilon$ or $2-\varepsilon$ independently and
equiprobably to each mesh cube of side $1/(2d)$. The mesh aligns with the large cube boundaries
and the layer midpoints, and each cell has diameter less than one, giving unit range of
dependence. The law may depend on $n$ because the constant of (1.53) depends only on
$q,d,\Lambda$. The homogenized matrix lies between $(2-\varepsilon^2/2)I$ and $2I$ by the
expected harmonic and arithmetic bounds.

On each triadic subcube of side at least $\ell$, both values of the coefficient occur in
equal proportions. The same harmonic and arithmetic bounds place its coarse matrix within
$O(\varepsilon^2)$ of the homogenized matrix. On smaller subcubes the difference is
$O(\varepsilon)$. Consequently (1.39) gives
$E(2n)=O((\varepsilon+\sigma\sqrt{\varepsilon})^2)=O(L^{-2})$.
Use a smooth product test rescaled from the unit cube, with first-coordinate factor $\psi$
satisfying $\psi(0)>0$ and the other factors of positive integral. In normalized coordinates,
the signed integral over the interval centered at $y$ is $\sigma^2\psi'(y)/4+O(\sigma^3)$
before applying the interval's sign. Summing these contributions and dividing by $\sigma$
gives the limit $\frac14\int\operatorname{sgn}(y)\psi'(y)\,dy=-\psi(0)/2$, multiplied by the
integrals of the other factors. The normalized negative Sobolev scaling makes the left side
of (1.53) at least $c\varepsilon\sigma$ for large $n$. The constant shift from the homogenized
coefficient is $O(\varepsilon^2)$. Here $\varepsilon\sigma=L^{-3/2}$, while the printed right
side is $O(L^{-2})$.

## Section 2.3: Theorem 2.17 (`Ch02/Sec03/`)

- Status: departure from the printed proof, erratum 2-23-E1 (Remark 2.6, the middle step of (2.23)). In the claim (2.68), `sqrt_coarseDeviation_le_os`
  applies Young (`le_add_rpow_mul_rpow`) to the O_{2d} part alone. The deterministic term C 3^{-mγ/2} stays outside, so the claim holds
  for every ρ > 0 and the conclusion of (2.68) is unchanged.
- Lean: `QSH.theorem_2_17`, for `d ≥ 2` (the book's standing assumption) and `Λ > 1` (the book:
  `Λ ≥ 1`), the hypotheses of Theorem 2.4 on which the proof rests. `∃ α ∈ (0, 1/d], ∀ s ∈ (0, d),
  ∃ C > 0`, for every law satisfying (0.10)–(0.11) and every `m`, there is a random variable `Y` with
  `OsBound P Y 1 (C 3^{m - ms})` such that, for every coefficient field, `p, q ∈ B₁` and every
  maximizer `v` of (2.9) on `□_m` (whose gradient is unique almost everywhere,
  `IsDefectMaximizer.ae_eq`) of gradient `g`, the left side of (2.66) is at most
  `C 3^{m - mα(d-s)} + Y`. This is (2.66) with the convention `X ≤ A + O₁(θ)` of (0.42), with one
  `Y` for all `p, q` and all maximizers, so the measurability of the left side is not needed. The
  norms are the normalized `Ĥ̲⁻¹(□_m)` norms of (0.31) (`vectorHatNegativeSobolevNorm`, the sum
  over the components), with values in `[0, ∞]`; `ā⁻¹` is the matrix inverse, and `ā ā⁻¹ q = q`
  by the lower bound `|e|² ≤ e · āe` of (1.25) (`homogenizedMatrix_mulVec_inv_mulVec`).
- Proof: the book's. (2.67): by Lemma 2.1, `-v(·, □_m, e, 0)` is the minimizer of `μ(□_m, e)`, so
  Proposition 1.10 bounds its gradient and flux; by (2.18) the maximizer is
  `v(·, p, 0) + v(·, ā⁻¹q, q) - v(·, ā⁻¹q, 0)` up to its gradient; the last terms are bounded by
  `‖f‖_{Ĥ̲⁻¹(□_m)} ≤ 3^m ‖f‖_{L̲²(□_m)}`, (2.19) and the completed square (2.12)
  (`dualityDefect_homogenizedMatrix_le`). This gives `vectorHat_defectMaximizer_le`, a bound by
  `K₁ (1 + 3^m E(m)^{1/2}) + K₂ 3^m (|a(□_m) - ā| + |a*(□_m) - ā|)^{1/2}` without squares.
  (2.68): Theorem 2.4 with `(s + d)/2` in place of `s`, stationarity for the subcubes, Lemma A.3
  and the triangle inequality for `O_{2d}`, and Young's inequality (2.23) with
  `ρ = 3^{-mβ(d-s)}`, `β = 1/(2(2d-1))` (`sqrt_coarseDeviation_le_os`). The book passes to `O_d`
  by Lemma A.3; `O_{2d}` is used here so that Lemma A.3, stated for `s < s'`, applies also for
  `d = 2`, and the square in (2.69) is not needed since `E(m)^{1/2}` is the weighted sum itself. The term
  `J(□_m, ā⁻¹q, q)^{1/2}` is bounded by (2.65), `X^{1/2} ≤ 2c^{1/2} + c^{-1/2}(X - c)₊`
  (`sqrt_le_two_mul_sqrt_add_os`). The exponent is `α = min(α₀/4, β)`, `α₀` that of Theorem 2.4.

## Section 1.5: Theorem 1.17 (`Ch01/Sec05/`)

- (1.55)–(1.56): `QSH.TwoScale.twoScaleDeviation a ā ε φ Dφ` is `E′(ε)` for given finite-volume
  correctors: `IsDirichletMinimizer a □_m e_k (φ k) (Dφ k)`, so that `ℓ_{e_k} + φ_k = v(·, □_m, e_k)`,
  with `m = triadicScale ε = ⌈log₃ ε⁻¹⌉` (the book's `⌈|log ε| / log 3⌉`, `3^{-m} ≤ ε < 3^{1-m}`). The
  norms are the normalized `L̲²(ε□_m)` and `H̲⁻¹(ε□_m)` norms (`scalarRms`,
  `vectorNegativeSobolevOneNorm 2`, the sum over the components as in Proposition 1.10), and
  `E′(ε)` takes values in `[0, ∞]`. The `H̲⁻¹(ε□_m)` norm, whose test functions are normalized by the
  sum of the norms of their partial derivatives, is at most the book's, so the Lean statement is at least as
  strong. The theorem holds for every choice of the minimizers.
- Lean: `QSH.TwoScale.theorem_1_17_of_isLipschitzDomain`, for `d ≥ 2` (the book's standing
  assumption) and a bounded Lipschitz domain `U ⊆ □_0`, and `QSH.TwoScale.theorem_1_17`, the same
  statement for a bounded open convex `U ⊆ □_0`; both from `QSH.TwoScale.theorem_1_17_of_estimates`,
  the book's proof with the two-scale estimate of its Steps 1–4 and Lemma 1.16 as inputs (on Lipschitz
  domains `exists_twoScale_estimate_of_isLipschitzDomain`, with the Meyers estimate
  `theorem_C_7_of_isLipschitzDomain`, the cutoff `η_r` of (1.60) and `|{η_r ≠ 1}| ≤ C r`, and
  `lemma_1_16_of_isLipschitzDomain`). Hypotheses: `ε ∈ (0, 1]`, `r ∈ (0, 1)`,
  `f ∈ W^{1,2+δ}(U)` with gradient `F` (`IsW1p`), and `u^ε, u` with `u^ε - f, u - f ∈ H¹₀(U)` whose
  fluxes `a(·/ε)∇u^ε` and `ā∇u` are weakly divergence free in `U`. The differences with (1.59) and the
  energy estimate: (i) `β = 1/2 - 1/q` with `q = min(2 + δ₀, 2 + δ)` depends also on `U` through the
  exponent `δ₀` of the Meyers estimate (Theorem C.7) on `U` (the book: `β(δ, d, Λ)`; its proof takes
  `q = 2 + δ` with `δ` smaller than the Meyers exponent); (ii) the norms are the normalized norms of
  (0.29)–(0.31): `‖∇f‖_{L̲^{2+δ}(U)}` in place of `‖∇f‖_{L^{2+δ}(U)}` (comparable for a fixed `U`),
  the gradient and flux errors in `Ĥ̲⁻¹(U)` (`vectorHatNegativeSobolevNorm`), the norm of (1.59), and
  the energy densities in `W̲^{-2,1}(U)` (`negativeSobolevTwoNorm 1`); (iii) `ā` is any constant symmetric matrix with `Id ≤ ā ≤ Λ Id`
  (the homogenized matrix is one by (1.25)); (iv) the right sides take values in `[0, ∞]`.
- Proof: the book's, with the following choices. The cutoff `η_r` of (1.60) is the mollification,
  by a radial kernel at scale `ρr/8`, of the indicator of the homothetic image of `U` of ratio
  `1 - r/2` about the center of a ball `B_ρ(x₀) ⊆ U` (`exists_cutoff_of_convex`); for convex `U` the set
  `{η_r ≠ 1}` has measure at most `d r |U|` (`measureReal_sdiff_homothety_image_le`), which replaces
  the boundary layer `U \ U_{2r}`. The interior estimate (1.61) is the estimate for weakly harmonic
  functions (`exists_smooth_harmonic_interior_bound`) after the change of variables `x = ā^{1/2} y`
  (`exists_smooth_interior_bound_of_constant`), and the multipliers are `η_r ∂_j ũ` with `ũ` smooth and
  `ũ = u` near the support of `η_r` (`exists_multipliers`), which gives (1.65). The Meyers estimate (1.62)
  on `U` is Theorem C.7 with the boundary density of convex domains
  (`meyers_constantCoefficient_of_convex`, `hasBoundaryDensity_of_convex`). Step 1 is the identity of
  `abs_integral_twoScaleGrad_le` (1.64); Steps 2–4 are `exists_twoScale_steps`, the energy estimate
  being Lemma C.8 for `u^ε - w^ε ∈ H¹₀(U)`; `‖u^ε - u‖_{L̲²(U)}` is bounded by the Poincaré inequality
  for `u^ε - w^ε` and the bound of `w^ε - u` instead of Lemma 1.13. The energy densities follow from
  Lemma 1.16 with exponent `1` and the energy estimate (Lemma C.8) for `∇u^ε`.

- Status: departure from the printed proof, erratum E-1.62-delta0 (DEVIATIONS.md): the Meyers exponent of (1.62) is
  `δ₀(U, d, Λ)` from Theorem C.7 (the print: `δ₀(d, Λ)`, p. 31, while C.7 gives `δ(U, d, Λ)`, p. 479),
  so `β(δ, U, d, Λ)` is chosen after `U` (departure (i)); otherwise the printed route.

## Section 1.5, (1.57), and Section 2.3: Theorem 2.18 (`Ch01/Sec05/TwoScaleDeviationBound.lean`, `Ch02/Sec03/CoarseDeviationRate.lean`, `Ch02/Sec03/Theorem218.lean`)

- (1.57): `QSH.TwoScale.twoScaleDeviation_le`, `E′(ε) ≤ C (3^{-2m} + E(m))` with `m = m(ε)`, for every
  choice of the finite-volume correctors and with `ā` the homogenized matrix; since `3^{-m} ≤ ε` this
  is at least as strong as `C (ε² + E(m))`. Proof: the book's, Proposition 1.10 and Lemma 1.13 with the
  scaling (0.30) of the normalized norms (`scalarRms_rescaled`,
  `negativeSobolevOneNorm_comp_inv_smul_le`). Proposition 1.10 is stated for slopes in the open unit
  ball, so it is applied to `(φ_k/2, ∇φ_k/2)`, the minimizer for `e_k/2`
  (`IsDirichletMinimizer.const_smul`).
- (2.68): `QSH.exists_sqrt_coarseDeviation_le`, `E(m)^{1/2} ≤ C 3^{-mα(d-s)} + V` with `V ≤ O₁(C 3^{-ms})`
  (the form quoted in the proof of Theorem 2.18; the same as the printed (2.68),
  `E(m)^{1/2} ≤ 3^{-mα(d-s)/2} + O₁(C 3^{-ms})`, up to the choice of `α` and `C`),
  the bound used in the proof of Theorem 2.17, stated separately for Theorem 2.18 (`d ≥ 2`, `Λ > 1`).
- Lean: `QSH.theorem_2_18_of_isLipschitzDomain`, for `d ≥ 2`, `Λ > 1` (the hypotheses of Theorem
  2.4, on which (2.68) rests) and a bounded Lipschitz domain `U ⊆ □_0` (the book: `U ⊆ B₁`; Theorem
  1.17 is stated for `U ⊆ □_0`), and `QSH.theorem_2_18`, the same for a bounded open convex
  `U ⊆ □_0`; both from `QSH.theorem_2_18_of_theorem_1_17`. `∃ β > 0, ∀ s ∈ (0, d), ∃ C > 0`, for every law satisfying
  (0.10)–(0.11) there is a random variable `X ≥ 0` with `OsBound P X 1 C` such that, for almost every
  coefficient field, every `ε ∈ (0, 1]`, `f ∈ W^{1,2+δ}(U)` and `u^ε, u` as in Theorem 1.17 with `ā`
  the homogenized matrix, (2.72) holds with `C ‖∇f‖²_{L̲^{2+δ}(U)} (ε^{β(d-s)} + X ε^s)` on the right.
  Departures: (i) `β` depends also on `U` (as in Theorem 1.17; the book: `β(δ, d, Λ)`); (ii) the
  estimate holds for almost every coefficient field: `X` is the sum over the scales `m` given by
  Lemma A.4 (`osBound_integral` for the counting measure on `ℕ`), which is finite almost surely, as in
  the book's proof; (iii) the norms are the normalized norms, as in Theorem 1.17, with values in
  `[0, ∞]`; (iv) `U ⊆ □_0` instead of `U ⊆ B₁` is equivalent up to constants: the scaling `x ↦ x/2`,
  `ε ↦ ε/2` maps a domain in `B₁` into `B_{1/2} ⊆ □_0`.
- Proof: the book's. Theorem 1.17, (1.57) and `E(m) ≤ (9/4) C(d, Λ)` (`coarseDeviation_le_structural`)
  give, for every `r ∈ (0, 1)`, the bound (2.73) by `‖∇f‖² (K₁ r^{β₁} + K₂ r^{-4-d} (3^{-2m} + E(m))^{1/2})`
  (`exists_dirichlet_bound`; the book has `r^{-6-d}`; squaring the factor `r^{-2-d/2}` of (1.59)
  gives `r^{-4-d}`, which is smaller for `r < 1`). (2.68) at `(s + d)/2`, the choice
  `r = 3^{-(m+1)α(d-s)/(4(4+d))}` and Lemma A.4 give the random variable (`exists_random_rate`), with
  `β = β₁ α / (4(4 + d))`.

- Status: departure from the printed proof, erratum E-1.62-delta0 (DEVIATIONS.md): `β(δ, U, d, Λ)` chosen after `U`
  (departure (i); the print `β(δ, d, Λ)`, p. 64, rests on (1.62) with `δ₀(d, Λ)`); otherwise the printed route.

## Section 3.1: Proposition 3.2 (`Ch03/Sec01/`)

- Lean: `QSH.proposition_3_2`, for `d ≥ 2` and `Λ > 1` (the hypotheses of Theorem 2.18, on which the
  proof rests; the book: `Λ ≥ 1`). `∃ α > 0, ∀ s ∈ (0, d), ∃ C > 0`, for every law satisfying
  (0.10)–(0.11) there is a random variable `X ≥ 1` with `OsBound P X s C`, (3.11), such that, for almost
  every coefficient field, every `R ≥ X` and every `u ∈ H¹(B_R)` with `a∇u` weakly divergence free in
  `B_R`, there is `ū ∈ H¹(B_{R/2})` with `ā∇ū` weakly divergence free in `B_{R/2}` and (3.13) in the
  normalized `L̲²` norms. Departures: (i) the book's `X_s` takes values in `[1, ∞]`; here `X` is real
  valued and the estimate holds for almost every coefficient field, as in Theorem 2.18, whose random
  variable is finite only almost surely; (ii) `Λ > 1`.
- Proof: the book's. (3.14) is `meyers_halfBall`: the book refers to Theorem C.1, which bounds
  `‖∇u‖_{L̲^{2+δ}(B_{r/2})}` by `‖∇u‖_{L̲²(B_r)}`; with the Caccioppoli inequality (Lemma C.2) it gives
  (3.14) on a smaller ball, and `B_{R/2}` is covered by the balls `B_{R/16}(c)` with centers on a grid
  of step `R/(16√d)`, on each of which Theorem C.1 (for the translated coefficient field,
  `interiorMeyers_center`) and Lemma C.2 on `B_{R/4}(c) ⊆ B_R` apply (`meyers_smallBall`). Theorem 2.18
  is applied on `B_{1/2} ⊆ □_0` to `x ↦ u(Rx)` with `ε = 1/R` and `(s + d)/2` in place of `s`
  (`harmonicApprox_of_bound`); the exponent `2 + δ` is the Meyers exponent reduced to at most `2 + 1/d`,
  so that `u ∈ L^{2+δ}(B_{R/2})` by the Sobolev inequality (Theorem B.9,
  `memLp_two_add_inv_of_h1_ball`); the homogenized solution with the boundary values of `u(R ·)` is
  given by the existence theorem of the elliptic regularity library (`exists_ballDirichlet`); the
  changes of variables are `rescale_h1_div`, `eLpMeanNormOn_comp_smul` and `eLpMeanNormOn_comp_add`.
  `X = max(X_{(s+d)/2}^{1/s}, 1)` and `α = min(β, 1)/4`, `β` the exponent of Theorem 2.18 for `B_{1/2}`.
  Theorem 2.18 is proved for bounded open convex `U ⊆ □_0`, which covers `B_{1/2}`, so this is
  Proposition 3.2 in full (for `Λ > 1`). `QSH.harmonicApproximation` (Ch03/Sec03) is the deterministic
  approximation on ellipsoids of the proof of Theorem 3.8, not Proposition 3.2.

## Chapter 11: Sections 11.1 and 11.2 (`Ch11/Sec01/`, `Ch11/Sec02/`)

- The set `Ω` of Section 11.1 is `QSH.Lagrangian d Λ K`: maps `L(p, x)` (gradient variable first),
  Borel measurable on `ℝᵈ × ℝᵈ`, with (11.8) for every `p` and almost every `x`, and (11.10) and
  (11.11) for every `p, p₁, p₂, x`. The book writes "measurable" here (and "Lebesgue measurable" in
  (0.6) and (10.2)); since `L(·, x)` is continuous, a Lebesgue measurable `L` agrees, for every `p`
  and almost every `x`, with a Borel one satisfying the same bounds. `D_p L` is `Lagrangian.flux`,
  the derivative of `L(·, x)`, which exists for every `x` by (11.10). The bound (11.8), and (11.4),
  is read `‖D_p L(p, ·)‖_{L^∞} ≤ K + Λ|p|`, with the factor `Λ` of (11.3), (11.7) and (11.11): with
  it, (11.4) holds for every linear equation `a(p, x) = a(x)p` satisfying (10.2), as the remark
  after (11.4) says, and the bound only restricts `|a(0, x)| ≤ K`. The constants `K` and `Λ` are
  real parameters; `Λ ≥ 1` follows from (11.10) when `d ≥ 1`, and the results that the book states
  for `K ∈ [1, ∞)` are stated for every `K`.
- `L(U)` (`Lagrangian.IsSolution`) is the set of weak solutions in `H¹_loc(U)` of
  `-∇·D_p L(∇w, ·) = 0`, tested against smooth compactly supported functions; `H¹_loc(U)` (`H1Loc`)
  asks for square integrability on every compact subset of `U`.
- Lemma 11.1 (`lemma_11_1`). The normalized `L²` norms are written as `|U|^{-1/2} ‖·‖_{L²(U)}` in
  `ℝ≥0∞`, so the right side is `∞` when `u - v` is not square integrable on `B_r`, and the
  inequality is then trivial. The constant depends on `d` and `Λ` only and is chosen before `K`, `L`
  and `r`.
- Lemma 11.2. The book fixes a bounded Lipschitz domain; the Lean statement is for bounded open convex
  nonempty sets, as Lemma 2.2, which include the cubes used in the rest of the chapter: the existence
  of the maximizer of (11.17) uses the Poincaré inequality on `U`. The pieces of the partition in
  (11.21) are open sets, not necessarily Lipschitz domains. The maximizer of (11.17) and the
  functions satisfying (11.23) are unique up to an additive constant (the book says "unique" for the
  first). In (11.23) the function `v` and the tests `w` range over `L(U) ∩ H¹(U)`, where the integrals
  are defined. (11.26) and (11.27) are stated as the differentiability of `μ(U, ·)` and `μ*(U, ·)`
  with the given gradients. The constant of (11.19) and (11.20) depends on `Λ` only (the proof
  gives `C = 4Λ³`) and is chosen before `d`.

## Chapter 11: Section 11.3 (`Ch11/Sec03/`)

- Definitions (`Ch11/Sec03/EffectiveLagrangian.lean`): `tau P n p` and `tauStar P n q` are `τₙ(p)`
  and `τₙ*(q)` of (11.42); `coarseLagrangian P U` is `L̄_U` of (11.32), the Legendre–Fenchel
  transform of `q ↦ E[μ*(U, q)]`, a real `⨆` of a family bounded above by (11.20);
  `effLagrangian P` is `L̄` of (11.39), the limit of `E[μ(□ₙ, p)]` (`limUnder`; the limit exists,
  `tendsto_integral_mu_effLagrangian`); `effLagrangianDual P` is `L̄*` of (11.40), a real `⨆`,
  finite by the quadratic bounds of `L̄` (`effLagrangian_quadratic_bounds`). Expectations are
  Bochner integrals over the law `P`; `μ(U, p)` and `μ*(U, q)` are measurable functions of the
  Lagrangian (`measurable_mu`, `measurable_muStar`). `D L̄_U` and `D L̄` are `gradient`, genuine
  derivatives (`differentiable_coarseLagrangian`, `differentiable_effLagrangian`).
- Common to the five results: `[NeZero d]` in place of the standing assumption `d ≥ 2`, which the
  proofs do not use; `K ≥ 1` is the hypothesis (11.4); there is no hypothesis on `Λ` (when
  `Λ < 1` the set `Ω` is empty and the statements hold trivially); the integrability of the random
  variables whose expectations are bounded is part of the conclusions. The constants are chosen
  before `K`, the law `P` and the slopes.
- Lemma 11.5 (`lemma_11_5`): for every choice of the maximizers `u(·, □_m, q)`; the slope `p` of
  the book's statement does not occur in (11.43). Lemma 11.6 (`lemma_11_6`): in (11.49) the
  maximizer is determined up to an additive constant only, so `u - p·x` is centered on `□_{n+1}`,
  as in Lemma 2.15; the factor `C 3^{2n}` multiplies the whole right side, as in (2.47) and
  (11.52). Lemma 11.7 (`lemma_11_7`): (11.51) with the same reading.
- Proposition 11.8 (`proposition_11_8`): the proof is the book's. Along the way, `D L̄_n(p)`
  converges to `D L̄(p)` (`tendsto_gradient_coarseLagrangian_triadicCube`), `L̄_n` converges to `L̄`
  and `L̄` is differentiable (`differentiable_effLagrangian`). Exercise 11.9, (11.61), is
  `tendsto_integral_muStar_effLagrangianDual`.
- Theorem 11.4 (`theorem_11_4`): `X ≤ A + O₁(θ)` is `OsBound P (X - A) 1 θ`, as in Theorem 2.4, so
  the measurability of the suprema is part of the conclusion; the suprema are real `⨆` over
  `B_M = originBall d M` of bounded families. In Step 2 the book applies Lemma A.7
  (`osBound_triadicCube_sub_two_integral`) to `μ(·, p)`, whose bound carries the factor `2` on the
  expectation; since `E[μ(□ₙ, p)]` tends to `L̄(p)` and not to `0`, the factor `2` does not give
  (11.41). The proof here uses Lemma A.7 with the factor `1 + δ` in place of `2`,
  `ρ(□_{n+m+1}) ≤ (1 + δ) E[ρ(□ₙ)] + O₁(K / (δ 3^{md}))` for `δ ∈ (0, 1]`
  (`osBound_triadicCube_sub_one_add_mul_integral`, from `exp x ≤ 1 + (1 + δ) x` on `[0, δ]`),
  applied to `μ(·, p) + K²/2 ≥ 0` and to `μ*(·, q)` (`osBound_mu_triadicCube_sub_le`), with
  `δ = 3^{-γn}`. The suprema over `B_M` are bounded on a grid of step `(K + M) ℓ` with the
  Lipschitz bounds of `μ`, `μ*`, `L̄` and `L̄*` in the slope (`Lagrangian.abs_mu_sub_mu_le`,
  `Lagrangian.abs_muStar_sub_muStar_le`, `osBound_iSup_originBall_sub_of_lipschitz`), giving
  `exists_osBound_iSup_abs_mu_muStar_sub`; the scales `n₀ = ⌊εn⌋`, `m = n - 1 - n₀` and
  `δ = ℓ = 3^{-γn}` give (11.41) with `α = min(α₀/(2d), 1/(4(d+1)))`.

## Chapter 11: Section 11.4 (`Ch11/Sec04/`)

- Definitions: `effFlux P` is `D L̄`, the `gradient` of `effLagrangian P`, and `holderSeminorm` is
  the Hölder seminorm of Theorem 11.10 (`Ch11/Sec04/EffectiveFlux.lean`). In the proof of Lemma
  11.11, `muDeviation P R U L` is `sup_{q ∈ B_R} |μ(U, q) - L̄(q)|` and `muScaleDeviation P R m n L`
  is its average over the subcubes `z + □ₙ ⊆ □_m` plus its value on `□_m`
  (`Ch11/Sec04/ScaleDeviation.lean`).
- Lemma 11.11 (`lemma_11_11`): the minimizers `v(·, □_m, p)`, `p ∈ B_M`, are given as families
  `v, g` with `L.IsMinimizer □_m p (v L p) (g L p)` for every `L` and every `p ∈ B_M`, as the
  maximizers of `lemma_11_5`; `H⁻¹` is read `Ĥ⁻¹` (`vectorHatNegativeSobolevNorm`, the sum over
  the components). The large parenthesis of (11.70) follows `sup_{p ∈ B_M}`, so the supremum is
  that of the sum of the two norms. The left side is a supremum in `ℝ≥0∞`; the conclusion states
  that it is finite and that its real value satisfies (11.70) as an `OsBound`, so measurability
  is part of the conclusion. `[NeZero d]` replaces `d ≥ 2`; there is no hypothesis on `Λ`.
- Proof of Lemma 11.11: the multiscale Poincaré inequality bounds the left side by
  `C (K+M) 3^{-m} + C ∑_{n<m} 3^{n-m} (√Aₙ + ηₙ + (K+M) √Aₙ / ηₙ)` for every choice of
  `ηₙ ∈ (0, K+M]`, with `Aₙ = muScaleDeviation P (2(K+M)) m n L` (`exists_deviationSup_le_sum`).
  Theorem 11.4 and (2.65) give, with `ηₙ = (K+M) 3^{-nγ}` and `γ = α(d-s)/8`, the bound
  `C (K+M) 3^{-nγ} + O₁(C (K+M) 3^{-nσ})` on the term of the scale `n`, for some `σ > s`
  (`exists_muScaleDeviation_bound`). The book sums these bounds over all the scales by Lemma A.4;
  when `s > 1` the scales `n` close to `0` then give only `O₁(C (K+M) 3^{-m})`. The proof here
  bounds the scales `n < θm` deterministically, for some `θ(s, d, α) ∈ (0, 1)`, and sums the
  `O₁` bounds over the scales `n ≥ θm` (`exists_osBound_sum_scales`). The exponent of (11.70)
  is then `α/8`, where `α ≤ 1/(4d)` is the exponent of Theorem 11.4.
- Lemma 11.12, (11.74) (`lemma_11_12_meyers`): an `L̄`-minimizer in `U` is a weak solution of
  `-∇·D L̄(∇u) = 0` in `U` (`HasWeakDivergence U (effFlux P ∘ g) 0`, with `g` the weak gradient
  of `u ∈ f + H¹₀(U)`); the `L^{2+δ}` norms are normalized (`PDE.eLpMeanNormOn`), which is
  immaterial since `U` is fixed before the constants; `δ₀` and `C` depend on `U, d, Λ` only and
  are chosen before `K` and `P`. The proof writes `b(ξ) = D L̄(ξ) - D L̄(0)` as `½ A(ξ) ξ` with the
  symmetric matrix `A = linearizationMatrix` (`Ch11/Sec04/LinearizationMatrix.lean`), which
  satisfies `I ≤ A ≤ (2Λ₀ + 1)² I`, `Λ₀ = max(Λ², 1)`, by the quadratic bounds of `L̄`. Then
  `u` solves the linear equation with the coefficient field `A(∇u(x))`, and Theorem C.7 gives
  (11.74) for `δ > 0` and Lemma C.8 for `δ = 0`.
- Lemma 11.12 (`lemma_11_12`, module `Ch11/Sec04/Lemma1112.lean`): the first conjunct is
  `lemma_11_12_meyers`. In (11.75), `∇u` is an almost everywhere class and `[∇u]_{C^{0,β}}` a
  pointwise seminorm (`holderSeminorm`), so the statement asserts a representative `g'` of the weak
  gradient on `B_{R/2}`; `L^∞` is the essential supremum of the Euclidean norm
  (`PDE.eLpMeanNormOn _ ⊤`), and the infimum over the affine functions is a real `⨅` over
  `(q, c) ∈ ℝᵈ × ℝ`; `β ≤ 1` is not asserted. The book mollifies `L̄`; the proof here uses the
  difference quotients of `u` instead. For `h ∈ ℝᵈ`, `w = u(· + h) - u` solves `∇·(a ∇w) = 0` with
  the symmetric coefficient field `a = linearizationMatrix` of `∇w` and
  `D L̄(∇u(· + h)) - D L̄(∇u)`, `I ≤ a ≤ (2Λ₀ + 1)² I`
  (`exists_coefficientField_weakDivergence_sub_comp_add`). The De Giorgi–Nash–Moser estimate of the
  `elliptic_regularity` dependency (`exists_ball_holder`), applied to `(w - t q_k)/t` with
  `h = t e_k`, and the bound of `‖w - h·q‖_{L²}` by `|h| ‖∇u - q‖_{L²}`
  (`integral_sq_sub_comp_add_le`) give uniform Hölder bounds for the difference quotients; they pass
  to the weak limit `∂_k u` (`tendsto_setIntegral_differenceQuotient_mul`,
  `exists_holder_of_tendsto_integral`), which gives the local estimate on `B_ρ(x₀)` in terms of
  `‖∇u - q‖_{L̲²(B_{4ρ}(x₀))}` (`exists_ball_gradient_holder`). The Caccioppoli inequality for
  monotone fluxes (`caccioppoli_of_monotoneFlux_ball`) bounds the latter by
  `(C/R) ‖u - (q·x + c)‖_{L̲²(B_R)}`; the local representatives glue on `B_{R/2}`
  (`exists_holder_of_local`, `exists_gradient_holder_of_local`), and the representatives obtained
  for the different `(q, c)` are continuous and agree almost everywhere, hence agree on `B_{R/2}`.
- Theorem 11.10 (`theorem_11_10`, module `Ch11/Sec04/Theorem1110.lean`): `U ⊆ □_0` is a Lipschitz
  domain (`IsLipschitzDomain`). The book prints `α(δ, d, Λ)`, but its proof (Step 3, the term
  `(3^{-m})^{δ/(2+δ)}` after the reduction `δ ≤ δ₀(U)`) gives `α(δ ∧ δ₀(U), d, Λ)` with `δ₀(U)`
  the Meyers exponent of `U`, so `α` is chosen after `U` and before `s`, as `β` in
  `theorem_2_18`. The `H⁻¹(U)` norms are the normalized `Ĥ⁻¹(U)` norms (dual of `H¹(U)`), which
  dominate the `H⁻¹(U)` norms; the vector norm is the sum of the component norms; the `L̲^{2+δ}`
  norm of `∇f` is normalized. The random variable `X_s` is real valued, nonnegative and chosen
  before `ε, f, u^ε, u`, and the estimate holds for almost every `L`. `1 < Λ` is not assumed.
- Proof of Theorem 11.10: for `ε` not small the left side is at most `C (K + M)` by the Meyers
  estimates and the growth of the fluxes (`exists_twoScale_apriori_le`). Otherwise fix `m` with
  `ε ∈ [3^{-m}, 3^{1-m}]` and the mesoscales of (11.76) as `m - k = ⌈θ (d - s) m⌉ + 6`,
  `m - ℓ = ⌈θ² (d - s) m⌉`, `r = 3^{-(m-ℓ)}` (the shift by `6` of the book's choice gives
  `4 · 3^k ε ≤ r`). The two-scale expansion uses unit-scale minimizers
  of `μ(3^k n + □_{k+2}, p)` rescaled to the scale `ε`, cutoffs `θₙ` subordinate to the boxes of
  half-width `3^k ε` with `Σ θₙ = η_r` (`exists_patchCutoffs`), and the slopes `pₙ = ∇u(3^k ε n)`
  of a Hölder representative of `∇u` (`exists_interior_gradient_bound`, from (11.75)). The
  deterministic core (`exists_twoScale_core_le`, Steps 4–8) bounds both `Ĥ⁻¹(U)` norms by five
  error terms: the correctors (Lemma 1.13), the Hölder term, the overlap of neighbouring patches
  (11.90) (`IsMinimizer.setIntegral_box_euclideanSq_sub_le`, by comparison with the cell
  minimizers), the patch fluxes and the boundary layer (11.93), where the slopes are bounded by
  `|∇u|` plus the Hölder increment; `exists_fixedScale_le` collects them at a fixed scale. The
  random quantities `E₁(m), E₂(m), E₃(m)` enter as plain sums over the patches
  (`exists_osBound_patchError`), the square root of `E₁` is removed by the inequality
  `√(ab) ≤ (a + b)/2`, and `X_s` is the supremum of the positive parts in (11.82), bounded in
  `O_1` by Lemma A.4 (`exists_osBound_scaleExcess`).

## Chapter 11: Section 11.5 (`Ch11/Sec05/`)

- Proposition 11.14 (`proposition_11_14`, module `Ch11/Sec05/Proposition1114.lean`): `α(d, Λ)` is
  chosen before `s`; the scale of (11.101) is read `C (K^{1/s} + M^{1/s})`. The random variable
  `X_s` is real valued with values in `[1, ∞)` and the estimate holds for almost every `L`; the
  solution `ū` of the homogenized equation is given with its weak gradient (`H1` on `B_{R/2}` and
  `HasWeakDivergence (effFlux P ∘ gbar) = 0`). `1 < Λ` is not assumed.
- Proof of Proposition 11.14: the Meyers estimate (11.79) on the half ball
  (`meyers_halfBall_flux`) comes from the linearization of the equation
  (`Lagrangian.exists_linearization`), the interior Meyers estimate with a bounded datum on small
  balls (`meyers_smallBall_datum`) and a covering of `B_{R/2}` by small balls
  (`exists_eLpMeanNormOn_halfBall_le_of_smallBalls`). Theorem 11.10 is applied on `B_{1/2}`
  (`isLipschitzDomain_ball`) with `ε = R⁻¹`, at the exponent `(s + d)/2` and with `M` replaced by
  `max C 1 (K + M)`; the function `y ↦ R⁻¹ u(R y)` and its gradient are rescaled by
  `H1.comp_smul_left` and `HasWeakDivergence.comp_smul_left`, and the homogenized Dirichlet problem
  is solved by the direct method (`Lagrangian.exists_dirichlet_solution`) for the Lagrangian
  `L̄ - L̄(0)` (`exists_lagrangian_effFlux`). The `L̲²` norm of `u - ū` is bounded by the `Ĥ⁻¹` norm
  of the gradients (`exists_scalarRms_le_vectorHat_of_H01`), and the result is rescaled back
  (`exists_nonlinear_harmonicApprox_of_bound`). The book's `X_s = X_{(s+d)/2}^{1/s} ∨ 1` is
  `max (X^{1/s}) 2`, so that `R ≥ X_s` gives `ε ≤ 1/2`.
- The decay estimate (11.106) for solutions of the homogenized equation
  (`exists_affine_decay_effFlux`, module `Ch11/Sec05/EffectiveAffineDecay.lean`) follows from
  (11.75) and the Poincaré inequality on balls; it is used in the proof of Theorem 11.13.
- Theorem 11.13 (`theorem_11_13`, module `Ch11/Sec05/Theorem1113.lean`): the scale of (11.98) is
  read `C (K^{1/s} + M^{1/s})`; `X_s` is real valued with values in `[1, ∞)`, the estimate holds
  for almost every `L` and `r` ranges over `[X_s, R/2]` (the Caccioppoli step uses `B_{2r}`).
  `1 < Λ` is not assumed.
- Proof of Theorem 11.13: the decay (11.106) and Proposition 11.14 give the improvement of the
  affine flatness from `B_t` to `B_{θt}` by `½` up to `C t^{-α(d-s)} (K + H (M + K))`
  (`exists_affineFlatness_improvement`); the induction (11.105) on the scales `θ^j R` keeps the
  oscillations below `H (M + K)` (`exists_oscillation_le_of_flatness_improvement`, with the slopes
  of the affine approximations measured on the unit ball), and the Meyers estimate on `B_{2r}` gives
  `‖∇u‖_{L̲²(B_r)} ≤ C (M + K)` (`exists_gradient_bound_of_harmonicApprox`). The book's induction
  bounds the gradient by `C (M + K)` with the level `M` fixed before `X_s`, while (11.100) has the
  oscillation `o = R⁻¹ ‖u - (u)_{B_R}‖_{L̲²(B_R)} ≤ M` in place of `M`. The stated form is obtained
  by applying the argument at the dyadic levels `K 2^i`, `K 2^i ≤ 2 max (M, K)`, and taking for
  `X_s` the maximum of the corresponding random variables: their scales decrease geometrically,
  so the maximum is `O_s(C (K^{1/s} + M^{1/s}))` uniformly in the number of levels
  (`osBound_sup'_range_geometric`); for a solution of oscillation `o` the first level
  `K 2^i ≥ o` is at most `2 (o + K)`.

## Section 5.2: Exercise 5.20 and the projection `P_ā` on smooth tests (`Ch05/Sec02/VectorWhiteNoiseMajorant.lean`, `Ch05/Sec02/ConstantCoefficientGreenSteps.lean`, `Ch05/Sec02/ConstantCoefficientGreen.lean`)

- **Exercise 5.20, (5.44).** `QSH.WhiteNoise.SmoothUnitBallVectorWhiteNoiseMajorant` is the vector form of the smooth-test
  statement of (5.20) proved for Proposition 5.14, with `n = d` components (the case used in Proposition 5.21; the book
  allows every `n`). For every `α > d/2` there is `C(d, α)` such that for every nonnegative symmetric `Q` there is a joint law
  of a sample `W = (W₁, …, W_d)` and a real `X` with: `W(f) = Σᵢ Wᵢ(fᵢ)` centred Gaussian of variance `∫ f·Qf` for every
  smooth compactly supported `f` (`IsVectorWhiteNoiseLaw`); `X ≤ O₂(θ)` for every `θ > C|Q|^{1/2}`, with `|Q|` the Frobenius
  norm (`matrixSize`), equivalent to the operator norm up to a factor `C(d)`; and, on one event, `|W(f)| ≤ X` for every smooth
  `f` with each `tsupport fᵢ` in the Euclidean unit ball and `Σᵢ ‖fᵢ‖_{W^{α,1}} ≤ 1`. The construction is `W = B Z` with
  `Q = B Bᵀ` and `Z` made of `d` independent copies of the scalar law of Proposition 5.14 (`smoothUnitBallVectorWhiteNoiseMajorant`).
  `IsVectorWhiteNoiseLaw.map_vecPairing` gives clause 3 of Definition 5.5 on smooth tests; the extension to `L²` tests is not
  done here.
- **(5.11), (5.45)–(5.47).** For `0 < d`, `ā` symmetric with (5.46), and `f` smooth with compact support,
  `u = constantCoefficientPotential ā f` (the convolution of `f` with the gradient of the fundamental solution of `∇·ā∇`) is
  smooth, solves `∇·ā∇u = ∇·f`, has `∇u ∈ L²`, and `∇u` is the Helmholtz projection in the sense of
  `WhiteNoise.IsHelmholtzProjection` (`isHelmholtzProjection_gradient_constantCoefficientPotential`). The projection is unique
  almost everywhere among `L²` gradient fields (`ae_eq_of_isHelmholtzProjection`), and (5.47) is proved in squared form,
  `∫|∇u|² ≤ ∫|f|²` (`integral_euclideanSq_gradient_constantCoefficientPotential_le`). The book's `P_ā` acts on `L²`; here it is
  constructed on smooth compactly supported fields; the extension to `L²` (by density, from (5.47)) is not done here. The decay
  `|u(x)| ≤ C|x|^{1-d}‖f‖₁`, `|∇u(x)| ≤ C|x|^{-d}‖f‖₁`, `|∇²u(x)| ≤ C|x|^{-d-1}‖f‖₁` for `|x| ≥ 2R` (`supp f ⊆ B_R`), with an extra
  factor `R|x|^{-1}` in the first two when `∫ f = 0`, `C = C(d, ā)`, is the form used in (5.140).
- **(5.140)** (`Ch05/Sec05/HelmholtzDecay.lean`). Status: departure from the printed proof, erratum T32a-5.140 (citation): the printed proof
  cites Lemma 5.27 (a random-variable criterion) for the decay; the Lean uses the Green dipole decay with zero mean from the
  two library lemmas named in the docstring.
- **(5.144)-(5.145), "the arguments exposed above also apply to F_m"** (`Ch05/Sec05/Theorem532HeatPart.lean`, the Helmholtz
  section of `Theorem532Solenoidal.lean`, `theorem_5_32_eq_5_143_helmholtz`, `Theorem532Law.lean`). Status: filled gap
  (p. 240, 'elementary to verify'): the arguments for `F_m = F − Φ_m∫F`,
  verified by linearity: the compactly supported part by the `C_c^∞` chain, the heat-kernel part by Theorem 4.1-type bounds.
  The zero-mean steps ((5.139), (5.140), step 6, (5.143)) are applied to `F_m` as a whole, for fields with Gaussian tails
  (`HasGaussianTail`). Only the linear link (5.137) ⇐ (5.138) is split: `F` by `tendstoInMeasure_correctorFluctuation_sub_smoothed`,
  `Φ_m v` by `tendstoInMeasure_correctorFluctuation_sub_smoothed_heatKernel` (Theorem 4.1 at every centre, Lemma A.4, the heat
  semigroup); together `tendstoInMeasure_correctorFluctuation_sub_smoothed_meanPart`.
- **Theorem 5.32 for `F ∈ C_c^∞`, (5.144)-(5.145)** (`theorem_5_32_testFunctions_of_lemma_5_35`,
  `Ch05/Sec05/Theorem532NonzeroMean.lean`): the statement of `theorem_5_32_testFunctions` from Lemma 5.35
  (hypothesis `Lemma535Statement`). The printed route: the zero-mean argument applied to `F_m = F − Φ_{m+1}∫F`
  (`theorem_5_32_testFunctions_gaussianTail_of_lemma_5_35`), `Y_m → Y` (`P_ā F_m − P_ā F = P_ā(−Φ_m∫F)` a.e., (5.47),
  the white noise continuous in `L²` in probability), (5.145), [26, Thm 3.2] (`tendstoInDistribution_of_approx`).

## Section 5.5: Lemma 5.35 (`Ch05/Sec05/Lemma535*.lean`)

- **Step 1, the definition of `b_r(z)`** (p. 236, Definition 5.23, (5.62); `Ch05/Sec05/Lemma535Steps.lean`):
  `coarsenedFluctuation` is the left side of (5.128). (5.62) with `p = e_j`, `p' = e`, summed against `F`
  (`dot_coarsenedCoefficient_mulVec_eq_sum`), on the event of (4.12), from `dot_coarsenedCoefficient_mulVec`.
- **Step 2, centring** (`coarsenedFluctuation_eq`, `coarsenedMean`, `tendsto_coarsenedMean`). Status: filled gap
  (p. 236, "immediate"): the left side of (5.128) is `Σ_j ½(X_j⁺ − X_j⁻) + m_r` with `X_j^±` the left sides of (5.77) at
  `(F_j, e_j ± e, āe_j)`; `m_r → 0` for `η > 1/2` by Theorem 4.6 (ii) (`uniformExpectationJ1_holds`) and the symmetry of `ā`
  (`homogenizedJ1_add_sub_sub`).
- **Step 4, the limit** (Section 5.5, the definition of `V(·, e)` before (5.126); `Ch05/Sec05/Lemma535Limit.lean`):
  `Σ_j ½(W(F_j ⊗ c(e_j + e, āe_j)) − W(F_j ⊗ c(e_j − e, āe_j))) = W(L_e F)` almost surely
  (`whiteNoise_correctorNoiseMap_ae`), from `L_e F = Σ_j ½(F_j ⊗ c⁺_j − F_j ⊗ c⁻_j)` in `L²`
  (`correctorNoiseMap_compLp_eq_sum`) and the linearity of the white noise.
- **Step 3, Theorem 5.26 and Remark 5.4** (`lemma_5_35`, `Ch05/Sec05/Lemma535.lean`):
  `theorem_5_26` for the given observations jointly with `(F_{j,l}, e_l ± e_j, āe_l)` (`ObsIndex535`), the continuous
  linear map `obsMap535` (continuous mapping theorem), and Slutsky's lemma (`tendstoInDistribution_of_tendstoInMeasure_sub`)
  for the difference `(0, 0, m_r)`, which tends to `0` (steps 1-2); the limit by step 4. `η'` is that of `theorem_5_26`. The
  measurability of the left side of (5.128) at every `r` is `aemeasurable_coarsenedFluctuation` (the version of `b_ρ`).
- **Theorem 5.32 for `F ∈ C_c^∞`, unconditional**: `lemma535Statement_holds` (the hypothesis `Lemma535Statement` of
  `theorem_5_32_testFunctions_of_lemma_5_35`, by `lemma_5_35`), and `theorem_5_32_testFunctions` (`Ch05/Sec05/Lemma535.lean`).

## Section 5.5: Theorem 5.32 in `H^{-γ}_loc` (`Ch05/Sec05/Theorem532Ball.lean`, `Ch05/Sec05/Theorem532Smoothing.lean`, `Ch05/Sec05/Theorem532Nets.lean`, `Ch05/Sec05/Theorem532Tight.lean`, `Ch05/Sec05/Theorem532Compact.lean`, `Ch05/Sec05/Theorem532Statement.lean`, `Ch05/Sec05/Theorem532Metric.lean`, `Ch05/Sec05/Theorem532Borel.lean`)

- `theorem_5_32` proves `Theorem532Printed` (pp. 236, 238–239).
  For each `γ > d/2` choose a noninteger order strictly between `d/2` and `γ`
  with fractional part different from `1/2`. The estimate (4.126) then applies.
  The interpolation estimate and finite nets of Sobolev tests give compactness
  on each ball and tightness in the local topology. The route for (5.136)
  on `B_R` is recorded in DEVIATIONS.md (row 'Theorem 5.32, (5.136) on B_R'). The remark E-Wloc-half
  leaves the range of `γ` unchanged.
- `Theorem532Versions.lean` constructs measurable versions of the rescaled field.
  `Theorem532GFFVersion.lean` builds the limit on the given probability space
  by the law of Proposition 5.21 and equality of Gaussian covariances on finite
  test lists. The sign of the gradient is negative. Countably many separating
  test projections determine the joint law, so convergence on finite lists
  identifies every subsequential limit, including both families of observations.
  At `Λ = 1` the covariance vanishes and the same projections identify all
  valid versions with zero almost surely.
- **Theorem 5.32, form (a), the statement** (`Theorem532HMinusLocAt`, `Theorem532Printed`, `Theorem532ProvedRange`,
  `Ch05/Sec05/Theorem532Statement.lean`): the statement (p. 236),
  on the norm (B.4) of `AppB/DefinitionB4.lean` (`negSobolevBallNorm`, `Ch05/Sec05/Theorem532Ball.lean`).
  `Theorem532Printed` is every `γ > d/2`; `Theorem532ProvedRange` is the narrowing `γ > ⌊d/2⌋ + 1` reached with an
  integer `γ′` ("by Theorem 4.21", p. 238, read as Theorem 4.24).
- **Readings R2, R3, R4 of `H^{-γ}_loc`** (pp. 236, 496; R2: the radii `B_{n+1}`; R3: the metric
  `∑ₙ 2^{-n} min(1, ‖u − v‖_{H^{−γ}(B_{n+1})})`; R4: the Borel σ-algebras of `HMinusLoc` and of the joint space
  `T32JointSpace`). H^{−γ}_loc is read with the radii n + 1 (R2). The R2 norms dominate ‖φu‖_{H^{−γ}(ℝ^d)} for
  φ ∈ C_c^∞(B_n), so convergence in R2 implies convergence in the print's second definition (p. 496) for every
  γ. For γ ∈ ℕ (and, citing McLean Thm 3.33, θ ≠ 1/2) R2 also equals the first definition; at γ ∈ ℕ + 1/2 the first
  definition is a different space (log-cutoff example). The reading's metric properties are proved in
  `Ch05/Sec05/Theorem532Metric.lean`: pseudometric, generated topology = metric topology (`hMinusLoc_topology_eq`), and
  for γ ⩾ 0 separation, T2 (`hMinusLoc_t2Space`) and completeness (`hMinusLoc_completeSpace`), and
  (`Ch05/Sec05/Theorem532Borel.lean`) second countability (`hMinusLoc_secondCountableTopology`), Borel = σ(pairings with
  countably many test fields) (`exists_hMinusLoc_borel_eq_iSup_comap`), and the Borel σ-algebra of the joint space = the
  product σ-algebra (`t32JointSpace_measurableSpace_eq`, reading R4); for γ ⩾ 0, d ⩾ 1. These
  are the proof obligations of readings R3 and R4, not filled gaps.
- **(5.136) on `B_R`** (`correctorFluctuation_negSobolevBall`, `Ch05/Sec05/Theorem532Ball.lean`). Status: route
  deviation (DEVIATIONS.md row 'Theorem 5.32, (5.136) on B_R'; no print error): the print passes from B₁ to bounded sets by translation
  invariance (p. 238); here (5.136) is applied at radius rR and B_R is moved to B₁ by the B.4 scaling law. (5.136) at
  radius rR is Theorem 4.24 at ε = 1/(rR); the scaling law is `negativeSobolevNormOnFun_scaling`
  (`AppB/DefinitionB4Scaling.lean`). The bound carries the growth
  R^m that the compact sets K_M of the tightness step use.
- **Theorem 5.32, the compact embedding `H^{−m}_loc → H^{−γ}_loc`, `γ > m`** (`heatSmoothing_pairing`,
  `Ch05/Sec05/Theorem532Smoothing.lean`; `pairing_heatCutoff_eq`, `heatCutoffPairing_finiteNet`,
  `negSobolevBall_totallyBounded`, `Ch05/Sec05/Theorem532Nets.lean`; `negSobolevBallNorm_anti`,
  `Ch05/Sec05/Theorem532Tight.lean`; `hMinusLoc_isCompact_closure`, `Ch05/Sec05/Theorem532Compact.lean`): Filled gap: the
  print uses the compactness of H^{−γ′}_loc → H^{−γ}_loc (p. 238) without proof or citation; standard argument,
  reconstructed: heat smoothing with a cutoff and (B.4) duality; at the fractional order, the heat
  rate from the ℝ^d Gagliardo seminorm, the zero extension from B_R at order s = (γ − m)/4 < 1/4 (the library
  fractional Hardy inequality on B₁, `fractionalSeminorm_rpow_le_of_test_of_lt_one`, moved to B_R by the B.4 scaling
  laws), and the lowering [f]_{s,B_R} ⩽ C(R, s, θ)[f]_{θ,B_R}; then Arzelà–Ascoli: the pairings
  x ↦ ⟨u, (χΦ_{x,ρ})eᵢ⟩, |x| ⩽ R, are bounded and equicontinuous uniformly on the H^{−m}(B_{R+1}) ball, hence finite
  nets, with ⟨u, χ(Φ_ρ ∗ G)⟩ = ∫ Σᵢ Gᵢ(x)⟨u, (χΦ_{x,ρ})eᵢ⟩ dx (by Riemann sums on aℤ^d, in W^{m,2}(B_{R+1})); so a set
  bounded in H^{−m}(B_{R+1}) is totally bounded in H^{−γ}(B_R); then (`hMinusLoc_isCompact_closure`) total
  boundedness for the metric of reading R3 by these nets on B_{n+1}, n ⩽ N, and the tail 2^{−N}, and compact closure by
  completeness (`hMinusLoc_completeSpace`); no deviation row. The continuity part of the embedding,
  ‖u‖_{H^{−γ}(B_R)} ⩽ ‖u‖_{H^{−m}(B_R)} for m ⩽ γ (`negSobolevBallNorm_anti`), is a step of the same gap.
- **Theorem 5.32, tightness in `H^{−γ}_loc`** (`rescaledCorrector_outside`, `osBound_chebyshev`,
  `Ch05/Sec05/Theorem532Tight.lean`; `rescaledCorrectorField_tight`, `Ch05/Sec05/Theorem532Compact.lean`): Filled gap:
  the print deduces tightness in H^{−γ}_loc from the B₁ tail (p. 238) without naming the compact sets; here
  K_M = {‖u‖_{H^{−m}(B_{n+1})} ⩽ M2^n(n+1)^m ∀n} and the union bound over n; the bounds on B_{n+1} are (5.136) on B_R
  by the departure from the printed proof of the row 'Theorem 5.32, (5.136) on B_R'. The Chebyshev step
  (`osBound_chebyshev`) is the printed one, in the exponential form of the tail of Lemma A.1 (p. 456).
  Here m = ⌊d/2⌋ + 1 is the printed γ′ ∈ (d/2, γ) taken as an integer, and M = C(1+|e|)/ε; the bound is
  uniform in r > 2.
- **Erratum E-Wloc-half** (p. 496, the remark on the two definitions of W^{α,p}_loc; minor; no DEVIATIONS row). p. 496: the two
  definitions of W^{−α,p}_loc agree except at α − ⌊α⌋ = 1/p (shown for p = 2, half-integer α); the book uses the second
  (multiplier) form; Lean reads H^{−γ}_loc with integer radii, which implies the second. The example (a log
  cutoff, k = 0, near one boundary point of B_r): g_n = 0 for dist ⩽ n^{−2}, g_n = log(n² dist)/log n for
  n^{−2} ⩽ dist ⩽ n^{−1}, g_n = 1 beyond; its H^{1/2} seminorm is ≲ (log n)^{−1/2}, so ‖g_n‖_{H^{1/2}(B_r)} stays
  bounded, while the Hardy term ∫_{B_r} g_n² dist^{−1} ⩾ log n − C → ∞ is dominated by ‖g_n‖²_{H^{1/2}(B_R)}; Hahn–Banach
  and successive extensions then give a distribution u with ‖u‖_{B_n} < ∞ for every integer n and ‖u‖_{B_r} = ∞.

## Proposition 5.21, Step 1, (5.54) (`Ch05/Sec02/Proposition521Increment.lean`)

- Proposition 5.21 Step 1: difference of form; erratum E-5.21-mesh (mesh misprint). (5.54) (p. 212) is
  `exists_abs_cutoffGradientField_cutoffHeat_sub_le`, with the `C^N` norm, `N = ⌊α⌋ + 2`, in place of `W^{d,1}`
  (the bound `‖χ₄P_ā h‖_{W^{α,1}} ≤ C‖h‖_{W^{d,1}}` needs `L^p`
  Calderón-Zygmund theory, not in the library): `|W(χ₄P_ā(χ[Φ(t,·−y) − Φ(t,·−x)]e_j))| ≤ C X t^{−(d+N+1)/2}|x − y|`; the mesh
  is then `t^M ℤ^d`, `M = ⌈(d+N+1)/2⌉`. The printed mesh `t^{−d}ℤ^d` (p. 212) is read `t^d ℤ^d` (erratum E-5.21-mesh).
- Filled gap: the majorant `X` on the closed Euclidean ball `B̄₈ ⊇ supp χ₄` ("by Proposition 5.14") is a hypothesis of the
  lemma (`|W(f)| ≤ X‖f‖_{W^{α,1}}` for tests supported in `B̄₈`); its passage from the unit-ball majorant of Exercise 5.20 is
  in `Ch05/Sec02/Proposition521Majorant.lean` (`exists_vecWhiteNoise_closedBall_eight_majorant`). The constant depends on `d`, `α` and `ā`; uniformity in `ā` (E-5.21-U, Step 5) is proved by comparison in
  `Ch05/Sec02/Proposition521.lean` (`IsGradientGFFLaw.exists_majorant`, `smoothUnitBallGradientGFFMajorant`).
- Deterministic pieces: `exists_fractionalSeminorm_le_of_lipschitz`, `exists_smoothSobolevOneNorm_le` (the `W^{α,1}` norm by
  the `C^{⌊α⌋+1}` norm on a fixed ball), `exists_abs_heatKernelDeriv_le`, `exists_abs_foldr_cutoffHeat_sub_le` (the `C^N`
  increment of `χΦ(t, · − x)` in `x`).

## Proposition 5.21, Step 1, the mesh (`Ch05/Sec02/Proposition521Mesh.lean`)

- Proposition 5.21 Step 1, first display after (5.54) (p. 212): `exists_abs_cutoffGradientField_cutoffHeat_le_mesh`,
  the supremum over `ℝ^d` by the supremum over the mesh `t^M ℤ^d` plus `C X` (erratum E-5.21-mesh, in the `C^N` form).
- Proposition 5.21 Step 1, second display (pp. 212–213, "arguing as in Step 2.a of Proposition 5.14 using (5.53)"):
  `exists_osBound_iSup_mesh`, the maximum over `t^M ℤ^d` is `O₂(K t^{−d/4} log^{1/2}(1 + t^{−1}))` and finite almost
  surely, by the union bound over the mesh with the Gaussian factor of (5.53) and `summable_spatialGaussian_and_tsum_le`.

## Proposition 5.21, Step 1, the majorant `X` (`Ch05/Sec02/Proposition521Majorant.lean`)

- Proposition 5.21 Step 1, "where the random variable X satisfies, by Proposition 5.14, X ≤ O₂(C)" (p. 212):
  `exists_vecWhiteNoise_closedBall_eight_majorant`, one joint law of a vector white noise `W` of covariance `Q` and
  `X ≤ O₂(θ)` for every `θ > C|Q|^{1/2}`, with `|W(g)| ≤ X ‖g‖_{W^{α,1}}` on one event for every vector test `g`
  supported in the closed Euclidean ball `B̄₈` (the hypothesis of (5.54) and of the mesh step). The library's
  Proposition 5.14 is for the unit ball; its construction is run with `cellBox R` (`exists_whiteNoise_normBall_majorant`)
  and mixed as in Exercise 5.20 (`exists_vecWhiteNoise_normBall_majorant`). The bound `X ‖g‖` comes from the bound on
  `‖g‖ ≤ 1` by homogeneity and finiteness of the test norm (`smoothSobolevOneNorm_smul`, `smoothSobolevOneNorm_ne_top`).
- Proposition 5.21 Steps 1-2, the majorants `X` of (5.54) and `X(z)` of (5.55) on one probability space (pp. 212–213, both "by Proposition 5.14"): `exists_vecWhiteNoise_step_majorants` (`Ch05/Sec02/Proposition521CellMajorant.lean`),
  one joint law of `W` and a family `X(β, z)`, `X(β, z) ≤ O₂(θ)` for `θ > C(β)|Q|^{1/2}` (uniform in `z`), with, for each
  `β > d/2` on one event, `|W(g)| ≤ X(β, 0) ‖g‖_{W^{β,1}}` for `g` supported in `B̄₈` and `|W(g)| ≤ X(β, z) ‖g‖_{W^{β,1}}` for
  `g` supported in the cell `z + (−1, 1)^d` (the hypotheses of the mesh step at `β = α` and of `annulus_majorant` at
  `β = d`). The construction of 5.14 is run on the balls `{‖y − z‖ ≤ R}` with the shifted cell majorants
  (`exists_whiteNoise_cell_majorants`), mixed as in Exercise 5.20 (`exists_vecWhiteNoise_cell_majorants`).
- Proposition 5.21 Step 3, "By Green's representation formula, for each k ∈ ℕ ... |∇^k(u_{x,t} − u_{y,t})(z)| ≤
  C|z|^{−(d+k)} ‖χ[Φ(t, · − x) − Φ(t, · − y)]‖_{L¹}" (p. 214): `exists_abs_foldr_constantCoefficientPotential_le`
  (`Ch05/Sec02/Proposition521Green.lean`), `|∂^l u(x)| ≤ C|x|^{1−d−|l|} ‖f‖₁` for `|x| ≥ 2R`, every list `l` of directions
  (with `|l| = k + 1` for `∇^k ∇u`), by Green's representation at every order
  (`foldr_coordinateDerivative_constantCoefficientPotential_eq`); the library had the orders `≤ 2`.
- Proposition 5.21 Step 3, "Combining this with (5.55)" (p. 214): `exists_vecSmoothSobolevOneNorm_annulus_le`
  (`Ch05/Sec02/Proposition521Step3.lean`), for a vector test `F` supported in `B̄₂` and `r ≥ 4`, the test
  `(χ_{2r} − χ_r) P_ā F` is supported in `{‖z‖ ≤ 4r}` and `‖(χ_{2r} − χ_r) P_ā F‖_{W^{d,1}} ≤ C ‖F‖₁` with `C(d, ā)`
  independent of `r`: the derivatives of order `m` are `≤ C r^{−d−m} ‖F‖₁` (`exists_abs_foldr_annulusGradient_le`, the
  Green bounds with `‖∇^m χ_r‖ ≤ C r^{−m}`, `exists_norm_iteratedFDeriv_euclideanCutoff_le`), and the integral-order norm
  is bounded with the volume `(8r)^d` explicit (`smoothSobolevOneNorm_natCast_le_of_foldr_le`).
- Proposition 5.21 Step 3, the first display after the Green bounds (p. 214): `annulusGradientField`
  (`∇_{2r} − ∇_r = W((χ_{2r} − χ_r) P_ā ·)`), `exists_abs_annulusGradientField_le` (with (5.55):
  `|W((χ_{2r} − χ_r) P_ā G)| ≤ C Y ‖G‖₁` for `G` supported in `B̄₂`) and `exists_abs_annulusGradientField_cutoffHeat_le_mesh`
  (the value at `x` by the maximum over the mesh `t r^{−d/2} ℤ^d` plus `C Y r^{−d/2}`; Filled gap:
  the printed mesh `tℤ^d` of (5.57) is refined to `t r^{−d/2} ℤ^d`), with the
  printed `L¹` increment `‖χ[Φ(t, · − y) − Φ(t, · − x)]‖₁ ≤ C t^{−1/2}|x − y|`
  (`exists_integral_euclideanNorm_cutoffHeatVecTest_sub_le`, from `‖∂ₖΦ(t)‖₁ = C t^{−1/2}` and the fundamental theorem
  of calculus on the segment, `exists_integral_abs_euclideanHeatKernel_sub_le`).
- Proposition 5.21 Step 1, "By Propositions B.13 and D.1, it suffices to show" (p. 212), and the same words in
  Step 3 (p. 214): `exists_abs_map_cutoffTest_le_heatTimeIntegral` (`Ch05/Sec02/Proposition521HeatDuality.lean`),
  for a continuous linear functional `L` on the tests and `f` supported in `{‖z‖ ≤ R}`,
  `|L(χ f)| ≤ C (∫_0^1 t^{α/2−1} sup_x |L(χΦ(t, · − x))| dt + sup_x |L(χΦ(1, · − x))|) ‖f‖_{W^{α,1}}`, `C = C(d, α)`.
  Filled gap: (5.52) ⟹ (5.50) "by Propositions B.13 and D.1" (p. 212): the first inequality of (D.2) at p = ∞,
  applied to the heat mollification of G₄ through the endpoint lemma of Proposition 5.14, ε → 0; the boundary term t = 1
  is bounded by (5.53). The proof: `u_ε(x) =
  L(χΦ(ε, · − x))` is in `L²`; the interchange `map_eq_integral_of_apply_eq_integral` with the test weight `f` and with the
  Gaussian weight `Φ(s, y − ·)` (semigroup) gives `∫ u_ε f = L(χ(Φ(ε) ∗ f))` and `Φ(s) ∗ u_t = u_{t+s}`; the endpoint lemma
  `abs_integral_mul_le_heatTimeIntegral_of_norm_le`; then `ε → 0` through the finitely many derivative norms bounding `L`
  on `𝓓_{B̄₂}` and `|Φ(ε) ∗ φ − φ| ≤ ε sup|Δφ|` (the heat equation). No DEVIATIONS row.
  Step 1, (5.52) ⟹ (5.50), and Step 3, (5.56) ⟹ (5.51): the print cites B.13, which does not cover this case.
  Our route: the first inequality of (D.2) at p = ∞ through the endpoint lemma
  `abs_integral_mul_le_heatTimeIntegral_of_norm_le`. It needs no embedding W^{α,1}(ℝ^d) → W^{α',p'}(ℝ^d).
- Proposition 5.21 Step 3, the maximum over the mesh (p. 214): `exists_osBound_iSup_annulus_mesh`
  (`Ch05/Sec02/Proposition521Step3Mesh.lean`): over the mesh `t r^{−d/2} ℤ^d` the maximum of
  `|W((χ_{2r} − χ_r) P_ā(χΦ(t, · − z) e_j))|` is `O₂(C r^{−d/2} (log(1 + t^{−1}) + log r)^{1/2})`. "As before" is the union
  bound of Step 1, written once for a variance scale `τ` (`exists_osBound_iSup_mesh_of_tail`); the variance is
  `≤ C r^{−d} ‖χΦ(t, · − z)‖₁² ≤ C r^{−d} e^{−(|z|−2)₊²/(4t)}` (`exists_integral_sq_annulus_le`, from the Green bound
  `|∇u(z)| ≤ C|z|^{−d}‖F‖₁` on the annulus; `integral_euclideanNorm_cutoffHeatVecTest_le`). The `log r` in the level is
  the count `δ^{−d} = t^{−d} r^{d²/2}` of the mesh; it is the `log^{1/2} r` of (5.51).
- Proposition 5.21 Steps 1 and 3, the `O₂` bounds of the time integrals (5.52) and (5.56) (Lemma A.4): the integrand must
  be jointly measurable in `(t, ω)`. `continuous_cutoffHeatK_exp` (`Ch05/Sec02/Proposition521HeatMeasurability.lean`): the
  tests `χΦ(e^s, · − x)` are continuous in `(s, x)` in `𝓓_{B̄₂}` (a jointly smooth family with supports in a fixed compact,
  `continuous_testDerivBCF_of_contDiff`); hence `(s, ω) ↦ L_ω(χΦ(e^s, · − c(s)))` is measurable
  (`measurable_map_cutoffHeatTest_exp`, Carathéodory), for `L_ω = ∇₄(· e_j)` and `∇_{2r} − ∇_r`
  (`cutoffGradientFieldCLM`, `annulusGradientFieldCLM`). `exists_osBound_timeIntegral_of_majorant`
  (`Ch05/Sec02/Proposition521RandomFactor.lean`): Lemma A.4 (`osBound_integral`) for `∫_0^1 t^{β−1} I(t) dt` with a pathwise
  majorant `I(t) ≤ S(t) + Z` (mesh maximum plus majorant), valid where the mesh maximum is finite; that event has full
  measure for each `t`, hence for a.e. `t` almost surely (Fubini, `Measure.ae_ae_comm`).
- Proposition 5.21 Step 1, (5.52) and (5.50) as random bounds (pp. 212–213):
  `exists_osBound_cutoffGradientField_heatTimeIntegral` (`Ch05/Sec02/Proposition521Step1Bound.lean`): the random factor
  `∫_0^1 t^{α/2−1} sup_x |G₄(χΦ(t, · − x) e_j)| dt + sup_x |G₄(χΦ(1, · − x) e_j)|` is `≤ R ≤ O₂(C(1 + θ_X))`, from the mesh
  display after (5.54), the mesh maximum `O₂(C t^{−d/4} log^{1/2}(1 + t^{−1}))` and the majorant `X ≤ O₂(θ_X)` of (5.54);
  `α > d/2` makes `t^{α/2−1−d/4} log^{1/2}(1 + t^{−1})` integrable (`integrableOn_rpow_mul_sqrt_log`). The boundary term
  `t = 1` is the same estimate at `t = 1`. `exists_osBound_cutoffGradientField_dual` is (5.50): almost surely
  `|G₄(f e_j)| ≤ R ‖f‖_{W^{α,1}}` for every test `f` with bounded support (the dual norm on tests).
- Proposition 5.21 Step 3, (5.56) and (5.51) as random bounds (pp. 213–214):
  `exists_osBound_annulusGradientField_heatTimeIntegral` (`Ch05/Sec02/Proposition521Step3Bound.lean`): for `r ≥ 4` the random
  factor of `(G_{2r} − G_r)(· e_j)` is `≤ R ≤ O₂(C r^{−d/2}(log^{1/2} r + θ_Y))`, from the mesh display after the Green bounds,
  the mesh maximum `O₂(C r^{−d/2}(log(1 + t^{−1}) + log r)^{1/2})` and the majorant `Y ≤ O₂(θ_Y)` of (5.55); with
  `θ_Y = C log^{1/2} r` (`annulus_majorant`) this is the printed `O₂(C r^{−d/2} log^{1/2} r)`. `exists_osBound_annulusGradientField_dual`
  is (5.51), for every test with bounded support at once almost surely.
- Proposition 5.21, the reduction to (5.50) and (5.51) (p. 212), filled gap (the limit `r → ∞` is not written):
  `exists_osBound_dyadicSeries` (`Ch05/Sec02/Proposition521Limit.lean`): along `r_k = 4 · 2^k` the series majorant
  `M = Σ_j (R_4^j + Σ_k R_{r_k}^j) ≤ O₂(C(1 + θ_X + C₀))` (Lemma A.4 on `ℕ`, `osBound_tsum_nat_of_summable_scale`; the scales
  `r_k^{−d/2} log^{1/2} r_k` are summable); `exists_tendsto_cutoffGradientField_dyadicRadius`: almost surely `G_{r_k}(f e_j)`
  converges for every test `f`, with `|G_{r_k}(f e_j)|` and the limit `≤ M ‖f‖_{W^{α,1}}`.
- Proposition 5.21, the translation-invariance remark (the law of `W` is invariant under translations): `Ch05/Sec02/Proposition521Translate.lean`,
  `translateNoiseCLM` (`f ↦ f(· + p)` on tests), `shiftSample` (`g ↦ W(g(· − p))`), `isVectorWhiteNoiseLaw_map_shiftSample`
  (`∫ f · Q f` is translation invariant) and `smoothSobolevOneNorm_translateNoiseTest` (the `W^{α,1}` norm is translation invariant).
- Proposition 5.21, the majorants at every center (translation-invariance remark): `Ch05/Sec02/Proposition521Center.lean`,
  `exists_vecWhiteNoise_center_majorants` (Proposition 5.14 on `{‖y − c‖ ≤ 9}`, `c ∈ ℤ^d`), `shiftSample_step_majorants` (Steps 1-2
  hypotheses for `W(·(· − p))`, `‖p − c‖ ≤ 1`) and `exists_osBound_dyadicSeries_center` (the series majorant of (5.50)-(5.51) at every `p`).
- Proposition 5.21, the limit field as a random distribution (filled gap: the gluing over centers): `Ch05/Sec02/Proposition521Sample.lean`,
  `gridCenter` (`p_z = z/(d+1)`), `gridPieceCLM` (`ψ f(· + p_z)`), `gridLimit` (`lim_k ∇_{r_k}` at `p_z`) and
  `exists_measurable_gradientSample` (a measurable vector sample `S_j(f) = Σ_z gridLimit`, with `M_z ≤ O₂(C)`).
- (5.9)-(5.11), `P_ā` on `L²(ℝ^d; ℝ^d)` (filled gap: the Helmholtz-Hodge decomposition recalled from (0.37), in the homogeneous
  form of the Definition 5.8 entry above): `Ch05/Sec02/HelmholtzL2.lean`, `exists_isHelmholtzProjection_of_memLp` (existence for every
  `f ∈ L²` and (5.47) `∫ |P_ā f|² ≤ ∫ |f|²`, by density from `C_c^∞`, the potential by Poincaré on balls), `isHelmholtzProjection_sub`,
  `isHelmholtzProjection_smul` (linearity; uniqueness is `ae_eq_of_isHelmholtzProjection`).
- Proposition 5.21, (5.49) and (5.45) on smooth tests: `Ch05/Sec02/Proposition521Law.lean`, `exists_isGradientGFFLaw` (for `|Q| ≤ 1`,
  the law of the sample is `IsGradientGFFLaw ā Q`: each `∇Ψ(f)` is centred Gaussian of variance `∫ P_ā f · Q P_ā f`; almost surely
  `∇Ψ(f) = lim_k W(T_k)`, `T_k = Σ_z τ_{p_z}(χ_{r_k} P_ā(ψ f(· + p_z)))`, and `T_k → P_ā f` in `L²` since `P_ā` commutes with
  translations, `isHelmholtzProjection_comp_add_right`, and `Σ_z ψ(· − p_z) = 1`); `IsGradientGFFLaw.ae_forall_eq_zero_of_div` ((5.45),
  the `pot`, on one event). Filled gap: the print argues (5.45) only for `∇Ψ_r`; for the limit field, `P_ā f = 0` gives
  variance `0` for each divergence-free test, and a countable dense family of these tests gives one event.
- Definition 5.8 for the limit field: `Ch05/Sec02/Proposition521GFF.lean`, `gffLimit F` (`W(F) = lim_n ∇Ψ(φ_n)`, `‖φ_n − F‖₂ ≤ 2^{-n}`,
  almost surely and in `L²(P)`, `IsGradientGFFLaw.tendsto_gffLimit`), `IsGradientGFFLaw.gffLimit_smul_add` (linear almost surely),
  `IsGradientGFFLaw.map_gffLimit` (centred Gaussian of variance `∫ P_ā F · Q P_ā F`), `IsGradientGFFLaw.gffLimit_ae_eq` (agrees with
  `∇Ψ(f)` on smooth tests); `IsGradientGFFLaw.memLp_and_integral_sq_le` (`E[∇Ψ(f)²] ≤ |Q| ∫ |f|²`, by (5.47)).
- **Proposition 5.21 on all balls.** `WhiteNoise.gradientGFFSobolevOneTests`
  gives a single law for the potential distribution and evaluation on compactly
  supported `W^{α,1}` tests, with the covariance from the Helmholtz projection.
  The transfer uses equality of finite-dimensional laws of smooth evaluations.
  Evaluations on Sobolev tests follow by approximation, with the bound for
  each ball on one event. The construction includes positive semidefinite
  covariance matrices of arbitrary size.
- **Proposition 5.21, (5.48)**: `Ch05/Sec02/Proposition521.lean`, `smoothUnitBallGradientGFFMajorant`
  (`SmoothUnitBallGradientGFFMajorant`). `P` is the law of `(∇Ψ, X)`: `∇Ψ` the sample of (5.49) for every
  `Q ≥ 0` (`exists_isGradientGFFLaw_of_posSemidef`, `|Q| > 1` by scaling, `IsGradientGFFLaw.map_smul`), `W = gffLimit`. Departure
  from the printed proof (erratum E-5.21-U): `X = sup_k |∇Ψ(E_k)|` along a countable dense family of the unit ball of `W^{α,1}` (tests supported
  in `B₁`), and `X ≤ O₂(θ)` for `θ > C₀(|I|^{1/2} + 1)|Q|^{1/2}`, `C₀` that of Exercise 5.20, uniform in `ā`: the covariance of
  `(∇Ψ(E_k))_{k<n}` (`IsGradientGFFLaw.map_toLp_vecPairing`) is at most that of a white noise of covariance `|Q| I` by (5.47)
  (`integral_dot_mulVec_gradient_le`), then `lintegral_exp_sq_le_of_covariance_le` (`IsGradientGFFLaw.lintegral_exp_sq_iSup_le`)
  and `exists_osBound_majorant_of_forall_lintegral_le` (`IsGradientGFFLaw.exists_majorant`).

## Lemma 3.17 (`Ch03/Sec04/Lemma317.lean`)

- Lemma 3.17, (3.88) and (3.86): as printed (`lemma_3_17_oscillation_gradient`, Ch03/Sec04/Lemma317OscillationGradient.lean, helpers in Lemma317PrintedSteps.lean). (3.88) from Theorem 3.8 (i)₁ with δ = α(d−s) ∧ ½ ((3.44), `theorem_3_8_i_one_exponent`), applied to ℓ_e + φ_e − (φ_e)_{B_r} ∈ A₁; the slope of the approximating p is e by the sublinearity of φ_e (difference of form: the Lean corrector is not defined through the bijection of Lemma 3.16, `slope_eq_of_approx`). The scale of (i)₁ is enlarged by the deterministic (2A+1)^{2/δ}, and β = α/2 ∧ 1/(4d). (3.86) by Caccioppoli on ℓ_e + φ_e ∈ A₁ (`caccioppoli_rms`). The external high-contrast bounds (`exists_corrector_bounds_highContrast`) are not used for Lemma 3.17.
- Status: printed route; difference of form F-3.17.
- Lemma 3.17 for every corrector (pp. 100–101; `Ch03/Sec04/Lemma317AllCorrectors.lean`): `exists_corrector_bounds`, the oscillation term of (3.85) and (3.86) for every `φ : Corrector P e`
  above one scale `X` chosen before `e` and `φ`, is proved from `lemma_3_17` with one `S` fixed by
  `homogenizationDataExists` before the scale (so `X` does not depend on `S`; `Measurable X` is the first field of
  `OsBound`). The passage from `S.linearize.corrector e` to `φ` is the uniqueness of Lemma 3.16 (p. 99):
  `Corrector.ae_eq_add_const_printed`, by (i)₀ of Theorem 3.8 (`IsSlopeCorrected.ae_eq_add_const`); the oscillation
  does not see the constant (`ballOscillation_eq_of_ae_eq_add_const`). `exists_translated_corrector_bounds` and the
  (3.85)-(3.86) inputs of its consumers (among them Theorem 8.20) are therefore printed, with no edit of their own.
  The high-contrast proof `exists_corrector_bounds_highContrast` serves
  the construction in `FluxCorrectorExistence.lean`. The printed
  construction uses `ae_heatFormulaHypotheses_representativeFlux_printed` and
  `nonempty_fluxCorrector_printed`. The separate Gaussian integrability argument in
  `Ch04/Sec01/J1HeatGram.lean` needs no flux corrector. Almost surely each corrected
  affine coordinate belongs to `HarmonicA1` by sublinearity. Apply the Gaussian energy
  estimate for that class from `Lemma414Gradient.lean`.
- `Corrector.ae_grad_eq` (`Ch06/Sec01/CorrectorGradAeEq.lean`): proved by the
  uniqueness of Lemma 3.16 (p. 99): for `1 < Λ` through `Corrector.ae_eq_add_const_printed`; for `Λ = 1`
  both gradients vanish (`Corrector.ae_grad_eq_zero_of_unit_ellipticity`) and no Lemma 3.16 is needed. It
  does not use the high-contrast route.
- The pairing radius `exists_corrector_flux_pairing_radius` (`Ch06/Sec01/CorrectorFluxPairingRadius.lean`; filled
  gap, the book prints no pairing radius): proved from `lemma_3_17` at `s = 1`. The pairing bound is the third term of (3.85), `‖a(e + ∇φ_e) − ā e‖_{Ĥ⁻¹(B_r)}`, read through the duality
  (0.31) (p. xxxiv; `hasScalePairingBound_of_hatNegativeSobolevNorm_le`); the Gaussian moments come from (3.86);
  one `S` from `homogenizationDataExists`, and both pass to every corrector by `Corrector.ae_eq_add_const_printed`.
  The radius is `O_1` instead of `O_d`, in this lemma and in the two non-book helpers
  `exists_fluxCorrector_gradient_component_ball_bound` and `exists_fluxCorrector_gradient_component_bound`: the
  printed scales are `X_s ≤ O_s(C)` for `s ∈ (0, d)` only (Theorem 3.8, Lemma 3.17; pp. 83, 100), and
  the book statements, among them `exists_fluxCorrector_gradient_ball_tail` and `lemma_6_1`, keep their printed form.
- `lemma_3_17` and `lemma_3_17_of_one_le` supply (i)₁ of Theorem 3.8 and (3.13) of
  Proposition 3.2 on the scale of (3.85) and (3.86). The first-order argument takes
  the maximum of the scales from `lemma_3_17_first_order_common_scale` and Proposition 3.2.
  For the full wording on p. 100, `lemma_3_17_all_orders_of_one_le` takes the
  maximum of that scale and the one from `theorem_3_8_full_of_one_le`. The bound
  follows from `osBound_max`. On the intersection of the two events, the outer
  and inner radii in (iii) above the maximum also lie above the regularity scale.
  Thus (3.40)–(3.42) hold for every order on the same event as (3.13) and
  (3.85)–(3.87). The constants in (3.85)–(3.87) precede the choice of `s`,
  the law and the homogenization data. Both endpoint results include `Λ = 1`.
- (3.85) is the sum of the four norms (the oscillation as `‖φ_e - (φ_e)_{B_r}‖_{L̲²(B_r)}`; the vector `Ĥ⁻¹` norm is the sum over
  components, equivalent to the book's up to `C(d)`); (3.87) is a random variable `Y ≥ sup_e ‖∇φ_e‖_{L̲²(B₁)}` with
  `Y ≤ O_{2+ε}(D)`. `β, C, ε, D` depend on `(d, Λ)` only; the prefactor `A` of (i)₁ depends on `s`, as in `theorem_3_8_i_one`.
- `X_s` is chosen after the corrector package `S : HomogenizationData P` (the correctors are those of
  `S.linearize`, `φ_e = Σᵢ eᵢ φ_{eᵢ}`); the (i)₁ and (3.13) clauses do not involve `S`, and corrector gradients are a.s. unique.

- **Remark 3.19, (3.94)** (`remark_3_19`, module `Ch03/Sec04/Remark319.lean`): for `d ≥ 2`, `Λ > 1`, there are
  `β(d, Λ) > 0`, `C(d, Λ)` such that for every `s ∈ (0, d)` one scale `X_s ≥ 1`, `X_s ≤ O_s(C_s)`, carries both the `L²`
  bound of (3.85) and `‖φ_e − (φ_e)_{B_r}‖_{L^∞(B_r)} ≤ C r^{1−β(d−s)}` for `|e| = 1`, `r ≥ X_s`, almost surely
  (essential supremum; Euclidean balls). `β, C` are chosen before `s`, which is stronger than the printed `β(s, d, Λ)`.
  Route: the printed one: (3.95) by the De Giorgi–Nash estimate (3.2) (`exists_ball_holder`) for `w = ℓ_e + φ_e − (φ_e)_{B_{4r}}`,
  the triangle inequality and (3.85), then the interpolation (3.96) of Exercise 3.20, proved pointwise (a filled gap).
  Status: proved.

## Section 3.4: Lemma 3.22 (`Ch03/Sec04/Lemma322.lean`)

- **Lemma 3.22** (`QSH.lemma_3_22`, Ch03/Sec04/Lemma322.lean): partial form (ψ smooth; the printed class W^{k,p'}_loc: `lemma_3_22_sobolev`, below), with the
  integral of f ψ(·/r) assumed to exist. Follows the printed proof: the decomposition (3.105) by the cutoffs η_m − η_{m-1}, each
  term m = 0, 1, ≥ 2 paired against f and bounded by (3.104) and ‖η₀‖_{W^{k,∞}}, then the sum over m written as the integral over
  t ∈ [2^m, 2^{m+1}). The shell B₂∖B₁ (t = 1) is a filled gap (limit t ↓ 1 of (3.104)). Departure from the printed
  proof (erratum E-3.22-C): the constant is C(d, k, β), not the printed C(d).
  Status: partial form; printed route.
- **Lemma 3.22 in the printed class** (`QSH.Lemma322SobolevStatement`, Ch03/Sec04/Lemma322SobolevStatement.lean):
  ψ ∈ W^{k,p'}_loc(ℝ^d) as `IsWkpLoc univ p' k ψ g` (Definition B.2, list-indexed weak
  derivatives), the norms of (3.104) as `wkpNormRescaled`. Difference with the print: the added hypothesis f ∈ L^p_loc (not
  printed; a reading of the unprinted class of f, so that the Lebesgue pairing is the pairing of (B.4) extended to the
  compactly supported W^{k,p'} pieces ψ(η_m − η_{m−1}), Remark B.5, p. 467); forced by the Lebesgue pairing.
  Constant C(d, k, β) (erratum E-3.22-C). The density step of the pairing (mollification, Young,
  convergence of the pairing; Ch03/Sec04/Lemma322Sobolev.lean) is a filled gap (pp. 104, 467).
  Proof (`QSH.lemma_3_22_sobolev`, Ch03/Sec04/Lemma322SobolevProof.lean): the printed proof, as `lemma_3_22`, whose
  assembly it shares (`Lemma322.ofReal_abs_integral_le_of_pieces`: the decomposition (3.105) and the sum over m as the
  integral over t ∈ [2^m, 2^{m+1}), also the body of `lemma_3_22`); each piece ψ(η_m − η_{m−1}) is paired with f on
  B_{2^m r} by the filled gap above (`ofReal_abs_integral_piece_le`) and bounded by (3.104) and ‖η₀‖_{W^{k,∞}} through
  the dilation of the weak derivatives (`IsWkpLoc.comp_smul`, `wkpNormRescaled_scaledFamily`) and the Leibniz rule
  (`IsWkpLoc.isWkp_mul`, `wkpNormRescaled_leibnizFamily_le`). The shell B₂∖B₁ (t = 1) is a filled gap (limit t ↓ 1 of
  (3.104), `wkpNormRescaled_shell_one_le`, as in `lemma_3_22`). Departure from the printed proof (erratum E-3.22-C):
  constant C(d, k, β).
  Status: proved.

## Section 8.6: Theorem 8.20, Steps 1-2 (`Ch08/Sec06/Theorem820Pointwise.lean`, `Ch08/Sec06/Theorem820FirstTerm.lean`)

- **(8.90), Step 1** (`QSH.theorem_8_20_L2_of_scale`): deterministic form, in the style of Lemmas 8.22-8.25; Lemmas 8.22 and
  8.25 are hypotheses (`lemma_8_22_statement`, `lemma_8_25_statement`), Lemma 8.23 is `lemma_8_23`. The book's split parameter `θ`
  is `κ = θ/(2(d + 2))` (`theorem820SplitExponent`; the print's `δ(2 + d)⁻¹(d − σ)` with its `δ(d − σ)` read as `θ/2`), `θ` being the corrector exponent; the exponent of (8.90) is `κ/2`. Printed route:
  `s = t^{1−κ}`, the decomposition into `v`, `P − Q`, `w`, `H − P̄` (with `−v`: `w = H − Q − v` by (8.85)), Lemmas 8.23, 8.22,
  8.25 (`ε = ½`) and (3.94). Filled gaps: the bound of `H − P̄` from (8.82) at the time `t` with the absorption of
  `1 + |x − y|/√t`; the times `t^κ < 3` (Lemma 8.22 needs `t ⩾ 3s`) by (8.47).
  Departure from the printed proof (erratum 8.20-s): the hypothesis `X² ⩽ t^{1−κ}` replaces `√t ⩾ Y_σ(y)`, whose printed
  implication fails for `Y_σ = X^{1+θ}`; with the corrected `Y_σ = X^{1/(1−θ)}` it holds (DEVIATIONS.md, 8.20-s).
- **(8.70), Step 2, term 1** (`QSH.theorem_8_20_first_term_of_scale`): departure from the printed proof (erratum 8.20-x): (8.91) at the
  times `(T, τ) = (t − τ, τ)` with the pairing swapped; term 1 `∫ P(τ, x, z)(P − P̄)(T, z, y) dz` as the printed first integral
  (Hölder with (8.90) at `(T, y)`), the second factor by (8.47) (filled gap: its `L²` norm, the print's "Observe that").
- **(8.70), Step 2, term 2** (`QSH.theorem_8_20_second_term`, `Ch08/Sec06/Theorem820SecondTerm.lean`): term 2
  `∫ (P(τ, x, z) − P̄(τ, x − z)) P̄(T, z − y) dz` for `τ ⩽ ρ₀T`, bounded by `C (τ/T)^{1/2} gaussianDecay α T (x − y)`.
  Mass `1` of both kernels ((E.4), `integral_homogenizedHeatKernel`) subtracts `P̄(T, x − y)`; the increment of
  `P̄(T, · − y)` by the mean value theorem and `√T|∂_kP̄| ⩽ C gaussianDecay`, with the change of centre of the envelope
  (`gaussianDecay_shift_le`); the first moment at the scale `√τ`.
- **(8.70), Step 2, assembly** (`Ch08/Sec06/Theorem820Assembly.lean`):
  - `QSH.theorem_8_20_abs_sub_le_of_scale`: `|P − P̄| ⩽ C t^{−κ/(2(d + 2))} gaussianDecay α t (x − y)` for `X² ⩽ t^{1−κ}`,
    with `τ = t^{1−2η}`, `η = κ/(2(d + 2))` (the balanced value), `T = t − τ`, by the semigroup property of `P` and of `P̄`
    (`integral_homogenizedHeatKernel_mul`). Filled gaps: term 1 at the time `T < t` is applied with the corrector
    exponent `θ/2` (the hypotheses are monotone in `θ` above `X ⩾ 1`: `CorrectorOscillationAbove.mono` and its
    companions), so that `X² ⩽ t^{1−κ}` gives `X² ⩽ T^{1−κ/2}` once `t^{κ/2} ⩾ 2`; the times below a threshold `t₀` by
    (8.47) and the Gaussian bound of `P̄`.
  - `QSH.theorem_8_20_H_sub_le`: `|H − P̄| ⩽ C t^{−θ/2} gaussianDecay α t (x − y)` at every `x`, by (8.82) at the time
    `t` (pp. 341–342). Filled gap: (8.82) holds almost everywhere, and at every point for continuous correctors
    (`le_of_ae_le_of_continuous`); the statement of Theorem 8.20 assumes continuous correctors almost surely.
  - `QSH.theorem_8_20_pointwise_of_scale`: (8.70), `|H − P| + |P − P̄| ⩽ C t^{−κ/(2(d + 2))} gaussianDecay α t (x − y)`, by
    `|H − P| ⩽ |H − P̄| + |P − P̄|` (pp. 342–343); the exponent `δ(d − σ)` of the statement is `κ/(2(d + 2))`.
  - The three modules take (E.8) (`GreenGradientEnergyBound`, constant `CE α'`) as a hypothesis, as
    `lemma_8_22_statement` does.
- **(8.70) above `Y_σ`, one realization** (`Ch08/Sec06/Theorem820Instantiation.lean`,
  `QSH.theorem820PointwiseAbove_of_scale`): the input `Theorem820PointwiseAbove` of `theorem_8_20_of_inputs`
  from `theorem_8_20_pointwise_of_scale`, with `X = latticeSupScale (Yl a)` (Remark 8.14) as the scale of
  (3.94), (3.85), (6.8) at every `y` and of (8.52) (`Xf = X`). `√t ⩾ X^p` gives `X² ⩽ t^{1/p} ⩽ t^{1−κ}` for
  `p(1 − κ) ⩾ 1` (erratum 8.20-s; `exists_theorem820Power`: `p = 1/(1 − κ)` for
  `κ ⩽ (d − σ)/(2d)`), and the rate `t^{−κ/(2(d + 2))} ⩽ t^{−δ(d−σ)}` for `δ(d − σ) ⩽ κ/(2(d + 2))`. Filled gap: the heat
  average at every `t > 0`, below the scale from `Φ(t, ·) ⩽ (t/s)^{−d/2} Φ(s, ·)` for `t ⩽ s`
  (`hasHeatAverage_of_le`).
- **Theorem 8.20 from Lemmas 8.22, 8.25 and named inputs** (same module, `QSH.theorem820Inputs_of_lemmas`,
  `QSH.theorem_8_20_of_lemmas_and_inputs`): `Theorem820Inputs`, hence `theorem_8_20_statement` by
  `theorem_8_20_of_inputs`. Constants: `δ = β/(4(d + 2)²)` before `σ` (the print's "after shrinking δ", p. 342),
  `θ = β(d − σ)`, `κ = θ/(2(d + 2)) ⩽ (d − σ)/(2d)`, `p = 1/(1 − κ)`. Named inputs, as hypotheses:
  `Theorem820ScaleInputs` (the lattice family of the minimal scales, pp. 322–323, with (3.94), (3.85), (6.8) at
  every centre, (8.52) and (E.8) almost surely, `Theorem820ScaleAt`) and `Theorem820GradientInput` ((8.71), Step 3).
  (3.94) at every centre, (8.52) (Theorem 8.15 needs `IsParabolicGreenRegular`, not a hypothesis of
  Theorem 8.20) and (E.8) do not follow from the hypotheses of `theorem_8_20_statement` in the library. Almost surely:
  the lattice supremum is finite (Remark 8.14) and the correctors are continuous (a hypothesis of the statement).
  `Theorem820ScaleAt` asks the `CorrectorData` to agree with the correctors of `S` at the unit slopes only (the
  potentials of a `CorrectorData` are linear in the slope, those of `S` need not be off the unit slopes).
- **(3.85), (6.13) and the `CorrectorData` from the library** (`Ch08/Sec06/Theorem820CorrectorScale.lean`):
  `QSH.ae_exists_correctorData_of_fluxCorrectors` (the construction of `Ch06/Sec02/Bridge.lean` with the given `S`
  and given flux correctors `T`: potentials of `S` at `e_k`, flux correctors the skew representatives of `T k`);
  `QSH.exists_lattice_correctorL2Above` ((3.85) at every `y` above the lattice scale, from
  `exists_translated_corrector_bounds` at the lattice point `v` nearest to `y`, radius `2r`, `|y − v| ⩽ d ⩽ r`, the
  mean as the best constant, `|B_{2r}| = 2^d|B_r|`); `QSH.exists_lattice_fluxCorrectorL2Above` ((6.13) likewise, from
  (6.13) at the origin by the printed route of Proposition 6.2, `exists_fluxCorrector_oscillation_rate` with `H := S` and the rate `proposition_3_21_printed_rate_forall`, for the flux correctors `S.linearizedFluxCorrector (fun i => (T i).skew) (unitVector k)` (potential `(T k).skew.potential`), carried to `v` by
  `FluxCorrector.ae_potential_add_latticeShift`; the scale at `v` is `X ∘ translate v`, stationarity);
  `QSH.theorem820ScaleInputs_of_named`: `Theorem820ScaleInputs` from `Theorem820NamedScaleInputs` ((3.94), (8.52),
  (E.8) only), the three lattice families combined by their maximum, the exponent `β(d − σ)` with
  `β = β₀ ∧ β₁/4 ∧ β₂/4 ∧ 1/d` (`d − s = (d − σ)/4` at `s = ((σ + d)/2 + d)/2`);
  `QSH.theorem_8_20_of_lemmas_and_named_inputs`. Inputs: (3.85) comes from `exists_translated_corrector_bounds`, printed from Lemma 3.17
  (`exists_corrector_bounds`, `Ch03/Sec04/Lemma317AllCorrectors.lean`); (6.13) by the printed route of
  Proposition 6.2 (`exists_fluxCorrector_oscillation_rate`).
  For the construction by
  `nonempty_fluxCorrector_printed`, see the entry for Lemma 3.17 above.
- **(3.94) from (3.85), Remark 3.19** (`Ch08/Sec06/Theorem820CorrectorOscillation.lean`,
  `QSH.exists_correctorOscillationAbove_of_correctorL2Above`): for one coefficient field, (3.85) at `y` above `X ⩾ 1`
  with exponent `θ` gives (3.94) at `y` above `X` with exponent `γθ`, `γ = β/(β + d)`, `β` the De Giorgi–Nash exponent
  of `exists_ball_holder` (the book's (3.2), "after shrinking the exponent", p. 102). The De Giorgi–Nash
  estimate in `B_{4r}(y)` for `w − e·y − (φ_e)_{B_{4r}}`, `w = e·x + φ_e`, whose `L̲²` norm is `⩽ 2(1 + K)4r` by (3.85)
  (the book's (3.95)). Filled gap: the interpolation (3.96) (Exercise 3.20) in the form used: `(M − D)²|B_ρ| ⩽
  ∫_{B_{4r}} (φ_e − c)²` for `M = |φ_e(z) − c|`, `D` the oscillation on `B_ρ(z)`, with `ρ = r^{1−θ/(β+d)}`.
  `QSH.theorem820NamedScaleInputs_of_green`: `Theorem820NamedScaleInputs` from `Theorem820GreenScaleInputs` ((8.52)
  and (E.8) only), with (3.85) from `exists_lattice_correctorL2Above`, exponent `β(d − σ)`, `β = γβ₁/4`;
  `QSH.theorem_8_20_of_lemmas_and_green_inputs`: Theorem 8.20 from Lemmas 8.22, 8.25 and the named inputs (8.52),
  (E.8), (8.71).
- **(8.52) and (E.8) in the form of the named input** (`Ch08/Sec06/Theorem820GreenInputs.lean`).
  `QSH.greenGradientDecayAbove_of_lipschitz`: `GreenGradientDecayAbove Λ DxP X CG` for every Green function whose
  `x`-gradient is the weak gradient at every time (a hypothesis of `theorem_8_20_statement`), with (8.47) and (8.24)
  above `X ⩾ 1`. The 8.20 form of (8.52) is written with `w ↦ ∇ₓP(t, w, x)` (symmetry (E.3)), so it is (8.51) at the
  centre `z` and the pole `x`: `QSH.theorem_8_15_first` (`Ch08/Sec05/Theorem815Slice.lean`), the (8.51) half of
  `theorem_8_15_first_second` with only the first clause of `IsParabolicGreenRegular` (the weak `x`-gradient at every
  time); the other two clauses enter only (8.52) by symmetry and (8.53). Same route as (8.51) above (erratum 8.5-c);
  the slice lemmas take that clause alone (`green_slice_le_of_ae_of_grad`, `green_slice_large_of_grad`,
  `green_slice_small_of_grad`; the former names are kept as corollaries). Exponent of (8.47): `α₁ = (α + Λ⁻¹)/2`.
  `QSH.greenGradientEnergyBound_of_propositionE1`: `GreenGradientEnergyBound DxG DyG α (CE α)` for every parabolic Green
  function from `propositionE1_statement` (pp. 500–501) by `greenBounds_of_propositionE1`, `CE(α) = max(C(α), 0)`;
  the root mean square is at most the normalized `L²` norm in `[0, ∞]`
  (`ofReal_vectorRms_le_spaceTimeMeanLpNorm_two`).
- **Assembly of the named Green inputs** (`Ch08/Sec06/Theorem820GreenScale.lean`).
  `QSH.Theorem820LipschitzScaleInput`: Theorem 8.7 at every centre and every final time above a lattice family,
  `ParabolicLipschitzEstimateAbove a (latticeSupScale (Yl a)) CL` a.s. with `Yl(z) = O_s(C₀)`; the conclusion of the
  translation of `theorem_8_7_statement` by stationarity, named here in that form.
  `QSH.theorem820GreenScaleInputs_of_lipschitzScale_E1`: `Theorem820GreenScaleInputs` from it at the exponent
  `((σ + d)/2 + d)/2` and `propositionE1_statement`; (E.8) holds for every coefficient field, so the lattice family is
  that of Theorem 8.7 alone. `QSH.theorem_8_20_of_lipschitzScale_E1`: Theorem 8.20 from Lemmas 8.22, 8.25,
  Proposition E.1, `Theorem820LipschitzScaleInput` and (8.71).
- **Theorem 8.20 from Theorem 8.7** (`Ch08/Sec06/Theorem820FromTheorem87.lean`, `theorem_8_20_of_theorem_8_7`): the
  input `Theorem820LipschitzScaleInput` is `exists_lattice_parabolicLipschitzEstimateAbove`
  (`Ch08/Sec06/Theorem820LipschitzScale.lean`), joined with `theorem_8_20_of_lipschitzScale_E1` and the proved `lemma_8_22` and `lemma_8_25`.
  The intermediate hypotheses are `theorem_8_7_statement`, `propositionE1_statement`
  and the gradient input (8.71) of Step 3 (`Theorem820GradientInput`).
  The proof of `theorem_8_20` below supplies these inputs.
- **The scale inputs of Theorem 8.20 from Proposition E.1** (`Ch08/Sec06/Theorem820ScaleInputsProved.lean`).
  `QSH.theorem820LipschitzScaleInput_holds : Theorem820LipschitzScaleInput` is
  `exists_lattice_parabolicLipschitzEstimateAbove` with the proved `theorem_8_7`.
  `QSH.theorem820ScaleInputs_of : (∀ d Λ, propositionE1_statement d Λ) → Theorem820ScaleInputs` composes the library
  reductions: `theorem820GreenScaleInputs_of_lipschitzScale_E1` ((8.52) from (8.51) of Theorem 8.15 above the lattice
  scale of Theorem 8.7, (E.8) from Proposition E.1), `theorem820NamedScaleInputs_of_green` ((3.94) from (3.85) by
  Remark 3.19), `theorem820ScaleInputs_of_named` ((3.85), (6.13), the `CorrectorData`; lattice families by their
  maximum, `β = β₀ ∧ β₁/4 ∧ β₂/4 ∧ 1/d`, `Yl(z) ≤ O_{((σ+d)/2+d)/2}(C₀)`, `θ = β(d − σ)`).
  `QSH.theorem_8_20_of_E1 : (∀ d Λ, propositionE1_statement d Λ) → theorem_8_20_statement` with
  `theorem_8_20_of_scaleInputs`. No route change of its own; inputs: (3.85) from the printed Lemma 3.17 (`exists_corrector_bounds`), (6.13) by the printed
  route of Proposition 6.2 (`exists_fluxCorrector_oscillation_rate`); for the printed flux construction
  see the DEVIATIONS row 'Lemma 3.17, (3.85)-(3.86) as used downstream'. The next step supplies `propositionE1_statement`.
- **Theorem 8.20 proved** (`Ch08/Sec06/Theorem820Proved.lean`): `QSH.theorem_8_20 : theorem_8_20_statement`
  is `theorem_8_20_of_E1 propositionE1_holds` (Proposition E.1 proved in `AppE/PropositionE1Holds.lean`). No
  open input; no route change of its own; (3.85) and (6.13) as printed (see above), with the known inputs of the DEVIATIONS row
  'Lemma 3.17, (3.85)-(3.86) as used downstream'.

## Section 8.6: Lemmas 8.24 and 8.25, proofs (`Ch08/Sec06/Lemma824*.lean`, `Ch08/Sec06/Lemma825*.lean`)

- **Lemma 8.24** (`lemma_8_24`, `Ch08/Sec06/Lemma824.lean`): the printed proof. The identity (8.83) in weak form
  (`lemma824_weak_identity`, `Lemma824HeatAverage.lean`, `Lemma824Identity.lean`), the heat averages of the correctors
  (`CorrectorHeatAverage.lean`), the derivative bounds of `P̄` with a constant uniform in the coefficient
  (`HomogenizedHeatKernelUniform.lean`) and (8.84) (`Lemma824Bound.lean`, `Lemma824Integral.lean`). Filled gaps, marked
  in the modules: `F_i, f ∈ L²` on bounded cylinders away from `t = 0`; `|∂ₜ∇P̄| ≤ C|∇³P̄|` by the heat equation (8.46);
  the integration of the pointwise bounds ("the last three displays yield (8.84)"); the bounds of the heat averages of
  `φ̃_{e_k}` and `S̃` on balls `B_r(y)`, `r ≥ √t`.
- **Lemma 8.25** (`lemma_8_25 := lemma_8_25_of_lemma_8_24 lemma_8_24`, `Ch08/Sec06/Theorem820FromTheorem87.lean`;
  `Lemma825.lean`, `Lemma825Expansion.lean`, `Lemma825Energy.lean`, `Lemma825Duhamel.lean`, `Lemma825LocalEnergy.lean`,
  `Lemma825Weighted.lean`, `Lemma825Global.lean`, `Lemma825Remainder.lean`, `Lemma825Final.lean`): the printed proof.
  Filled gaps, marked in the modules: (8.88) is integrated against a cutoff `η_R ψ` on `B_{2R}` and `R → ∞`, where the
  print integrates over `ℝ^d` directly; `w = H − Q − v` of (8.85) lies in `H¹_par` on bounded cylinders; the Duhamel
  integrals solve the Cauchy problem with their data in `L²(ℝ^d)`; Steps 2-3 with `ε₁ = min(ε, (1 − Λα)/4)`.

## Section 3.3: (3.42) and (3.76) for every k (`Ch03/Sec03/Theorem38DimensionInduction.lean`)

- (3.42) and (3.76) (`equation_3_42`, `equation_3_76`, module `Ch03/Sec03/Theorem38DimensionInduction.lean`): the book's
  induction. `dim` is the dimension of the span modulo almost-everywhere equality (`classSpan`), and `A_k` is asserted
  finite-dimensional. The canonical isomorphism `A_k/A_{k−1} ≅ Ā_k/Ā_{k−1}` is `u ↦ p_k`, the degree-`k` part of the polynomial
  of (i)_k. It is well defined by (3.27) and homogeneity, its kernel is `A_{k−1}`, and by (ii)_k its range is the degree-`k`
  parts of `Ā_k`. The formula for `dim Ā_k` (the book cites [6, Cor. 2.1.4]) is `finrank_span_harmonicPolys`. The case `k = 0`
  (value 1) is stated too, which is stronger than printed (the book's ℕ starts at 1).
  Status: printed route.

## Section 3.3: Theorem 3.8 as one theorem (`Ch03/Sec03/Theorem38Full.lean`)

- Theorem 3.8: `QSH.theorem_3_8_full`, the conjunction of `theorem_3_8_uniform` ((i)_k, (ii)_k, (iii)_k with one
  exponent `δ(s, d, Λ) ∈ (0, 1/2]` and one random scale `X_s ≥ 1`, `X_s ≤ O_s(C(s, d, Λ))`, for every `k`) and
  `equation_3_42` ((3.42) almost surely for every `k`), with `δ` and the constants chosen before the law.
  Departures: the constants are `C(s, k, d, Λ)` (departure from the printed proof, erratum E-T38c-enlarge); the dimensions are those of
  the spans modulo almost-everywhere equality (`classSpan`); `k = 0` is included in (i)_k-(iii)_k and (3.42), stronger
  than printed (the book's ℕ starts at 1, p. xxix); (i)-(iii) at `k = 0` is Theorem 3.3 (`theorem_3_8_zero`), (3.42)
  at `k = 0` has value 1; `d ≥ 2`, `Λ > 1`.

## Section 3.6: Lemma 3.40 (`Ch03/Sec06/Lemma340.lean`, `Ch03/Sec06/CheckerboardSolution.lean`)

- Lemma 3.40: `QSH.lemma_3_40` (Ch03/Sec06/Lemma340.lean; the solution is `checkerboardSolution` in
  Ch03/Sec06/CheckerboardSolution.lean).
  - Status: printed route.
  - The change of variables to (3.155), the separable harmonic v = r^α sin(πθ/(2θ*)) and (3.154) in Q are as printed.
  - The reflections giving a weak solution in ℝ² are a filled gap from (3.154): the interior equation in each quadrant, the
    conormal condition on {x₁ = 0}, and the Dirichlet condition with the odd reflection on {x₂ = 0}, with integration by
    parts on coordinate lines.
  - The statement adds that u is not a.e. zero.

## Section 9.2: Lemma 9.19, setup (`Ch09/Sec02/Lemma919Setup.lean`, `Lemma919Coeff.lean`)

- (9.83), p. 382: the cut-off `τ` (`QSH.Lemma919.cutoff`, right derivative `cutoffDeriv`,
  `hasDerivWithinAt_cutoff`) and the combination `K̃ = τK + (1 − τ)K̄` coefficient by coefficient (`combo`, `comboTime`,
  `twoScaleClass_combo`); `cutoff` is the printed `τ` for every `s`; the endpoint values `τ(t) = 1` for `s ≥ 2`
  (`cutoff_left`) and `τ(t + s) = 0` (`cutoff_right`).
- Departure from the printed proof, erratum L919-tau (DEVIATIONS.md): for `s ∈ [1, 2)` the printed `τ` has `τ(t) = s − 1 < 1` and (9.83) fails; that case is proved
  without `τ` by `Ch09/Sec02/Lemma919Short.lean` (below). Status: departure from the printed proof, erratum L919-tau.
- (9.84) prerequisite: `isTwoScaleCoefficients_combo`, the coefficients of `K̃` are in the two-scale class of
  `duhamelTwoScale_statement` when those of `K` are (filled gap: fundamental theorem of calculus with right derivatives,
  `combo_absCont`).
- `Ch09/Sec02/Lemma919Coeff.lean`: `K̄` (p. 382, `terminalExpansion`, terminal time `T = t + s`) with its
  coefficients `terminalCoeffA` (affine in `z`) and `terminalCoeffB` (constant), `terminalExpansion_eq_twoScaleClass`;
  `K̄(x) = K(T, x, y)` (`terminalExpansion_self`); the hypotheses of `isTwoScaleCoefficients_combo` on them
  (`terminalCoeff_hyps`); the coefficients `kernelCoeffA`, `kernelCoeffB` of `K` (9.59), `kernel_eq_twoScaleClass`.
- `Ch09/Sec02/Lemma919Kernel.lean` (first part): `(t, x) ↦ P̄(t, x)` is `C^∞` at positive times
  (`contDiffAt_homogenizedHeatKernel_joint`); partial derivatives as slices of the space-time derivative and their
  `C^∞` regularity on open sets (`contDiffOn_coordinateDerivative_slice`, `contDiffOn_deriv_slice`). Library facts.
- `Ch09/Sec02/Lemma919Kernel.lean` (second part): `Q = P̄ − m · ∇P̄` (9.57) and `B_k = ∂_{x_k}Q` (9.59) as
  combinations `∑_l c_l(t) H_l(t, z − y)` of space-time `C^∞` functions (`firstMomentHeatKernel_eq_combFun`,
  `kernelCoeffB_eq_combFun`); the regularity fields of the two-scale class for `B_k` on `[t₀, t₁]`, `t₀ > 0`
  (`kernelCoeffB_regularity`), from the differentiability of `t ↦ m(t, y)` in Lemma 9.14 (p. 373);
  its time derivative `B′_k` (`hasDerivAt_kernelCoeffB`); joint measurability of `B_k`, `B′_k` at times clamped to
  `[t₀, t₁]` (`clampTime`, `measurable_kernelCoeffB_clamp`); `B_k(t′) = B_k(t₀) + ∫_{t₀}^{t′} B′_k` from the bound
  (9.63) on `∂ₜm` (`deriv_greenFirstMoment_le`, `kernelCoeffB_absCont`). Library facts for the two-scale class.
- `Ch09/Sec02/Lemma919Growth.lean`: polynomials in `x` with coefficients smooth in `t > 0` (`IsPolyCoeff`) and the
  class `GaussClass` of their products with `P̄`, closed under `∂_{x_i}` and `∂ₜ`, with polynomial growth on
  `[t₀, t₁] × ℝ^d` (`GaussClass.growth`), for the growth field of the two-scale class; with it, the growth field for
  `B_k` (`kernelCoeffB_growth`). Library facts.
- `Ch09/Sec02/Lemma919KernelA.lean`: `A = Q − ∑_k h_k ∂_{x_k}Q` (9.59) as a combination (`kernelCoeffA_eq_combFun`,
  coefficients `aCoeff`, functions `aFun`), with `h_k(t) = (φ_{e_k} ∗ Φ(t, ·))(y)`; the fields of the two-scale class for
  `A` on `[t₀, t₁]`, `t₀ > 0` (`kernelCoeffA_regularity`, `hasDerivAt_kernelCoeffA`, `measurable_kernelCoeffA_clamp`,
  `kernelCoeffA_absCont`, `kernelCoeffA_growth`); the time regularity of `h_k` from the heat calculus of Section 4.4
  (`hasDerivAt_correctorHeatAverage`, `HeatCalculusData`, a.s. for the correctors by `Corrector.ae_heatCalculusData`;
  derivative `heatAverageTimeDeriv` of Lemma 8.24's file); `K` in the class at clamped times
  (`kernel_isTwoScaleCoefficients`) and `K̃` (`combo_isTwoScaleCoefficients`, with `K̄` and the cut-off `τ`). Library facts.
- `Ch09/Sec02/Lemma919Duhamel.lean`: at positive times `∂ₜK` and `∇ₓK` of `lemma_9_19_statement` are the time derivative and
  the gradient of the two-scale class of the coefficients of `K` (`deriv_twoScaleFirstMoment`, `twoScaleFirstMomentGrad_eq`);
  (9.84) for `K` (p. 382, the outer equality `∫∫ (∂t − ∇·a∇)K P = K(t + s, x, y) − ∫ K(t, z, y)P(s, x, z) dz`),
  with the interval integrability of the integrand, from `duhamelTwoScale_statement` (proved: `duhamelTwoScale`, `Ch09/Sec02/DuhamelTwoScale.lean`) for the coefficients
  of `K` clamped to `[t, t + s]` (`duhamel_kernel_of`, and `duhamel_kernel` almost surely, for continuous potentials);
  (9.83) for `K̃` (`tilde_left`, for `s ≥ 2`; `tilde_right`) and (9.84) for `K̃` (`duhamel_9_84`, `s ≥ 2`: the integral
  for `K̃` equals that for `K`, both `K(t + s, x, y) − ∫ K(t, z, y)P(s, x, z) dz` by `duhamelTwoScale_statement`).
- `Ch09/Sec02/Lemma919Terminal.lean`: `∇K̄ = ∑_k ∂_{x_k}Q(t + s, x, y)(e_k + ∇φ_{e_k})` (`terminalGrad_eq`); the flux
  `a∇K̄` is weakly divergence-free (`hasWeakDivergence_terminalFlux`, p. 382 "∇z · a∇z K̄(z) = 0 by the equation
  for the first-order correctors"), in `L²_loc` (`memLp_terminalFlux`), and `P(r, x, ·)a∇K̄` is integrable under a
  Gaussian bound on `P` (`integrable_green_mul_terminalFlux`).
- Filled gap (the K̄ flux term of (9.85)): `∫ a∇K̄ · ∇zP(r, x, z) dz = 0` for almost every `r > 0`
  (`ae_integral_flux_greenGradY_eq_zero`): the corrector equation, stated for smooth compactly supported tests, is tested
  against `χ(·/R)P(r, x, ·)`, `R → ∞` (`integral_mul_dot_grad_eq_neg` with `Φ ≡ 1`); `∇zP(r, x, ·) ∈ L²_loc` for almost
  every `r` by Fubini on the `H¹_par` cylinders of (E.2) (`ae_memLp_greenGradY_slice`). Same route as the book's
  sentence; almost every `t′` suffices for the time integral. With `duhamelTwoScale_statement` for the time-independent
  coefficients of `K̄`:
  the integrand of `K̄` has space integral `0` at almost every `t′ ∈ (t, t + s)`, every `s > 0`
  (`ae_terminal_classIntegrand_eq_zero`, `Lemma919Display85.lean`; used by `display_9_85` and `display_9_85_short`).
- `Ch09/Sec02/Lemma919Display85.lean`: (9.85), p. 382, for `s ≥ 2` (`display_9_85_of` at one field,
  `display_9_85` almost surely in the objects of `lemma_9_19_statement`): the integrand of `K̃` is
  `τ · (integrand of K) + τ′(K − K̄)P + (1 − τ) · (flux term of K̄)` (`classIntegrand_combo`), the last term vanishes
  (the filled gap above), `τ = 0` after `t + s − 1`, `τ′ = −1` on `[t + s − 2, t + s − 1)` and `0` elsewhere. Form of the
  display in Lean: `|∫_t^{t+s} ∫ (∂t − ∇z · a∇z)K P dz dt′| ≤ ∫_t^{t+s−1} |∫ (∂t − ∇z · a∇z)K P dz| dt′
  + ∫_{t+s−2}^{t+s−1} |∫ (K(t′, z, y) − K̄(z))P dz| dt′`: the printed display with the absolute value of the bounded
  quantity on the left and the absolute values inside the time integrals on the right (needed because `τ ∈ [0, 1]`
  multiplies the first integrand on `[t + s − 2, t + s − 1]`; Step 1 bounds that integrand pointwise in `t′`). `K̄` is in
  the two-scale class (`isTwoScaleCoefficients_const`); the Gaussian bound (E.7) is used as `|P(r, x, z)| ≤ CΦ(2Λr, x − z)`
  (`green_le_heatKernel`, Proposition E.1). Status: as printed.
- `Ch09/Sec02/Lemma919Transfer.lean`, filled gap (the representative transfer): the statement of Lemma 9.19
  has no continuity hypothesis, `duhamelTwoScale_statement` needs it. Two correctors of the same slope have a.s. the same
  gradient (`Corrector.ae_grad_eq`), so their potentials differ by a constant a.e.
  (`ae_sub_const_of_hasWeakGradient_919`); the heat averages shift by the same constant (`∫ Φ = 1`,
  `correctorHeatAverage_eq_add_const`), so the integrand in `z` is unchanged a.e. (`integrand_eq_of_ae_sub_const`) and
  the random variable of the statement is the same a.s. (`ae_integral_transfer`); `exists_continuous_transfer` gives the
  correctors with continuous, jointly measurable potentials of `measurableCorrectors` for which this holds.
- `Ch09/Sec02/Lemma919Flux.lean`, difference of form ((9.87), "some computations omitted for brevity", p. 383):
  the computation (6.27) of Lemma 6.7 done directly for `K` (no mollifier, no ε-scaling; `lemma_6_7_statement` is the
  mollified expansion). Pointwise `a∇K = ā∇Q + ∑_k ∂_kQ (a(e_k + ∇φ_k) − āe_k) + ∑_k (φ_k − c_k) a∇∂_kQ`
  (`mulVec_twoScaleGrad`); by (6.6) and (6.5) the row divergence of the skew field `∂_kQ (S_k − c)` is weakly divergence
  free (`hasWeakDivergence_fluxField`, with `hasWeakDivergence_zero_of_skew_rows` of Lemma 6.7's proof), so tested
  against `P(t + s − t′, x, ·)` the flux term is `−∫ (S_k − c)∇∂_kQ · ∇_zP` for any constant `c`, the book's remark that
  `(S_k)_{E_{t′}}` may replace `(S_k ∗ Φ)(0)` (`integral_flux_identity`); the pointwise bounds by `f` (9.88), `g` (9.89)
  and `|∇²Q|` (`abs_dot_skewCentered_le`, `abs_corrector_dot_le`); `∫ ā∇Q · ∇_zP = −∫ ∇·(ā∇Q) P`
  (`integral_mulVec_gradient_dot`); (9.87) at one slice (`abs_integral_le_9_87`), with the first term on the right
  as a `lintegral` and the heat equation of `P̄` as a hypothesis `∇·ā∇Q = ∂ₜP̄ − ∇·ā∇²P̄ m`.
- `Ch09/Sec02/Lemma919FluxWeighted.lean`, `Lemma919GreenL2.lean`, `Lemma919QBounds.lean`, `Lemma919Weights.lean`,
  `Lemma919Slice.lean`, filled gap (the integrability that (9.87) uses without comment, p. 383): every field
  paired with `P(t + s − t′, x, ·)` or `∇_zP` in the computation is in `L²(ℝ^d)` once the derivatives of `Q` of order one
  and two are at most `Mω`, `ω(z) = exp(−|z − y|²/(16Λt′))`, and `φ_{e_k}`, `∇φ_{e_k}`, `S_{e_k}` are square integrable
  against `ω` (`abs_integral_le_9_87_of_weight`); `∇_zP(r, x, ·) ∈ L²(ℝ^d)` for almost every `r > 0` from (E.8) squared,
  averaged over the cylinder centers, and Tonelli on rational slabs (`ae_memLp_gradY_of_E1`); the Gaussian class decays
  like a Gaussian at each fixed time (`GaussClass.decay`, `firstMoment_bounds`); the correctors and the flux correctors
  against `ω` from the heat calculus data and the Gaussian energy of `e·x + φ_e` (`weightedL2_of_heatCalculusData`,
  `weightedL2_grad_of_corrector`, `Corrector.ae_weightedL2`). `abs_integral_le_9_87_slice`: (9.87) at one coefficient
  field and one time slice for `K` (9.59), `∇K = twoScaleFirstMomentGrad`, `c_k = (φ_{e_k} ∗ Φ(t′, ·))(y)`; the
  flux-corrector equations (6.5)-(6.6), the heat equation of `Q` and the time terms against `P` are hypotheses there.
- `Ch09/Sec02/Lemma919Heat.lean`, `Lemma919Time.lean`, `Lemma919SliceAE.lean`, filled gap (the computations omitted
  before (9.87), p. 383): the heat equation of `Q`, `∇·ā∇Q(t′, ·, y)(z) = ∂ₜP̄(t′, z − y) −
  ∇·ā∇²P̄(t′, z − y)m(t′, y)` (`divMulVecGrad_firstMoment`, from (8.46) and the linearity of `∇·ā∇`; the book's
  `∇·ā∇²P̄ m` is `heatW`, `∂ₜP̄(t′, z − y)` is `heatT`, both bounded at a fixed time); `∂ₜK` (9.59) against `P(r, x, ·)`
  integrable (`integrable_deriv_twoScaleFirstMoment_mul`: `|A′| ≤ M`, `|B′_k| ≤ Mω`, `φ_{e_k}` against `ω`);
  `abs_integral_le_9_87_time`: (9.87) at one slice with the statement's `∂ₜK` and no integrability hypothesis left;
  `FluxHyps` ((6.5), (6.6), `S_{e_k}` against `ω`) almost surely for every `Λ ≥ 1` (`exists_ae_fluxHyps`: the flux
  correctors of Section 6.1 for `Λ > 1`, `S = 0` for `Λ = 1`); `ae_abs_integral_le_9_87`: (9.87) almost surely, for
  every `y` with `m(·, y)` differentiable (Lemma 9.14), every `x`, `T`, almost every `t′ ∈ (0, T)` and every choice of
  the constants of (9.88), with `r = T − t′`.
- `Ch09/Sec02/Lemma919Display91.lean` ((9.90) for `P̄` and (9.91), pp. 383–384): `phiShort β t w` is the
  book's shorthand `Φ(t/β, w) = t^{−d/2}exp(−β|w|²/(4t))`. Filled gap: the bounds on `∇P̄`, `∇²P̄`, `∇³P̄` of the first display
  (`display_9_90_first`, `_second`, `_third`, constant `2K(β, d, Λ)`), from the pointwise bounds of the proof of (9.70)
  (`Estimate970.pw_*`) at `s = √t′`. The bound before (9.91) at one coefficient field
  (`abs_heatW_le`: `|∇·ā∇²P̄ m| ≤ C|m(t′, y)|(t′)^{−3/2}Φ(t′/β, z − y)`); the first application of Lemma 8.19 with
  `g ≡ 1`, `p = ∞`, `Γ_∞[1] ≤ 1` (`lintegral_heatKernel_green_le`: Lemma 8.19 where `t′ ≥ X(y)²`, its form without scale where `t′ < X(y)²`);
  (9.91) pathwise (`abs_integral_heatW_le`) and in the book's sense, a majorant `X ≤ O_σ(C dimLog(1 + t′)(t′)^{−3/2}
  T^{−d/2}exp(−α|x − y|²/(4T)))` by (9.65) (`display_9_91`; Lemma 9.14 a hypothesis). Minor slip: the right side of (9.91) has the argument `((t + s)/α, x − y)`, not the printed
  `(t′/β, z − y)`; it is proved with `T = t + s`.
- `Ch09/Sec02/Lemma919Display93.lean` ((9.93) and the semigroup step of (9.97), pp. 384–385):
  `abs_integral_mul_green_le`: "by the semigroup property and the Nash–Aronson bound for P", for one term: if
  `|f(z)| ≤ MΦ(t′/β, z − y)` then `|∫ f P(r, x, ·)| ≤ CM(r + t′)^{−d/2}exp(−β|x − y|²/(4(r + t′)))` (deterministic; (E.7)
  at the exponent `β`, `Lemma918Bridges.green_gaussian_bound`, and `lintegral_heatKernel_mul_gauss`). (9.93) at one
  coefficient field (`abs_dtm_grad_le`, by (9.90)) and in the book's sense (`display_9_93`: majorant
  `X = C|∂ₜm(t′, y)|(t′)^{−1/2} ≤ O_σ(C(t′)^{−3/2})` by (9.64), `t′ ≥ 1`, `d ≥ 2`; for `d = 2` without the printed
  `log^{1/2}(1 + t′)`, a stronger bound since (9.64) has no logarithm).
- `Ch09/Sec02/Lemma919Display92.lean` ((9.92), p. 384): `sliceT_sliceD_comm` (Schwarz in
  space-time), `sliceT_sliceD_kernelST` (`∂ₜ∂_lP̄ = ∑ ā_{kj}∂_k∂_j∂_lP̄`, by (8.46)), `dot_dtGrad_eq_heatW`
  (`m(t′, y) · ∂ₜ∇P̄(t′, z − y) = ∇·ā∇²P̄(t′, z − y)m(t′, y)`, the identity of erratum E-9.92-m), and
  `deriv_twoScaleFirstMoment_sub_heatT`: `∂ₜK − ∂ₜP̄ = −∂ₜm · ∇P̄ − ∇·ā∇²P̄ m + ∑_k (φ_{e_k}(z) − h_k)∂ₜ∂_kQ −
  ∑_k h′_k ∂_kQ`, `h_k = (φ_{e_k} ∗ Φ(t′, ·))(y)` (the book's `∂ₜ(∑_k (φ_{e_k} − h_k)∂_{z_k}Q)` written out). The
  second term is the one missing from the printed (9.92) (erratum E-9.92-m, recorded at the (9.97)
  lemma, `display_9_97`). Minor slip: the printed `φ_{e_k}(x)` in (9.92) reads
  `φ_{e_k}(z)`.
- `Ch09/Sec02/Lemma919Display90Q.lean` ((9.90) second display, p. 384): `display_9_90_Q` (Lemma
  9.14 a hypothesis): `t|∂ₜQ| + t|∇_z²Q| ≤ CΦ(t/β, z − y)` is (9.70) at the exponent `β`; `t^{1/2}|∂_{z_k}Q| ≤ CΦ`
  (in (9.70), restated for `kernelCoeffB`, used in (9.96)); Filled gap: `t^{3/2}|∂ₜ∂_{z_k}Q| ≤ CΦ` (`kernelCoeffBTime`)
  is not in (9.70), although the book cites (9.70) for it; proved as (9.70) is, from (9.63) and the product rule
  (`kernelCoeffBTime_eq`, `abs_kernelCoeffBTime_le`), with `∂ₜ∂_kP̄`, `∂ₜ∂_k∂_jP̄` from (8.46) and Schwarz and the new
  bound `|∇⁴P̄(t, w)| ≤ Ct^{−2}Φ(t/β, w)` (`pw_fourth`, `display_9_90_fourth`, direct computation).
- `Ch09/Sec02/Lemma919Display94.lean` ((9.94)-(9.96), pp. 384–385): `display_9_94`: (9.94) for every
  `d ≥ 2`, `Λ ≥ 1`, at exponents `s ∈ [1, 2)`: `|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)| ≤ O_s(M dimLog(1 + t′)(1 +
  |z − y|/√t′))`, by Theorem 4.1 and Remark 3.19 through the corrector bounds of Lemma 9.15 (`corrector_bound_three_le`,
  `corrector_bound_two` with (4.147) a hypothesis, `corrector_zero_one`). Filled gap (as in Lemma 9.15): the change of
  centre gives `1 + |z − y|/√t′`, absorbed by `Φ(t′/β, ·) ≤ cΦ(t′/α, ·)`, `α < β` (`one_add_mul_phiShort_le`); for
  `d = 2` the factor `log^{1/2}(1 + t′)(1 + |z − y|/√t′)` replaces the printed `log^{1/2}(1 + t′ + |z − y|)`.
  `abs_heatAverageTimeDeriv_le`: `|∂ₜ(φ ∗ Φ(t′, ·))(y)| ≤ 2^d(24 + d)(t′)^{−1}∫|φ − (φ ∗ Φ(t′, ·))(y)|Φ(2t′, · − y)`
  (`∫∂ₜΦ = 0`), the step "by (9.94)" of (9.96). Filled gap: Lemma A.4 integrates (9.94) in `z`
  (`aeOsBound_integral_abs_sub_mul`, `integral_9_95` against `Φ(t′/β, z − y)` and the Nash–Aronson majorant
  `greenGauss`, `integral_9_96` against `Φ(2t′, · − y)`); the book uses it without naming it here (it names it at (9.98)).
  The potentials are assumed almost surely continuous (as in Lemma 9.15); the transfer to the potentials of
  `lemma_9_19_statement` belongs to the assembly of Step 1.
- `Ch09/Sec02/Lemma919Display97.lean` ((9.97), pp. 385–386): `display_9_97`: for `1 ≤ t′ < T = t + s`,
  almost surely (given the differentiability of `m(·, y)`, Lemma 9.14) `|∫(∂ₜK − ∂ₜP̄)(t′, z, y)P(T − t′, x, z) dz| ≤ X`,
  `X ≤ O_σ(C dimLog(1 + t′)(t′)^{−3/2}T^{−d/2}exp(−α|x − y|²/(4T)))`, from the expansion
  `deriv_twoScaleFirstMoment_sub_heatT`: (9.93) (`display_9_93`), the term of erratum E-9.92-m by (9.91)
  (`display_9_91`), (9.95) (`display_9_90_Q`, `integral_9_95`) and (9.96) (`display_9_90_Q`,
  `abs_heatAverageTimeDeriv_le`, `integral_9_96`), with the Nash–Aronson bound (`abs_green_le_greenGauss`) and the
  semigroup property (`integral_phiShort_mul_gauss_le`). If the integrand is not integrable its integral is `0`.
  Status: departure from the printed proof, erratum E-9.92-m (DEVIATIONS.md): the printed (9.92) misses
  `−m(t′, y) · ∂ₜ∇P̄(t′, z − y)`; it is added, and its convolution with `P(T − t′, x, ·)` is bounded by (9.91).
  Note: d > 2 proved at O_σ (σ < 2); the printed O_{2+δ} is not supported by (9.91)/(9.93), which
  are O_σ; (9.82) needs only O_σ.
- `Ch09/Sec02/Lemma919Display98.lean` ((9.98), (9.100), pp. 386–387): `lintegral_gradGreen_le`: Lemma
  8.19 with `p = 2` for `|h||∇_yP(r, x, ·)|` against `Φ(t′/β, · − y)`, by Lemma 8.19 where `t′ ≥ X_σ(y)²` and by its
  form without scale where `t′ < X_σ(y)²`, with the factor `(r ∧ t′)^{−1/2}`; `lemma819Gamma_two_le`: `Γ₂[h] ≤ 2^{d/4}` times the tail on the
  balls of the book's `E_{t′,r}` (`B_{r√t′}(y)` if `t′ < r`, `B_{r√r}(x)` else). Filled gap (Lemma A.4 for `Γ₂`):
  `tailMeasure`, `greenTailLpNorm_two_eq` write the tail of `Γ₂` as an `L²` norm on `(1, ∞) × ℝ^d` (Tonelli), and
  `aeOsBound_greenTailLpNorm_two` is Lemma A.4 for it (pointwise `O_s` bounds `θ ≤ B(1 + r)` on `B_{rρ}(c)` give the
  tail `≤ O_s(C B)`). `display_9_98`: (9.98) for the `g`-part. By (9.90) and (9.94): the factor 1 + |z − y|/√t′ of
  (9.94) is absorbed into Φ(t′/β, z − y) → Φ(t′/β₋, z − y) (`one_add_mul_phiShort_le`, `hess_absorb_98`), as the
  display before (9.98) does; Lemma 8.19 (`lintegral_gradGreen_le` at `(α′, β₋)`) with g
  the O_σ(C dimLog(1+t′)) remainder `Σ_k|φ_{e_k} − (φ_{e_k} ∗ Φ(t′))(y)|/(1 + |z − y|/√t′)`; Lemma A.4 for its Γ₂
  tail (`aeOsBound_greenTailLpNorm_two`, constant majorant `d M dimLog(1 + t′)`); then
  `exp(−α′|x − y|²/(4T)) ≤ exp(−α|x − y|²/(4T))` (`exp_le_98`).
  `display_9_100`: (9.100) for the `f`-part centred at the averages over `E_{t′}` (`fluxAverage919`), from (9.99) taken
  as the hypothesis `h99` (the tail of `Γ₂` of `f`, with the `Γ₂` weight `exp(−2(β − α)r²/8)`, is `O_σ(C dimLog(1 + t′))`;
  (9.99) is proved with the `Γ₂` weight of (8.60), by the printed proof). (9.99) is a hypothesis
  of `display_9_100` / `display_9_101`; it is proved in `Lemma919Display99.lean` (`h99_three`, `h99_two`,
  `h99_unit`, below) and supplied at the assembly. In (9.98) and (9.100) the right side has the argument
  `(·, x − y)` in place of the printed `(·, z − y)`: print slip (erratum L919-S2).
- `Ch09/Sec02/Lemma919Display101.lean` ((9.101), p. 387): `display_9_101`: the first term of
  (9.87) with `f` centred at the averages over `E_{t′}`: the sum of `display_9_98` and `display_9_100` (`h99` at the
  exponent `max σ 1`), for `1 ≤ t′`, `t′ + 1 ≤ T`. The right side has the argument `(T/α, x − y)` (the printed
  `(·, z − y)`: print slip, erratum L919-S2).
  Status (Step 1, the regime of Lemma 8.19): filled gap on {t' < X_sigma(y)^2} only (`greenConvolution_8_19_noScale`);
  Lemma 8.19 (`greenConvolution_8_19_of`) as printed for t' >= X_sigma(y)^2. The print applies Lemma 8.19 at weight times below its scale;
  (9.91), (9.97) need only Nash–Aronson; (9.98), (9.100) use (8.60) with `(t′ ∧ (t + s − t′))^{1/2}` and no scale
  (`greenConvolution_8_19_noScale`: Lemma 8.2 and (E.8) in place of (8.52)), and
  `∫ t′^{−1}(t′ ∧ (t + s − t′))^{−1/2} dt′ ≤ 5t^{−1/2}`.
- `Ch09/Sec02/Lemma919Display99.lean` ((9.99), pp. 386–387): "Proposition 6.2 for the flux
  correctors and Lemma A.4 yield" the bound of the `Γ₂`-weighted tail of `f = Σ_{k,i,j} |S_{e_k,ij} − (S_{e_k,ij})_{E_{t′}}|`
  on the balls `E_{t′,r}`, in the form of the hypothesis `h99` of `display_9_100` / `display_9_101` (`h99_three`,
  `h99_two`, `h99_unit`). `d > 2`, `Λ > 1` (`display_9_99_three`): the stationary flux correctors of Proposition 6.2
  (`proposition_6_2_stationary`, (6.14) `‖S_e‖_{L²(□₀)} ≤ O_{2+δ}(C)`); by stationarity the norm on the cell `z + □₀` is
  the norm on `□₀` of the translated field, with the same law, and Lemma A.4 for the series of the cells with the
  Gaussian weights (`aeOsBound_gaussEnergy_stationary`) bounds `∫ Φ(λ²ρ², z − c)|S_e(z)|² dz ≤ O_{1+δ/2}(C)`; the tail
  of `Γ₂` with the centring at the averages over `B_ρ(c)` is bounded by these Gaussian energies deterministically
  (`greenTailLpNorm_flux_le`: Jensen for the averages, `1_{B_{rρ}(c)} ≤ e^{γr²}e^{−γ|z−c|²/ρ²}`). Proved at every
  `σ ≤ 2 < 2 + δ`. `d = 2`, `Λ > 1` (`display_9_99_two`, `σ ∈ [1, 2)`): Proposition 6.2 in two dimensions, (6.15)
  (`proposition_6_2_planar_oscillation`: the oscillation on `B_R(0)` about the Gaussian average is
  `O_s(C log^{1/2}(1 + R))`, `s < 2`), for any flux correctors; `B_{rρ}(c) ⊂ B_R(z)` with `z` the lattice point of the
  cell of `c`, `R = (⌊r⌋ + 1)ρ + 2` (`normSq_flux_le_ball`); the oscillation on `B_R(z)` about a constant is that on
  `B_R(0)` of the translated field (`ae_lintegral_ball_shift`, from the stationarity of the gradients,
  `FluxCorrector.ae_potential_add_latticeShift`), with the same law; Lemma A.4 (`Induction973.lemmaA4`) in `r` against
  the weight of `Γ₂`; `log(1 + R) ≤ (5r/log 2) log(1 + ρ)`, `ρ ≤ √t′ ≤ t′`. `Λ = 1`: `S = 0`
  (`ae_fluxHyps_unit`), the tail is `0`.
  Status: as printed (Proposition 6.2 and Lemma A.4); Filled gap: the passage from the cell bound (6.14) and the
  ball oscillations (6.15) at the origin to the `Γ₂` tail on `E_{t′,r}` (stationarity, the Gaussian majorant of the
  weight, the centring at the averages over `E_{t′}`), which the print does not write out.
- `Ch09/Sec02/Lemma919Measurability.lean`: the measurability in `(a, t′)` of the space integral
  `I(a, t′) = ∫ (∂ₜK P + a∇K · ∇_zP) dz` of `lemma_9_19_statement`, needed by "integrating over time and applying
  Lemma A.4" (p. 387) and by the measurability of the random variable of the statement. Filled gap
  (the book does not discuss it): `exists_measurable_integrand_9_19`, a measurable `Ĩ(a, t′)` equal to `I(a, t′)` for
  `t′ ∈ (0, t + s)` wherever `m(·, y)` and the heat averages of the correctors are differentiable; `∇_zP` by its
  mollified version (`gradYVersion`, measurable in `(a, t, x, y)` from `measurable_green`: the a-measurability of the
  DyG term is derived, no new hypothesis), `a(z)` by `coefficientVersion`, `K` and `∇K` as combinations
  `∑_l c_l(t′)H_l(t′, z − y)` (`measurable_kernelPos`, `measurable_kernelGradPos`), `∂ₜK` as the limit of difference
  quotients (`derivPos`). `ae_ae_memLp_gradY`: the square integrability of `∇_zP(s, x, ·)` (Proposition E.1, a.s. for
  a.e. `s`) holds for a.e. `s` a.s. (Fubini on the measurable set given by `gradYVersion`), so (9.87) holds at a.e.
  fixed `t′` almost surely, as Lemma A.4 in time needs. Lemma A.4 is applied to `1_N|Ĩ|`, with `N` a measurable
  full-measure set of times on which (9.87) holds a.s.; `∫|I| = ∫1_N|Ĩ|` a.s. (this is the printed
  step "integrating over time and applying Lemma A.4", p. 387; `lemmaA4_time`, `step1_9_86_of`). The
  fixed-`t′` form of (9.87), `abs_integral_le_9_87_fixed`, takes `∇_zP(T − t′, x, ·) ∈ L²` as a hypothesis, which the
  book uses implicitly; it is discharged for `t′ ∈ N` by `ae_ae_memLp_gradY`. Off `N`, `X = 0` satisfies the
  hypothesis of Lemma A.4 trivially.
- `Ch09/Sec02/Lemma919TimeWeights.lean` (p. 387): the time integrals of the weights,
  `∫_t^b t′^{−1}(t′ ∧ (T − t′))^{−1/2} dt′ ≤ 6t^{−1/2}` (`integral_weight_101_le`, split at `T/2`: `weight_101_le`) and
  `∫_t^b t′^{−3/2} dt′ ≤ 2t^{−1/2}`. Status: filled gap: the weight `(t′ ∧ (T − t′))^{−1/2}` is that of
  the filled gap without scale, `greenConvolution_8_19_noScale` (the printed `(T − t′)^{−1/2}` for `t′ ⩾ T − t′`); its
  time integral is the price of that filled gap. The
  `(t′)^{−3/2}` integral is as printed.
- `Ch09/Sec02/Lemma919Step1Time.lean`, `Ch09/Sec02/Lemma919Step1.lean` (Step 1 for `s ≥ 2`, (9.86),
  pp. 382–387): `perTime_9_86` combines (9.101), (9.91), (9.97) through (9.87) at one `t′ ∈ N` (the three
  `O`-bounds added at the exponent `max σ 1`, as in `display_9_101`, and lowered to the common `σ` of (9.82)
  (d > 2: the printed `O_{2+δ}` is not supported; d = 2: the print's `O_σ`)); `lemmaA4_time` is "integrating over time and applying Lemma A.4" (above);
  `integral_weight_9_86_le`: `∫_t^b dimLog(1 + t′)((t′)^{−1}(t′ ∧ (T − t′))^{−1/2} + 2(t′)^{−3/2}) dt′ ≤
  42 dimLog(1 + t)t^{−1/2}`, the factor `dimLog(1 + t′)` kept inside (by
  `log(1 + t′) ≤ log(1 + t) + log(t′/t)` and `log u ≤ 2u^{1/2}`), which gives the printed `log^{1/2}(1 + t)` of (9.86);
  `step1_9_86_of` (flux correctors with (6.5), (6.6), (9.99)) and `step1_9_86` (the flux correctors of Section 6.1:
  `h99_three`, `h99_two`, `h99_unit`). (9.86) is stated with the absolute value inside the time integral, as
  `display_9_85_of` uses it. `step1_9_86_transfer`: (9.86) for the correctors of `lemma_9_19_statement` (no continuity
  hypothesis), by the representative transfer (the filled gap above, `integrand_eq_of_ae_sub_const`) at each time. Status: as
  printed.
- `Ch09/Sec02/Lemma919Short.lean` (`1 ≤ t ≤ s < 2`, erratum L919-tau, pp. 382 and 388):
  (1) (9.84)'s outer equality for `K` (`duhamel_kernel`); (2) the same integration by parts for `K̄` ("K̄ is independent
  of t′ and ∇z · a∇z K̄(z) = 0", p. 382: `duhamelTwoScale_statement` for `K̄`, `ae_terminal_classIntegrand_eq_zero`;
  `K̄(x) = K(t + s, x, y)`, `terminalExpansion_self`); (3) `L = ∫(K̄(z) − K(t, z, y))P(s, x, z) dz`
  (`display_9_85_short`, with the integrability of `K(t, ·, y)P(s, x, ·)` and `K̄P(s, x, ·)` as hypotheses); (4) at
  `t′ = t`, `r = s`, `T = t + s < 4`: (9.70), (9.90), (9.94), the semigroup property and Lemma A.4, Step 2's first
  display used only as the decomposition `K − K̄ = A + B − B̄`: `step2_det_short`, the variant of
  `step2_det` with `integral_A_abs_le` (`|Q| ≤ CΦ` and `√τ|∇Q| ≤ CΦ` by (9.70), Nash–Aronson at
  `β = (α + Λ⁻¹)/2`, the semigroup property; no near/far split, no (8.63)) and `Φ(T/α) ≤ 2T^{−1/2}Φ(T/α)`, `B`, `B̄` as
  in `step2_det`; it also gives the integrability of `K̄P(r, x, ·)` (Gaussian moments for the affine part, the `B̄` bound
  for the corrector part); `step2_pointwise_short` (the `O_σ` bound, as `step2_pointwise`, `integral_B_le`,
  `integral_Bbar_le`, Lemma A.4 in `z`, at `max σ 1` lowered to `σ`); (5) `lemma_9_19_short`: (9.82)
  for `1 ≤ t ≤ s < 2` in the objects of `lemma_9_19_statement` (no continuity hypothesis: `exists_continuous_transfer`,
  the filled gap above; `m(·, y)` by (9.63), `Lemma914.estimate_9_63_of`, `|∂ₜm| ≤ |C|` on `[1, ∞)`; the random variable measurable
  by `exists_measurable_integrand_9_19`), with `(t + s)^{−1/2} ≤ t^{−1/2}`. No `τ`, no Step 1, no flux correctors and no
  time integral for `s < 2`. Status: departure from the printed proof, erratum L919-tau.
- `Ch09/Sec02/Lemma919Of.lean` (the assembly, p. 388 "Combining (9.85), (9.86) and (9.102) yields
  (9.82)"): `lemma_9_19_of : lemma_9_19_statement` from the named inputs `lemma_9_14_statement`,
  `duhamelTwoScale_statement`, Lemma 8.19 with and without scale, `h427`
  and Proposition E.1. `by_cases 2 ≤ s`: for `s ≥ 2`, for the correctors with continuous, jointly measurable potentials
  of `exists_continuous_transfer` (the filled gap above), (9.85) (`display_9_85`) with (9.86) (`step1_9_86`) and (9.102)
  (`display_9_102`) pathwise, the two `O`-bounds added at `max σ 1` and lowered to `σ`,
  `log^{1/2}(1 + t) ≤ log^{1/2}(1 + t + s)` and `(t + s)^{−1/2} ≤ t^{−1/2}`; the random variable is measurable
  (`aemeasurable_integral_9_19`, `Lemma919Short.lean`) and agrees a.s. with that of the statement's correctors; for
  `s ∈ [1, 2)`, `lemma_9_19_short` (erratum L919-tau). One constant: the maximum of the two branches. Status: as printed
  (Step 3), resting on errata L919-S2 (Step 2), L919-tau (`s < 2`), E-9.92-m (Step 1) and the filled gaps above.
  `lemma_9_19_of_inputs`: `lemma_9_19_of` with `greenConvolution_8_19_of`,
  `greenConvolution_8_19_noScale_of` and Proposition E.1 (`propositionE1_holds`) supplied; inputs: Lemma 9.14,
  `duhamelTwoScale_statement` and (4.147) for `d = 2` (all proved; supplied by the later compositions below). Status: composition, no step of the book.
  `lemma_9_19_of_open_inputs` (`Ch09/Sec02/Lemma914Inputs.lean`): `lemma_9_19_of_inputs` with Lemma 9.14
  supplied by `lemma_9_14_of_inputs`; inputs: Theorem 9.1, Lemma 9.6, Remark 4.28, `duhamelTwoScale_statement` and (4.147) for `d = 2` (all proved; supplied by the later compositions below). Status:
  composition, no step of the book. Later compositions: `Lemma919.lemma_9_19_of_proved_inputs`, `Lemma919.lemma_9_19_of_remaining_inputs` (section "Chapter 9: Theorem 8.20 supplied") and `Lemma919.lemma_9_19_of_estimate_4_147` (input (4.147); section "Chapter 9: Remark 4.28 supplied"), then `lemma_9_19_of_h427` and `lemma_9_19` (section "Chapter 9: (4.147) supplied").

## Section 9.2: Lemma 9.19, Step 2 (`Ch09/Sec02/Lemma919Step2*.lean`), departure from the printed proof, erratum L919-S2

Erratum L919-S2 (DEVIATIONS.md): the first
pointwise display of Step 2 (p. 388) fails for `|z − x| ≫ √(t + s)`; (9.102) holds by a near/far split
at `|z − x| = √T`, `T = t + s`. Notation: `A(z) = Q(t′, z, y) − Q(T, x, y) − ∇ₓQ(T, x, y) · (z − x)`,
`B(z) = ∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)) ∂_{x_k}Q(t′, z, y)`,
`B̄(z) = ∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(T, ·))(y)) ∂_{x_k}Q(T, x, y)`, `β = (α + Λ⁻¹)/2`, `β′ = (β + Λ⁻¹)/2`, `r = T − t′`.

- The decomposition `K(t′, z, y) − K̄(z) = A + B − B̄` (pp. 387–388): `twoScale_sub_terminal_eq`
  (`Lemma919Step2Tools.lean`). Status: as printed.
- The first pointwise display (p. 388), "by (9.90)": on `|z − x| < √T` only, `abs_A_le_near`
  (`Lemma919Step2A.lean`): the time increment by the mean value inequality and `τ|∂ₜQ| ≤ CΦ(τ/β, ·)` on
  `[t′, T] ⊂ [T/3, T]` (`abs_time_sub_le`, `phiShort_le_three`), the space increment by Taylor's formula to second order
  with `T|∇²Q(T, ·)| ≤ CΦ(T/β, ·)` (`abs_taylor_two_le`), both from (9.90) (`display_9_90_Q`); then (8.63) on `B_{√T}(x)`
  (`phiShort_le_of_mem_ball`, from `heatKernel_div_le_of_mem_ball_left`). Status: departure from the printed proof, erratum L919-S2.
- The far region (not printed): `abs_A_le_far` by (9.70) (`estimate_9_70_of_lemma_9_14`); the Nash–Aronson bound at
  `β′` and its tail `Γ(r/β′) ≤ e^{−(β′−β)T/8}Γ(r/β)` on `|z − x|² ≥ T`, `r ≤ 2` (`greenGauss_le_tail`); the semigroup
  property (`integral_phiShort_mul_gauss_le`), `(1 + |z − x|²)Γ(r/γ′) ≤ CΓ(r/γ)` (`one_add_sq_mul_greenGauss_le`) and
  `e^{−cT} ≤ c^{−1/2}T^{−1/2}` (`exp_neg_mul_le_inv_sqrt`). Together `integral_A_le`:
  `∫|A||P(r, x, ·)| ≤ CT^{−1/2}Φ(T/α, x − y)`, deterministic. Status: departure from the printed proof, erratum L919-S2.
  Without the split (for the `s < 2` branch of L919-tau): `integral_A_abs_le`,
  `∫|A||P(r, x, ·)| ≤ CΦ(T/α, x − y)`.
- The second pointwise display (p. 388) with "the semigroup property, together with Lemma A.4"
  (p. 388) in `z`: `integral_B_le` (`Lemma919Step2B.lean`), the bound `√t′|∂_{x_k}Q| ≤ CΦ(t′/β, ·)` of (9.70)
  (`display_9_90_Q`) with (9.94) and Lemma A.4 (`integral_9_95`). Status: as printed, at `O_σ` for every `d`.
- The third term `B̄` (filled gap, recorded in erratum L919-S2: the second display at `t′ = T` has `∂_{x_k}Q(T, z, y)`, not
  `∂_{x_k}Q(T, x, y)`): `integral_Bbar_le` by (9.94) at time `T` (`display_9_94`) and Lemma A.4 in `z`
  (`aeOsBound_integral_abs_sub_mul`) with `|z − y| ≤ |x − y| + |z − x|` (`integral_one_add_div_greenGauss_le`), and
  `|∂_{x_k}Q(T, x, y)| ≤ CT^{−1/2}Φ(T/β, x − y)` by (9.70), `(1 + |x − y|/√T)Φ(T/β, ·) ≤ CΦ(T/α, ·)`. Status: route
  deviation, erratum L919-S2.
- The bound at one time, `step2_pointwise` (`Lemma919Step2B.lean`): for `1 ≤ t′`, `0 < r ≤ 2`,
  `∫|(K(t′, z, y) − K̄(z))P(r, x, z)| dz ≤ O_σ(C dimLog(1 + T)T^{−1/2}Φ(T/α, x − y))` (`integral_step2_le` adds the
  three parts; `step2_det`: the deterministic bound at one field, with the integrability of the corrector factors of
  `B`, `B̄` as hypotheses). The branch `s ∈ [1, 2)` of L919-tau uses its variant `step2_pointwise_short` (with
  `integral_A_abs_le`, `Lemma919Short.lean`). Status: departure from the printed proof, erratum L919-S2.
- (9.102) after integration in time (p. 388), `display_9_102` (`Lemma919Step2.lean`), for `s ≥ 2`:
  `step2_det` at every `t′`, Lemma A.4 on `[T − 2, T − 1] × ℝ^d` (`aeOsBound_integral_abs_sub_mul_prod`, with (9.94)
  at times `t′` and `T`; slices by `integrable_prod_Ioc_le`). The right side has `dimLog d (1 + t + s)`: the printed
  `log^{1/2}(1 + t + s)` for d = 2 (p. 387), no factor for d > 2; d > 2 is proved at `O_σ` (σ < 2),
  the printed `O_{2+δ}` is not needed by (9.82). Status: departure from the printed proof, erratum L919-S2.
- Print slip (recorded in erratum L919-S2): the right side of (9.102) reads `Φ((t + s)/α, z − y)` (p. 387) with `z` integrated out; read `x − y`, as in (9.82) and (9.86). The same slip is on the right of (9.98),
  (9.100) and (9.101); the Lean reads `x − y` throughout.
- The objects: the potentials are assumed almost surely continuous and jointly measurable, as in the rest of Lemma 9.19
  (the transfer to the potentials of `lemma_9_19_statement` goes with the assembly, `Lemma919Transfer.lean`); the
  differentiability of `m(·, y)` (Lemma 9.14) is a hypothesis of the almost sure bounds, as in `display_9_97`.

## Section 5.4: Theorem 5.26, steps 1-12 and `theorem_5_26` (`Ch05/Sec04/Theorem526*.lean`)

- Status: printed route for steps 1, 3-5, 7, 8, 10 (the countable Lemma 5.28) and 11 (filled gaps stated below); step 2:
  departure from the printed proof (erratum E-5.26-S2), DEVIATIONS.md; step 9 (a) (Remark 5.31, uniformly): the same erratum;
  step 9 (b) (the variance); step 9 (c) by `exists_parameters_526`; step 12: departure from the printed proof (erratum E-5.26-S12).
- `theorem_5_26` is in Lean (`Ch05/Sec04/Theorem526.lean`, rows below); these modules prove the steps of the printed
  proof for abstract fields (jointly measurable, bounded), which the assembly takes from the joint version of `J₁` and
  `LocalizedFieldInput`.
- Step 1 ((5.85)): `tendstoInDistribution_of_localization_526`. The difference of the weighted fluctuations is bounded by
  Lemma A.4 (`abs_weightedFluct526_sub_le`), tends to zero in probability when `r^{d/2} c(r) → 0`
  (`tendstoInMeasure_of_osBound_526`, by Lemma A.1), and Slutsky's lemma transfers the convergence in law.
- Step 2 (Lemma 5.2): `tendstoInDistribution_pi_of_forall_sum_526` is Lemma 5.2 (1) along `r → ∞` (Mathlib's Cramér–Wold
  theorem on sequences, via `tendsto_iff_seq_tendsto`). Departure from the printed proof (erratum E-5.26-S2):
  `tendstoInDistribution_of_entryWeights_526` reduces to vector weights `(F_b)_b`, not to one weight `f`
  (DEVIATIONS.md).
- Steps 3-5: `osBound_step345_526` ((5.88) with Lemma A.4, the identity `∫ f(x)(Φ_{rx} ∗ J) dx = r^{-d} ∫ g J`, the
  decomposition (5.122)). The defect of the library's (5.88) is `CA r₁^{-γ}` (Theorem 4.6 (i) at the exponent `γ`).
- (5.123): `abs_weight526_sub_le`, for `|y - y'|² ≤ t` (the print: `|y - y'| ≤ r^η`; cubes of side `r^κ ≪ r^η`).
- Step 7, the Jensen bound after (5.124): `summable_and_tsum_sq_weight526_factor_le`; the lattice sum of the heat kernel
  is a filled gap.
- Step 7, (5.124): `exists_centeredOsBound_tsum_cellDiff526`. Each cell term is `θ'_k L^d` times the block of (5.90)
  with the weight `(g - g(Lk))/θ'_k` (clamped, of modulus at most one by (5.123)), then Lemma 5.29 (i)
  (`blockCLT_holds`), Lemma A.9 (`exists_centeredOsBound_of_osBound_abs`) and Lemma A.12 for the pathwise series
  (`centeredOsBound_tsum_cells_526`: the `L²` sum of `exists_l2Sum_centeredOsBound_lattice` agrees a.s. with the
  pathwise sum, a filled gap). Scale `C (L/√t) (r^d ∫ f²)^{1/2}`, `L = r^κ`.
- Step 8, (5.125): `exists_centeredOsBound_tsum_frameTerm526`, the same with Lemma 5.29 (ii) (`blockBoundary_holds`) on
  the frames removed by the trimming (`trimmedCube`, width `2t₁^{1+δ} + 2`); scale
  `C L^{-(1-β)/2} (r^d ∫ f²)^{1/2}`.
- Step 10, "an immediate generalization of Lemma 5.28" for the countable lattice: `isNearGaussian_tsum_526` (finite part
  by `lemma_5_28_sum`, tail `𝒪_s`-small by Lemma 5.30, constant `Σ c + ε` for every `ε > 0`; the form of the
  generalization is a filled gap). `CenteredOsBound.integral_eq_zero_526`: a centered bound has mean zero (filled gap).
- Step 11: `abs_riemannSum_weight526_sub_le` (the Riemann sum, error `C r^{-(η-κ)}`; the print has `r^{-2(η-κ)}`, (5.123)
  gives the first power, harmless since only the limit is used) and `tendsto_integral_sq_weight526`
  (`r^{-d} ∫ g² → ‖f‖²₂`, not printed: parabolic scaling and the `L²` continuity of the heat flow).
- Step 9 (a), Remark 5.31 (pp. 230–231) as used on p. 233: `remark_5_31_uniform_526`
  (Theorem526Remark531.lean). Departure from the printed proof (erratum E-5.26-S2): uniformly in `z`, in `λ ∈ [-1, 1]^B` (finite net
  `-1 + 2j/M`, Lemma 5.29 (i) `exists_osBound_abs_comboIntegral_cube` for the block of `(M/2)(λ - λ')`, Lemma 5.30),
  in the scale `t ∈ [R^η, R^b]` (Lemma 5.29 (iii) `exists_osBound_abs_comboIntegral_change`, Lemma 5.30) and in the set
  `□_{R-R^β}(z) ⊆ S ⊆ □_R(z)` (Lemma 5.29 (ii) `exists_smallCentered_comboIntegral_frame`, Lemma 5.30). The net is
  `exists_isNearGaussian_comboBlock_uniform_526` and the Lemma 5.30 step `exists_isNearGaussian_add_small_526`. Helpers:
  `exists_isNearGaussian_comboBlock_526` ((5.106) with one `σ` for all `λ₂`, `c`, uniformly in `z`),
  `IsNearGaussian.le_of_centeredOsBound_526` (the variance bound `v ≤ 2c + 2θ²`, a filled gap),
  `comboIntegral_eq_add_sub_526`, `comboIntegral_const_mul_526` (linearity in the coefficients, filled gaps).
- Step 9 (b), the variance (p. 231, "we let σ² be the variance of this Gaussian"):
  `map_polarCombo_eq_gaussianReal_526` (Theorem526Variance.lean). With the vector weights of erratum E-5.26-S2 the
  variance `σ(λ)²` of the combination blocks at the polarization points `(v_b/3, v'_b/3)` is identified with the law
  `μ` of (5.72): `Σ_b λ_b Q(v_b, v'_b)` has law `N(0, 81 σ(λ)²)` under `μ` (uniqueness of limits in law, with
  (5.85) and Lemma 5.29 (iii) as in Proposition 5.25: `negligible_versionFluctuation_sub_polarBlocks_526`);
  `integral_sq_polarCombo_526` (the second moment). Filled gaps: `polarCoeff`, `sum_polarCoeff_mul`,
  `polarCombo_polarCoeff` (the polarization `Σ_b c_b(p, q) Q(v_b, v'_b) = Q(p, q)`), `polarCombo_sum`,
  `nine_mul_comboBlock_polar_526`, `Negligible.tendstoInMeasure_526`.
- Step 9 (c) (Theorem526Assembly.lean): step 1 for one weight as a difference tending to zero in
  probability, `tendstoInMeasure_weightedFluct526_sub` (any weight; `weightedFluct526_eq_zero_of_integral_abs`
  for `∫ |f| = 0`); steps 3-5 for one weight in the same form,
  `tendstoInMeasure_weightedFluct526_sub_weight` (the difference is `r^{d/2} (D - E D)`,
  `weightedFluct526_sub_eq_centered`, Fubini `integrable_integral_mul_and_swap_526`; `D` bounded by
  `osBound_step345_526`); step 1 at the polarization points,
  `tendstoInMeasure_weightedFluct526_version_sub_familyJ1` (the version at `(v_b, v'_b)` is 9 times the version at
  `(v_b/3, v'_b/3)`, then (5.85) there: `osBound_abs_heatVersion_sub_familyJ1`, in
  Proposition525Steps.lean); the decomposition (5.122) + (5.124) + (5.125) + trimmed blocks, pathwise,
  `hasSum_trimmedTerm526`; the cell and frame series times `r^{-d/2}` tend to zero in probability,
  `tendstoInMeasure_tsum_cellDiff526`, `tendstoInMeasure_tsum_frameTerm526` (with
  `tendstoInMeasure_of_centeredOsBound_526`). Toward step 10 for the trimmed blocks: `iIndepFun_trimmedCombo526`
  (independence), `isNearGaussian_mul_comboIntegral_526` (scaling of a block of Remark 5.31),
  `centeredOsBound_tsum_sub_sum_526` (the tails of a series of Lemma A.12 are `𝒪_s`-small, the hypothesis of
  `isNearGaussian_tsum_526`; filled gap), `exists_centeredOsBound_mul_comboIntegral_526` (Lemma 5.29 (i) and A.9 for a
  block); step 10 for the trimmed blocks at one scale, `isNearGaussian_tsum_trimmedCombo526`, with Remark 5.31 on
  each trimmed block, `isNearGaussian_trimmedCombo_of_remark_526`; the lattice bounds of the vector weight,
  `latticeBound_weight526` (filled gap); the main sum at one scale, `isNearGaussian_mainSum526`
  (`N(Σ_k a_k² ς(g(Lk)/m_k)², l/2, 81 |B| e^{5d} Σ_b ∫ |f_b| c + ε)`, with `abs_comboIntegral_le_526`); the
  variance of a block, `sq_mul_variance_eq_526` (`a_k² ς(g(Lk)/m_k)² = r^{-d} L^d ∫ polarCombo(g(Lk))² dμ` by
  step 9 (b); `polarCombo_const_mul_526`). Step 11 along the parameters: `tendsto_riemannSum_sq_weight526`
  (`r^{-d} L^d Σ_k g(Lk)² → ‖f‖²`), and for products by polarization, `tendsto_riemannSum_mul_weight526`
  (`weight526_linear_526`; filled gaps). Steps 9-11 along `r`: the main sum `mainSum526` is eventually
  `N(mainVar526, λ₁, c)` for every `λ₁`, `c > 0`, `eventually_isNearGaussian_mainSum526` (Remark 5.31 uniformly at
  `R = L(r) → ∞`); step 9 (b) for every combination, `eq_integral_sq_polarCombo_526`
  (`81 ς(λ)² = E_μ[(Σ_b λ_b Q_b)²]`), with the moments `memLp_entry_526`, `memLp_quadFormValue_526`,
  `memLp_polarCombo_526`, `integral_sq_polarCombo_eq_sum_526`, `integral_sq_polarCombo_le_526` (the bound
  `ς(λ)² ≤ K`; filled gaps); the decomposition of the main sum, `mainSum526_eq`; the variance limit,
  `mainVar526_eq`, `tendsto_mainVar526` (`→ Σ_{b,b'} E_μ[Q_b Q_{b'}] ∫ f_b f_{b'}`, `polarMoment526`); the
  Gaussian limit with converging variances, `tendstoInDistribution_gaussianReal_of_isNearGaussian_tendsto_526`
  (steps 10-11; filled gap). Steps 3-5 at a polarization point for the localized family,
  `tendstoInMeasure_weightedFluct526_familyJ1_sub_526` ((5.88) from `LocalizedAdditivityInput` at `r₁ = t₁(r)`,
  `R = r^η`, `ρ = √(R² - r₁²)`; `rpow_half_mul_inv_pow_526`). Steps 1-9 for a bounded vector weight: the sum of the
  weighted fluctuations of the version at the polarization points minus the main sum tends to zero in probability,
  `tendstoInMeasure_sum_version_sub_mainSum526` (step 1, steps 3-5, `mainSum526_eq`, (5.124), (5.125); the
  components with `∫ |F_b| = 0` by `weight526_eq_zero_of_integral_abs`; filled gaps `measurable_tsum_of_summable_526`,
  `negligible_of_tendstoInMeasure_526`, `negligible_of_eventually_zero_526`).
  Steps 10-11 for a bounded vector weight: `tendstoInDistribution_sum_version_526` (ς from `remark_5_31_uniform_526`,
  step 9 (b) `eq_integral_sq_polarCombo_526`, the main sum along r, `tendsto_mainVar526`, the Gaussian limit and
  Slutsky with `tendstoInMeasure_sum_version_sub_mainSum526`; the main sum is replaced by an a.e. measurable
  representative, `IsNearGaussian.aemeasurable_526`); any bound by scaling and the case `∫ |F_b| = 0` for every b,
  `tendstoInDistribution_sum_version_bdd_526`. The parameters of step 9 (c), `t₁ = r^e`, `L = r^κ`,
  `t = r^{2η} - r^{2e}`: `exists_parameters_526` (filled gaps `eventually_const_mul_rpow_le_526`, `trimWidth_rpow_le_526`,
  `sq_bounds_526`, `tendsto_sq_div_sq_526`, `tendsto_rpow_div_sqrt_526`, `eventually_parM_526`). The white noise
  (the white-noise form of (5.77)): the variance identity `sum_integral_inner_quadNoiseTest_eq_526`
  (`integral_quadFormValue_mul_eq_526`) and (5.77) jointly for the version,
  `tendstoInDistribution_version_whiteNoise_526` (step 2 by `tendstoInDistribution_of_entryWeights_526`; filled gaps
  `tendstoInDistribution_congr_limit_526`, `tendstoInDistribution_congr_eventually_526`,
  `tendstoInDistribution_zero_526`, `weightedFluct526_const_mul`, `memLp_two_of_abs_le_one_526`).
  (5.77) jointly for `J₁` (`Ch05/Sec04/Theorem526.lean`): `j1WeightedFluctuation`, `j1PointFluctuation`,
  `tendstoInDistribution_j1WeightedFluctuation_526` for `η > etaPrime526 d = η₁(1 + δ)` with
  the window of `proposition_5_25` (κ = (η₁(1+δ) + η)/2, b = η₁/κ, β = (b(1+δ) + 1)/2), `J₁ = V` a.s.
  (`tendstoInDistribution_congr_ae_526`) and bounded representatives of `f_k ∈ L¹ ∩ L^∞`
  (`exists_bounded_rep_526`).
  Theorem 5.26 step 12 ((5.78) from (5.77), p. 234; departure from the printed proof, erratum E-5.26-S12,
  DEVIATIONS.md): `tendstoInMeasure_j1PointFluctuation_sub_526` (`Ch05/Sec04/Theorem526.lean`),
  for every `p, q` and `η ∈ (η', 1)`, `η' = etaPrime526 d`, with the intermediate exponent
  `ζ = (max(η, 1 − 4(1−η)/d) + 1)/2`, in `O_s` bounds as in the erratum: (5.87) in `O_s` form,
  `JointVersionAdditivity` (from `jointVersionAdditivity`, Theorem 4.6 (i) and Lemma A.3 (i)) at the window of
  `proposition_5_25` (`blockWindow_526`: `s = 3/2`, `γ = (9d+1)/16`, `ηγ > d/2` by `half_lt_mul_gamma_526`), three
  times, at the scales `(r^η, √(r² + r^{2η}))`, `(r^ζ, r)` and `(r^ζ, √(r² + r^{2η}))`; Theorem 4.6 (iii) at `r^ζ`
  (`uniformFluctuationJ1_holds`) integrated against `|Φ(r² − r^{2ζ}) − Φ(r² + r^{2η} − r^{2ζ})|` by Lemma A.4
  (`osBound_integral_mul_lemma536`); the heat-kernel bound `∫ |Φ(t₁, x) − Φ(t₀, x)| dx ≤ C (t₁ − t₀)/t₀` for
  `t₀ ≤ t₁ ≤ 2t₀` (`integral_abs_euclideanHeatKernel_sub_le_526`, by the mean value inequality with
  `euclideanHeatKernel_le_of_mem_Icc_526`, `abs_heatKernel_timeDeriv_le_526`, `le_exp_half_526`); the triangle
  inequality for `O_s` (`osBound_add`); the centring `|E X| ≤ E|X| ≤ C θ` for `X = O_s(θ)`
  (`OsBound.integral_le_of_nonneg`): the decomposition `abs_step12_le_526` (majorant `step12Majorant526`) and the bound
  at one scale `osBound_step12_526` (rate `step12Rate526`, `step12_scales_526`), so `D_r = O_s(θ_r) + C θ_r` with
  `θ_r → 0`, and convergence in probability by `tendstoInMeasure_of_osBound_526`. Also the change of variables
  `x ↦ r x` (`integral_heatKernel_one_mul_smul_526`), `J₁ = V` a.s. with the quadratic dependence on `(p, q)`
  (`j1Point_sub_j1Weighted_ae_eq_526`), the transfer from the version of `JointVersionAdditivity` to `V`
  (`ae_ae_eq_of_forall_ae_eq_526`, `osBound_of_aeOsBound_ae_eq_526`); filled gaps `integrable_of_abs_le_526`,
  `measurable_integral_mul_526`, `measurable_integral_left_526`, `abs_integral_mul_le_526`,
  `integrable_mul_of_abs_le_526`, `integral_integral_mul_swap_526`, `eventually_rpow_sq_le_half_526`,
  `rpow_half_mul_rpow_rpow_526`, `rpow_step12_heat_526`, `heatL1Const526`.
  Theorem 5.26: `theorem_5_26`, with
  `η' = etaPrime526 d` (`etaPrime526_mem`); the last sentence of step 12 (the joint law, Remark 5.4, p. 234)
  by Slutsky's lemma
  (`tendstoInDistribution_of_tendstoInMeasure_sub`, `tendstoInMeasure_pi_526`) from (5.77) jointly for the weights
  `(f_k)_k` and `(φ_l)_l` (`tendstoInDistribution_j1WeightedFluctuation_526`; `φ_l ∈ L¹ ∩ L^∞` by
  `heatKernel_le_526`) and step 12 for each `l`.

## Section 3.3: Lemma 3.9 (`Ch03/Sec03/Lemma39.lean`, `Ch03/Sec03/Lemma39Proof.lean`)

- **Lemma 3.9** (`QSH.lemma_3_9`, module `Ch03/Sec03/Lemma39Proof.lean`): one `δ(s, d, Λ) > 0` and one random
  scale `X_s ≤ O_s(C)` for every `k`, the constants `C(k)` chosen before the law; for every polynomial `p` of degree
  at most `k` (an `MvPolynomial` of total degree `≤ k`) there is `u ∈ A_k[p]` with
  `‖u − p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for `R ≥ X_s`. `A[p](B_R)` and `A_k[p]` are `IsSourceSolutionBall`
  and `solutionGrowthSpaceSource` (module `Ch03/Sec03/Lemma39.lean`), with the coefficient `ā` of the right side.
- Route: the printed one, the proof of (3.46) (p. 95): the reduction to homogeneous parts with
  `A_k[p₁] + A_k[p₂] ⊆ A_k[p₁ + p₂]`; Step 1, (3.52) with the right side −∇·(ā∇p), `equation_3_52_source`, by
  Theorem 2.18 with a smooth source (rows F-2.18s-1.61, F-2.18s-1.63, DEVIATIONS.md); Step 2 by compactness,
  `implication_346_source`, with (3.53) (`bound_353`), (i)_{k−1} and (iii')_{k−1} from `theorem_3_8_uniform`.
  Filled gaps, stated in the docstrings: Caccioppoli on `v_n − v_{j+1}` (Lemma C.2 has no right side), Rellich on balls
  (`RellichBall.lean`), the weak limit of the gradients (`H1WeakLimit.lean`), the diagonal subsequence in product
  form (`SolutionLimitCompact.lean`), and the dyadic radii to every `R ≥ X`.
  Status: printed route.

## Section 3.3: Corollary 3.10 (`Ch03/Sec03/Corollary310.lean`, `Ch03/Sec03/Corollary310Dimension.lean`)

- **Corollary 3.10** (`QSH.corollary_3_10`, `QSH.corollary_3_10_affine`): (i)_k, (ii)_k and (iii)_k
  with one `δ ∈ (0, ½]` and one random scale `X_s ≤ O_s(C)` for every `k`, the constants `C(k)`
  chosen before the law; `A[p]`, `A_k[p]` are `IsSourceSolutionBall`, `solutionGrowthSpaceSource`
  of Lemma 3.9 and `P_k` is `polynomialFunctions`. (3.80) is `equation_3_80` (`Equation380Statement`,
  Ch03/Sec03/Corollary310Dimension.lean): almost surely, for every `k` and `p ∈ P_k`, `A_k[p]` is
  nonempty and the dimension of its direction modulo a.e. equality (`vectorSpan` of its image in the quotient) is
  `dim A_k` with the count of (3.42); by the printed route: (ii)_k (Lemma 3.9), linearity
  (`vectorSpan_mkQ_solutionGrowthSpaceSource`, from `A_k[p] = v + A_k`) and `equation_3_42` (Theorem 3.8).
- Route: the printed one ("the lemma and linearity reduce the statement to Theorem 3.8"). (ii)_k is
  Lemma 3.9. For (i)_k and (iii)_k, `p` is replaced by its projection `Tp` onto a complement of the
  `ā`-harmonic polynomials (`A_k[p]` depends only on `∇·ā∇p`), Lemma 3.9 is applied to `Tp` and
  Theorem 3.8 (i), (iii) to the difference. The two bounds used for the projection,
  `‖Tp‖_{L̲²(B_R)} ≤ C‖p‖_{L̲²(B_R)}` and `‖Tp‖_{L̲²(B_R)} ≤ C R²‖∇·ā∇p‖_{L̲²(B_R)}`, are filled gaps: they
  are proved for the Laplacian by finite dimension and homogeneity, and carried to `ā = M Mᵀ` by
  `x ↦ M⁻¹x`, so that `C(k, d, Λ)` does not depend on `ā`.
- Departure from the printed proof (erratum E-3.10-scale): (3.79) is stated with R^{j+2}‖∇^j f‖_{L^∞(B_R)} (j < k)
  in place of the printed R^j (a factor R² is missing in the print: the f-bracket must be scaled
  like ‖u‖, since u(R·) solves an equation with right side R²f(R·)); the Hölder term
  R^{k−1+β}[∇^{k−1}f]_{C^{0,β}(B_R)} is omitted because ∇^{k−1}f ≡ 0 for f = −∇·(ā∇p), p ∈ P_k.
  The printed R^j form is plausible for the corollary but unproved; it is false for (3.83).
  Status: proved; printed route except the erratum E-3.10-scale (DEVIATIONS.md); (3.80) by `equation_3_80`.
## Section 3.5: Lemma 3.30 (`Ch03/Sec05/HalfBall*.lean`, `Ch03/Sec05/Lemma330.lean`)

- **Lemma 3.30** (`QSH.lemma_3_30`, Ch03/Sec05/Lemma330.lean, pp. 108–109): the
  representative `v` of `u` is smooth in `E_R` and `|∇^k v| ≤ C R^{-k} ‖u‖_{L̲²(E_R)}` on `E_{R/2}`, `C(k, d, Λ)`.
- Proof: as printed. The rotation to `e = e_i` (Householder reflection) with the antisymmetric part of `ā` dropped
  (filled gap); `u_m = (∇')^m u` solves the same problem (`HalfBallZeroSolution.tangential`); the Caccioppoli estimate at the
  flat part (`halfBall_caccioppoli`) and its iteration (3.123) (`halfBall_tangential_iterate`, `N` steps of size
  `R/(4N)`); the normal derivatives by the equation (`scalarRms_tangentialDeriv_le_of_tangential`); the smooth
  representative (filled gap: Weyl's lemma, `exists_contDiffOn_of_constant`). Filled gap: Morrey (box Sobolev): Morrey's
  inequality for sufficiently large m (p. 109) in the form of the Sobolev inequality on boxes and Cauchy–Schwarz,
  `m ⩾ d` (no DEVIATIONS row).
  Status: as printed; filled gap: Morrey (box Sobolev).

## Section 3.5: Lemma 3.29 (`Ch03/Sec05/Boundary*.lean`, `Ch03/Sec05/Lemma329*.lean`)

- **Lemma 3.29** (frozen `lemma_3_29_statement`, Ch03/Sec05/Lemma329to332Statements.lean, p. 108): proved,
  `QSH.Lemma329.lemma_3_29` (Ch03/Sec05/Lemma329.lean), from `upToFlat` ((3.119) for `R ≤ R₀`, `g(0) = 0`,
  `∇g(0) = 0`), `upTo_of_upToFlat` (subtracting the tangent plane of `g`) and `lemma_3_29_of_upTo` (large `R`).
- Steps 1-2 (pp. 109–110): chart with `∇ψ(0) = 0`, (3.124)-(3.127), the flattened equation (BoundaryChartNormal,
  BoundaryFlattening).
- Step 3 (pp. 110–111), the comparison problems (Lemma329Comparison.lean): the Dirichlet problems (3.128), (3.130) on a bounded open
  set for a symmetric elliptic field (`exists_fieldDirichlet_solution`); the `H¹₀` energy estimate behind (3.129) and
  (3.131) (`integral_euclideanSq_le_of_H01`); "the ellipticity of b is dictated by a" from (3.126)
  (`flattenedCoefficient_elliptic_of_chartBall`).
- Step 3 (pp. 110–111, (3.128)-(3.133)): `Lemma329.step3` (Lemma329Small.lean), on the flat half ball `E_{R/8}`
  with `ā = QAQᵀ`; the Caccioppoli step (3.129) is done in the `x` coordinates on `B_{R/2} ∩ U`
  (`integral_caccioppoli`) and transported by the volume-preserving `Ψ`; Poincaré on a cube containing `E_{R/8}`.
- Step 4 (p. 111): `Lemma329.flat_decay` (Lemma329FlatDecay.lean) proves `FlatDecayStatement`.
- Filled gap (affine classes under the chart, Lemma329.lean `transfer_top`, `transfer_small`, `bound_Ir`,
  `bound_J`): the book passes between the excesses of `u` on `B_s ∩ U` and of `ũ = u ∘ Ψ` on half balls without
  comment; here `|(Qᵀp)·Ψ(y) − p·y| ≤ |p| H s^{1+γ}` (3.124), `|p|` is bounded by the slope of a linear function on a
  half ball and absorbed for `R ≤ R₀`, and the volumes of `Φ(B_s ∩ U)` are compared with half balls through
  `E_{s/2} ⊆ Φ(B_s ∩ U) ⊆ E_{2s}`. The scales `θ ∈ (1/16, 1/8]` use `regime3` (volume ratios only). No erratum id,
  no statement change.
- Filled gap (3.29, R beyond the chart scale): the printed proof covers
  `R ≤ c r₀`; `R > c r₀` by volume ratios and the `L²` Poincaré bound on `U`, using that `U` is connected
  (`Lemma329.lemma_3_29_of_upTo`, Lemma329Large.lean: (3.119) for `R ≤ R₀` gives it for every `R`). No erratum id,
  no statement change.
  Status: printed route with the filled gaps above and the erratum E-3.29-gnorm (DEVIATIONS.md).

## Section 3.5: Lemma 3.31 (`Ch03/Sec05/Lemma331*.lean`, `Ch03/Sec05/GraphCylinder*.lean`)

- **Lemma 3.31** (`lemma_3_31_statement`, Ch03/Sec05/Lemma329to332Statements.lean, pp. 111–112): proved (as corrected by errata
  E-3.31-bc and E3-31-large), `QSH.lemma_3_31` (Ch03/Sec05/Lemma331Final.lean), from `lemma_3_31_of_class` with the class form of Theorem 2.18
  (`theorem218ClassStatement_holds`) and the boundary Meyers estimate (`boundaryMeyers_holds`).
- Route: the printed one (Theorem 1.17 and Theorem 2.18 on `B_{εR} ∩ U` after rescaling, the boundary Meyers
  estimate from Theorem C.7). Filled gap (L331-unif): the constants `C`, `X` of the two displays (p. 112) do
  not depend on `t = εR`; the class versions of Theorems C.7 (`theorem_C_7_zero_uniform`), 1.17 and 2.18 over
  sandwich domains and Lipschitz graph cylinders.
- Departure from the printed proof (errata E-3.31-bc and E3-31-large): the hypothesis `u = g on B_{εR} ∩ ∂U` is added; the conclusion
  is stated for `εR ≤ T(U)`.
  Status: printed route with the filled gap L331-unif and the errata E-3.31-bc, E3-31-large
  (DEVIATIONS.md).
- Domain: `U` is any `C^{1,γ}` domain with `0 ∈ ∂U`, as printed; no boundedness (not in FROZEN.md). The proof needs only
  that `∂U` is null (`Lemma331DataExtension.volume_frontier_eq_zero`, for every `C^{1,γ}` domain: the layer
  bound `exists_volume_frontier_layer_ball_le` in a chart ball and `measure_null_of_locally_null`); a boundedness
  hypothesis is absent from `exists_chartExtension`, `BoundaryMeyersStatement`, `boundaryMeyers_holds`, `lemma_3_31_of_class`.
  Lemmas 3.29, 3.32 and Theorem 3.26 keep `U` bounded (E-3.26-bounded).

## Section 3.5: Lemma 3.31 at the half space (`Ch03/Sec05/Lemma331HalfSpace*.lean`)

- **Lemma 3.31 at `U = H_e`** (`lemma_3_31_half_space_statement`, Ch03/Sec05/Theorem338Statements.lean,
  pp. 111–112 with `U = H_e`, p. 114): proved, `QSH.lemma_3_31_half_space` (Ch03/Sec05/Lemma331HalfSpace.lean).
- Route: the printed one, as in the library's proof of `lemma_3_31_statement` (`lemma_3_31_of_class`): the boundary
  Meyers and Caccioppoli estimates (the two displays, p. 112) and Theorem 2.18 on the class `G_{1/20}` on the
  sandwich domain `B_{t/2} ∩ H_e ⊆ 2tV ⊆ B_{7t/8} ∩ H_e`, `t = εR` (`lemma331_at_scale`, `lemma331HalfSpaceSmall`,
  Lemma331HalfSpaceSmall.lean). `H_e` is a `C^{1,1}` domain with `∂H_e = {x·e = 0}` (Lemma331HalfSpaceGeometry.lean).
- Filled gap (p. 112 at `U = H_e`): the boundary Meyers estimate with `δ(d, Λ)`, `C(d, Λ)` independent of `e`
  (`halfSpaceMeyers`, Lemma331HalfSpaceMeyers.lean): the library's `boundaryMeyers_holds` step by step, with the
  extension `g ∘ π_e` of the boundary data (`π_e` the orthogonal projection onto `∂H_e`, `|∇(g ∘ π_e)| ≤ |∇g ∘ π_e|`,
  `u = g` on `B_t ∩ ∂H_e` gives `u = g ∘ π_e` there; Lemma331HalfSpaceExtension.lean) in place of the chart extension
  (which holds at small scales and has a constant depending on `U`).
- Filled gap (pp. 111–112, all scales): the small-scale result holds for `εR ≤ T(e)`; for `εR > T` the dilation
  `x ↦ λx`, `λ = εR/T`, preserves `H_e`, `R` and the random scale, maps `a(·/ε)` to `a(·/(ε/λ))`, and multiplies every
  term of (3.136) by `λ⁻¹` (`lemma_3_31_half_space`, module docstring of Lemma331HalfSpace.lean).
  Status: printed route with the filled gaps above; no erratum, no statement change.

## Section 3.5: Lemma 3.35, Lemma 3.37 and Theorem 3.38 (`Ch03/Sec05/Theorem338Statements.lean`)

- Status: Lemma 3.35 proved (`lemma_3_35`, `lemma335Statement_holds`,
  `Ch03/Sec05/Lemma335.lean`), Lemma 3.37 proved (`lemma_3_37`, `lemma337Statement_holds`,
  `Ch03/Sec05/Lemma337.lean`), Theorem 3.38 proved (`QSH.theorem_3_38`, `Ch03/Sec05/Theorem338.lean`; rows
  below). `halfSpace e` is `H_e`, `E_r = ball 0 r ∩ halfSpace e`;
  `halfSpaceHarmonicSpace` and `halfSpaceGrowthSpace` are `Ā_k(H_e)` and `A_k(H_e)` (pp. 114, 116; the
  first display's `u ∈ A(ℝ^d)` read as `Ā(H_e)`). `Lemma335Statement` (3.144), `Lemma337Statement`
  (3.145)-(3.146), with `γ ∈ (0, 1]` and `g` of class `C^k` quantified, `Theorem338Statement` (3.147)-(3.150) in the
  form of `theorem_3_8_uniform`, its constants depending on `s` (E-T38c-enlarge, extended to Theorem 3.38; DEVIATIONS.md). `lemma_3_31_half_space_statement`: the printed Lemma 3.31 at `U = H_e` (needed by Exercise 3.39).
- The proofs: erratum E-3.35-q (the step "we may assume `q = 0`", p. 115,
  needs `‖q‖_{L̲²(E_r)} ⩽ C ‖u‖_{L̲²(E_r)} + C r^{k+γ} [∇^k g]_{C^{0,γ}}`, which is not printed; filled by a
  Green-identity duality bound); the display of Lemma 3.37 has print slips (`B_t` for `E_t`, the power of `2`, `α = 0`);
  Exercise 3.39 uses mixed-degree forms of Lemmas 3.35 and 3.37 (filled gap).
- Names: the helpers of the Lemma 3.35/3.37 files shared between files are in the namespace `QSH.HalfSpace335`
  (`GramIndex`, `gramMono`, `gramMatrix`, `gramConst`, `gramCoeff`, `hyperplaneBump`, `continuous_euclideanSq_gr`,
  `contDiff_euclideanSq_gr`, `testOp`, `testHessBound`, `comparisonConst`, `exists_comparison`, `abs_ext_le`,
  `h1_eval_poly`, `dot_add_smul_left`, `hasCompactSupport_finset_sum'`, `abs_apply_le_frob`, `polyDivGrad_symmPart`,
  `symmPart_entries_of_bounds`, `polyWeightedL1`, `flatTraceConst`, `traceBoundConst`, `traceBound`,
  `gradient_sub_of_differentiable`, shared by Lemmas 3.35 and 3.37; `dot_self_eq_one`, also used by (3.52) on half
  balls, whose step `(c x) · e = c (x · e)` is `TwoScale.dot_smul_left'`); helpers used
  in one file only are private.
- **Half-space facts** (`Ch03/Sec05/Lemma335HalfSpace.lean`): `H_e` open and convex, its frontier the
  hyperplane `{x · e = 0}`; the divergence theorem on `H_e` (`integral_halfSpace_div`), filled gap (pp. 115–116 use
  integration by parts on `E_r` without comment): `kadlec_flat_divergence` with `γ = 0` after the orthonormal chart
  `halfSpaceChart`; a `C¹` function vanishing on `∂H_e` has zero trace there
  (`vanishesOnFrontierWithin_of_eq_zero_on_hyperplane`); the bridge `g ∘ π_e`
  (`vanishesOnFrontierWithin_sub_comp_halfSpaceProj`, `gradient_comp_halfSpaceProj`); `[∇^k (g − P)]_{C^{0,γ}} =
  [∇^k g]_{C^{0,γ}}` for `deg P ≤ k` (`iteratedHolderSeminorm_sub_poly`).
- **Polynomial traces on `∂H_e`** (`Ch03/Sec05/Lemma335Trace.lean`), filled gap (p. 115,
  "an `ā`-harmonic polynomial `q ∈ Ā_k` agreeing with the `k`-th degree Taylor series of `g`"; (3.142) is
  for `A = I`): `exists_harmonicPolys_trace`, every polynomial of degree `≤ k` on `∂H_e` is the trace of some
  `q ∈ Ā_k`, with `|q| ≤ C(k, d, Λ) ‖τ‖_r` on `B_r` (`‖τ‖_r = ∑ |τ_u| r^{|u|}`, `polyWeightedL1`); the correction
  `x_{i₀}² M` by the downward induction of `monomial_mem_map_polyDivGrad` (`exists_harmonic_flat_correction`) after
  the rotation `halfSpaceFrame`; the bound is used for the erratum E-3.35-q.
- **Taylor polynomial at the boundary point** (`Ch03/Sec05/Lemma335Taylor.lean`), filled gap
  (pp. 115–116, "Lemma 3.30 and the previous display imply the result": the Taylor polynomial of `v_r` at `0 ∈ ∂E_r`
  and its `ā`-harmonicity are not printed): `exists_boundaryTaylorPoly`, for `v` smooth on a convex open `U` with
  `‖D^m v‖ ≤ M_m` on `U` (`m ≤ k + 1`) the limits of the derivatives along `y₀/(n + 1) → 0` give `P` of degree `≤ k`,
  `|v − P| ≤ M_{k+1}‖x‖^{k+1}/(k+1)!` on `U`, and `P ∈ Ā_k` when `∑ A_{ij}∂_i∂_j v = 0` on `U`
  (`sum_fderiv_fderiv_eq_zero_of_hasWeakDivergence` from the weak equation).
- **Taylor remainders with a Hölder seminorm** (`Ch03/Sec05/Lemma335Holder.lean`), filled
  gap (p. 115, `‖q − g‖_{L^∞(B_s ∩ ∂H_e)} ⩽ C s^{k+γ}[∇^k g]` stated without proof):
  `abs_sub_taylorPoly_le` (`|g(p) − T(p)| ⩽ H|p|^{k+γ}/k!`) and `abs_fderiv_sub_taylorPoly_le`
  (`|D(g − T)(p)w| ⩽ H|p|^{k−1+γ}|w|/(k−1)!`) for the degree-`k` Taylor polynomial `T = PDE.taylorPoly g k`, by
  Taylor's formula with Lagrange remainder along `s ↦ sp` (`taylor_ray_of_contDiff`); the symmetry of the iterated
  derivatives of a `C^n` function (`isSymm_iteratedFDeriv_of_contDiff`) and the Frobenius bound
  `|B(m)| ⩽ |B| ∏|m_l|` (`abs_apply_le_frob`).
- **The extension and the comparison** (`Ch03/Sec05/Lemma335Comparison.lean`), filled
  gap (p. 115, the extension and "by testing" are not spelled out): `Ext(R) = R ∘ π_e` with
  `|Ext| ⩽ H r^{k+γ}/k!`, `|∇Ext| ⩽ H r^{k−1+γ}/(k−1)!` on `B_r` (`abs_ext_le`, `euclideanNorm_gradient_ext_le`;
  only `j ⩽ 1` of the printed `∑_j r^j‖∇^j Ext‖_∞` is used); `frob_sub_le_of_iteratedHolderSeminorm` turns a finite
  `[∇^k g]_{C^{0,γ}}` into the pointwise bound; `exists_comparison`: `v_r ∈ u − Ext + H¹₀(O)` `ā`-harmonic with
  `∫_O (u − v_r)² ⩽ C(M₀² + r²M₁²)|O|`, testing by `Lemma329.flat_comparison` (`δ = 0`, symmetric part of `ā`) and
  Poincaré's inequality `setIntegral_sq_le_of_H01`.
- **Bound on the trace of `q` (erratum E-3.35-q)** (`Ch03/Sec05/Lemma335Gram.lean`, `Lemma335TestFn.lean`,
  `Lemma335Duality.lean`, `Lemma335TraceBound.lean`; the filled gap of E-3.35-q): `traceBound`, for a
  symmetric `S` with `|ξ|² ⩽ ξ·Sξ ⩽ Λ|ξ|²`, an `S`-harmonic polynomial `q` with trace `τ` on `∂H_e` and `w`
  vanishing on `B_r ∩ ∂H_e` with `−∇·(S∇w) = 0` in `E_r`, `∑_u |τ_u| r^{|u|} ⩽ C(d, k, Λ) ‖q + w‖_{L̲²(E_r)}`;
  by duality with `Φ_ι(x) = Ψ_ι(r⁻¹Fx)` (`traceTestFn`), Green's identity on `H_e`
  (`setIntegral_eval_mul_testOp`, from `integral_halfSpace_div`), the weak equation tested with
  `Φ_ι ∈ H¹₀(E_r)` (`setIntegral_mul_testOp_eq_zero`), and the invertible Gram matrix of the monomials
  against `θ(|z|²)` (`gramMatrix_isUnit`, `sum_abs_le_gramConst_mul`).
- **Lemma 3.30 and the Taylor polynomial of `v_r`** (`Ch03/Sec05/Lemma335Interior.lean`), filled gap (pp. 115–116, "by Lemma 3.30"): `exists_halfBallTaylorPoly`, Lemma 3.30 for every order
  `m ⩽ k + 1` (the representatives agree on `E_r`, being continuous and a.e. equal), `‖D^m v‖ ⩽ d^m |D^m v|_F`
  (`norm_le_card_pow_mul_frob`) and `exists_boundaryTaylorPoly` on `E_{r/2}`: `P ∈ Ā_k`, `sup_{B_r} |P| ⩽ C‖v_r‖`,
  `‖v_r − P‖_{L̲²(E_s)} ⩽ C(s/r)^{k+1}‖v_r‖_{L̲²(E_r)}` for `s ⩽ r/2`.
- **Assembly of Lemma 3.35** (`Ch03/Sec05/Lemma335Pieces.lean`, `Ch03/Sec05/Lemma335.lean`):
  `exists_chartTrace` (the trace of `T_k g` on `∂H_e`), `scalarRms_halfBall_dir_le`
  (`‖f‖_{L̲²(E_s)} ⩽ (r/s)^{d/2}‖f‖_{L̲²(E_r)}`, p. 115), `vanishesOnFrontierWithin_replacement` (filled gap,
  p. 115: `v_r = (v_r − (u − q) + Ext) + (u − g) + (R − R ∘ π_e) + (T − q)` vanishes on `B_r ∩ ∂H_e`);
  `exists_replacement` (the pieces above with the departure of erratum E-3.35-q from the printed proof: `q` is kept
  and bounded by `traceBound`; DEVIATIONS.md), `lemma335_real` (the triangle inequality of p. 115 with `p = q + P`, for
  `s ⩽ r/2` by the Taylor remainder and for `s > r/2` by `sup_{B_r}|P|`), `lemma_3_35` (the case
  `[∇^k g]_{C^{0,γ}} = ∞` is trivial) and `lemma335Statement_holds`.
- **Lemma 3.35 with `Ā_m`, `m ⩾ k`, and data `g − P₀`** (`Ch03/Sec05/Lemma335.lean`): `exists_replacement`
  and `lemma335_real` for data `g − P₀`, `P₀` a polynomial of degree `⩽ m`, the polynomial `q ∈ Ā_m` with trace
  `T_k g − P₀` and the decay `(s/r)^{m+1}` (the printed proof verbatim; `lemma_3_35` is `m = k`, `P₀ = 0`), and
  `lemma335_of_le` (the form (3.144) with `Ā_m`). Used by Lemma 3.37 (`g − p`, `p ∈ Ā_m`) and by Exercise 3.39.
- **Lemma 3.35 with the trace of its polynomial** (`Ch03/Sec05/Lemma335BoundaryValue.lean`,
  `Ch03/Sec05/Lemma335Interior.lean`, `Ch03/Sec05/Lemma335.lean`): `lemma335_real_trace`
  (`lemma335_real` with `p = T_k g − P₀` on `∂H_e`; `lemma335_real` is its corollary). The printed `p = q + T_r` (pp. 115–116): `q` has trace `T_k g − P₀` by construction,
  and the Taylor polynomial `T_r` at `0` of the replacement `w` (trace `0`) vanishes on `∂H_e`
  (`exists_halfBallTaylorPoly`). Since the smooth representative of `w` (Lemma 3.30) lives in the open
  half ball only, the vanishing is proved pointwise: `abs_le_of_vanishesOnFrontierWithin` (`|w(y + te)| ⩽ t sup|∇w|`
  for `y ∈ ∂H_e`, from the weak trace by the divergence theorem on `H_e` with a shifted cut-off field),
  `eval_eq_zero_of_abs_le_pow` and `eval_eq_zero_of_vanishesOnFrontierWithin` (a polynomial of degree `⩽ k` within
  `K|x|^{k+1}` of such a `w` vanishes on `∂H_e`).
- **Theorem 3.38, Step 4 of (3.47) on `H_e`: the trace of the limit polynomial**
  (`Ch03/Sec05/Theorem338StepFourTrace.lean`, namespace `QSH.HalfSpace358`).
  Filled gap (trace of the Step 4 polynomial): on H_e, Step 4 of (3.47) (pp. 87–92, via 'follows closely
  Theorem 3.8', p. 117) needs the degree-k part of u's trace to equal q on dH_e, which Steps 1-3 (an L2 infimum over
  A_{k+1}, (3.146)) do not give; it is proved from the approximants w_r of (3.145) and Lemma 3.35 with the trace of
  its polynomial (printed proof, pp. 115–116). Pieces: `eval_homogeneousComponent_eq_of_eqOn_hyperplane`
  (restriction to the linear hyperplane `∂H_e` commutes with `π_k`), `exists_approx_close`,
  `exists_trace_poly` (`lemma335_real_trace` on `E_{r/2}`, `‖π_k p_r‖_{L̲²(E_1)} ⩽ K r^{−k}‖w_r − q‖`),
  `eval_eq_zero_of_tendsto` (the polynomials of degree `⩽ k` vanishing on `∂H_e` form a
  finite-dimensional, hence closed, subspace of `L²(E_1)`, and a polynomial vanishing a.e. on `E_1` is `0`),
  and `eval_homogeneousComponent_trace_eq` (the degree-`k` part of the trace `Q` of `u` equals `q` on `∂H_e`).
- **Theorem 3.38, Step 4 of (3.47) on `H_e`** (`Ch03/Sec05/Theorem338StepFour.lean`, namespace
  `QSH.HalfSpace358`), pp. 91–92 via p. 117:
  `implication_347_halfSpace`, the analogue of `implication_347` step by step: Steps 1-3 are
  `HalfSpace347.exists_homogeneous_growth` on the half balls (`family347_halfBall`, `halfBall_open_vol`, `H50` in the
  form of `H50_halfSpace`); `(ii)_k` in the form `HalfStatementII`, with traces, gives `φ_q` with trace `q`; the printed
  "u − φ_q ∈ A_{k−1}" uses the trace `Q − q = (Q − π_k Q) + (π_k Q − q)`, the second part vanishing on `∂H_e`
  (`eval_homogeneousComponent_trace_eq` with `HalfSpaceApprox`; then `vanishesOnFrontierWithin_of_eq_zero_on_hyperplane`
  drops it); `(i)_{k−1}` gives `q̃ ∈ Ā_{k−1}(H_e)`, a.e. on `H_e` an element of `Ā_{k−1}` by (3.143), and
  `p = q + q̃` with (3.27) on half balls. Filled gap (trace of the Step 4 polynomial): on H_e, Step 4 of (3.47)
  (pp. 87–92, via 'follows closely Theorem 3.8', p. 117) needs the degree-k part of u's trace to equal q on dH_e,
  which Steps 1-3 (an L2 infimum over A_{k+1}, (3.146)) do not give; it is proved from the approximants w_r of
  (3.145) and Lemma 3.35 with the trace of its polynomial (printed proof, pp. 115–116).
- **Theorem 3.38, (3.47) on `H_e` above a random scale** (`Ch03/Sec05/Theorem338StatementISucc.lean`, namespace
  `QSH.HalfSpace358`), pp. 87–92 via p. 117:
  `statementI_succ_halfSpace`, `HalfStatementI k` and `HalfStatementII (k+1)` give `HalfStatementI (k+1)`, the
  analogue of `statementI_succ` step by step: `δ = 2/(2m+1) ⩽ δ₀` of `H50_halfSpace` (so `δ < 1`), `θ`, `C` of (3.50)
  at degree `k + 1`, (3.27) on half balls (`scalarRms_homogeneousComponents_halfBall`), the deterministic
  `implication_347_halfSpace` per field (with the filled gap on the trace of the Step 4 polynomial), the random scale
  the maximum of the input scales. Half-space substitution: `lemma_3_31_half_space` supplies `HalfSpaceApprox` for
  that trace, and its scale enters
  the maximum.
- **Theorem 3.38, (3.146)⁰: the flatness over the zero-trace polynomials `Ā_k⁰`** (`Ch03/Sec05/Theorem338Flatness0.lean`,
  namespace `QSH.HalfSpaceFlat0`): `zeroTraceHarmonicPolys A e k`
  (`Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}`, a linear subspace of `Ā_k`, `zeroTraceHarmonicPolys_le`, finite-dimensional),
  `zeroTraceFlatness` and its minimizer `exists_eq_zeroTraceFlatness` (the near-minimizer selection stays in `Ā_k⁰`);
  `lemma_3_37_zeroTrace` ((3.146)⁰, the infimum over `Ā_k⁰` on both sides, Lemma 3.37's printed proof with
  `p ∈ Ā_k⁰` through `lemma335_real_trace` at `g = 0`; `α = 0` as in `lemma337_of_le`) and
  `H50_zeroTrace_halfSpace` (above the random scale of `lemma_3_31_half_space`, the shape of `equation_3_50`).
  Filled gap: Theorem 3.38 is left as Exercise 3.39 ('follows closely that of
  Theorem 3.8', p. 117); on H_e the iteration of the proof of (3.48) (p. 92) is run with the flatness
  of (3.146) taken over the zero-trace polynomials Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The
  printed proof of Lemma 3.35 (pp. 115–116) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor
  polynomial of v_r vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
  infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in (3.146) do not decay
  at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1.
- **Theorem 3.38, the (3.48)-analogue on `H_e` for zero data** (`Ch03/Sec05/Theorem338Implication348Steps.lean`,
  `Ch03/Sec05/Theorem338Implication348.lean`, namespace `QSH.HalfSpace348`),
  pp. 92–93 via p. 117: `implication_348_halfSpace` (deterministic, one field `a`), the model `implication_348`
  step by step on `E_r = B_r ∩ H_e`: (3.146)⁰ above `r₀` (the flatness over `Ā_k⁰` on both sides), `(i)_k` and
  `(ii)_k` on half balls (`(ii)_k` for `p ∈ Ā_k⁰`, the solution with the trace of `p`) give, for every
  solution `u` with zero trace on `B_R ∩ ∂H_e`, some `φ ∈ A_k(H_e)` with zero trace and
  `‖u − φ‖_{L̲²(E_r)} ⩽ C (r/R)^{k+1−δ/2} ‖u‖_{L̲²(E_R)}`, `r ∈ [r₀, R]` (the form of `HalfStatementIIIPrime`).
  `exists_correction_step_halfSpace` (selection in `Ā_k⁰`, a linear subspace of `Ā_k` closed under the
  near-minimizer selection, `exists_eq_zeroTraceFlatness`),
  `isSolutionHalfBall_zero_of_mem_zeroTraceHarmonicPolys` (`(ii)_k` preserves the trace),
  `exists_correction_iteration_halfSpace`, `estimate_3_73_halfSpace`, `scalarRms_growth_of_near_halfSpaceHarmonic`,
  `scalarRms_dyadic_step_halfSpace`, `scalarRms_dyadic_sum_halfSpace`,
  `scalarRms_sub_fixed_le_halfSpace`; the pure real lemmas of the model are reused. Constants: `θ^{−d/2}` of the
  model is written `(1/θ)^{d/2}` (`scalarRms_halfBall_dir_le`), `2^{d/2}` likewise; as in the model, the book's
  `L^∞` bound on `p_{j−1}` enters only through its `L̲²` consequence.
  Filled gap: Theorem 3.38 is left as Exercise 3.39 ('follows closely that of
  Theorem 3.8', p. 117); on H_e the iteration of the proof of (3.48) (p. 92) is run with the flatness
  of (3.146) taken over the zero-trace polynomials Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The
  printed proof of Lemma 3.35 (pp. 115–116) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor
  polynomial of v_r vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
  infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in (3.146) do not decay
  at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1.
- **Theorem 3.38, the (3.48)-analogue on `H_e` above a random scale, zero data**
  (`Ch03/Sec05/Theorem338Implication348Random.lean`, namespace `QSH.HalfSpace348`), pp. 92–93 via p. 117: `halfStatementIIIPrime_of_halfStatements`: `HalfStatementI` and
  `HalfStatementII` at `k` give `HalfStatementIIIPrime` at `k`, as the model `implication_348_random`:
  `H50_zeroTrace_halfSpace` ((3.146)⁰ above the random scale, the role of `equation_3_50`) and
  `implication_348_halfSpace` at `r₀ = max(X_I, X_II, X₅₀, H)` (the book's `r₀ = H ∨ X_s`; `H` deterministic for
  the smallness conditions, `exists_scale_rpow_le_three`; `osBound_max`, `osBound_of_le_const`), with
  `δ ⩽ min(δ_I, δ_II, δ₀)`; `(ii)_k` is used for `p ∈ Ā_k⁰ ⊆ Ā_k(H_e)` with its trace clause at `q = p`. The filled gap
  of the previous row (stated in the docstring); no DEVIATIONS row.
- **Theorem 3.38, the (3.49)-analogue on `H_e` with boundary data** (`Ch03/Sec05/Theorem338Implication349Data.lean`,
  `Theorem338Implication349Replacement.lean`, `Theorem338Implication349Psi.lean`, `Theorem338Implication349.lean`,
  namespace `QSH.HalfSpace349`), pp. 93–94 and
  (3.149) via Exercise 3.39 (p. 117): `implication_349_halfSpace` (deterministic, one field `a`, above
  `r₀ ⩾ X_A ∨ H₃`): `(i)_{k+1}`, `(ii)_k`, `(ii)_{k+1}` (with traces) and the zero-data `(iii')_{k+1}` give `(iii)_k` in the
  frozen ENNReal form (`k ⩾ 1`; `φ = 0` when `[∇^k g]_{C^{0,γ}} = ∞`). Steps: `exists_tracePoly_control` (q with
  trace `T_k g`, Lemma 3.31 at scale R and the trace bound of E-3.35-q), `isSolutionHalfBall_sub_ext`,
  `exists_fieldReplacement`, `step_ext`, `scalarRms_le_of_ext_trace` (the step of (3.146)⁰ at degree 0, iterated),
  `exists_psi_data` ((3.74) with the data term), `exists_phi_of_psi` ((3.49) as printed, (3.75) with the data
  term; `π_{k+1} q_ψ = 0` on `∂H_e` by `HalfSpace358.eval_homogeneousComponent_trace_eq` at degree `k + 1`).
  Filled gap: the (3.49)-analogue with boundary data (stated in the docstrings); no DEVIATIONS row.
- **Theorem 3.38 with one scale, the per-field pieces** (`Ch03/Sec05/Theorem338UniformScale.lean`, namespace
  `QSH.HalfSpace358`), p. 83 and pp. 85–87 via p. 117: `SIh`, `SIIh` (with the trace clause),
  `SIIIph` (zero data), `SIIIh` (the frozen (3.149) body) above a deterministic `r₀`, as the model's `SI`,
  `SII`, `SIIIp`, `SIII`; `sih_mono`, `siih_mono`, `siiiph_mono`, `siiih_mono`; `level_zero_halfSpace` (`k = 0` from
  the per-field conclusions of `statementI_zero`, `statementIIIPrime_zero`, `(ii)₀` by (3.143)); `ii_succ_at_halfSpace`
  ((3.46) above `r₀`, the deterministic core of `statementII_succ_halfSpace`); `enlarge_poly_halfSpace`,
  `enlarge_iii_halfSpace` (below `H`; the data term of (3.149) carried with the same factor). Departure from the printed proof
  E-T38c-enlarge (extended to Theorem 3.38, DEVIATIONS rows E-T38c-enlarge and Theorem 3.38): factors
  `H^{d/2+k}`, `H^{d/2+k+1}`, constants through `H`; the half-ball prefactor `H^{d/2}` is written as an `rpow`.
- **Theorem 3.38 with one exponent and one random scale** (`Ch03/Sec05/Theorem338UniformInduction.lean`, namespace
  `QSH.HalfSpace358`), p. 83 and pp. 84–87 via p. 117: `theorem_3_38_uniform` (model
  `theorem_3_8_uniform`): one `δ = γ₅₂ ∧ δ₀⁰ ∧ δ₁`, constants before `e` and the law, one `X` (the maximum of the
  scales of `statementI_zero`, `statementIIIPrime_zero`, `lemma_3_31_half_space`, `H50_halfSpace`,
  `H50_zeroTrace_halfSpace`, `equation_3_52_halfSpace`; `osBound_max`); for a.e. `a` and every `k`: `SIh`, `SIIh`
  and, for `k ⩾ 1`, `SIIIh` above `X`. Key induction `key_halfSpace` with `ii_succ_at_halfSpace`,
  `implication_347_halfSpace`, `implication_348_halfSpace`; `(iii)_k` by `implication_349_halfSpace`; enlargement
  below `H(k)` (E-T38c-enlarge, as in the previous row). No other DEVIATIONS row.
- **Theorem 3.38, (3.150) on `H_e`, the quotient step** (`Ch03/Sec05/Theorem338Dimension.lean`, namespace
  `QSH.HalfSpace358`), p. 94 via p. 117, as the model `Theorem38DimensionInduction`:
  `DegreeRelHalf` (`u ∈ A_k(H_e)`, `p` the degree-`k` part of some `P ∈ Ā_k`, `R^{−k}‖u − P‖_{L̲²(E_R)} → 0`);
  `DegreeRelHalf.unique` (a polynomial vanishing a.e. on a half ball is `0`), `.add`, `.smul`, `.zero_of_mem`;
  `exists_degreeRelHalf_of_sih` (from `SIh` and (3.143)), `exists_degreeRelHalf_of_siih` (from `SIIh`); `degreeRelHalf_zero_iff`, `exists_degreeMapHalf`,
  `finrank_classSpan_halfSpaceGrowthSpace_succ(_add)` (`dim A_{k+1}/A_k = dim Ā_{k+1}/Ā_k` per field); also
  `halfSpaceGrowthSubmodule`, `mem_classSpan_halfSpaceGrowthSpace`, `homogeneousComponent_eq_zero_of_tendsto_halfBall`,
  `ae_restrict_of_mkQ_indicator`. Kernel via `(i)_{k+1}` and `hT` (p. 94, no filled gap): `(i)_{k+1}`
  gives `‖u‖_{L̲²(E_R)} ⩽ M R^k`, and the trace of `u` must have degree `⩽ k`: hypothesis `hT`, discharged per field
  by `mem_halfSpaceGrowthSpace_of_growth` (the trace of the Step 4 polynomial at `q = 0`,
  `eval_homogeneousComponent_trace_eq`; the trace change by `isSolutionHalfBall_of_eqOn_hyperplane` of
  `Theorem338StepFour.lean`), named `traceStep_halfSpace` in `Theorem338.lean`.
- **Theorem 3.38** (`Ch03/Sec05/Theorem338.lean`), pp. 116–117 (Exercise 3.39; the proof
  "follows closely that of Theorem 3.8", p. 117): `QSH.theorem_3_38 : Theorem338Statement d`. `(i)_k`, `(ii)_k`
  and `(iii)_k` from `theorem_3_38_uniform` (without the trace clause of `(ii)_k`); (3.150) as the proof of
  (3.42) (p. 94, model `finrank_classSpan_solutionGrowthSpace`, `equation_3_42`):
  `finrank_classSpan_halfSpaceGrowthSpace_zero` (`k = 0`: `(i)_0` makes `u ↦ p` injective, `(ii)_0` onto `Ā_0`),
  `finrank_classSpan_halfSpaceGrowthSpace_eq` (induction with the quotient step), `traceStep_halfSpace` (the `hT` of
  the quotient step on the event of `lemma_3_31_half_space`), and the count of `Ā_k(H_e)`
  (`finrank_classSpan_halfSpaceHarmonicSpace(_eq)`, by (3.143) and the injectivity of the restriction of
  polynomials to `H_e`; `posDef_homogenizedMatrix`). The pieces, in order:
  base `k = 0` ((i)₀ from Theorem 3.26), (3.146) and (3.146)⁰, Step 4 and (3.47), the
  (3.48)-analogue (zero data), the (3.49)-analogue with data, the per-field pieces, one
  exponent and one random scale, the quotient step, this row. Filled gaps: the inclusion `⊆` of (3.143) (Exercise
  3.36), the base case `k = 0` with constant data, the trace of the Step 4 polynomial, the (3.49)-analogue with
  boundary data, and a polynomial vanishing a.e. on a nonempty open set is `0`; departure from the printed proof E-T38c-enlarge
  (constants `C(s, k, d, Λ)`, factors `H^{d/2+k}`, `H^{d/2+k+1}`; DEVIATIONS rows E-T38c-enlarge and Theorem 3.38).
  No other DEVIATIONS row.
- **Lemma 3.37** (`Ch03/Sec05/Lemma337.lean`), p. 116: `halfBall_step_sub_poly` (Lemma 3.35 at
  radius `r/2` applied to `w_r − p` with data `g − p`, p. 116), `lemma337_real` (the triangle inequality with
  (3.145) at `t = θr`, `θ = (4M)^{−2/α}`, p. 116; `iteratedHolderSeminorm_mono` passes from `B_{r/2}` to `B_r`),
  `lemma337_of_le`, `lemma_3_37`, `lemma337Statement_holds`. Print slips (no
  erratum): (a) the left side of the display is on `E_t` (printed `B_t`), the right side on `E_{r/2}`; (b) `θ`: the
  printed `(C 2^{k+3+d/2})^{−2/α}` is read with the generic `C` absorbing the factor `2^{k+1}` from radius `r/2`
  (θ form either way); (c) `α = 0`: the printed `θ` is undefined, and (3.146) holds with `p = g(0)` (constants are in
  `Ā_k`), `θ = 1/4`, `C = 4^{d/2}` (the term `CK r^{−α}‖u − g(0)‖_{L̲²(E_r)}`, `K ⩾ 1`); (d) `E_r ∩ ∂H_e` in (3.145)
  is read `B_r ∩ ∂H_e`.
- **Mixed-degree forms (Exercise 3.39)**: private `lemma_3_35_mixed` (`Lemma335.lean`) and `lemma_3_37_mixed`
  (`Lemma337.lean`), filled gap: Lemmas 3.35/3.37 with `Ā_{k+1}` and `C^{k,γ}` data, the printed proof verbatim with
  the degree-`(k+1)` Taylor polynomial of `v_r` (decay `(s/r)^{k+2}`, `θ^{k+2−α/2}`; data term
  `C r^{k+γ}[∇^k g]_{C^{0,γ}}`). In the iteration over `r = θ^j R` the data terms sum geometrically to
  `C R^{k+γ}[∇^k g]_{C^{0,γ}(B_R ∩ ∂H_e)}` (`r^{k+γ}` with `k + γ > 0`); the formal sum belongs to Theorem 3.38.
  The (3.149) data term without the `(R/r)^{d/2}` factor comes from the (3.49)-analogue with data (a filled gap,
  not from these mixed-degree forms) and is carried to the frozen (3.149) by `theorem_3_38_uniform`.
- **`k = 0` with constant data**: private `lemma_3_35_zero`, `lemma_3_37_zero` (`Lemma337.lean`),
  filled gap: Lemmas 3.35/3.37 with `k = 0` and `g = c` (the statements have `k ⩾ 1`), by the printed proof through
  the forms above at `k = 1`, `m = 0` (`totalDegree_taylorPoly_const`, `iteratedHolderSeminorm_const`: the data terms
  vanish).
- **(3.50)-(3.51) on half balls** (`Ch03/Sec05/Equation350HalfSpace.lean`):
  `QSH.HalfSpace350.equation_3_50_halfSpace` (the form of `equation_3_50`, pp. 84–85): `δ₀ = min(α(d − s), 1)`
  (`α` of Lemma 3.31) before every exponent `δ ∈ (0, δ₀]`; `θ(δ, k, m, d, Λ) ∈ (0, ½)`, `C(s, δ, k, m, d, Λ)` and
  `C_X` before `e` and the law; the random scale `X ⩽ O_s(C_X)` of `lemma_3_31_half_space`, independent of `k`;
  for a.e. `a`, `1 ⩽ k ⩽ m`, `γ ∈ (0, 1]`, `R ⩾ 2X`, `g ∈ C^k`, `a`-harmonic `u ∈ H¹(E_R)` with `u = g` on
  `B_R ∩ ∂H_e` and `r ∈ [X, R]`: (3.146) with `Ā_m`, decay `¼θ^{m+1−δ/2}`, data `C r^{k+γ}[∇^k g]_{C^{0,γ}}` and
  `C r^{−δ}(‖u − g(0)‖_{L̲²(E_r)} + r‖∇_{e⊥} g‖_{L^∞(B_r ∩ ∂H_e)})`. `m = k` is (3.50) (times `(θr)^k`, as
  `equation_3_50`), `m = k + 1` is (3.51) (at `k + 1` for `g ∈ C^{k+1}`, or the mixed-degree form at `k`).
  Proof as `equation_3_50` with Proposition 3.2 + Lemma 3.6 replaced by Lemma 3.31 at `H_e` + Lemma 3.37
  (`lemma337_of_le`, `α = δ`, `K = max(C_{3.31}, 1)`). Filled gap (`exists_approx`): Lemma 3.31 at `H_e` is
  stated for `a(·/ε)` on `B_{εR}`; at each radius `t ∈ [X, R]` it is applied with `ε = ½`, `R = t` to the dilation
  `½u(2·)` (data `½(g ∘ π_e)(2·)`), and `w_t = 2ū(·/2)` on `E_{t/2}` gives (3.145) (every term scales by `½`;
  the helpers `HalfSpaceL331.H1_smul`, `divergence_smul`, `vanishes_smul`, `scalarRms_smul`,
  `iSup_gradient_smul`). Filled gap: (3.136) has `sup|∇g|`, (3.145) the tangential `sup|∇_{e⊥}g|`
  (`tangentialGradientSup`, which is the smaller, `tangentialGradientSup_le`); Lemma 3.31 is applied to the data
  `g ∘ π_e` (same trace, `vanishesOnFrontierWithin_comp_proj`), whose full gradient on `∂H_e` is `∇_{e⊥}g`
  (`iSup_gradient_comp_proj`).
- **Theorem 3.38, base case `k = 0`: (ii)₀ and (iii')₀** (`Ch03/Sec05/Theorem338Base.lean`).
  Filled gap (the print uses Theorem 3.3 (p. 84); the half-space Theorem 3.26 needs U bounded,
  E-3.26-bounded): `QSH.HalfSpace338.scalarRms_zeroTrace_le` (an `ā`-harmonic `w ∈ H¹(E_r)` with `w = 0` on
  `B_r ∩ ∂H_e` has `‖w‖_{L̲²(E_s)} ⩽ C (s/r) ‖w‖_{L̲²(E_r)}`, `C(d, Λ)`: Lemma 3.35 at `k = 0` with zero data,
  `lemma335_real` at `k = 1`, `m = 0`, gives a constant `p`, and `traceBound` (erratum E-3.35-q) with `q = −p` gives
  `|p| ⩽ C ‖w − p‖_{L̲²(E_s)}`); `halfSpaceHarmonicSpace_zero` (Liouville for `Ā_0(H_e)`: `p ∈ Ā_0(H_e)` with trace
  `c` equals `c` on every `E_R`); `const_mem_halfSpaceGrowthSpace`; `statementII_zero` ((ii)₀ for every `a`, with
  `u = c`, `‖u − p‖_{L̲²(E_R)} = 0`); `statementIIIPrime_zero` ((iii')₀ with constant data `c`, the form of
  `StatementIIIPrime` at `k = 0`: `δ₁ = min(α(d − s), ½)`, for `δ ∈ (0, δ₁]` constants `C(s, δ, d, Λ)`, `C_X` before
  `e` and the law, `X = max(X_{3.31}, H) ⩽ O_s(C_X)`, `‖u − c‖_{L̲²(E_r)} ⩽ C (r/R)^{1−δ/2} ‖u − c‖_{L̲²(E_R)}` for
  `r ∈ [X, R]`; the proof of Lemma 3.37 with the approximating class `{0}`: `exists_approx` with data `c`,
  `scalarRms_zeroTrace_le` for `w − c`, `θ = (4 C₀ 2^{d/2})^{−2/δ}`, the deterministic scale `H` where
  `C r^{−δ} ⩽ ½θ^{1−δ/2}`, and `decay_of_step` over `θ^j R`). (i)₀: next item (the growth `o(r)` of
  `A_0(H_e)` needs decay with exponent exactly `1`, the print's Theorem 3.3; (iii')₀ gives `1 − δ/2`).
- **Theorem 3.38, base case `k = 0`: (i)₀, from Theorem 3.26 at `U = H_e` with constant data**
  (`Ch03/Sec05/Theorem326HalfSpace.lean`). Filled gap: the print's base case uses Theorem 3.3 (p. 84); its half-space analogue,
  Theorem 3.26 at U = H_e (pp. 106–107, 114), is not in the library (the library statement has U bounded,
  E-3.26-bounded, whose counterexample needs a non-flat boundary at large scales); it is proved here for H_e with
  constant data by the printed proof of Theorem 3.26 (Lemma 3.31 at H_e and the Lemma 3.32 iteration with the flat
  decay of Lemma 3.30). No DEVIATIONS row.
  `QSH.HalfSpace338.theorem_3_26_halfSpace`: (3.114) with `g = c`, `ε = 1`: `C(s, d, Λ)`, `C_X` before `e` and the law,
  `X = max(X_{3.31}, H) ⩽ O_s(C_X)` (quantifiers as `statementIIIPrime_zero`); for a.e. `a`, `R ⩾ X`, `a`-harmonic
  `u ∈ H¹(E_R)` with `u = c` on `B_R ∩ ∂H_e`, `r ∈ [X, R]`: `r⁻¹ ‖u − c‖_{L̲²(E_r)} ⩽ C R⁻¹ ‖u − c‖_{L̲²(E_R)}`.
  Route: (3.140) from `HalfSpace350.exists_approx`; (3.141) by `exists_flat_improvement` (Lemma 3.35 at `m = 1` (`lemma335_real`, `k = m = 1`, data `−q·x`) plus `traceBound` (erratum
  E-3.35-q) for the constant term, in the printed class `L_g = {c + q·x}`; the slope by
  `Lemma332.slope_le_scalarRms`); `θ = (16 C 2^{d/2})⁻¹` (`Cθ = ½`); the recursion for `E₁`, the summation of the
  slopes and the reabsorption of `M = max E₀` by `discrete_flatness_iteration` of Lemma 3.4 ("very similar to
  Lemma 3.4", p. 113), along `θ^j R` from `q_0 = 0`; `H` makes the sum of the errors `C_{3.31} r^{−α(d−s)}` small.
  No chart and no `R₀` (`E_r = B_r ∩ H_e`, volume ratios `(t/r)^{d/2}` exact). The minimizers `p_j` of `E₁(θ^j r)`
  are the affine functions produced by the steps (as in the library's Lemma 3.4).
  `halfSpaceGrowthSpace_zero`: (i)₀ as p. 84 (`A_0(H_e)` = constants: `‖u − c‖_{L̲²(E_R)} = 0` for every
  `R`, `c` the trace); `statementI_zero`: (i)₀ in the form (3.148) with `p = c ∈ Ā_0(H_e)`
  (`const_mem_halfSpaceHarmonicSpace`), every `δ`, `C ⩾ 0`.
- **Tools of (3.46) on half balls** (`Ch03/Sec05/Implication346HalfSpace.lean`), namespace
  `QSH.HalfSpace346`: `HalfBallSolution a e R q gq u G` (`u ∈ H¹(E_R)` with gradient `G`, `−∇·(aG) = 0` in `E_R`,
  `u = q` on `B_R ∩ ∂H_e` as `VanishesOnFrontierWithin` of `u − q`, `G − gq`) and `IsSolutionHalfBall a e R q u`
  (`gq = ∇q`); `mem_halfSpaceGrowthSpace_iff`; the algebra of `A_k(H_e)` as Implication348.lean for `A_k`:
  `HalfBallSolution.mono/add/const_mul/sub/sub_same`, `IsSolutionHalfBall.mono/add/const_mul/sub` (differentiable
  traces), `zero_mem_`, `add_mem_`, `const_mul_mem_`, `sub_mem_`, `sum_mem_halfSpaceGrowthSpace` (the trace
  polynomials add: `P + Q`, `C c * P`); `memLp_eval_halfBall`. `hasWeakGradient_of_tendsto`,
  `hasWeakDivergence_of_tendsto` (the limit step of `solution_limit`, on a set of finite measure).
  `solution_limit_halfSpace` (and the `IsSolutionHalfBall` form `solution_limit_isSolutionHalfBall`): the analogue
  of `solution_limit` (Step 2 of (3.46), p. 86) on `E_{2^n r₀}`, solutions with the same trace `q`. Filled
  gap (the print is silent on the boundary condition of the limit): the increments have zero trace, so
  `halfBall_caccioppoli` (σ = ½) replaces the interior Caccioppoli for the gradients; the limit keeps `H¹(E_R)`, the
  equation and the trace `q` (the zero extensions of `v_n − q`, `g_n − gq` converge in `L²(B_R)`). Hypothesis
  `q, gq ∈ L²(E_R)` for every `R` (polynomial traces: `memLp_eval_halfBall`).
- **(3.53) on a family of sets; (3.46) on half balls for homogeneous `q`** (`Ch03/Sec05/Implication346HalfSpaceStep.lean`),
  namespace `QSH.HalfSpace346`: `Family353 E k q D` (the facts on the sets `E_r` used by the
  library proof of (3.53): monotone, `‖q‖_{L̲²(E_{tr})} = t^k ‖q‖_{L̲²(E_r)}`, doubling `‖f‖_{E_r} ⩽ D ‖f‖_{E_{2r}}`,
  `q ∈ L²(E_r)`); `Family353.increment_le/correction_small/correction_large/bound_353`: (B1), (B2), (B4) and
  `bound_353` (pp. 85–86) for such a family, step by step (a generalization of the ball proof, which
  uses the balls only through these facts; the library `bound_353` keeps its own proof); `family353_halfBall`:
  the half balls `B_r ∩ H_e` are a family with `D = 2^{d/2}` (`H_e` a cone).
  `implication_346_homogeneous_halfSpace`: `implication_346_homogeneous` (pp. 85–87) on half balls,
  deterministic, step by step: from (3.52) on half balls (data `q`), `(iii')_{k−1}` with zero data
  (corrections `φ ∈ A_{k−1}(H_e)` with zero trace), `(i)_{k−1}` (into `Ā_{k−1}(H_e)`) and the growth (3.27) of
  `Ā_{k−1}(H_e)` (from (3.143)) as hypotheses, some `u ∈ A_k(H_e)` with the trace `q` and
  `‖u − q‖_{L̲²(E_{2^j r₀})} ⩽ C (2^j r₀)^{−δ} ‖q‖_{L̲²(E_{2^j r₀})}`. Filled gap (the print does not say which
  trace the solution of (ii)_k has): the differences `u_{m+1} − u_m` have zero trace, so `(iii')_{k−1}` is used with
  zero data, every `v_n` has the trace `q`, and the limit (`solution_limit_isSolutionHalfBall`) keeps it.
- **(3.46) on half balls above a random scale, for every `p ∈ Ā_{k+1}(H_e)`; (ii)₁**
  (`Ch03/Sec05/Implication346HalfSpaceRandom.lean`), namespace `QSH.HalfSpace346`:
  `scalarRms_homogeneousComponents_halfBall`, `scalarRms_poly_growth_halfBall` ((3.27) for polynomials on `E_r`,
  the proof of `scalarRms_homogeneousComponents_zero`: Vandermonde combination of the dilates `Q(t_j ·)`,
  `t_j E_r ⊆ E_r`); `growth_halfSpaceHarmonicSpace` (the growth (3.27) of `Ā_k(H_e)`, `C(k, d)` uniform in `A`, `e`,
  from (3.143)); `halfSpaceGrowthSpace_succ`, `eq_of_ae_eq_halfSpace`,
  `isSolutionHalfBall_const`. `HalfStatementI/II/IIIPrime d Λ s k`: the forms of `StatementI/II/IIIPrime` on `E_R`
  with `A_k(H_e)`, `Ā_k(H_e)` (unit `e` before the law); filled gap: in (ii)_k the solution has the trace of
  every `q ∈ Ā_k` with `p = q` a.e. on `H_e`, and (iii')_k is stated for zero data and zero-trace corrections (the
  form `implication_346_homogeneous_halfSpace` uses). `statementII_succ_halfSpace`: (i)_k, (ii)_k,
  (iii')_k ⇒ (ii)_{k+1}, the proof of `statementII_succ` (pp. 85–87 via p. 117) step by step on `E_R`:
  `δ = min(δ₁, δ₂, δ₃, γ)`, (3.52) on half balls, the scale `max(X₁, X₂, X₃, X₅, H)`; `p = q` a.e. (by (3.143)), `q` = (parts
  of degree `⩽ k`) + (part of degree `k+1`), the latter by `implication_346_homogeneous_halfSpace`, the former by
  (ii)_k; `u = u_q + v` with trace `q`; the dyadic radii `R ⩽ 2^j r₀ ⩽ 2R`. `halfStatements_zero`: (i)₀, (ii)₀,
  (iii')₀ in these forms (from `HalfSpace338.statementI_zero`, (3.143) with `Ā_0` = constants, `statementIIIPrime_zero` at
  `c = 0`); `halfStatementII_one`: (ii)₁.
- **Steps 1–2 of (3.47) on a family of sets, for the half balls** (`Ch03/Sec05/GrowthIterationHalfSpace.lean`),
  namespace `QSH.HalfSpace347`: `Family347 E D` (the facts on the sets `E_r` used by Steps 1–2
  of the library proof: polynomials in `L²(E_r)`, `‖Q_m‖_{L̲²(E_r)} = r^m ‖Q_m‖_{L̲²(E_1)}` for homogeneous components,
  `‖f‖_{L̲²(E_r)} ⩽ (t/r)^D ‖f‖_{L̲²(E_t)}`); `familyFlatness` (`E_m(r)` on `E_r`), `exists_eq_familyFlatness`;
  `step_356`, `step_2_increment`, `steps_354_358`, `step_361`, `step_363_364`, `steps_12_347`: the library lemmas of
  GrowthIterationHigher.lean ((3.54)–(3.64), pp. 87–88) step by step on such a family (a generalization; the
  library keeps its own proofs), with `iteration_356_360` reused as is. Filled gap (the data term of (3.146),
  which the print does not mention): the hypothesis (3.51) carries the extra term `C₆ r^{k−δ}` (the data term
  `C r^{−δ}(‖u − P(0)‖ + r ‖∇_{e⊥}P‖)` of (3.146) for a trace `P` of degree `⩽ k`: the rest of the data term of
  (3.146) after the part `C r^{−δ} ‖u‖`, bounded by `C₆ r^{k−δ}` for `r ⩾ 1`),
  carried through (3.56) as `c r_{j+1}^{−(1+δ)}` (`data_term_sum`), so (3.64) holds with the extra term
  `C₁ (1 − θ^{1+δ})^{−1} r_m^{−δ}`. The half balls as a `Family347` and the bound of the data term from (3.146):
  next bullet.
- **The half balls as a `Family347`, and `H50` from (3.146)** (`Ch03/Sec05/GrowthIterationHalfBall.lean`),
  namespace `QSH.HalfSpace347`: `family347_halfBall` (`D = d/2`); `flatness_le_of_3146` and
  `H50_halfSpace` ((3.146) at `m = k + 1`, `HalfSpace350.equation_3_50_halfSpace` with `γ = 1`, gives the hypothesis
  `H50` of `steps_12_347` for `u` with trace `Q`, `deg Q ⩽ k`). Filled gap (the data term of (3.146)):
  `[∇^k Q]_{C^{0,γ}} = 0` (`iteratedHolderSeminorm_poly`), `‖u − Q(0)‖ ⩽ ‖u‖ + |Q(0)|`, and for `r ⩾ 1`
  `r ‖∇_{e⊥}Q‖_{L^∞(B_r)} ⩽ K_Q r^k` (`euclideanNorm_gradient_poly_le`, `tangentialGradientSup_poly_le`), so the data
  term is at most `C r^{−δ} ‖u‖_{L̲²(E_r)} + C K'_Q r^{k−δ}` (`polyDataConst`).
- **Step 3 of (3.47) on a family of sets, for the half balls** (`Ch03/Sec05/GrowthIterationHalfSpaceStep3.lean`,
  namespace `QSH.HalfSpace347`: `exists_limit_homogeneousHarmonic_family`
  ((3.70) in `L̲²(E_1)`; injective because `E_1` contains a nonempty open set, on which a polynomial vanishing a.e.
  is `0`), `increment_362` ((3.62)),
  `step_371` ((3.71)), `exists_homogeneous_growth` (Steps 1–3: `‖u − q‖_{L̲²(E_{r_j})} ⩽ M r_j^{k−δ}` along
  `r_j = r₁ θ^{−j}`, `q ∈ Ā_k` homogeneous of degree `k`): the library lemmas of GrowthIterationHigher.lean
  ((3.61)–(3.71), pp. 88–91) step by step on a `Family347`; `halfBall_open_vol` for the half balls. Filled gap:
  the extra term `C₁ (1 − θ^{1+δ})^{−1} r_m^{−δ}` of (3.64) enters `iteration_361_369` (reused as is) through
  the augmentation `x'_k(j) = x_k(j) + r_j^k` of the degree-`k` parts (`iteration_361_369_data`).
- **(3.52) on half balls** (`Ch03/Sec05/Equation352HalfSpace.lean`):
  `QSH.HalfSpace352.equation_3_52_halfSpace_exponent` (α(d, Λ) before `s`; `C_k`, `C_X` before the law; the random
  scale `X ≤ O_s(C_X)` before `e`) and `QSH.HalfSpace352.equation_3_52_halfSpace` (the form of `equation_3_52`): for
  a.e. `a`, every unit `e`, `k`, `r ≥ X` and `q ∈ Ā_k` there is `u ∈ H¹(E_r)`, `−∇·(a∇u) = 0` in `E_r`, `u = q` on
  `B_r ∩ ∂H_e`, with `‖u − q‖_{L̲²(E_r)} ⩽ C_k r^{−α(d−s)} ‖q‖_{L̲²(E_r)}`. Filled gap (pp. 85, 117):
  (3.52) is printed on balls only; the route of `dirichletApproximation`/`equation_3_52_exponent` (Meyers for `ā`,
  the Dirichlet problem with the values of `q`, Theorem 2.18 after the dilation, growth (3.27)), with Theorem 2.18 on
  the flat cylinder `V ∈ G_0` (`exists_flatCylinder`, `B_{1/4} ∩ H_e ⊆ V ⊆ B_{1/2} ∩ H_e`) through
  `Theorem218ClassStatement` so that `β` and the random variable do not depend on `e` (`theorem_2_18` on `E_{1/2}`
  gives `β(δ, E_{1/2}, d, Λ)` after the domain, erratum E-1.62-delta0), the solution on `4rV ⊇ E_r` restricted to
  `E_r`, and `‖q‖_{L̲²(B_{4r})} ⩽ C(k, d) ‖q‖_{L̲²(E_r)}` (`scalarRms_ball_le_halfBall`). The data is `q ∈ Ā_k`
  restricted to `E_r`, as the printed Step 1 (`q ∈ A_k`); `Ā_k(H_e)` = restrictions of `Ā_k` is (3.143).
- **(3.143), Exercise 3.36: `Ā_k(H_e)` = restrictions of `Ā_k`** (`Ch03/Sec05/HalfSpacePolynomials.lean`).
  Filled gap (Exercise 3.36, pp. 114–116 "Verify (3.143) using Lemma 3.35"):
  `QSH.HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace` (`d ⩾ 2`, `HomogenizedMatrixBounds A Λ`,
  every `k ⩾ 0`): every `u ∈ Ā_k(H_e)` agrees a.e. on `H_e` with some `q ∈ Ā_k`, and `q` has every polynomial trace
  `P` of `u` (`VanishesOnFrontierWithin` for `q − P` on every `B_R`). Route: Lemma 3.35 with data the trace `P`
  (seminorm `0`; `lemma335_real` with `g = 0`, `P₀ = −P`) on `E_r` gives `p_r ∈ Ā_k` with
  `‖u − p_r‖_{L̲²(E_s)} ⩽ C (s/r)^{k+1} ‖u‖_{L̲²(E_r)} → 0` (`r → ∞`, growth of `u`); the image of `Ā_k` in `L²(E_s)`
  is finite dimensional, hence closed, so `u = q_s` a.e. on `E_s`, and `q_s = q_1` by the next filled gap. Conversely
  `mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys` (`Ā_k ⊆ Ā_k(H_e)`, trace `q` itself).
  Filled gap: `mvPolynomial_eq_zero_of_eqOn_open`, `mvPolynomial_eq_zero_of_ae_restrict`,
  `eq_zero_of_mem_harmonicPolys_of_ae_restrict` (a polynomial vanishing (a.e.) on a nonempty open set is `0`).
  (3.143) modulo a.e. equality: `classSpan_halfSpaceHarmonicSpace_eq` (`classSpan (1_{H_e} '' Ā_k(H_e)) =
  classSpan (1_{H_e} '' Ā_k)`). The `Ā` part of (3.150): `finrank_classSpan_halfSpaceHarmonicSpace`
  (finite dimensional, `dim = finrank (span Ā_k)`: the restriction `Q ↦ [1_{H_e} Q]` is injective on polynomials)
  and `finrank_classSpan_halfSpaceHarmonicSpace_eq` (for `A` positive definite: `C(d+k−1, k) + C(d+k−2, k−1)`,
  `k ⩾ 1`; `1` for `k = 0`, via `finrank_span_harmonicPolys`).

## Section 3.5: Lemma 3.32 and Theorem 3.26 (`Ch03/Sec05/Lemma332*.lean`, `Ch03/Sec05/Theorem326*.lean`)

- **Lemma 3.32** (frozen `lemma_3_32_statement`, pp. 112–114): proved, `QSH.lemma_3_32`
  (Ch03/Sec05/Theorem326Final.lean), from `Lemma332.lemma_3_32_of` (Lemma 3.29 and the library fact L-H01,
  `LipschitzDirichlet.H01_of_vanishesOnFrontierWithin`). The printed iteration of (3.138) with Lemma 3.29; filled gap
  for large `R` (absorb (3.138) at `r₂ = max(4D, ε max(X, (2K)^{1/α}))`, Lemma332Large.lean).
  Departure from the printed proof (errata E-3.29-gnorm, E3-32-ball): the seminorms of `g` on `B_R ∩ U`; `w_r` on `B_{r/2} ∩ U`.
  Status: printed route with the filled gap above and the errata E-3.29-gnorm, E3-32-ball (DEVIATIONS.md).
- **Theorem 3.26** (frozen `theorem_3_26_statement`, pp. 106–107): proved, `QSH.theorem_3_26`
  (Ch03/Sec05/Theorem326Final.lean), by `theorem_3_26_of_lemma_3_29_3_31` (Theorem326.lean). "Theorem 3.26 is now a
  consequence of Lemmas 3.31 and 3.32" (p. 114), filled as in the docstring: Lemmas 3.31 and 3.32 at
  `R' = min(R, 2T)`, the volume ratio up to `R₀` and the energy estimate for `R > R₀`.
  Departure from the printed proof (erratum E-3.26-bounded): `U` bounded.
  Status: printed route with the filled gap above and the erratum E-3.26-bounded (DEVIATIONS.md).
## Section 8.6: Theorem 8.20, (8.71), Step 3 for all radii (`Ch08/Sec06/Theorem820GradientLarge.lean`)
- **Route: departure from the printed proof, erratum 8.20-large, and departure from the printed proof, erratum 8.20-E1** (DEVIATIONS.md, Theorem 8.20,
  (8.71)). No statement change: the scale of Theorem 8.20 is existential. The print proves (8.71) for `r ⩽ t^{1/2−δ(d−σ)/2}`
  (p. 345) and says for the larger radii (p. 345) "the desired estimate follows from the
  Caccioppoli inequality, (8.70) and Lemma 8.24"; these tools give bounds on cylinders, not at the fixed time `t`.
- **The exponents** (`QSH.theorem820RadiusExponent`, `QSH.theorem820EnvelopePower`, `QSH.theorem820StepThreeRate`):
  Step 3's radius exponent `θ₃ = min(θ, δ′(d−σ), (d−σ)/(4d))` (the print: "θ as in Step 1", p. 344), the
  power `q = 1/(1−θ₃)` of the envelope scale, the rate and covering exponent `κ = min(θ₃/2, δ′(d−σ)/2, γ(1−θ₃)/2)`.
- **The envelope scale** (`QSH.theorem820EnvelopeScale`, `QSH.latticeSupScale_le_envelopeScale`,
  `QSH.latticeSupScale_le_of_envelopeScale_le`): `E(x) = sup_z (2d(8dX₀(z))^q − |x − z|)`; `X ⩽ E`; for `t ⩾ 1`,
  `E(x) ⩽ √t/2` and `|x′ − x| ⩽ d√t`, `X(x′) ⩽ ½t^{(1−θ₃)/2}` (from `(8dX₀(z))^q ⩽ |x′ − z| + √t` and
  `(a + b)^{1−θ₃} ⩽ a^{1−θ₃} + b^{1−θ₃}`).
- **The `O_σ` check** (`QSH.osBound_theorem820EnvelopeScale`, `QSH.envelope_exponent_lt`): `X₀ ⩽ O_{q(σ+d)/2}(C₀)`
  gives `(8dX₀)^q ⩽ O_{(σ+d)/2}((8dC₀)^q)` and, by Remark 8.14, `E ⩽ O_σ(C)` with the supremum finite almost surely;
  `θ₃ < (d−σ)/(2d)` gives `q(σ+d)/2 < d`.
- **The covering** (`QSH.exists_ball_cover_grid`, `QSH.vectorRms_ball_le_of_centres`): for `0 < ρ ⩽ r`, `B_r(x)` is
  covered by the balls `B_ρ(c_i)` of a grid of step `ρ/d`, `|c_i − x| ⩽ 2dr`, `#centres·ρ^d ⩽ (5dr)^d`, so
  `‖f‖_{L̲²(B_r(x))} ⩽ (5d)^{d/2} max_i ‖f‖_{L̲²(B_ρ(c_i))}` (and `f ∈ L²(B_r(x))`).
- **Step 3 at a centre** (`QSH.green_gradient_centre_rate_uniform`): the proof of `green_gradient_small_radius_rate`
  (`Theorem820GradientSmallRate.lean`) with `X(x) ⩽ ½t^{(1−θ)/2}` as a hypothesis instead of `r ⩾ X(x)^p`.
- **(8.71) for all radii** (`QSH.green_gradient_envelope_rate_uniform`): for `r ⩽ ρ = t^{1/2−κ₀}` Step 3 at `x`; for
  `r ∈ (ρ, √t/2]` the covering, Step 3 at every centre (`X(x_j) ⩽ r₀ ⩽ ρ` by the envelope bound, `κ₀ ⩽ θ₃/2`), and
  the Gaussian moved from `x_j` to `x` by `gaussian_shift_le` (`α(1 + η)² ⩽ α₀`).
- **One realization** (`QSH.theorem820GradientAbove_of_envelope_uniform`): `Theorem820GradientAbove` for the scale
  `max(E, √2Y₀)`, with the bounds of `P̄_{ā}` from the law-free `exists_homogenizedHeatKernel_taylor_le`,
  `exists_gradient_homogenizedHeatKernel_le_gaussianDecay`, `exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay`
  applied to `ā`, and (3.85), (3.94), (8.52) from `Theorem820ScaleAt`. Filled gap: (8.70) is used on `Q_r(t, x)` at times below `t`
  (p. 343), which needs `√(t/2) ⩾ Y₀(y)`; the factor `√2` gives it from `√t ⩾ Y(y)`. Named hypotheses: the
  `C^{1,1}` estimate (`CaloricC11At`, Theorem 8.12), the corrector gradients (`hDφ`), (8.70) (`h870`).
- **The constant before the law** (the three `_uniform` lemmas): the constant depends only on the numbers and is
  chosen before the law, the Green function and the realization. Filled gap: the print writes `C(α, σ, d, Λ)` without
  saying where the constant is chosen; the frozen statement chooses it before the law. `QSH.green_gradient_centre_rate`,
  `QSH.green_gradient_envelope_rate` and `QSH.theorem820GradientAbove_of_envelope` are their corollaries for one
  realization (no second proof).
- **The random layer** (`Ch08/Sec06/Theorem820RandomEnvelope.lean`): the scale of the statement is
  `QSH.theorem820EnvelopeRandomScale p q Yl = max(max 1 X_c, (max 1 E)^{1/p})^p`, `X_c = latticeSupScale(2^{1/(2p)}Yl)`.
  It dominates `X^p` and `max(E, √2X^p)` where the suprema of Remark 8.14 are finite (`2^{1/(2p)}X ⩽ X_c`,
  `(2^{1/(2p)})^p = √2`; `QSH.le_theorem820EnvelopeRandomScale`); it is `⩾ 1`, jointly measurable, continuous in `y`;
  the exposure `Y^{1/p}` is 1-Lipschitz, with exposure exponent `θ = p − 1` (`u ↦ u^{1/p}` is 1-Lipschitz on
  `[1, ∞)`, `QSH.abs_rpow_sub_rpow_le_of_one_le`); `Y ⩽ max(X_c^p, E)` almost surely, so `Y = O_σ` by
  `osBound_theorem820Scale`, `osBound_theorem820EnvelopeScale` and `osBound_max`.
- **The assembly** (`QSH.theorem_8_20_of_envelope_inputs`, with `QSH.theorem820_envelope_exponents`,
  `QSH.osBound_theorem820EnvelopeRandomScale` and `QSH.theorem820_envelope_constant`): `theorem_8_20_statement` from Lemmas 8.22, 8.25 and the
  named inputs `Theorem820ScaleInputs` and `QSH.Theorem820StepThreeInputs` (Lemmas 8.1, 8.2, the `C^{1,1}` estimate
  (8.93), the corrector gradients and their weak gradients). The exponents: `δ = β/(8(d+2)²)` before `σ`;
  `δ′ = 2δ`; Step 3's `θ = δ′(d−σ)`, so `θ₃ = δ′(d−σ) ⩾ c(d, Λ)(d−σ)`; `θ₃(σ+3d) ⩽ d−σ` gives
  `q(σ+d)/2 ⩽ ((σ+d)/2+d)/2`, so the lattice family is `O_{q(σ+d)/2}`; `δ(d−σ) = θ₃/2 ⩽ κ`. (8.70) at `(α, δ)`
  and at `(α₁, δ′)` by `theorem820PointwiseAbove_of_scale`. For `α`, before the law: `α₁ = α₂ = (α + Λ⁻¹)/2`,
  `η = ε = ζ = (α₁ − α)/(30α₁)`, `α₀ = α(1 + ζ)²`, `ε′ = (α₁ − α)/8`, from `(1 + ζ)⁴ ⩽ 1 + 15ζ`; `C(α)` is the
  constant of (8.70) at `α` plus the constant of `theorem820GradientAbove_of_envelope_uniform`. (8.76) by symmetry.
- The assembly is proved in `QSH.theorem_8_20_of_envelope_inputs_pos` from the weaker Step 3 input used (at
  `θ = β(d−σ) > 0`, where the supremum of Remark 8.14 at the origin is finite); `theorem_8_20_of_envelope_inputs`
  is its corollary.
- Status: printed route except the departures from the printed proofs 8.20-large and 8.20-E1.

## Section 8.6: Theorem 8.20, the Step 3 inputs the library proves (`Ch08/Sec06/Theorem820StepThreeHolds.lean`)

- This module proves three of the four parts of
  `QSH.Theorem820StepThreeInputs`. The full proof is `QSH.theorem_8_20`.
  - Lemmas 8.1 and 8.2 at a centre (the cylinders `Q_r(t₀, x₀)` of Step 3) ↔ `QSH.lemma_8_1_at`, `QSH.lemma_8_2_at`;
  - the weak gradients of the correctors ↔ `Corrector.weak_gradient`;
  - the bound on `‖∇φ_{e_k}‖_{L̲²(B_r(x))}` for `r ⩾ X(x)` (p. 345: "the desired estimate follows from the
    Caccioppoli inequality, (8.70) and Lemma 8.24") ↔ `QSH.corrector_grad_bound_of_correctorL2`,
    `QSH.ae_theorem820StepThree_corrector`: Caccioppoli for `ℓ_e + φ_e` on `B_{2r}(x)` (`vectorRms_corrector_grad_le`),
    with (3.85) of `Theorem820ScaleAt`, `‖φ_e − (φ_e)_{B_{2r}(x)}‖_{L̲²(B_{2r}(x))} ⩽ K(2r)^{1−θ} ⩽ 2Kr` for
    `2r ⩾ X ⩾ 1`, `θ ⩾ 0`; so `L = 1 + C(2 + 2 max(K, 0))`, `C = caccioppoliRmsConstant d Λ`, chosen after `K`,
    before the law.
- `QSH.theorem_8_20_of_envelope_inputs_C11`: `theorem_8_20_statement` from `Theorem820ScaleInputs` and the `C^{1,1}`
  part only (Theorem 8.12 `(iii)_1` above `X` at every centre, `CaloricC11At`, written inline), with `lemma_8_22`
  and `lemma_8_25`.
- The complete proof is `theorem_8_20` in `Ch08/Sec06/Theorem820Proved.lean`.
  `theorem_8_12_per_k_of_8_3` (conditional on Theorem 8.3 (random)) gives
  `parabolicStatementIII` at `k = 1`, which differs from `CaloricC11At` in three ways:
  - it is stated at the centre `(0, 0)`; the space translation needs lattice stationarity plus a covering step;
  - it holds above its own scale `X_s`, not above `latticeSupScale Yl` of `Theorem820ScaleInputs`;
  - it gives some `φ ∈ A_1(Q_∞)`, not `c + ℓ_ξ + φ_ξ`; this needs the random half of (8.39).
- **The assembly with a lower lattice family** (`QSH.theorem_8_20_of_envelope_inputs_above`,
  `QSH.Theorem820ScaleAt.mono_family`): the Step 3 input is asked only above families `Yl ⩾ Z`, `Z = O_s(C_Z)` with `C_Z`
  chosen before `CA`; the proof uses `max(Yl, Z)`, as the random layer of Corollary 8.21 does.
  `theorem_8_20_of_envelope_inputs_pos` is its case `Z = 1`.

## Section 8.6: Theorem 8.20, the `C^{1,1}` estimate of Step 3 from Theorem 8.12 (`Ch08/Sec06/Theorem820C11Centre.lean`, `Ch08/Sec06/Theorem820C11.lean`)

- Book: proof of Theorem 8.20, Step 3 (p. 343, (8.93)): Theorem 8.12 with `k = 1` at the centre `(t, x)`
  gives `ξ`, `c` with `‖P − (c + ℓ_ξ + φ_ξ)‖_{L̲²(Q_r(t,x))}` bounded for `r ∈ [X(x), √t/2]`; the description
  `A_1(Q_∞) = {c + ℓ_ξ + φ_ξ}` is the parabolic copy of Theorem 3.8 (p. 320).
- **The centre (printed route, filled gap).** `QSH.ae_caloric_iii_one_near_lattice`:
  `(iii)_1` of `theorem_8_12_per_k_of_8_3` at `k = 1` for the translated field `a(v + ·)`, `v = latticeShift m`,
  transported to centres `(t₀, x)` with `2|x − v| ⩽ r₀`, `2X₀(a(v + ·)) ⩽ r₀`: the translate of the solution
  (`exists_translate_solution`, `parH1Translate`), the cylinder inclusion `Q_r(t₀, x) ⊆ Q_{2r}(t₀, v)`
  (`backwardCylinder_subset_of_add_le`, `scalarRms_backwardCylinder_le_of_subset`), the element of `A_1(Q_∞)` moved
  back (`comp_sub_mem_caloricGrowthSpace_translate`) and in the case `R < 4r` the triangle
  inequality and the growth bound of `A_1` between `R/2` and `2r` (`scalarRms_caloric_growth_of_close`, `scalarRms_caloric_iii_two_cylinder`, `caloricPolys_scalarRms_growth`).
  `QSH.caloric_iii_one_above_lattice_of_8_3`: the nearest lattice point (`exists_latticeShift_near_le_scale`, as in
  Remark 8.14) for every family `Y ⩾ X₀(a(z + ·))`, above `latticeSupScale Y x`; `X₀ = max(X₁, X₃, c₀) ⩾ 2`, with
  `X₁`, `X₃` the scales of `(i)_1`, `(iii)_1` and `c₀` the scale of the growth bound; `X₀ ⩽ O_s(C_Z)` by `osBound_max`.
- **The scale (no departure from the printed proof).** The lower lattice family `Z(z) = X₀(a(z + ·))`
  (stationarity, `OsBound.comp_measurePreserving`) enters `theorem_8_20_of_envelope_inputs_above`.
- **The named input.** `QSH.CaloricA1Classification`: for `d ⩾ 2`, `Λ > 1`, every law and every
  homogenization data `S`, almost surely every `φ ∈ A_1(Q_∞)` equals `c + ℓ_ξ + φ_ξ` almost everywhere on
  `ℝ^d × (−∞, 0]`.
- **The named input, proved.** `QSH.caloricA1Classification_of_8_3 (h83 :
  theorem_8_3_random_statement) : CaloricA1Classification` (module `Ch08/Sec06/CaloricDimensionRandom.lean`). The printed
  route (pp. 320 and 343: the parabolic copy of Theorem 3.8 at `k = 1`). Filled gap: the print does not say
  that `c + ℓ_ξ + φ_ξ ∈ A_1(Q_∞)`; it is proved, without a new input:
  - the time-independent `c + ℓ_ξ + φ_ξ` solves the parabolic equation in every `Q_R`
    (`isParabolicFluxSolution_of_time_independent`, `isParabolicSolution_correctedAffineCylinderParH1`): by Fubini,
    the time term vanishes on each line by the fundamental theorem of calculus, and the space term on each slice by
    the elliptic equation, the slice of a `C¹` test being in `H¹₀(B_R)` (`H01_of_contDiff_one`);
  - its growth `o(r²)` on `Q_r` is its growth on `B_r` (`scalarRms_prod_comp_fst`), that of the element of `A_1`
    of Section 3.3 (`ae_exists_harmonicA1_correctedAffine`); `correctedAffine_mem_caloricGrowthSpace`.
  Then `1, ℓ_{e_k} + φ_{e_k}` are `d + 1` elements of `A_1(Q_∞)` independent modulo almost-everywhere equality on
  `Q_∞` (a vanishing `c + ℓ_ξ + φ_ξ` has vanishing gradient, so `ξ = 0` by
  `ae_eq_zero_of_correctedAffineGrad_ae_eq_zero`, then `c = 0`), so they span `A_1(Q_∞)` by (8.39) with `k = 1`.
  `QSH.theorem_8_20_of_scaleInputs_8_3_only (hS : Theorem820ScaleInputs) (h83 : theorem_8_3_random_statement) :
  theorem_8_20_statement`.
- **The adapter to `CaloricC11At`.** `QSH.caloricC11At_of_approx`: `ψ = c + ℓ_ξ + φ_ξ` as an element of
  `H¹_par(B_R(x) × (t₀ − R², t₀])` (`correctedAffineParH1`, gradient `correctedAffineGrad`); its equation comes from
  the witness of `ψ ∈ A(Q_{|x|+R})`, restricted and shifted to the final time `t₀` (`exists_timeShift_solution`),
  which agrees with `ψ` almost everywhere, so the gradients agree almost everywhere
  (`ae_eq_grad_of_ae_eq_toFun`: uniqueness of weak gradients on the slices and Fubini) and the weak form passes over
  (`isParabolicSolution_of_ae_eq`). `QSH.ae_caloricC11At_of_8_3`: `CaloricC11At S a (latticeSupScale Y x) C x` at
  every `x`, almost surely, for every `Y ⩾ Z` with finite Remark 8.14 supremum.
- `QSH.theorem_8_20_of_scaleInputs_8_3 (hS : Theorem820ScaleInputs) (h83 : theorem_8_3_random_statement)
  (hA1 : CaloricA1Classification) : theorem_8_20_statement`, through `theorem_8_20_of_envelope_inputs_above` with
  `lemma_8_22`, `lemma_8_25`, `lemma_8_1_at`, `lemma_8_2_at`, `ae_theorem820StepThree_corrector`.

## Section 9.1: the representation (9.3) of the corrector, proved (`Ch09/Sec01/CorrectorRepresentationStatement.lean`)

- `QSH.correctorRepresentation_9_3_statement`: (9.3)-(9.4), p. 348, where the
  print writes φ_e = ∫_0^∞ u_e(t, ·) dt only "formally" ("the integral in (9.3) may not converge").
  Its only use is p. 375 (Lemma 9.14, (9.65) for d = 2: "by sending T → ∞ and using
  (9.3)"), so the statement is that limit form: for d ≥ 2, 1 ≤ Λ, for every x and s, s' > 0,
  ∫_0^T (u_e(t, ·) ∗ (P̄(s', ·) − P̄(s, ·)))(x) dt → (φ_e ∗ P̄(s', ·) − φ_e ∗ P̄(s, ·))(x)
  as T → ∞ in probability (TendstoInMeasure), with the integrabilities almost surely; the almost sure limit is
  not reached by the printed tools (cf. L92-grad). Status: printed route; (9.3) as a limit in probability
  (difference of form, DEVIATIONS row "(9.3), used in (9.69)"); no erratum. Consumer: Lemma
  9.14, d = 2. Proof: `QSH.correctorRepresentation_9_3` (identity (I_T), ∫φ_e P(T)K = −∫F·∇P(T)φ_e, stationarity of ∇P(T)φ_e under lattice shifts,
  lattice average and Markov, sublinearity at scale √T via (9.9), bounded convergence), modules
  `Ch09/Sec01/CorrectorRepresentation{Growth, Cutoff, Initial, Dual, Limit, Tail, Test, Flux,
  Semigroup, SemigroupGrad, Scale, Shift, Measurable, Lattice, Probability, Proof}.lean`;
  Filled gap (the print writes (9.3) only formally, p. 348; no printed proof): the Duhamel identity (I_T) and
  ∫φ_eP_TK = −∫F·∇v_T → 0 in probability (∇v_T at scale √T by the Green gradient bound (9.9) under the integral, sublinearity,
  ℤ^d-stationarity in law via the lattice shifts, Markov with min(1,·), bounded convergence; no caloric extension
  of v_T, L¹ Gaussian-lattice weights).

## Section 9.2: the continuity of the corrector potentials (`Ch09/Sec02/Statements.lean`)

The hypothesis `∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)`: `φ_{e_k}` is the continuous version
(scalar case, De Giorgi–Nash; Remark 3.19), and these statements evaluate it at points
(no erratum).
- **Lemma 9.15** (`lemma_9_15_statement`): continuity hypothesis.
- **The induction step (9.73)** (`induction_9_73_statement`): continuity hypothesis.
- **Lemma 9.17** (`lemma_9_17_statement`): continuity hypothesis.
- **Lemma 9.18** (`lemma_9_18_statement`): continuity hypothesis.

## Sections 9.1 and 9.2: completions of the statements (`Ch09/Sec01/Statements.lean`, `Ch09/Sec02/MeasurableCorrectors.lean`)

Completions of the statements, except L99-ts below, which is a statement erratum.
- **Section 9.1 data** (`IsSemigroupDecayData`, field `measurable_green`): `(a, t, x, y) ↦ G a t x y`
  is measurable, so Lemma 9.3 applies to the Section 9.1 data (p. 351: `P_{x',r}` is a random
  variable).
- **Lemma 9.3, (9.10)** (`IsLocalizedGreenFunction`, field `measurable`): besides (9.10) at each
  `x`, `Pr` and `DPr` are jointly measurable in `(a, x', y)` on `x' ∈ B_ρ(x)` for `F(B_{ρ+r}(x)) ⊗ Borel`,
  the locality the z-side Step 2 of Lemma 9.10 uses.
- **Lemma 9.9** (`lemma_9_9_statement`): `Y_σ(x) ⩾ 0` for every `x` and `a` (a length scale,
  built from scales `⩾ 1`; `OsBound` controls only `max(Y, 0)`, and Step 1 of Lemma 9.10 needs `Y ⩾ 0`).
  The statement chooses `Y` after the law and `(g,G,DxG,DyG)`. The integrand in (9.40) is independent of `g`.
  Statement erratum L99-ts: the hypothesis
  `t ≤ s` in (9.40). Without it, (9.40) fails for `s` fixed and `t → ∞`: the leading term is
  `−Σ_k ∂_kP̄(t, x − y) ∂_s(φ_{e_k} ∗ P̄(s))(x)`, with no gain `t^{-δ}`. The printed Step 1 uses `t ≤ s` in its bound
  `Ct^{-1}s^{-1/2}` (p. 364), and the passage from (9.42) to (9.40) bounds `((t+s)/s)^{d/4}` by
  `2^{d/4}`, again for `t ≤ s`. The only consumer, Lemma 9.10, has `s ⩾ t`.
  Step 1 (`Ch09/Sec01/Lemma99Step1.lean`): print slip: the print centres the flux
  corrector at `(S_{e_k})_{B_{√s}(y)}` (p. 364); the Lean centres it at `B_{√t}(y)` (`greenFluxShift`), as
  Section 8.6 does (p. 337) and as the next printed bound `‖f‖_{L̲²(B_{r√t}(y))} ⩽ C(r√t)^{1−δ(d−σ)}` requires.
  Step 1 in the printed order (`Ch09/Sec01/Lemma99Step1Bound.lean`, `exists_step1_bound`): the
  decomposition, the integrations by parts (with (6.6) for the flux term), (8.61) on `|f|·Φ(s/β, · − x)`, Hölder on each
  `B_{r√t}(y)` with the `L²` bounds (3.85) and (6.8), Hölder in `r`, (8.62) (`exists_printed_holder`,
  `exists_step1_f_bound`). Status: proved.
  The scale `X_σ` (`Ch09/Sec01/Lemma99Scale.lean`, `exists_scale_X_sigma`): difference of form (forced):
  'its stationary extension, see Remark 3.13' (p. 362) is taken in the book's lattice-supremum form of
  Remark 8.14 (pp. 322–323); the library has no Remark 3.13 form of the (3.85) bound at every centre. Status: proved.
  Step 2 and the scale `Y_σ` (`Ch09/Sec01/Lemma99Of.lean`, `Lemma99Step2.lean`): erratum L99-step2 (gap):
  printed justification of (9.43) incomplete: (8.71) needs Y(z′) ⩽ r ⩽ √t/2 at all
  centres; filled by the reach envelope in the Y of Lemma 9.9 and the cover. (9.43) is a misprint: read as the right
  side of (9.40). Status: proved (`exists_step2_bound`).
  The far region of the cover (refinement of L99-step2; no other erratum id): the reach envelope does not control X_σ(z′), so ∇φ_k and the corrector increment are bounded on B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y) by (3.86) and Lemma 3.17 at the centre y, above X_σ(y) ⩽ √t; fixed radius √t/8 on the whole cover; ∇P by Lemma 8.2 + (E.7).
  Far threshold `K ⩾ 1/2`. Status: proved (`exists_far_ball_le`).
  Assembly `lemma_9_9_of` (`Ch09/Sec01/Lemma99Assembly.lean`): `theorem_8_20_statement → lemma_9_9_statement`, E.1 by
  `propositionE1_holds`; `Λ = 1` by `statement_one`; `Λ > 1`: `Y = scale (max(√t₀, X_σ)) Y₈ (2c₁)`, 8.20 at
  `(σ + d)/2`, `δ = min(δ₈/2, β/2)` (`β` the exponent of `X_σ`, taken `⩽ 1/d`), the split (9.41) into Step 1 and Step 2.
  Status: proved from the input `theorem_8_20_statement`; Theorem 8.20 is supplied in `lemma_9_9`, `Ch09/Sec02/Theorem820Supplied.lean`.
- **Correctors with measurable potentials** (`measurableCorrectors_statement`): the potentials are almost surely
  continuous in `x` (the continuous version, De Giorgi–Nash, Remark 3.19), as Lemmas 9.15, 9.17, 9.18 and (9.73)
  assume.

## Appendix B: Lemma B.17 (`AppB/LemmaB17.lean`)

- **Lemma B.17** (`QSH.lemma_B_17_statement`): weak `-Δu = f` in `B_1` with
  `f ∈ L²(B_1)`, `u ∈ H¹(B_1)`; conclusion `u ∈ H²(V)` for every `V` with `closure V ⊆ B_1` and (B.12) with `w2pNorm` on
  `B_{1/2}`, `C(d)`. `2 ≤ d` is not printed (B.17 also holds for d = 1): the library's standing convention, as in
  `proposition_B_18_statement`. Proof `QSH.lemma_B_17` by the printed route (p. 471):
  `∂_j u` solves `∇·(∇∂_j u + f e_j) = 0` (`hasWeakDivergence_coord_of_laplacian`, i.e. `-Δ∂_j u = ∂_j f`), and Lemma C.2
  (`interiorCaccioppoli`, `a = I`, `h = 0`, `F = f e_j`, `‖∇·(f e_j)‖_{H̲⁻¹} ≤ ‖f‖_{L̲²}` by Remark B.6) bounds `∇∂_j u` on
  `B_{1/2}`. Filled gaps (Lemma B.17): `∂_j u ∈ H¹(V)` for `V ⋐ B_1` (presupposed by the print) from the interior `H²` lemma
  `exists_isW2p_of_hasWeakDivergence_of_isCompact_closure` (`B = I`), which also gives `u ∈ H²_loc(B_1)`; Lemma C.2
  (`B_{r/2}` in `B_r`) is applied on finite covers of `B_{1/2}` and `B_{3/4}` by balls `B_{1/8}(z)` inside `B_{1/4}(z)`;
  `‖∂_j u‖_{L²(B_{3/4})}` is bounded by Lemma C.2 for `u` (right side `f`, `‖f‖_{H̲⁻¹} ≤ |B|^{1/d} ‖f‖_{L̲²}`), giving the
  printed `‖u‖_{L²(B_1)} + ‖f‖_{L²(B_1)}`. C(d) = (1 + d + d²) √M with M from the two cover constants.

## Appendix B: Lemma B.19 (`AppB/LemmaB19Statement.lean`, `AppB/LemmaB19.lean`, `AppB/LemmaB19Proof.lean`)

- **Lemma B.19** (`QSH.LemmaB19Statement`): the Neumann problem (B.15) on an axis-parallel cube
  `cube z R` (every centre and side), in the weak form tested against all of H¹(□), with f ∈ L²(□), ∫ f = 0; conclusion
  w ∈ H²(□) (`IsW2p`) with the Frobenius L² bound (B.16), C(d). Route: the printed reflection of
  f to (−1,1)^d and the periodic solution (pp. 471–472); the H² identity of the periodic solution by Fourier/Parseval
  is a filled gap (the printed testing presupposes ∂_j w̃ ∈ H¹); the boundary condition is checked by the symmetry of the
  weak form (even reflection of the tests) instead of the normal trace, a difference of form (forced), see DEVIATIONS.md.
  The uniqueness up to constants (`neumann_grad_ae_eq`, `IsW2p.of_grad_ae_eq`) is route independent.
  Proof (`QSH.lemma_B_19`, `AppB/LemmaB19Proof.lean`), C(d) = 2^{d/2}, by the printed steps; this constant is not
  sharp (the reflection symmetry gives ∫_□ |∇²w̃|² = 2^{-d} ∫_□̃ |∇²w̃|², i.e. C = 1), and (B.16) needs only some
  C(d):
  P1 translation and scaling `y ↦ (z − R/2) + R y` to □ = (0,1)^d (`AppB/LemmaB19Transport.lean`:
  `setIntegral_comp_affine`, `IsW1p.comp_affine`, `IsW2p.comp_affine`); P2 the even reflection f̃ to □̃ = (−1,1)^d,
  through the decomposition of □̃ into the 2^d reflected copies of □ (`AppB/LemmaB19Orthants.lean`:
  `restrict_cell_eq_sum`, `parityRefl`, `integral_cell_parityRefl_mul`); P3-P4 the periodic mean-zero solution w̃
  by its Fourier coefficients f̂̃(k)/|ξ_k|², w̃ ∈ H²(□̃) and ∫_□ |∇²w̃|² ≤ ∫_□̃ |∇²w̃|² = ∫_□̃ f̃² = 2^d ∫_□ f²
  (`AppB/LemmaB19Periodic.lean`: `periodicSolution_exists`); P5 the restriction of w̃ solves (B.15)
  (`AppB/LemmaB19Neumann.lean`: `neumann_weak_form_unitCube`); P6 the given w has the gradient of w̃ on □
  (`neumann_H2_unitCube`).
  Names: the step helpers of P2-P6 and of the marks below, with `halfVec` and the cube maps of P1, are in the
  namespace `QSH.LemmaB19` (e.g. `QSH.LemmaB19.periodicSolution_exists`); `lemma_B_19`, `LemmaB19Statement`,
  the P1 transport lemmas, `neumann_grad_ae_eq` and `IsW2p.of_grad_ae_eq` are `QSH.` names.
  Marks:
  - Filled gap (p. 472, the printed testing of −Δ∂_j w̃ = ∂_j f̃ presupposes ∂_j w̃ ∈ H¹): the H² bound
    is the testing identity in Fourier coefficients, Σ_k |ξ_k|⁴|ŵ(k)|² = Σ_k |f̂̃(k)|², which also gives the
    existence of w̃ (P3) (module docstring of `AppB/LemmaB19Periodic.lean`).
  - Departure from the printed proof (difference of form, forced): the printed normal-trace argument (p. 472: continuity of
    ∂_ν : H²_per → L²(∂□) and a symmetric smooth approximation) is replaced by the weak form: for φ ∈ H¹(□) the even
    reflection φ̃ is tested in the periodic equation, and the reflection symmetries of ∂_l w̃ (odd in x_l, even in
    the other coordinates) reduce both sides to 2^d times the integrals over □; reason: (B.15) of the
    statement is the weak form and the library has no H² normal trace on cubes. DEVIATIONS.md row F-B.19-P5.
  - Filled gap (the coefficient formula of a periodic H¹ function): the coefficients of the odd reflection of
    ∂_l φ are iξ_l times those of φ̃ (`cellCoeff_reflected_gradient`), by integration by parts on □ against
    sin(πk_l y_l) Π_{i≠l} cos(πk_i y_i), which vanishes on the faces y_l ∈ {0, 1}
    (`integral_unitCube_mul_coordinateDerivative`, `AppB/LemmaB19FaceIBP.lean`; `cellCoeff_parityRefl`,
    `AppB/LemmaB19Coefficients.lean`).
  - Filled gap (the H¹_per membership of φ̃): `isW1p_evenRefl`, from that formula and the multiplier theorem.
  - Filled gap (p. 472, the identification of the given w with w̃|_□): `neumann_grad_ae_eq` and
    `IsW2p.of_grad_ae_eq` in `neumann_H2_unitCube`.
  The proof `lemma_1_13_via_B19` in `Ch01/Sec04/Lemma113ViaB19.lean`
  applies this estimate directly to (1.47).
  Status: proved.
