import QuantitativeStochasticHomogenization.Ch08.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec02.ResidualRepresentative
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch08.Sec03.CauchyDirichletSource
import PDEFoundation.Analysis.Newtonian.WeakType.MollifyScalar
import PDEFoundation.Measure.ProbabilityConvolutionLp
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceMollify
import PDEFoundation.Euler.L2Limit
import PDEFoundation.Sobolev.W1p.ConvexApprox.Kernel
import EllipticRegularity.Guerra.Field.Elliptic
import EllipticRegularity.Parabolic.NashLower.Restrict

/-!
# Existence for the Cauchy–Dirichlet problem with a constant matrix (plan row T7)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3: `cauchy_dirichlet_existence_statement`, the homogenized solution
"`u ∈ f + H¹_par,⊔(I × U)`" presupposed by Theorem 8.3 (AKM 19061-19066) and used for Theorem 8.7.

Filled gap: no printed proof (the analogue of the elliptic Dirichlet problem in the proof of
Theorem 3.3).

The reduction: for data `f` with `∂ₜf = ∇·G`, the function `w = f - u` must solve
`∂ₜw = ∇·(A∇w + G - A∇f)` with zero lateral and initial data (`H¹_par,⊔`). Its existence is
Lions' theorem with the source `∇·(G - A∇f)`: the open input `exists_domain_parH1_solution_source`
below (the statement of team C's `exists_domain_parH1_solution` with a source `F`), an explicit
hypothesis of `cauchy_dirichlet_existence` pending team C's source generalization (ruling lc-coord
10 Dec 04:59Z). Its source parts that follow the source-free ones are proved in
`CauchyDirichletSource.lean`.

* `isParabolicDirichletZero_of_icc`: zero weak initial value against the `C¹` tests of `U` and
  `H¹₀(U)` slices give `H¹_par,⊔` (the `C¹` tests are dense in `L²_c(U)`,
  `setIntegral_mul_eq_zero_of_isL2c`, and `ParH1Function` is weakly continuous at `t₀`);
* `cauchyDirichletZeroSource_of_source`: the open input for the constant matrix `A`, zero
  initial datum, restricted to `(t₀, t₁)`;
* `cauchy_dirichlet_existence`: `u = f - w` (`parH1Sub`) solves `∂ₜu = ∇·(A∇u)`, and
  `u - f = -w ∈ H¹_par,⊔`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

noncomputable section

namespace QSH

/-- **The Cauchy–Dirichlet problem on `U` with a source** (the statement of team C's
`exists_domain_parH1_solution`, AppE, with the source `F`): for `U` open of finite measure,
`s < T`, a parabolic coefficient field `A`, `f ∈ L²` and `F ∈ L²(U × [s, T])`, there is
`w ∈ H¹_par(U × [s, T])` with
* `∫ w(·, s) ψ = ∫ f ψ` for every `C¹` test `ψ` of `U` (the initial value, in the weak sense);
* `w(·, t) ∈ H¹₀(U)` with gradient `∇w(·, t)` for almost every `t ∈ [s, T]`;
* `∂ₜw = ∇·(A∇w + F)` weakly in `U × (s, T)`.

Proved: `exists_domain_parH1_solution_source_holds` (`Ch08/Sec04/CauchyDirichletFieldSource.lean`),
from team C's source lemma of Appendix E (ruling lc-coord 10 Dec 04:59Z). -/
def exists_domain_parH1_solution_source (d : ℕ) : Prop :=
  ∀ U : Set (Vec d), IsOpen U → volume U ≠ ⊤ →
  ∀ lam Lam s T : ℝ, ∀ A : PDE.ParCoeffField d, s < T →
  PDE.IsParabolicCoeff lam Lam A univ (Icc s T) →
  ∀ f : Vec d → ℝ, MemLp f 2 (volume : Measure (Vec d)) →
  ∀ F : Vec d × ℝ → Vec d,
    (∀ i : Fin d, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Icc s T))) →
    ∃ w : PDE.ParH1Function U (Icc s T),
      (∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ x, w.toFun (x, s) * ψ x = ∫ x, f x * ψ x) ∧
      (∀ᵐ t ∂(volume.restrict (Icc s T)),
        H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ φ : PDE.ParTestFunction U (interior (Icc s T)),
        IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + F z) (PDE.parSpaceGrad φ.toFun z))
          (U ×ˢ Icc s T) ∧
        ∫ z in U ×ˢ Icc s T, (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + F z) (PDE.parSpaceGrad φ.toFun z)) = 0

/-- The problem with zero data and a source, for a constant matrix, on `(t₀, t₁)`: there is
`w ∈ H¹_par,⊔((t₀, t₁) × U)` with `∂ₜw = ∇·(A∇w + F)`. -/
def CauchyDirichletZeroSource (d : ℕ) : Prop :=
  ∀ Λ : ℝ, 1 ≤ Λ →
  ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
  ∀ t₀ t₁ : ℝ, t₀ < t₁ →
  ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
  ∀ F : Vec d × ℝ → Vec d,
    (∀ i : Fin d, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    ∃ w : PDE.ParH1Function U (Ioo t₀ t₁),
      IsParabolicDirichletZero U t₀ t₁ w.toFun w.grad ∧
      IsParabolicFluxSolution U (Ioo t₀ t₁) w (fun z => A.mulVec (w.grad z) + F z)

variable {d : ℕ}

/-- `H¹_par,⊔` is closed under `v ↦ -v`. -/
theorem isParabolicDirichletZero_neg {U : Set (Vec d)} {t₀ t₁ : ℝ} {v : Vec d × ℝ → ℝ}
    {Dv : Vec d × ℝ → Vec d} (h : IsParabolicDirichletZero U t₀ t₁ v Dv) :
    IsParabolicDirichletZero U t₀ t₁ (fun z => -v z) (fun z => -Dv z) := by
  refine ⟨?_, fun ψ hψ => ?_⟩
  · filter_upwards [h.1] with t ht
    refine (ht.linearCombination ht (-1) 0).congr (fun x => ?_) (fun x => ?_)
    · simp [PDE.parSlice]
    · simp [PDE.parSlice]
  · have h2 := (h.2 ψ hψ).neg
    rw [neg_zero] at h2
    refine h2.congr fun t => ?_
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [neg_mul])

/-- **Zero weak initial value against `L²_c(U)` tests** from the `C¹` tests of `U`: if `v ∈ L²(K)`
for every compact `K ⊆ U` and `∫ v φ = 0` for every `C¹` compactly supported `φ` with support in `U`,
then `∫_U v ψ = 0` for every `ψ ∈ L²_c(U)` (mollification of `ψ`). -/
theorem setIntegral_mul_eq_zero_of_isL2c {U : Set (Vec d)} (hU : IsOpen U) {v : Vec d → ℝ}
    (hL2 : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → MemLp v 2 (volume.restrict K))
    (h0 : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, v x * φ x = 0)
    {ψ : Vec d → ℝ} (hψ : PDE.IsL2c U ψ) : ∫ x in U, v x * ψ x = 0 := by
  obtain ⟨hψ2, K, hK, hKU, hψ0⟩ := hψ
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening δ K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  have hψU : U.indicator ψ = ψ := by
    refine indicator_eq_self.2 fun x hx => ?_
    by_contra hxU
    exact hx (hψ0 x fun hxK => hxU (hKU hxK))
  have hψg : MemLp ψ 2 (volume : Measure (Vec d)) := by
    rw [← hψU]
    exact (memLp_indicator_iff_restrict hU.measurableSet).2 hψ2
  set a : ℝ := min δ 1 with hadef
  have ha : 0 < a := lt_min hδ one_pos
  set ε : ℕ → ℝ := fun n => a * (1 / ((n : ℝ) + 1)) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => mul_pos ha (by positivity)
  have hεa : ∀ n, ε n ≤ a := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simpa [hεdef] using mul_le_mul_of_nonneg_left h1 ha.le
  have hε1 : ∀ n, ε n ≤ 1 := fun n => (hεa n).trans (min_le_right _ _)
  have hεδ : ∀ n, ε n ≤ δ := fun n => (hεa n).trans (min_le_left _ _)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul a
    simpa [hεdef] using h
  set φ : ℕ → Vec d → ℝ := fun n => PDE.wholeSpaceMollify (ε n) ψ with hφdef
  have hsupp : ∀ n, Function.support (φ n) ⊆ K' := by
    intro n x hx
    by_contra hxn
    apply hx
    refine PDE.NewtonWeakType.wholeSpaceMollify_eq_zero (hε n) fun t ht => hψ0 _ fun hxt => hxn ?_
    refine mem_cthickening_of_dist_le x (x - t) δ K hxt ?_
    rw [dist_eq_norm]
    simpa using ht.trans (hεδ n)
  have hφsupp : ∀ n, tsupport (φ n) ⊆ K' := fun n =>
    closure_minimal (hsupp n) isClosed_cthickening
  have hφc : ∀ n, ContDiff ℝ 1 (φ n) ∧ MemLp (φ n) 2 volume := by
    intro n
    have h := PDE.contDiff_memLp_convolution_scaledConvexApproxKernel
      (PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)) (hε n)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hψg
    exact ⟨h.1.of_le (by exact_mod_cast le_top), h.2.1⟩
  have hφ0 : ∀ n, ∫ x, v x * φ n x = 0 := fun n =>
    h0 _ (hφc n).1 (HasCompactSupport.of_support_subset_isCompact hK'
      ((subset_tsupport _).trans (hφsupp n))) ((hφsupp n).trans hδU)
  have hconv := PDE.tendsto_eLpNorm_wholeSpaceMollify_sub (p := 2) (by norm_num) (by norm_num)
    hψg hε hε1 hε0
  have hvK := hL2 K' hK' hδU
  have hzero : ∀ n x, x ∉ K' → φ n x = 0 := fun n x hx =>
    Function.notMem_support.1 fun h => hx (hsupp n h)
  have hψK' : ∀ x, x ∉ K' → ψ x = 0 := fun x hx =>
    hψ0 x fun hxK => hx (self_subset_cthickening K hxK)
  set C := (eLpNorm v 2 (volume.restrict K')).toReal
  have hdiff : ∀ n, |∫ x in U, v x * ψ x| ≤ C * (eLpNorm (φ n - ψ) 2 volume).toReal := by
    intro n
    have e1 : (∫ x in U, v x * ψ x) = ∫ x in K', v x * ψ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hδU
        fun x hx => by rw [hψK' x hx.2, mul_zero]
    have e2 : (∫ x, v x * φ n x) = ∫ x in K', v x * φ n x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hzero n x hx, mul_zero]).symm
    have hψr : MemLp ψ 2 (volume.restrict K') := hψg.restrict K'
    have hφr : MemLp (φ n) 2 (volume.restrict K') := (hφc n).2.restrict K'
    have hI1 : Integrable (fun x => v x * ψ x) (volume.restrict K') := hvK.integrable_mul hψr
    have hI2 : Integrable (fun x => v x * φ n x) (volume.restrict K') := hvK.integrable_mul hφr
    have e3 : (∫ x in U, v x * ψ x) = ∫ x in K', v x * (ψ - φ n) x := by
      rw [e1, ← sub_zero (∫ x in K', v x * ψ x), ← hφ0 n, e2, ← integral_sub hI1 hI2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [e3]
    refine (PDE.abs_integral_mul_le_eLpNorm_two hvK (hψr.sub hφr)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h1 : eLpNorm (ψ - φ n) 2 (volume.restrict K') ≤ eLpNorm (φ n - ψ) 2 volume := by
      rw [← eLpNorm_neg, neg_sub]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact ENNReal.toReal_mono (((hφc n).2).sub hψg).eLpNorm_ne_top h1
  have hreal : Tendsto (fun n => C * (eLpNorm (φ n - ψ) 2 volume).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa [Function.comp_def, hφdef] using this.const_mul C
  exact abs_nonpos_iff.1 (ge_of_tendsto' hreal hdiff)

/-- **From `[t₀, t₁]` to `H¹_par,⊔`**: a function of `H¹_par(U × [t₀, t₁])` with `H¹₀(U)` slices
almost everywhere and zero weak initial value against the `C¹` tests of `U` has zero lateral and
initial data on `(t₀, t₁)` (the weak continuity of `ParH1Function` at `t₀`). -/
theorem isParabolicDirichletZero_of_icc {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (w : PDE.ParH1Function U (Icc t₀ t₁))
    (hH01 : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t))
    (hinit : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w.toFun (x, t₀) * φ x = 0) :
    IsParabolicDirichletZero U t₀ t₁ w.toFun w.grad := by
  refine ⟨ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hH01, fun ψ hψ => ?_⟩
  have hs : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.le⟩
  have hval : ∫ x in U, w.toFun (x, t₀) * ψ x = 0 :=
    setIntegral_mul_eq_zero_of_isL2c (v := fun x => w.toFun (x, t₀)) hU
      (fun K hK hKU => w.sliceL2loc t₀ hs K hK hKU) hinit hψ
  have hc := ((w.weakCont ψ hψ) t₀ hs).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht)
  rw [ContinuousWithinAt, hval] at hc
  exact hc

/-- `U × (t₀, t₁)` and `U × [t₀, t₁]` agree up to a null set. -/
theorem prod_Ioo_ae_eq_prod_Icc (U : Set (Vec d)) (t₀ t₁ : ℝ) :
    (U ×ˢ Ioo t₀ t₁ : Set (Vec d × ℝ)) =ᵐ[volume] U ×ˢ Icc t₀ t₁ := by
  rw [Set.prod_eq, Set.prod_eq, Measure.volume_eq_prod]
  exact ae_eq_set_inter EventuallyEq.rfl
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))
      (ν := (volume : Measure ℝ))).preimage_ae_eq Ioo_ae_eq_Icc)

/-- The library's dot product and matrix action are those of the book's notation. -/
theorem vecDot_matVecMul_eq (A : Mat d) (g F h : Vec d) :
    PDE.vecDot (PDE.matVecMul A g + F) h = dot (A.mulVec g + F) h := by
  simp [PDE.vecDot, dot, PDE.matVecMul, Matrix.mulVec, dotProduct]

/-- A symmetric `A` with `1 ≤ A ≤ Λ` is a parabolic coefficient field (constant in space-time). -/
theorem isParabolicCoeff_const {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat d} (hA : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) (I : Set ℝ) :
    PDE.IsParabolicCoeff 1 Λ (fun _ => A) univ I := by
  have hq : ∀ ξ : Vec d, PDE.vecDot ξ (PDE.matVecMul A ξ) = dot ξ (A.mulVec ξ) := fun ξ => by
    simp [PDE.vecDot, dot, PDE.matVecMul, Matrix.mulVec, dotProduct]
  have hn : ∀ ξ : Vec d, PDE.vecNormSq ξ = euclideanSq ξ := fun ξ => by
    simp [PDE.vecNormSq, PDE.vecDot, euclideanSq, dot]
  have hell : PDE.IsEllipticMatrix 1 Λ A := by
    refine PDE.Guerra.isEllipticMatrix_of_symm_bounds one_pos hΛ (fun i j => ?_)
      (fun ξ => ?_) (fun ξ => ?_)
    · have := congrFun (congrFun hA j) i
      simpa [Matrix.transpose_apply] using this
    · rw [hq, hn, one_mul]
      exact (hAb ξ).1
    · rw [hq, hn]
      exact (hAb ξ).2
  exact ⟨fun _ _ => aemeasurable_const, ae_of_all _ fun _ => hell⟩

/-- **The open input for a constant matrix with zero initial datum**, restricted to `(t₀, t₁)`:
`exists_domain_parH1_solution_source` gives `CauchyDirichletZeroSource` (by
`isParabolicDirichletZero_of_icc`). -/
theorem cauchyDirichletZeroSource_of_source (h : exists_domain_parH1_solution_source d) :
    CauchyDirichletZeroSource d := by
  intro Λ hΛ U hU hUb t₀ t₁ ht A hA hAb F hF
  have hμ : volume.restrict (U ×ˢ Ioo t₀ t₁) = volume.restrict (U ×ˢ Icc t₀ t₁) :=
    Measure.restrict_congr_set (prod_Ioo_ae_eq_prod_Icc U t₀ t₁)
  obtain ⟨w, hinit, hH01, hflux⟩ := h U hU hUb.measure_lt_top.ne 1 Λ t₀ t₁ (fun _ => A) ht
    (isParabolicCoeff_const hΛ hA hAb _) 0 (MemLp.zero) F (fun i => hμ ▸ hF i)
  let w' : PDE.ParH1Function U (Ioo t₀ t₁) :=
    PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Icc_self w
  have hinit0 : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w.toFun (x, t₀) * φ x = 0 := fun φ h1 h2 h3 => by
    rw [hinit φ h1 h2 h3]
    simp
  refine ⟨w', isParabolicDirichletZero_of_icc hU ht w hH01 hinit0, fun φ => ?_⟩
  have hint : interior (Ioo t₀ t₁) = interior (Icc t₀ t₁) := by
    rw [interior_Ioo, interior_Icc]
  let ψ : PDE.ParTestFunction U (interior (Icc t₀ t₁)) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hint ▸ φ.tsupport_subset⟩
  obtain ⟨hI, he⟩ := hflux ψ
  have heq : (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul A (w.grad z) + F z) (PDE.parSpaceGrad φ.toFun z)) =
      fun z => -(w'.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (A.mulVec (w'.grad z) + F z) (PDE.parSpaceGrad φ.toFun z) := by
    funext z
    rw [vecDot_matVecMul_eq]
    rfl
  rw [heq] at hI he
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, hμ]
    exact hI
  · rw [hμ]
    exact he

/-- The components of `G - A∇f` are in `L²`. -/
theorem memLp_sub_mulVec {μ : Measure (Vec d × ℝ)} {A : Mat d} {G Df : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 μ) (hDf : ∀ i, MemLp (fun z => Df z i) 2 μ) (i : Fin d) :
    MemLp (fun z => (G z - A.mulVec (Df z)) i) 2 μ := by
  have hAf : MemLp (fun z => ∑ j : Fin d, A i j * Df z j) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ => (hDf j).const_mul _
  have he : (fun z => (G z - A.mulVec (Df z)) i) = fun z => G z i - ∑ j : Fin d, A i j * Df z j := by
    funext z
    simp [Matrix.mulVec, dotProduct]
  rw [he]
  exact (hG i).sub hAf

/-- The integrand of the flux equation of `f - w` is the difference of those of `f` (flux `G`) and
of `w` (flux `A∇w + G - A∇f`). -/
theorem fluxIntegrand_sub (A : Mat d) (u w φt : ℝ) (Du Dw G Dφ : Vec d) :
    -((u - w) * φt) + dot (A.mulVec (Du - Dw)) Dφ =
      (-(u * φt) + dot G Dφ) - (-(w * φt) + dot (A.mulVec Dw + (G - A.mulVec Du)) Dφ) := by
  simp only [dot, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- **Existence for the Cauchy–Dirichlet problem** (`cauchy_dirichlet_existence_statement`), from
the problem with zero data and a source: with `w` the solution with source `G - A∇f`,
`u = f - w`. -/
theorem cauchy_dirichlet_existence_of_zeroSource (hsrc : ∀ d : ℕ, CauchyDirichletZeroSource d) :
    cauchy_dirichlet_existence_statement := by
  intro d Λ hΛ U hU hUb t₀ t₁ ht A hA hAb f G hfG
  obtain ⟨-, hDf, hG, hfflux⟩ := hfG
  obtain ⟨w, hw0, hwflux⟩ := hsrc d Λ hΛ U hU hUb t₀ t₁ ht A hA hAb
    (fun z => G z - A.mulVec (f.grad z)) (memLp_sub_mulVec hG hDf)
  refine ⟨parH1Sub f w, ?_, ?_⟩
  · -- `u - f = -w`
    have e1 : (fun z => (parH1Sub f w).toFun z - f.toFun z) = fun z => -w.toFun z := by
      funext z
      simp only [parH1Sub_toFun]
      ring
    have e2 : (fun z => (parH1Sub f w).grad z - f.grad z) = fun z => -w.grad z := by
      funext z
      simp only [parH1Sub_grad]
      abel
    rw [e1, e2]
    exact isParabolicDirichletZero_neg hw0
  · intro φ
    obtain ⟨hIf, hef⟩ := hfflux φ
    obtain ⟨hIw, hew⟩ := hwflux φ
    have heq : (fun z => -((parH1Sub f w).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (A.mulVec ((parH1Sub f w).grad z)) (PDE.parSpaceGrad φ.toFun z)) =
        fun z => (-(f.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot (G z) (PDE.parSpaceGrad φ.toFun z)) -
          (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot (A.mulVec (w.grad z) + (G z - A.mulVec (f.grad z)))
              (PDE.parSpaceGrad φ.toFun z)) := by
      funext z
      simp only [parH1Sub_toFun, parH1Sub_grad]
      exact fluxIntegrand_sub A _ _ _ _ _ _ _
    rw [heq]
    refine ⟨hIf.sub hIw, ?_⟩
    rw [integral_sub hIf hIw, hef, hew, sub_zero]

/-- **Existence for the Cauchy–Dirichlet problem with a constant matrix**
(`cauchy_dirichlet_existence_statement`), given the open input
`exists_domain_parH1_solution_source` (the source Lions lemma of team C).

Filled gap: no printed proof (the analogue of the elliptic Dirichlet problem in the proof of
Theorem 3.3). -/
theorem cauchy_dirichlet_existence (hsrc : ∀ d : ℕ, exists_domain_parH1_solution_source d) :
    cauchy_dirichlet_existence_statement :=
  cauchy_dirichlet_existence_of_zeroSource fun d => cauchyDirichletZeroSource_of_source (hsrc d)

end QSH
