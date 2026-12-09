import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientDilation
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# Section 6.3: the estimate (6.52)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, Step 1 in the proof of Theorem 6.11.

`estimate_6_52_of_lemma_6_13` is `estimate_6_52_statement`, assuming `lemma_6_13_statement`. It
follows the book's Step 1 (variational formulation): `T_ε` lies in the affine class
`(w^ε - u) + H¹₀(U)` of `v^ε`, since `v^ε - T_ε = (v^ε - (w^ε - u)) - (T_ε - (w^ε - u))` lies in
`H¹₀(U)` (`h01_boundaryLayerTest_sub`), and the variational principle
`‖∇v^ε‖²_{L²(U)} ≤ ∫_U ∇v^ε·a^ε∇v^ε ≤ ∫_U ∇T_ε·a^ε∇T_ε ≤ Λ ‖∇T_ε‖²_{L²(U)}`
(`setIntegral_energy_le_of_orthogonal`: the expansion of the energy by the symmetry of `a`, the
equation of `v^ε` tested with `v^ε - T_ε`, and ellipticity) gives
`‖∇v^ε‖_{L²(U)} ≤ Λ^{1/2} ‖∇T_ε‖_{L²(U)} ≤ Λ ‖∇T_ε‖_{L²(U)}` (`eLpNorm_le_of_orthogonal`, which
holds with value `0` on the left when `∇T_ε = 0` almost everywhere, whatever `‖u‖_{W^{1+α,p}}`
is). Lemma 6.13, (6.54), bounds `‖∇T_ε‖_{L²(U)}`. The condition `1 ≤ Λ` follows from the
ellipticity of the coefficient field.

The integrability of `w^ε - u` and of `∇w^ε - ∇u` on a bounded set, needed to apply
`h01_boundaryLayerTest_sub`, is `memLp_twoScaleExpansion_sub_of_isBounded`; the comparison of the
`L²` norm of a function with that of a gradient through an integral inequality is
`eLpNorm_le_mul_of_integral_sq_le`.
-/

open MeasureTheory
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The `L²` norm through the integral of the square -/

/-- **Comparison of `L²` norms through integrals of squares.** If `f, g ∈ L²(μ)` and
`∫ f² ≤ c² ∫ g²` with `c ≥ 0`, then `‖f‖_{L²(μ)} ≤ c ‖g‖_{L²(μ)}`. -/
theorem eLpNorm_le_mul_of_integral_sq_le {μ : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ x, f x ^ 2 ∂μ ≤ c ^ 2 * ∫ x, g x ^ 2 ∂μ) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c * eLpNorm g 2 μ := by
  have key : ∀ {k : Vec d → ℝ}, MemLp k 2 μ →
      eLpNorm k 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, k x ^ 2 ∂μ)) := by
    intro k hk
    rw [hk.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    congr 1
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Real.sqrt_eq_rpow, one_div]
  rw [key hf, key hg, ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ Real.sqrt (c ^ 2 * ∫ x, g x ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt h
    _ = c * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The Euclidean length of an `L²` vector field is in `L²`. -/
theorem memLp_euclideanNorm_of_memLp_two {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 μ) : MemLp (fun x => euclideanNorm (F x)) 2 μ := by
  have hg : MemLp (fun x => ∑ j, ‖F x j‖) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ => (hF.eval j).norm
  refine hg.of_le (Real.continuous_sqrt.comp_aestronglyMeasurable
    (integrable_euclideanSq_of_memLp hF).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ euclideanNorm (F x) := Real.sqrt_nonneg _
  have hs : 0 ≤ ∑ j, ‖F x j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg hs]
  simpa only [Real.norm_eq_abs] using euclideanNorm_le_sum_abs_apply (F x)

/-- A vector field with coordinates a.e. strongly measurable and finite `L²` norm of its length is
in `L²`. -/
theorem memLp_two_of_eLpNorm_euclideanNorm_lt_top {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (hm : ∀ i, AEStronglyMeasurable (fun x => F x i) μ)
    (hF : eLpNorm (fun x => euclideanNorm (F x)) 2 μ < ⊤) : MemLp F 2 μ := by
  refine memLp_pi_iff.mpr fun i => ?_
  have hle : eLpNorm (fun x => F x i) 2 μ ≤ eLpNorm (fun x => euclideanNorm (F x)) 2 μ := by
    refine eLpNorm_mono (hm i) fun x => ?_
    have hn : 0 ≤ euclideanNorm (F x) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hn]
    exact abs_coord_le_euclideanNorm _ i
  exact lt_of_le_of_lt hle hF

/-! ## Measurability and integrability of `a^ε h` -/

/-- A vector field is almost everywhere strongly measurable iff its coordinates are. -/
private theorem aestronglyMeasurable_vec_iff_coord {μ : Measure (Vec d)} {v : Vec d → Vec d} :
    AEStronglyMeasurable v μ ↔ ∀ i, AEStronglyMeasurable (fun x => v x i) μ := by
  rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
  simp only [aestronglyMeasurable_iff_aemeasurable]

/-- The product of a matrix field with measurable entries and a measurable vector field. -/
private theorem aestronglyMeasurable_mulVec_of_entries {μ : Measure (Vec d)} {A : Vec d → Mat d}
    {v : Vec d → Vec d} (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j) μ)
    (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => (A x).mulVec (v x)) μ := by
  refine aestronglyMeasurable_vec_iff_coord.2 fun i => ?_
  have e : (fun x => (A x).mulVec (v x) i) = fun x => ∑ j, A x i j * v x j := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
    (hA i j).mul (aestronglyMeasurable_vec_iff_coord.1 hv j)

/-- The entries of `a(ε⁻¹ ·)` are measurable. -/
private theorem aestronglyMeasurable_rescaledCoefficient_entry (a : CoefficientField d Λ)
    {ε : ℝ} (hε : 0 < ε) (i j : Fin d) :
    AEStronglyMeasurable (fun x => a (ε⁻¹ • x) i j) volume := by
  have hc : 0 < ε⁻¹ := inv_pos.2 hε
  have hm : Measure.map (fun x : Vec d => ε⁻¹ • x) volume =
      ENNReal.ofReal |((ε⁻¹) ^ d)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun]
  have hf : AEStronglyMeasurable (fun x => a x i j)
      (Measure.map (fun x : Vec d => ε⁻¹ • x) volume) := by
    rw [hm]
    exact (a.locally_integrable i j).aestronglyMeasurable.smul_measure _
  exact hf.comp_aemeasurable (measurable_const_smul ε⁻¹).aemeasurable

/-- The flux `a(ε⁻¹ ·) h` of an `L²(U)` field `h` is in `L²(U)`. -/
private theorem memLp_rescaledCoefficient_mulVec (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {h : Vec d → Vec d}
    (hh : MemLp h 2 (volume.restrict U)) :
    MemLp (fun x => (a (ε⁻¹ • x)).mulVec (h x)) 2 (volume.restrict U) := by
  have hmeasv : AEStronglyMeasurable (fun x => (a (ε⁻¹ • x)).mulVec (h x))
      (volume.restrict U) :=
    aestronglyMeasurable_mulVec_of_entries (A := fun x => a (ε⁻¹ • x))
      (fun i j => (aestronglyMeasurable_rescaledCoefficient_entry a hε i j).restrict)
      hh.aestronglyMeasurable
  refine memLp_pi_iff.mpr fun i => ?_
  have hmeas := aestronglyMeasurable_vec_iff_coord.1 hmeasv i
  have hg : MemLp (fun x => |Λ| * ∑ j, ‖h x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hh.eval j).norm).const_mul |Λ|
  refine hg.of_le hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ |Λ| * ∑ j, ‖h x j‖ :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  have e1 := abs_coord_le_euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) i
  have e2 : euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) ≤ |Λ| * euclideanNorm (h x) := by
    rw [euclideanNorm, euclideanNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (euclideanSq_coefficient_mulVec_le_sq a (ε⁻¹ • x) (h x))
  have e3 := euclideanNorm_le_sum_abs_apply (h x)
  simp only [Real.norm_eq_abs]
  calc |(a (ε⁻¹ • x)).mulVec (h x) i| ≤ euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) := e1
    _ ≤ |Λ| * euclideanNorm (h x) := e2
    _ ≤ |Λ| * ∑ j, |h x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

/-! ## The `L²` norm of `w^ε - u` and `∇w^ε - ∇u` on a bounded set -/

/-- An `L²` vector field times a continuous scalar function is `L²` on a ball. -/
private theorem memLp_continuous_smul_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → E} {h : Vec d → ℝ} (hh : Continuous h) {R : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => h x • f x) 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hh.continuousOn
  refine hf.of_le_mul (c := C) (hh.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero (d := d) R)] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall_zero R hx)) (norm_nonneg _)

/-- An `L²` scalar function times a continuous vector field is `L²` on a ball. -/
private theorem memLp_smul_continuous_ball {s : Vec d → ℝ} {v : Vec d → Vec d}
    (hv : Continuous v) {R : ℝ} (hs : MemLp s 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => s x • v x) 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hv.continuousOn
  refine hs.of_le_mul (c := C) (hs.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero (d := d) R)] with x hx
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall_zero R hx)) (norm_nonneg _)

/-- Dilation `x ↦ f(x/ε)` preserves local square integrability. -/
private theorem memLp_comp_inv_smul_ball {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 < R) : MemLp (fun x => f (ε⁻¹ • x)) 2 (volume.restrict (ball 0 R)) := by
  have hsub : ε⁻¹ • ball (0 : Vec d) R ⊆ ball 0 (ε⁻¹ * R) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : euclideanNorm x < R := by simpa [ball] using hx
    show euclideanNorm (ε⁻¹ • x - 0) < ε⁻¹ * R
    rw [sub_zero, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε.le)]
    exact mul_lt_mul_of_pos_left hx' (inv_pos.2 hε)
  exact MemLp.comp_smul_restrict (inv_pos.2 hε).ne' (measurableSet_ball_zero (d := d) R)
    ((hf (ε⁻¹ * R) (mul_pos (inv_pos.2 hε) hR)).mono_measure (Measure.restrict_mono hsub le_rfl))

/-- The rescaled corrector `ε φ^ε` is `L²` on balls. -/
private theorem memLp_mul_rescaledCorrector_ball {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (h : IsH1Loc φ Dφ) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 < R) :
    MemLp (fun x => ε * rescaledCorrector ε φ x) 2 (volume.restrict (ball 0 R)) := by
  have h1 := ((memLp_comp_inv_smul_ball (fun R hR => (h.1 R hR).1) hε hR).sub
    (memLp_const (∫ y, heatKernel 0 ε⁻¹ y * φ y))).const_mul ε
  have e : (fun x => ε * rescaledCorrector ε φ x) =
      fun x => ε * (φ (ε⁻¹ • x) - ∫ y, heatKernel 0 ε⁻¹ y * φ y) := by
    funext x
    simp only [rescaledCorrector]
  rw [e]
  exact h1

/-- `w^ε - u` and `∇w^ε - ∇u` (explicit gradient) are `L²` on a ball. -/
private theorem memLp_twoScaleExpansion_sub_ball {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {R : ℝ} (hR : 0 < R) :
    MemLp (fun x => twoScaleExpansion ε u Du D.φ x - u x) 2 (volume.restrict (ball 0 R)) ∧
    MemLp (fun x => twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x) 2
      (volume.restrict (ball 0 R)) := by
  constructor
  · have e : (fun x => twoScaleExpansion ε u Du D.φ x - u x) = fun x => ∑ k : Fin d,
        mollifiedPartial ε Du k x * (ε * rescaledCorrector ε (D.φ (unitVector k)) x) := by
      funext x
      simp only [twoScaleExpansion, add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), MemLp (fun x => mollifiedPartial ε Du k x *
        (ε * rescaledCorrector ε (D.φ (unitVector k)) x)) 2 (volume.restrict (ball 0 R)) :=
      fun k _ => by
        simpa only [smul_eq_mul] using memLp_continuous_smul_ball
          (contDiff_mollifiedPartial hε hu k).continuous
          (memLp_mul_rescaledCorrector_ball (D.corrector_h1 _ (euclideanNorm_unitVector k)) hε hR)
    rw [e]
    exact memLp_finsetSum _ hk
  · have e : (fun x => twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x) = fun x => ∑ k : Fin d,
        (mollifiedPartial ε Du k x • D.Dφ (unitVector k) (ε⁻¹ • x) +
          (ε * rescaledCorrector ε (D.φ (unitVector k)) x) • gradient (mollifiedPartial ε Du k) x) := by
      funext x
      simp only [twoScaleExpansionGradient, add_sub_cancel_left]
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), MemLp (fun x => mollifiedPartial ε Du k x •
        D.Dφ (unitVector k) (ε⁻¹ • x) + (ε * rescaledCorrector ε (D.φ (unitVector k)) x) •
          gradient (mollifiedPartial ε Du k) x) 2 (volume.restrict (ball 0 R)) := by
      intro k _
      have hg := contDiff_mollifiedPartial hε hu k
      have hdg : Continuous (gradient (mollifiedPartial ε Du k)) :=
        continuous_pi fun j => (contDiff_coordinateDerivative_top hg j).continuous
      exact (memLp_continuous_smul_ball hg.continuous
        (memLp_comp_inv_smul_ball (fun R hR =>
          ((D.corrector_h1 _ (euclideanNorm_unitVector k)).1 R hR).2) hε hR)).add
        (memLp_smul_continuous_ball hdg
          (memLp_mul_rescaledCorrector_ball (D.corrector_h1 _ (euclideanNorm_unitVector k))
            hε hR))
    rw [e]
    exact memLp_finsetSum _ hk

/-- **`w^ε - u ∈ L²(U)` and `∇w^ε - ∇u ∈ L²(U)` for a bounded open `U`**, for `u ∈ H¹_loc(ℝ^d)`
and every weak gradient `Dw` of `w^ε` in `U`. -/
theorem memLp_twoScaleExpansion_sub_of_isBounded {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {Dw : Vec d → Vec d} (hDw : HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw) :
    MemLp (fun x => twoScaleExpansion ε u Du D.φ x - u x) 2 (volume.restrict U) ∧
      ∀ i, MemLp (fun x => (Dw x - Du x) i) 2 (volume.restrict U) := by
  obtain ⟨R, hR, hUR⟩ := exists_subset_ball_zero hUb
  obtain ⟨h1, h2⟩ := memLp_twoScaleExpansion_sub_ball D hε hu hR
  have hsub : volume.restrict U ≤ volume.restrict (ball (0 : Vec d) R) :=
    Measure.restrict_mono hUR le_rfl
  refine ⟨h1.mono_measure hsub, fun i => ?_⟩
  have hae : Dw =ᵐ[volume.restrict U] twoScaleExpansionGradient ε Du D.φ D.Dφ :=
    hasWeakGradient_ae_eq_of_isOpen hUo hDw
      ((hasWeakGradient_twoScaleExpansion D hε hu).mono (Set.subset_univ U))
  refine ((h2.mono_measure hsub).eval i).ae_eq ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-! ## The ellipticity constant is at least `1` -/

/-- **`1 ≤ Λ`**: in dimension `d ≥ 1` the ellipticity bounds of a coefficient field, tested at a
unit vector, force the upper bound `Λ` to be at least `1`. -/
theorem CoefficientField.one_le (a : CoefficientField d Λ) (hd : 0 < d) : 1 ≤ Λ := by
  have hne : euclideanSq (unitVector (⟨0, hd⟩ : Fin d)) = 1 := by
    have h1 := euclideanNorm_unitVector (⟨0, hd⟩ : Fin d)
    have h2 : euclideanNorm (unitVector (⟨0, hd⟩ : Fin d)) ^ 2 =
        euclideanSq (unitVector (⟨0, hd⟩ : Fin d)) := Real.sq_sqrt (euclideanSq_nonneg _)
    rw [← h2, h1]
    norm_num
  have h3 := a.elliptic 0 (unitVector (⟨0, hd⟩ : Fin d))
  rw [hne] at h3
  linarith [h3.1, h3.2]

/-! ## The energy estimate for `v^ε` -/

/-- **The variational principle for `v^ε`** (the book's Step 1, the variational formulation): if
`∇·(a^ε gv) = 0` weakly in `U` and `gv - DT` is the gradient of a function of `H¹₀(U)`, then
`∫_U gv·a^ε gv ≤ ∫_U DT·a^ε DT`. With `h = DT - gv`, the symmetry of `a` gives
`∫_U DT·a^ε DT = ∫_U gv·a^ε gv + 2 ∫_U h·a^ε gv + ∫_U h·a^ε h` (`dot_add_mulVec_add_eq`); the
middle term vanishes by the equation of `v^ε` tested with the `H¹₀(U)` function of gradient
`gv - DT`, and the last term is nonnegative by ellipticity. -/
private theorem setIntegral_energy_le_of_orthogonal (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {gv DT : Vec d → Vec d} {z : Vec d → ℝ}
    (hgv : MemLp gv 2 (volume.restrict U)) (hDT : MemLp DT 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0))
    (hz : H01 U z (fun x => gv x - DT x)) :
    ∫ x in U, dot (gv x) ((a (ε⁻¹ • x)).mulVec (gv x)) ≤
      ∫ x in U, dot (DT x) ((a (ε⁻¹ • x)).mulVec (DT x)) := by
  have hAg := memLp_rescaledCoefficient_mulVec a hε hgv
  have hpair : ∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (gv x)) (gv x - DT x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hAg hdiv hz
  have hh : MemLp (fun x => DT x - gv x) 2 (volume.restrict U) := hDT.sub hgv
  have iv := integrable_dot_of_memLp_two hgv hAg
  have ip : Integrable (fun x => dot ((a (ε⁻¹ • x)).mulVec (gv x)) (gv x - DT x))
      (volume.restrict U) := integrable_dot_of_memLp_two hAg (hgv.sub hDT)
  have ih := integrable_dot_of_memLp_two hh (memLp_rescaledCoefficient_mulVec a hε hh)
  have hexp : ∀ x, dot (DT x) ((a (ε⁻¹ • x)).mulVec (DT x)) =
      dot (gv x) ((a (ε⁻¹ • x)).mulVec (gv x)) -
        2 * dot ((a (ε⁻¹ • x)).mulVec (gv x)) (gv x - DT x) +
        dot (DT x - gv x) ((a (ε⁻¹ • x)).mulVec (DT x - gv x)) := fun x => by
    have h := dot_add_mulVec_add_eq (a.symmetric (ε⁻¹ • x)) (gv x) (DT x - gv x)
    have e : gv x + (DT x - gv x) = DT x := by abel
    rw [e] at h
    have hc : dot (DT x - gv x) ((a (ε⁻¹ • x)).mulVec (gv x)) =
        -dot ((a (ε⁻¹ • x)).mulVec (gv x)) (gv x - DT x) := by
      simp only [dot, Pi.sub_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, hc]
    ring
  have hT : ∫ x in U, dot (DT x) ((a (ε⁻¹ • x)).mulVec (DT x)) =
      (∫ x in U, dot (gv x) ((a (ε⁻¹ • x)).mulVec (gv x))) -
        2 * (∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (gv x)) (gv x - DT x)) +
        ∫ x in U, dot (DT x - gv x) ((a (ε⁻¹ • x)).mulVec (DT x - gv x)) := by
    have ivp : Integrable (fun x => dot (gv x) ((a (ε⁻¹ • x)).mulVec (gv x)) -
        2 * dot ((a (ε⁻¹ • x)).mulVec (gv x)) (gv x - DT x)) (volume.restrict U) :=
      iv.sub (ip.const_mul 2)
    rw [← integral_const_mul, ← integral_sub iv (ip.const_mul 2), ← integral_add ivp ih]
    exact integral_congr_ae (Filter.Eventually.of_forall hexp)
  have hpos : 0 ≤ ∫ x in U, dot (DT x - gv x) ((a (ε⁻¹ • x)).mulVec (DT x - gv x)) :=
    integral_nonneg fun x =>
      (euclideanSq_nonneg _).trans (a.elliptic (ε⁻¹ • x) (DT x - gv x)).1
  rw [hT, hpair]
  linarith

/-- **The energy estimate of (6.52)** (the book's Step 1, the variational formulation): if
`gv ∈ L²(U)` has `∇·(a^ε gv) = 0` weakly in `U` and `gv - DT` is the gradient of a function of
`H¹₀(U)`, then `‖gv‖²_{L²(U)} ≤ ∫_U gv·a^ε gv ≤ ∫_U DT·a^ε DT ≤ Λ ‖DT‖²_{L²(U)}` (ellipticity,
`setIntegral_energy_le_of_orthogonal`, the upper bound of `a`), so
`‖gv‖_{L²(U)} ≤ Λ^{1/2} ‖DT‖_{L²(U)} ≤ Λ ‖DT‖_{L²(U)}` since `1 ≤ Λ`. -/
private theorem eLpNorm_le_of_orthogonal (a : CoefficientField d Λ) (hΛ : 1 ≤ Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {gv DT : Vec d → Vec d} {z : Vec d → ℝ}
    (hgv : MemLp gv 2 (volume.restrict U)) (hDT : MemLp DT 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0))
    (hz : H01 U z (fun x => gv x - DT x)) :
    eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) := by
  have hΛ0 : 0 < Λ := by linarith
  have hSg := integrable_euclideanSq_of_memLp hgv
  have hSD := integrable_euclideanSq_of_memLp hDT
  have iv := integrable_dot_of_memLp_two hgv (memLp_rescaledCoefficient_mulVec a hε hgv)
  have iT := integrable_dot_of_memLp_two hDT (memLp_rescaledCoefficient_mulVec a hε hDT)
  -- `‖∇v^ε‖² ≤ ∫_U ∇v^ε·a^ε∇v^ε`, by ellipticity
  have c1 : ∫ x in U, euclideanSq (gv x) ≤
      ∫ x in U, dot (gv x) ((a (ε⁻¹ • x)).mulVec (gv x)) :=
    integral_mono hSg iv fun x => (a.elliptic (ε⁻¹ • x) (gv x)).1
  -- `∫_U ∇v^ε·a^ε∇v^ε ≤ ∫_U ∇T_ε·a^ε∇T_ε`, the variational principle
  have c2 := setIntegral_energy_le_of_orthogonal a hε hgv hDT hdiv hz
  -- `∫_U ∇T_ε·a^ε∇T_ε ≤ Λ ‖∇T_ε‖²`
  have c3 : ∫ x in U, dot (DT x) ((a (ε⁻¹ • x)).mulVec (DT x)) ≤
      ∫ x in U, Λ * euclideanSq (DT x) :=
    integral_mono iT (hSD.const_mul Λ) fun x => (a.elliptic (ε⁻¹ • x) (DT x)).2
  rw [integral_const_mul] at c3
  have hsq : ∀ k : Vec d → Vec d, ∫ x in U, euclideanNorm (k x) ^ 2 =
      ∫ x in U, euclideanSq (k x) := fun k =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => Real.sq_sqrt (euclideanSq_nonneg _))
  have hST : ∫ x in U, euclideanNorm (gv x) ^ 2 ≤
      Real.sqrt Λ ^ 2 * ∫ x in U, euclideanNorm (DT x) ^ 2 := by
    rw [hsq gv, hsq DT, Real.sq_sqrt hΛ0.le]
    linarith
  have hroot : Real.sqrt Λ ≤ Λ :=
    calc Real.sqrt Λ ≤ Real.sqrt (Λ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Λ := Real.sqrt_sq hΛ0.le
  calc eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U)
      ≤ ENNReal.ofReal (Real.sqrt Λ) *
          eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) :=
        eLpNorm_le_mul_of_integral_sq_le (memLp_euclideanNorm_of_memLp_two hgv)
          (memLp_euclideanNorm_of_memLp_two hDT) (Real.sqrt_nonneg _) hST
    _ ≤ ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hroot) le_rfl

/-- **The estimate (6.52)** of the proof of Theorem 6.11, from Lemma 6.13. -/
theorem estimate_6_52_of_lemma_6_13 (h13 : lemma_6_13_statement) : estimate_6_52_statement := by
  intro d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hUl hUb
  obtain ⟨C₀, hC₀, h⟩ := h13 d p α γ hd hp hα hα1 hγ0 hγp hγα U hUl hUb
  refine ⟨C₀ * max Λ 1, mul_pos hC₀ (lt_max_of_lt_right one_pos), ?_⟩
  intro a aBar D ε hε hε2 u Du D2u hW hW2 Dw hDw vε gv hH hdiv
  have hUo : IsOpen U := hUl.1
  have hu : IsH1Loc u Du := hW.isH1Loc hp.le
  have hΛ : 1 ≤ Λ := a.one_le (by omega)
  have hmax : max Λ 1 = Λ := max_eq_left hΛ
  rw [hmax]
  -- Lemma 6.13
  obtain ⟨⟨DT, hDT0⟩, hbound⟩ := h Λ a aBar D ε hε hε2 u Du D2u hW hW2
  have hDT : HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT :=
    hDT0.mono (Set.subset_univ U)
  have hB := hbound DT hDT
  have hDTle : eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ * sobolevOnePlusNorm α p u Du D2u :=
    le_trans le_add_self hB
  have hK : ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ *
      sobolevOnePlusNorm α p u Du D2u ≤ ENNReal.ofReal (C₀ * Λ) *
        boundaryLayerZ U ε p α γ D.φ D.Dφ * sobolevOnePlusNorm α p u Du D2u := by
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    exact le_mul_of_one_le_right hC₀.le hΛ
  by_cases htop : eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) = ⊤
  · rw [htop] at hDTle
    exact le_trans le_top (hDTle.trans hK)
  -- `T_ε - (w^ε - u) ∈ H¹₀(U)`
  have hDT2 : MemLp DT 2 (volume.restrict U) :=
    memLp_two_of_eLpNorm_euclideanNorm_lt_top
      (fun i => (hDT i).2.1.aestronglyMeasurable) (lt_top_iff_ne_top.2 htop)
  obtain ⟨hwu2, hDw2⟩ := memLp_twoScaleExpansion_sub_of_isBounded D hε hu hUo hUb hDw
  have hu1 : HasWeakGradient U u Du := hW.2.2.mono (Set.subset_univ U)
  have hTH := h01_boundaryLayerTest_sub hUo hUb hε hε2 hu1 hDw hwu2 hDw2 hDT
  have hz := hH.sub hTH
  have hz' : H01 U (fun x => (vε x - (twoScaleExpansion ε u Du D.φ x - u x)) -
      (boundaryLayerTest U ε u Du D.φ x - (twoScaleExpansion ε u Du D.φ x - u x)))
      (fun x => gv x - DT x) :=
    hz.congr (fun _ => rfl) fun x => by
      funext i
      simp only [Pi.sub_apply]
      ring
  have hDw2' : MemLp (fun x => Dw x - Du x) 2 (volume.restrict U) := memLp_pi_iff.mpr hDw2
  have hgv : MemLp gv 2 (volume.restrict U) := by
    have e : gv = fun x => (gv x - (Dw x - Du x)) + (Dw x - Du x) := by
      funext x
      exact (sub_add_cancel _ _).symm
    rw [e]
    exact hH.2.1.add hDw2'
  have hmain := eLpNorm_le_of_orthogonal a hΛ hε hgv hDT2 hdiv hz'
  calc eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U)
      ≤ ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) := hmain
    _ ≤ ENNReal.ofReal Λ * (ENNReal.ofReal C₀ * boundaryLayerZ U ε p α γ D.φ D.Dφ *
        sobolevOnePlusNorm α p u Du D2u) := mul_le_mul' le_rfl hDTle
    _ = ENNReal.ofReal (C₀ * Λ) * boundaryLayerZ U ε p α γ D.φ D.Dφ *
        sobolevOnePlusNorm α p u Du D2u := by
      rw [ENNReal.ofReal_mul hC₀.le]
      ring

end QSH
