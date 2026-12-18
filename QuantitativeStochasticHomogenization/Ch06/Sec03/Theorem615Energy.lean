import QuantitativeStochasticHomogenization.Ch06.Sec03.SkewFluxRepresentation
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexBoundaryDensity
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction

/-!
# Theorem 6.15: the energy step

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, Theorem 6.15 (Exercise 6.16): the deterministic energy estimate for the
Neumann problem, before the bound on the two terms of the right side.

Let `U` be bounded and open, `ε > 0`, `u ∈ H¹_loc(ℝ^d)` with weak gradient `Du`, `D` a corrector
datum, `u^ε ∈ H¹(U)` with weak gradient `gε` satisfying the weak form
`∫_U ∇ψ · (a^ε ∇u^ε - ā ∇u) = 0` for every `ψ ∈ H¹(U)`, `Dw` a weak gradient of the two-scale
expansion `w^ε` in `U`, `R > 0`, `η = boundaryLayerCutoff U R` and `M = skewFluxField ε Du D`. Then

`‖ |∇u^ε - Dw| ‖_{L²(U)} ≤ ‖ |F^ε| ‖_{L²(U)} + ‖ |η rowDiv M + M ∇η| ‖_{L²(U)}`

(`eLpNorm_gradient_sub_le_flux_add_skewFlux`, in `ℝ≥0∞`; the corollary
`eLpNorm_gradient_sub_le_flux_add_skewFlux_of_isW1p` takes `R = boundaryLayerWidth d ε`,
`ε ∈ (0, 1/2]` and `u ∈ W^{1,p}(ℝ^d)`, `p ≥ 2`, as in `theorem_6_15_statement`).

The proof tests the weak form with `z = u^ε - w^ε ∈ H¹(U)` (the membership `w^ε ∈ H¹(U)` follows
from `u ∈ H¹_loc`, the local square integrability of the correctors and the smoothness of
`ζ_ε ∗ ∂_k u`: `memLp_twoScaleExpansion_ball`, `memLp_twoScaleExpansionGradient_ball`). With
`a^ε ∇w^ε - ā ∇u = F^ε + rowDiv M` almost everywhere in `U` (the identity (6.30)) and
`rowDiv M = rowDiv ((1 - η) M) + rowDiv (η M)`, the term `rowDiv ((1 - η) M)` is weakly divergence
free with support in `{dist(·, ∂U) ≥ R}`; it is paired with `χ z ∈ H¹₀(U)`, where
`χ = 1 - (cutoff of width R / 6)` is smooth with compact support in `U` and equal to `1` near
that support (`setIntegral_dot_cutoff_skewFlux_eq_zero`). Ellipticity and Young's inequality give
the estimate.
-/

open MeasureTheory Filter
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Measurability and integrability helpers -/

private theorem abs_apply_le_euclideanNormAux (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

private theorem dot_commAux (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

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
  have e1 := abs_apply_le_euclideanNormAux ((a (ε⁻¹ • x)).mulVec (h x)) i
  have e2 : euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) ≤ |Λ| * euclideanNorm (h x) := by
    rw [euclideanNorm, euclideanNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (euclideanSq_coefficient_mulVec_le_sq a (ε⁻¹ • x) (h x))
  have e3 := euclideanNorm_le_sum_abs_apply (h x)
  simp only [Real.norm_eq_abs]
  calc |(a (ε⁻¹ • x)).mulVec (h x) i| ≤ euclideanNorm ((a (ε⁻¹ • x)).mulVec (h x)) := e1
    _ ≤ |Λ| * euclideanNorm (h x) := e2
    _ ≤ |Λ| * ∑ j, |h x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

/-- A constant matrix times an `L²` field is `L²`. -/
private theorem memLp_constMat_mulVec (A : Mat d) {μ : Measure (Vec d)} {v : Vec d → Vec d}
    (hv : MemLp v 2 μ) : MemLp (fun x => A.mulVec (v x)) 2 μ := by
  refine memLp_pi_iff.mpr fun i => ?_
  have e : (fun x => A.mulVec (v x) i) = fun x => ∑ j, A i j * v x j := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact memLp_finsetSum _ fun j _ => (hv.eval j).const_mul (A i j)

/-- A measurable vector field whose Euclidean length is in `L²` is in `L²`. -/
private theorem memLp_of_eLpNorm_euclideanNorm_ne_top {μ : Measure (Vec d)} {f : Vec d → Vec d}
    (hm : AEStronglyMeasurable f μ) (hf : eLpNorm (fun x => euclideanNorm (f x)) 2 μ ≠ ⊤) :
    MemLp f 2 μ := by
  refine memLp_pi_iff.mpr fun i => ?_
  have hle : eLpNorm (fun x => f x i) 2 μ ≤ eLpNorm (fun x => euclideanNorm (f x)) 2 μ := by
    refine eLpNorm_mono (aestronglyMeasurable_vec_iff_coord.1 hm i) fun x => ?_
    have hn : 0 ≤ euclideanNorm (f x) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hn]
    exact abs_apply_le_euclideanNormAux _ i
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hf)

/-- The `L²` norm of `|f|` is monotone in `∫ |f|²`. -/
private theorem eLpNorm_euclideanNorm_two_le_of_integral_le {μ : Measure (Vec d)}
    {f g : Vec d → Vec d} (hf : Integrable (fun x => euclideanSq (f x)) μ)
    (hg : Integrable (fun x => euclideanSq (g x)) μ)
    (h : ∫ x, euclideanSq (f x) ∂μ ≤ ∫ x, euclideanSq (g x) ∂μ) :
    eLpNorm (fun x => euclideanNorm (f x)) 2 μ ≤ eLpNorm (fun x => euclideanNorm (g x)) 2 μ := by
  have key : ∀ {k : Vec d → Vec d}, Integrable (fun x => euclideanSq (k x)) μ →
      eLpNorm (fun x => euclideanNorm (k x)) 2 μ =
        ENNReal.ofReal (∫ x, euclideanSq (k x) ∂μ) ^ ((1 : ℝ) / 2) := by
    intro k hk
    have hmeas : AEStronglyMeasurable (fun x => euclideanNorm (k x)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
      ofReal_integral_eq_lintegral_ofReal hk
        (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun x => ?_
    have hn : 0 ≤ euclideanNorm (k x) := Real.sqrt_nonneg _
    have hsq : euclideanNorm (k x) ^ 2 = euclideanSq (k x) :=
      Real.sq_sqrt (euclideanSq_nonneg _)
    rw [Real.enorm_of_nonneg hn, ENNReal.ofReal_rpow_of_nonneg hn (by norm_num),
      Real.rpow_two, hsq]
  rw [key hf, key hg]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (by norm_num)

/-- Young's inequality for the scalar product. -/
private theorem neg_dot_le_half_add (g h : Vec d) :
    -dot g h ≤ 1 / 2 * euclideanSq h + 1 / 2 * euclideanSq g := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (show -(g i * h i) ≤ 1 / 2 * (h i * h i) + 1 / 2 * (g i * g i) by
      nlinarith [sq_nonneg (g i + h i)]))
  simp only [dot, euclideanSq]
  simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hs

/-- A bounded set lies in a ball around the origin. -/
private theorem exists_subset_ball_zeroAux {U : Set (Vec d)} (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hb
  refine ⟨d * |r| + 1, by positivity, fun x hx => ?_⟩
  show euclideanNorm (x - 0) < _
  rw [sub_zero]
  calc euclideanNorm x ≤ ∑ j, |x j| := euclideanNorm_le_sum_abs_apply x
    _ ≤ ∑ _j : Fin d, |r| := Finset.sum_le_sum fun j _ => by
        have h1 := norm_le_pi_norm x j
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((hr x hx).trans (le_abs_self r))
    _ = d * |r| := by simp
    _ < d * |r| + 1 := lt_add_one _

/-! ## `w^ε ∈ H¹` on bounded sets -/

/-- A continuous scalar factor preserves `L²` of a ball. -/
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

/-- The rescaled corrector is `L²` on balls. -/
private theorem memLp_rescaledCorrector_ball {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (h : IsH1Loc φ Dφ) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 < R) :
    MemLp (rescaledCorrector ε φ) 2 (volume.restrict (ball 0 R)) :=
  (memLp_comp_inv_smul_ball (fun R hR => (h.1 R hR).1) hε hR).sub (memLp_const _)

/-- **The two-scale expansion `w^ε` is in `L²` of every ball**, for `u ∈ H¹_loc(ℝ^d)`. -/
theorem memLp_twoScaleExpansion_ball {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {R : ℝ} (hR : 0 < R) :
    MemLp (twoScaleExpansion ε u Du D.φ) 2 (volume.restrict (ball 0 R)) := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), MemLp (fun x => mollifiedPartial ε Du k x *
      rescaledCorrector ε (D.φ (unitVector k)) x) 2 (volume.restrict (ball 0 R)) := fun k _ =>
    memLp_continuous_smul_ball (contDiff_mollifiedPartial hε hu k).continuous
      (memLp_rescaledCorrector_ball (D.corrector_h1 _ (euclideanNorm_unitVector k)) hε hR)
  exact (hu.1 R hR).1.add ((memLp_finsetSum _ hk).const_mul ε)

/-- **The explicit gradient of `w^ε` is in `L²` of every ball**, for `u ∈ H¹_loc(ℝ^d)`. -/
theorem memLp_twoScaleExpansionGradient_ball {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {R : ℝ} (hR : 0 < R) :
    MemLp (twoScaleExpansionGradient ε Du D.φ D.Dφ) 2 (volume.restrict (ball 0 R)) := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), MemLp
      (fun x => mollifiedPartial ε Du k x • D.Dφ (unitVector k) (ε⁻¹ • x) +
        (ε * rescaledCorrector ε (D.φ (unitVector k)) x) • gradient (mollifiedPartial ε Du k) x)
      2 (volume.restrict (ball 0 R)) := by
    intro k _
    have hg := contDiff_mollifiedPartial hε hu k
    have hdg : Continuous (gradient (mollifiedPartial ε Du k)) :=
      continuous_pi fun j => (contDiff_coordinateDerivative_top hg j).continuous
    have hφ := D.corrector_h1 _ (euclideanNorm_unitVector k)
    exact (memLp_continuous_smul_ball hg.continuous
      (memLp_comp_inv_smul_ball (fun R hR => (hφ.1 R hR).2) hε hR)).add
      (memLp_smul_continuous_ball hdg ((memLp_rescaledCorrector_ball hφ hε hR).const_mul ε))
  exact (hu.1 R hR).2.add (memLp_finsetSum _ hk)

/-! ## Gradients of constants and of `1 - f` -/

private theorem gradient_eq_zero_of_eventuallyEq {f : Vec d → ℝ} {x : Vec d} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : gradient f x = 0 := by
  funext i
  simp [gradient, coordinateDerivative, h.fderiv_eq (𝕜 := ℝ)]

private theorem gradient_one_sub {f : Vec d → ℝ} (x : Vec d) :
    gradient (fun y => 1 - f y) x = -gradient f x := by
  funext i
  simp [gradient, coordinateDerivative, fderiv_const_sub]

/-! ## The pairing with `rowDiv ((1 - η) M)` -/

/-- **The row divergence of `(1 - η) M` pairs to zero with gradients of `H¹(U)`.** Let `U` be
bounded and open, `R > 0`, `η = boundaryLayerCutoff U R`, `z ∈ H¹(U)` with weak gradient `h`, and
`V = (1 - η) rowDiv M + M ∇(1 - η)` in `L²(U)`. Then `∫_U V · h = 0`: `V` is weakly divergence free
with support in `{dist(·, ∂U) ≥ R}`, and `χ z ∈ H¹₀(U)` has gradient `h` there for a smooth cutoff
`χ` with compact support in `U` equal to `1` near that set. -/
theorem setIntegral_dot_cutoff_skewFlux_eq_zero {U : Set (Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : IsH1Loc u Du) {z : Vec d → ℝ} {h : Vec d → Vec d}
    (hz : H1 U z h) {V : Vec d → Vec d}
    (hV : ∀ x, V x = (1 - boundaryLayerCutoff U R x) • skewFluxRowDiv ε Du D x +
      (skewFluxField ε Du D x).mulVec (gradient (fun y => 1 - boundaryLayerCutoff U R y) x))
    (hV2 : MemLp V 2 (volume.restrict U)) :
    ∫ x in U, dot (V x) (h x) = 0 := by
  have hR6 : 0 < R / 6 := by positivity
  have hη1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => 1 - boundaryLayerCutoff U R y) :=
    contDiff_const.sub (contDiff_boundaryLayerCutoff hU.measurableSet hR)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun y => 1 - boundaryLayerCutoff U (R / 6) y) :=
    contDiff_const.sub (contDiff_boundaryLayerCutoff hU.measurableSet hR6)
  have hH01 := h01_cutoff_mul_of_isOpen hU hz.1 (fun i => hz.2.1.eval i) hz.2.2 hχ
    (hasCompactSupport_one_sub_boundaryLayerCutoff hb hR6)
    (tsupport_one_sub_boundaryLayerCutoff_subset hR6)
  have hdiv : HasWeakDivergence U V (fun _ => 0) :=
    ((hasWeakDivergence_zero_cutoff_skewFluxField D hε hu hη1).mono_univ (U := U)).congr_ae_restrict
      hU (Filter.Eventually.of_forall fun x => (hV x).symm)
  have hpair := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hV2 hdiv hH01
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) hpair
  by_cases hx : Metric.infDist x Uᶜ < R
  · have h1 : (fun y => 1 - boundaryLayerCutoff U R y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt (Metric.continuous_infDist_pt (Uᶜ))
        continuous_const).mem_nhds hx] with y hy
      simp [boundaryLayerCutoff_eq_one_of_infDist_lt hR hy]
    have hV0 : V x = 0 := by
      rw [hV x, gradient_eq_zero_of_eventuallyEq h1, boundaryLayerCutoff_eq_one_of_infDist_lt hR hx]
      simp
    simp [hV0, dot]
  · have hx' : R ≤ Metric.infDist x Uᶜ := not_lt.1 hx
    have hz0 : ∀ y, R / 2 < Metric.infDist y Uᶜ → 1 - boundaryLayerCutoff U (R / 6) y = 1 :=
      fun y hy => by
        rw [boundaryLayerCutoff_eq_zero_of_le_infDist hR6 (by linarith), sub_zero]
    have h1 : (fun y => 1 - boundaryLayerCutoff U (R / 6) y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (Metric.continuous_infDist_pt (Uᶜ))).mem_nhds
        (show R / 2 < Metric.infDist x Uᶜ by linarith)] with y hy
      exact hz0 y hy
    have e : (1 - boundaryLayerCutoff U (R / 6) x) • h x +
        z x • gradient (fun y => 1 - boundaryLayerCutoff U (R / 6) y) x = h x := by
      rw [gradient_eq_zero_of_eventuallyEq h1, hz0 x (by linarith)]
      simp
    exact congrArg (dot (V x)) e.symm

/-! ## The energy estimate -/

/-- **The energy estimate in abstract form.** Let `h = gε - Dw ∈ L²(U)` satisfy
`∫_U h · (a^ε gε - ā Du) = 0` and `∫_U V · h = 0`, and let
`a^ε Dw - ā Du = F + V + W` almost everywhere in `U` with `F`, `V`, `W` in `L²(U)`. Then
`‖|h|‖_{L²(U)} ≤ ‖|F|‖_{L²(U)} + ‖|W|‖_{L²(U)}`. -/
private theorem eLpNorm_le_of_energy_identity (a : CoefficientField d Λ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (Vec d)} {aBar : Mat d} {gε Dw Du F W V : Vec d → Vec d}
    (hg : MemLp gε 2 (volume.restrict U)) (hDw : MemLp Dw 2 (volume.restrict U))
    (hDu : MemLp Du 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (hW : MemLp W 2 (volume.restrict U)) (hV : MemLp V 2 (volume.restrict U))
    (hweak : ∫ x in U, dot (gε x - Dw x)
      ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) = 0)
    (hVpair : ∫ x in U, dot (V x) (gε x - Dw x) = 0)
    (hid : ∀ᵐ x ∂(volume.restrict U),
      (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) = F x + V x + W x) :
    eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (F x)) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (W x)) 2 (volume.restrict U) := by
  have hh : MemLp (fun x => gε x - Dw x) 2 (volume.restrict U) := hg.sub hDw
  have hG : MemLp (fun x => F x + W x) 2 (volume.restrict U) := hF.add hW
  have hΦ : MemLp (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) 2
      (volume.restrict U) :=
    (memLp_rescaledCoefficient_mulVec a hε hg).sub (memLp_constMat_mulVec aBar hDu)
  have hAh := memLp_rescaledCoefficient_mulVec a hε hh
  have i1 := integrable_dot_of_memLp_two hAh hh
  have iΦ := integrable_dot_of_memLp_two hΦ hh
  have iG := integrable_dot_of_memLp_two hG hh
  have iV := integrable_dot_of_memLp_two hV hh
  have hSh := integrable_euclideanSq_of_memLp hh
  have hSG := integrable_euclideanSq_of_memLp hG
  -- `a^ε h = Φ - (F + W) - V` almost everywhere
  have hae : ∀ᵐ x ∂(volume.restrict U),
      dot ((a (ε⁻¹ • x)).mulVec (gε x - Dw x)) (gε x - Dw x) =
        dot ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) (gε x - Dw x) -
          dot (F x + W x) (gε x - Dw x) - dot (V x) (gε x - Dw x) := by
    filter_upwards [hid] with x hx
    have e : (a (ε⁻¹ • x)).mulVec (gε x - Dw x) =
        ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) - (F x + W x) - V x := by
      funext i
      have hi := congrFun hx i
      simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply] at hi ⊢
      linarith
    rw [e]
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hΦ0 : ∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
      (gε x - Dw x) = 0 := by
    rw [← hweak]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_commAux _ _)
  have iΦG : Integrable (fun x => dot ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
      (gε x - Dw x) - dot (F x + W x) (gε x - Dw x)) (volume.restrict U) := iΦ.sub iG
  have hI : ∫ x in U, dot ((a (ε⁻¹ • x)).mulVec (gε x - Dw x)) (gε x - Dw x) =
      -∫ x in U, dot (F x + W x) (gε x - Dw x) := by
    rw [integral_congr_ae hae, integral_sub iΦG iV, integral_sub iΦ iG, hΦ0, hVpair]
    ring
  have p1 : ∀ x, euclideanSq (gε x - Dw x) ≤
      dot ((a (ε⁻¹ • x)).mulVec (gε x - Dw x)) (gε x - Dw x) := fun x =>
    calc euclideanSq (gε x - Dw x) ≤ dot (gε x - Dw x) ((a (ε⁻¹ • x)).mulVec (gε x - Dw x)) :=
          (a.elliptic (ε⁻¹ • x) (gε x - Dw x)).1
      _ = _ := dot_commAux _ _
  have c1 := integral_mono hSh i1 p1
  have c2 : ∫ x in U, -dot (F x + W x) (gε x - Dw x) ≤ ∫ x in U,
      (1 / 2 * euclideanSq (gε x - Dw x) + 1 / 2 * euclideanSq (F x + W x)) :=
    integral_mono iG.neg ((hSh.const_mul _).add (hSG.const_mul _)) fun x =>
      neg_dot_le_half_add _ _
  rw [integral_neg, integral_add (hSh.const_mul _) (hSG.const_mul _), integral_const_mul,
    integral_const_mul] at c2
  have hST : ∫ x in U, euclideanSq (gε x - Dw x) ≤ ∫ x in U, euclideanSq (F x + W x) := by
    linarith
  have h1 := eLpNorm_euclideanNorm_two_le_of_integral_le hSh hSG hST
  have hmeasG : AEStronglyMeasurable (fun x => euclideanNorm (F x + W x)) (volume.restrict U) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hSG.aestronglyMeasurable
  calc eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U)
      ≤ eLpNorm (fun x => euclideanNorm (F x + W x)) 2 (volume.restrict U) := h1
    _ ≤ eLpNorm (fun x => euclideanNorm (F x) + euclideanNorm (W x)) 2 (volume.restrict U) := by
        refine eLpNorm_mono hmeasG fun x => ?_
        have n1 : 0 ≤ euclideanNorm (F x + W x) := Real.sqrt_nonneg _
        have n2 : 0 ≤ euclideanNorm (F x) + euclideanNorm (W x) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.norm_of_nonneg n1, Real.norm_of_nonneg n2]
        exact euclideanNorm_add_le' _ _
    _ ≤ _ := eLpNorm_add_le (f := fun x => euclideanNorm (F x))
        (g := fun x => euclideanNorm (W x)) (by norm_num)

/-! ## Theorem 6.15, the energy step -/

/-- Departure from the printed proof (erratum E-a): Theorem 6.15 has no printed proof (Exercise 6.16, p. 266);
its energy step follows Step 2 of the proof of Theorem 6.11, which bounds the pairing
`∫_U ∇z^ε·a^ε∇w^ε − ∫_U ∇z^ε·ā∇u` by `C ‖∇z^ε‖_{L²(U)} ‖∇·a^ε∇w^ε − ∇·ā∇u‖_{H⁻¹(B₁)}`
(p. 265). That needs `z^ε`, extended by `0`, in `H¹₀(B₁)`, that is `U ⊆ B₁` (and here
`z^ε = u^ε − w^ε` is not even `0` on `∂U`). Replacement: the pairing is `∫_U ∇z^ε·F^ε` plus the pairing
with `rowDiv M` by (6.30), and `F^ε` is bounded in `L²(U)`: `‖|F^ε|‖_{L²(U)}` on the right side.

**Theorem 6.15, the energy step.** Let `U` be bounded and open, `ε > 0`, `R > 0`,
`u ∈ H¹_loc(ℝ^d)` with weak gradient `Du`, `u^ε ∈ H¹(U)` with weak gradient `gε` satisfying
`∫_U ∇ψ · (a^ε gε - ā Du) = 0` for every `ψ ∈ H¹(U)`, and `Dw` a weak gradient of the two-scale
expansion `w^ε` in `U`. With `η = boundaryLayerCutoff U R` and `M = skewFluxField ε Du D`,
`‖|gε - Dw|‖_{L²(U)} ≤ ‖|F^ε|‖_{L²(U)} + ‖|η rowDiv M + M ∇η|‖_{L²(U)}`. -/
theorem eLpNorm_gradient_sub_le_flux_add_skewFlux {U : Set (Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : IsH1Loc u Du) {uε : Vec d → ℝ} {gε : Vec d → Vec d}
    (hH1 : H1 U uε gε)
    (hweak : ∀ (ψ : Vec d → ℝ) (h : Vec d → Vec d), H1 U ψ h →
      ∫ x in U, dot (h x) ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) = 0)
    {Dw : Vec d → Vec d} (hDw : HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw) :
    eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
        (volume.restrict U) +
      eLpNorm (fun x => euclideanNorm (boundaryLayerCutoff U R x • skewFluxRowDiv ε Du D x +
        (skewFluxField ε Du D x).mulVec (gradient (boundaryLayerCutoff U R) x))) 2
        (volume.restrict U) := by
  obtain ⟨R₀, hR₀, hUR₀⟩ := exists_subset_ball_zeroAux hb
  have hrestrict : volume.restrict U ≤ volume.restrict (ball (0 : Vec d) R₀) :=
    Measure.restrict_mono hUR₀ le_rfl
  have hη : ContDiff ℝ (⊤ : ℕ∞) (boundaryLayerCutoff U R) :=
    contDiff_boundaryLayerCutoff hU.measurableSet hR
  obtain ⟨W, hW⟩ : ∃ W : Vec d → Vec d, ∀ x, W x = boundaryLayerCutoff U R x •
      skewFluxRowDiv ε Du D x +
      (skewFluxField ε Du D x).mulVec (gradient (boundaryLayerCutoff U R) x) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Vec d → Vec d, ∀ x, V x = (1 - boundaryLayerCutoff U R x) •
      skewFluxRowDiv ε Du D x + (skewFluxField ε Du D x).mulVec
        (gradient (fun y => 1 - boundaryLayerCutoff U R y) x) := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Vec d → Vec d, ∀ x, F x = twoScaleFlux a aBar ε u Du D.φ D.S x :=
    ⟨_, fun _ => rfl⟩
  have eW : (fun x => euclideanNorm (boundaryLayerCutoff U R x • skewFluxRowDiv ε Du D x +
      (skewFluxField ε Du D x).mulVec (gradient (boundaryLayerCutoff U R) x))) =
      fun x => euclideanNorm (W x) := by
    funext x
    rw [hW]
  have eF : (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) =
      fun x => euclideanNorm (F x) := by
    funext x
    rw [hF]
  rw [eW, eF]
  have hVW : ∀ x, V x = skewFluxRowDiv ε Du D x - W x := fun x => by
    rw [hV x, hW x, gradient_one_sub, Matrix.mulVec_neg]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  -- square integrability on `U`
  have hE2 : MemLp (twoScaleExpansionGradient ε Du D.φ D.Dφ) 2 (volume.restrict U) :=
    (memLp_twoScaleExpansionGradient_ball D hε hu hR₀).mono_measure hrestrict
  have hw2 : MemLp (twoScaleExpansion ε u Du D.φ) 2 (volume.restrict U) :=
    (memLp_twoScaleExpansion_ball D hε hu hR₀).mono_measure hrestrict
  have hDu2 : MemLp Du 2 (volume.restrict U) := (hu.1 R₀ hR₀).2.mono_measure hrestrict
  have hae : Dw =ᵐ[volume.restrict U] twoScaleExpansionGradient ε Du D.φ D.Dφ :=
    hasWeakGradient_ae_eq_of_isOpen hU hDw
      (hasWeakGradient_twoScaleExpansion D hε hu).mono_univ
  have hDw2 : MemLp Dw 2 (volume.restrict U) := hE2.ae_eq hae.symm
  have hAE := memLp_rescaledCoefficient_mulVec a hε hE2
  have hAD := memLp_constMat_mulVec aBar hDu2
  -- the identity (6.30) for the explicit gradient
  have hid0 : ∀ x, (a (ε⁻¹ • x)).mulVec (twoScaleExpansionGradient ε Du D.φ D.Dφ x) -
      aBar.mulVec (Du x) - F x = skewFluxRowDiv ε Du D x := fun x => by
    rw [hF]
    exact skewFluxRowDiv_eq_twoScale_explicit D hε hu x
  -- measurability of `rowDiv M`, `W` and `F`
  have hrowm : AEStronglyMeasurable (skewFluxRowDiv ε Du D) (volume.restrict U) :=
    (aestronglyMeasurable_vec_iff_coord.2 fun i => (locallyIntegrableOn_univ.1
      ((hasWeakDivergence_skewFluxRowDiv D hε hu).1 i)).aestronglyMeasurable).restrict
  have hWm : AEStronglyMeasurable W (volume.restrict U) := by
    have hWe : W = fun x => boundaryLayerCutoff U R x • skewFluxRowDiv ε Du D x +
        (skewFluxField ε Du D x).mulVec (gradient (boundaryLayerCutoff U R) x) := funext hW
    rw [hWe]
    exact (aestronglyMeasurable_vec_iff_coord.2 fun i => (locallyIntegrableOn_univ.1
      ((hasWeakDivergence_zero_cutoff_skewFluxField D hε hu hη).1 i)).aestronglyMeasurable).restrict
  have hFm : AEStronglyMeasurable F (volume.restrict U) := by
    have hFe : F = fun x => ((a (ε⁻¹ • x)).mulVec
        (twoScaleExpansionGradient ε Du D.φ D.Dφ x) - aBar.mulVec (Du x)) -
        skewFluxRowDiv ε Du D x := by
      funext x
      rw [← hid0 x]
      abel
    rw [hFe]
    exact (hAE.aestronglyMeasurable.sub hAD.aestronglyMeasurable).sub hrowm
  -- the trivial cases
  by_cases hFtop : eLpNorm (fun x => euclideanNorm (F x)) 2 (volume.restrict U) = ⊤
  · rw [hFtop, top_add]
    exact le_top
  by_cases hWtop : eLpNorm (fun x => euclideanNorm (W x)) 2 (volume.restrict U) = ⊤
  · rw [hWtop, add_top]
    exact le_top
  have hF2 := memLp_of_eLpNorm_euclideanNorm_ne_top hFm hFtop
  have hW2 := memLp_of_eLpNorm_euclideanNorm_ne_top hWm hWtop
  have hrow2 : MemLp (skewFluxRowDiv ε Du D) 2 (volume.restrict U) := by
    have he : skewFluxRowDiv ε Du D = fun x => ((a (ε⁻¹ • x)).mulVec
        (twoScaleExpansionGradient ε Du D.φ D.Dφ x) - aBar.mulVec (Du x)) - F x :=
      funext fun x => (hid0 x).symm
    rw [he]
    exact (hAE.sub hAD).sub hF2
  have hV2 : MemLp V 2 (volume.restrict U) := by
    have he : V = fun x => skewFluxRowDiv ε Du D x - W x := funext hVW
    rw [he]
    exact hrow2.sub hW2
  -- the test function `z = u^ε - w^ε` and the pairing
  have hz : H1 U (fun x => uε x - twoScaleExpansion ε u Du D.φ x) (fun x => gε x - Dw x) :=
    ⟨hH1.1.sub hw2, hH1.2.1.sub hDw2, hasWeakGradient_sub hH1.2.2 hDw⟩
  have hVpair := setIntegral_dot_cutoff_skewFlux_eq_zero hU hb D hε hR hu hz hV hV2
  have hid : ∀ᵐ x ∂(volume.restrict U),
      (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) = F x + V x + W x := by
    filter_upwards [hae] with x hx
    funext i
    have h1 := congrFun (hid0 x) i
    have h2 := congrFun (hVW x) i
    rw [hx]
    simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
    linarith
  exact eLpNorm_le_of_energy_identity a hε hH1.2.1 hDw2 hDu2 hF2 hW2 hV2 (hweak _ _ hz) hVpair hid

/-- **Theorem 6.15, the energy step, with the data of `theorem_6_15_statement`:**
`R = boundaryLayerWidth d ε`, `ε ∈ (0, 1/2]` and `u ∈ W^{1,p}(ℝ^d)` with `p ≥ 2`. -/
theorem eLpNorm_gradient_sub_le_flux_add_skewFlux_of_isW1p {U : Set (Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {p : ℝ≥0∞} (hp : 2 ≤ p)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p Set.univ p u Du) {uε : Vec d → ℝ}
    {gε : Vec d → Vec d} (hH1 : H1 U uε gε)
    (hweak : ∀ (ψ : Vec d → ℝ) (h : Vec d → Vec d), H1 U ψ h →
      ∫ x in U, dot (h x) ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) = 0)
    {Dw : Vec d → Vec d} (hDw : HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw) :
    eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
        (volume.restrict U) +
      eLpNorm (fun x => euclideanNorm
        (boundaryLayerCutoff U (boundaryLayerWidth d ε) x • skewFluxRowDiv ε Du D x +
          (skewFluxField ε Du D x).mulVec
            (gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x))) 2
        (volume.restrict U) :=
  eLpNorm_gradient_sub_le_flux_add_skewFlux hU hb D hε (boundaryLayerWidth_pos hε hε2)
    (hu.isH1Loc hp) hH1 hweak hDw

end QSH
