import QuantitativeStochasticHomogenization.AppB.W2p
import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage

/-!
# Basic facts on `W^{2,p}(U)`

Armstrong–Kuusi–Mourrat, Appendix B, Definition B.2 and the norm (B.1) for `k = 2`: the elementary
properties of `IsW2p` and `w2pNorm` used in the proof of the global `H²` estimate (Proposition
B.18) and of the extension theorem (Proposition B.14).

* Weak derivatives on an arbitrary set `U` are unchanged by changes of the functions on null
  subsets of `U` (`HasWeakGradient.congr_ae`), and satisfy the product rule with a smooth
  compactly supported function (`HasWeakPartialDerivative.smooth_mul`,
  `HasWeakGradient.smooth_mul`).
* `IsW1p` and `IsW2p` are stable under restriction to subsets (`IsW2p.mono`), almost-everywhere
  changes of the function and of its derivatives (`IsW2p.congr_ae`), linear combinations
  (`IsW2p.linearCombination`, `IsW2p.add`, `IsW2p.const_mul`) and products with smooth compactly
  supported functions (`IsW2p.smooth_mul`, with the Leibniz formula for the derivatives).
* `w2pNorm` is monotone in `U` (`w2pNorm_mono`), subadditive (`w2pNorm_add_le`), homogeneous
  (`w2pNorm_const_mul`), bounded under products with a smooth compactly supported `ζ`
  (`exists_w2pNorm_smooth_mul_le`), and dominates `w1pNorm` (`w1pNorm_le_w2pNorm`).
* On `ℝ^d`, `w2pNorm Set.univ 2` and the norm `sobolevOnePlusNorm 1 2` of Section 6.2 are
  equivalent (`w2pNorm_univ_le_sobolevOnePlusNorm`, `sobolevOnePlusNorm_le_w2pNorm_univ`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary bounds -/

/-- A coordinate is bounded by the Euclidean norm: `|v_j| ≤ |v|`. -/
theorem norm_apply_le_euclideanNorm (v : Vec d) (j : Fin d) : ‖v j‖ ≤ euclideanNorm v := by
  have h : v j ^ 2 ≤ ∑ i, v i * v i := by
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
      (Finset.mem_univ j)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

private theorem continuous_euclideanNorm_aux : Continuous (euclideanNorm : Vec d → ℝ) := by
  have : Continuous fun v : Vec d => Real.sqrt (∑ i, v i * v i) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i))
  exact this

/-- Finitely many continuous compactly supported functions have a common bound. -/
theorem exists_forall_norm_le_of_hasCompactSupport {ι : Type*} [Fintype ι] {F : ι → Vec d → ℝ}
    (hF : ∀ i, Continuous (F i)) (hFc : ∀ i, HasCompactSupport (F i)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, ‖F i x‖ ≤ M := by
  choose C hC using fun i => (hF i).bounded_above_of_compact_support (hFc i)
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i x => (hC i x).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i))

/-- The coordinate derivatives of a smooth function are smooth. -/
theorem contDiff_top_coordinateDerivative {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i ζ) :=
  ((contDiff_infty_iff_fderiv.mp hζ).2).clm_apply contDiff_const

/-- The coordinate derivatives of a compactly supported function are compactly supported. -/
theorem HasCompactSupport.coordinateDerivative {ζ : Vec d → ℝ} (hζc : HasCompactSupport ζ)
    (i : Fin d) : HasCompactSupport (coordinateDerivative i ζ) :=
  hζc.fderiv_apply ℝ (unitVector i)

/-- A smooth function times a test function in `U` is a test function in `U`. -/
theorem IsSpatialTest.smooth_mul {U : Set (Vec d)} {ψ ζ : Vec d → ℝ} (hψ : IsSpatialTest U ψ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) : IsSpatialTest U (fun x => ζ x * ψ x) :=
  ⟨hζ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_right (f := ζ)).trans hψ.2.2⟩

/-- A locally integrable function times a bounded continuous one is locally integrable. -/
theorem locallyIntegrableOn_mul_of_forall_norm_le {U : Set (Vec d)} {f ζ : Vec d → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hζ : Continuous ζ) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M) :
    LocallyIntegrableOn (fun x => ζ x * f x) U volume := fun x hx => by
  obtain ⟨t, ht, hft⟩ := hf x hx
  exact ⟨t, ht, hft.bdd_mul hζ.aestronglyMeasurable (Filter.Eventually.of_forall hM)⟩

/-- `locallyIntegrableOn_mul_of_forall_norm_le` with the factors in the other order. -/
theorem locallyIntegrableOn_mul_of_forall_norm_le' {U : Set (Vec d)} {f ζ : Vec d → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hζ : Continuous ζ) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M) :
    LocallyIntegrableOn (fun x => f x * ζ x) U volume := fun x hx => by
  obtain ⟨t, ht, hft⟩ := hf x hx
  exact ⟨t, ht, hft.mul_bdd hζ.aestronglyMeasurable (Filter.Eventually.of_forall hM)⟩

/-- A function of `L^p` times a bounded continuous one is in `L^p`. -/
theorem memLp_mul_of_forall_norm_le {μ : Measure (Vec d)} {p : ℝ≥0∞} {f ζ : Vec d → ℝ}
    (hf : MemLp f p μ) (hζ : Continuous ζ) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M) :
    MemLp (fun x => ζ x * f x) p μ :=
  hf.of_le_mul (hζ.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
    show ‖ζ x * f x‖ ≤ M * ‖f x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- `memLp_mul_of_forall_norm_le` with the factors in the other order. -/
theorem memLp_mul_of_forall_norm_le' {μ : Measure (Vec d)} {p : ℝ≥0∞} {f ζ : Vec d → ℝ}
    (hf : MemLp f p μ) (hζ : Continuous ζ) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M) :
    MemLp (fun x => f x * ζ x) p μ :=
  hf.of_le_mul (hf.aestronglyMeasurable.mul hζ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
    show ‖f x * ζ x‖ ≤ M * ‖f x‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- `‖ζ f‖_{L^p} ≤ M ‖f‖_{L^p}` for `|ζ| ≤ M`. -/
theorem eLpNorm_mul_le_of_forall_norm_le {μ : Measure (Vec d)} {p : ℝ≥0∞} {f ζ : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) (hζ : Continuous ζ) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M) :
    eLpNorm (fun x => ζ x * f x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hζ.aestronglyMeasurable.mul hf)
    (Filter.Eventually.of_forall fun x => by
      show ‖ζ x * f x‖ ≤ M * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) p

/-- `eLpNorm_mul_le_of_forall_norm_le` with the factors in the other order. -/
theorem eLpNorm_mul_le_of_forall_norm_le' {μ : Measure (Vec d)} {p : ℝ≥0∞} {f ζ : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) (hζ : Continuous ζ) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M) :
    eLpNorm (fun x => f x * ζ x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf.mul hζ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      show ‖f x * ζ x‖ ≤ M * ‖f x‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) p

/-! ## Weak derivatives on an arbitrary set -/

/-- A weak partial derivative in `U` is unchanged when the function and the derivative are
modified on null subsets of `U` (no openness of `U` is needed). -/
theorem HasWeakPartialDerivative.congr_ae {U : Set (Vec d)} {i : Fin d} {f f' g g' : Vec d → ℝ}
    (h : HasWeakPartialDerivative U i f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : HasWeakPartialDerivative U i f' g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ hφ => ?_⟩
  calc (∫ x in U, f' x * coordinateDerivative i φ x)
      = ∫ x in U, f x * coordinateDerivative i φ x :=
        integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
    _ = -(∫ x in U, g x * φ x) := h.2.2 φ hφ
    _ = -(∫ x in U, g' x * φ x) := by
        congr 1
        exact integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])

/-- A weak gradient in `U` is unchanged when the function and the gradient are modified on null
subsets of `U`. -/
theorem HasWeakGradient.congr_ae {U : Set (Vec d)} {f f' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : HasWeakGradient U f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : HasWeakGradient U f' g' := fun i =>
  (h i).congr_ae hf (hg.mono fun _ hx => congrFun hx i)

private theorem hasWeakPartialDerivative_linearCombination {U : Set (Vec d)} {i : Fin d}
    {f₁ f₂ g₁ g₂ : Vec d → ℝ} (h₁ : HasWeakPartialDerivative U i f₁ g₁)
    (h₂ : HasWeakPartialDerivative U i f₂ g₂) (a b : ℝ) :
    HasWeakPartialDerivative U i (fun x => a * f₁ x + b * f₂ x) (fun x => a * g₁ x + b * g₂ x) := by
  refine ⟨(h₁.1.smul a).add (h₂.1.smul b), (h₁.2.1.smul a).add (h₂.2.1.smul b), fun φ hφ => ?_⟩
  have hdφ := isSpatialTest_coordinateDerivative hφ i
  have I1 := integrableOn_mul_spatialTest h₁.1 hdφ
  have I2 := integrableOn_mul_spatialTest h₂.1 hdφ
  have J1 := integrableOn_mul_spatialTest h₁.2.1 hφ
  have J2 := integrableOn_mul_spatialTest h₂.2.1 hφ
  have e1 : ∀ x, (a * f₁ x + b * f₂ x) * coordinateDerivative i φ x =
      a * (f₁ x * coordinateDerivative i φ x) + b * (f₂ x * coordinateDerivative i φ x) :=
    fun x => by ring
  have e2 : ∀ x, (a * g₁ x + b * g₂ x) * φ x = a * (g₁ x * φ x) + b * (g₂ x * φ x) :=
    fun x => by ring
  show (∫ x in U, (a * f₁ x + b * f₂ x) * coordinateDerivative i φ x) =
    -(∫ x in U, (a * g₁ x + b * g₂ x) * φ x)
  simp_rw [e1, e2]
  rw [integral_add (I1.const_mul a) (I2.const_mul b),
    integral_add (J1.const_mul a) (J2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h₁.2.2 φ hφ,
    h₂.2.2 φ hφ]
  ring

/-- **Product rule** in `U` with a smooth compactly supported `ζ`: if `∂_i f = g` weakly in `U`,
then `∂_i (ζ f) = ζ g + f ∂_i ζ` weakly in `U`. The support of `ζ` need not lie in `U`. -/
theorem HasWeakPartialDerivative.smooth_mul {U : Set (Vec d)} {i : Fin d} {f g ζ : Vec d → ℝ}
    (hfg : HasWeakPartialDerivative U i f g) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) :
    HasWeakPartialDerivative U i (fun x => ζ x * f x)
      (fun x => ζ x * g x + f x * coordinateDerivative i ζ x) := by
  have hdζ := contDiff_top_coordinateDerivative hζ i
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨M', hM'⟩ := hdζ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.coordinateDerivative hζc i)
  refine ⟨locallyIntegrableOn_mul_of_forall_norm_le hfg.1 hζ.continuous hM,
    (locallyIntegrableOn_mul_of_forall_norm_le hfg.2.1 hζ.continuous hM).add
      (locallyIntegrableOn_mul_of_forall_norm_le' hfg.1 hdζ.continuous hM'), fun ψ hψ => ?_⟩
  have hχ := hψ.smooth_mul hζ
  have hθ := hψ.smooth_mul hdζ
  have hdχ := isSpatialTest_coordinateDerivative hχ i
  have key : (∫ x in U, f x * coordinateDerivative i (fun y => ζ y * ψ y) x) =
      -(∫ x in U, g x * (ζ x * ψ x)) := hfg.2.2 _ hχ
  have I1 : IntegrableOn (fun x => f x * coordinateDerivative i (fun y => ζ y * ψ y) x) U volume :=
    integrableOn_mul_spatialTest hfg.1 hdχ
  have I2 : IntegrableOn (fun x => f x * (coordinateDerivative i ζ x * ψ x)) U volume :=
    integrableOn_mul_spatialTest hfg.1 hθ
  have I3 : IntegrableOn (fun x => g x * (ζ x * ψ x)) U volume :=
    integrableOn_mul_spatialTest hfg.2.1 hχ
  have e1 : ∀ x, ζ x * f x * coordinateDerivative i ψ x =
      f x * coordinateDerivative i (fun y => ζ y * ψ y) x -
        f x * (coordinateDerivative i ζ x * ψ x) := by
    intro x
    rw [coordinateDerivative_mul' (hζ.differentiable (by simp)) (hψ.1.differentiable (by simp)) i x]
    ring
  have e2 : ∀ x, (ζ x * g x + f x * coordinateDerivative i ζ x) * ψ x =
      g x * (ζ x * ψ x) + f x * (coordinateDerivative i ζ x * ψ x) := fun x => by ring
  show (∫ x in U, ζ x * f x * coordinateDerivative i ψ x) =
    -(∫ x in U, (ζ x * g x + f x * coordinateDerivative i ζ x) * ψ x)
  simp_rw [e1, e2]
  rw [integral_sub I1 I2, integral_add I3 I2, key]
  ring

/-- **Product rule for weak gradients** in `U`: `∇(ζ f) = ζ ∇f + f ∇ζ` for a smooth compactly
supported `ζ`. -/
theorem HasWeakGradient.smooth_mul {U : Set (Vec d)} {f ζ : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HasWeakGradient U f g) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    HasWeakGradient U (fun x => ζ x * f x) (fun x => ζ x • g x + f x • gradient ζ x) :=
  fun i => (h i).smooth_mul hζ hζc

/-! ## `W^{1,p}`: almost-everywhere changes, linear combinations, products -/

section W1p

variable {U : Set (Vec d)} {p : ℝ≥0∞}

/-- `W^{1,p}(U)` is unchanged by modifications of the function and the gradient on null subsets
of `U`. -/
theorem IsW1p.congr_ae {u u' : Vec d → ℝ} {g g' : Vec d → Vec d} (h : IsW1p U p u g)
    (hu : u =ᵐ[volume.restrict U] u') (hg : g =ᵐ[volume.restrict U] g') : IsW1p U p u' g' :=
  ⟨h.1.ae_eq hu, h.2.1.ae_eq hg, h.2.2.congr_ae hu hg⟩

/-- `W^{1,p}(U)` is a vector space: `a u + b v` has weak gradient `a ∇u + b ∇v`. -/
theorem IsW1p.linearCombination {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d} (hu : IsW1p U p u Du)
    (hv : IsW1p U p v Dv) (a b : ℝ) :
    IsW1p U p (fun x => a * u x + b * v x) (fun x => a • Du x + b • Dv x) :=
  ⟨(hu.1.const_mul a).add (hv.1.const_mul b), (hu.2.1.const_smul a).add (hv.2.1.const_smul b),
    fun i => hasWeakPartialDerivative_linearCombination (hu.2.2 i) (hv.2.2 i) a b⟩

/-- The sum of two functions of `W^{1,p}(U)`. -/
theorem IsW1p.add {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d} (hu : IsW1p U p u Du)
    (hv : IsW1p U p v Dv) : IsW1p U p (fun x => u x + v x) (fun x => Du x + Dv x) :=
  (hu.linearCombination hv 1 1).congr_ae (Filter.Eventually.of_forall fun x => by simp)
    (Filter.Eventually.of_forall fun x => by simp)

/-- A scalar multiple of a function of `W^{1,p}(U)`. -/
theorem IsW1p.const_mul {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p U p u Du) (c : ℝ) :
    IsW1p U p (fun x => c * u x) (fun x => c • Du x) :=
  (hu.linearCombination hu c 0).congr_ae (Filter.Eventually.of_forall fun x => by simp)
    (Filter.Eventually.of_forall fun x => by simp)

/-- **Product with a smooth compactly supported function**: `ζ u ∈ W^{1,p}(U)` with
`∇(ζ u) = ζ ∇u + u ∇ζ`. The support of `ζ` need not lie in `U`. -/
theorem IsW1p.smooth_mul {u ζ : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p U p u Du)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    IsW1p U p (fun x => ζ x * u x) (fun x => ζ x • Du x + u x • gradient ζ x) := by
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  refine ⟨memLp_mul_of_forall_norm_le hu.1 hζ.continuous hM, memLp_pi_iff.2 fun i => ?_,
    hu.2.2.smooth_mul hζ hζc⟩
  obtain ⟨M', hM'⟩ :=
    (contDiff_top_coordinateDerivative hζ i).continuous.bounded_above_of_compact_support
    (HasCompactSupport.coordinateDerivative hζc i)
  exact (memLp_mul_of_forall_norm_le (hu.2.1.eval i) hζ.continuous hM).add
    (memLp_mul_of_forall_norm_le' hu.1 (contDiff_top_coordinateDerivative hζ i).continuous hM')

end W1p

/-! ## `W^{2,p}` -/

section W2p

variable {U V : Set (Vec d)} {p : ℝ≥0∞}

/-- A function of `W^{2,p}(U)` is in `W^{1,p}(U)`. -/
theorem IsW2p.isW1p {u : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (h : IsW2p U p u Du D2u) : IsW1p U p u Du :=
  h.1

/-- `W^{2,p}(U)` restricts to `W^{2,p}(V)` for `V ⊆ U`. -/
theorem IsW2p.mono (hVU : V ⊆ U) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (h : IsW2p U p u Du D2u) : IsW2p V p u Du D2u :=
  ⟨h.1.mono hVU, fun k => (h.2 k).mono hVU⟩

/-- `W^{2,p}(U)` is unchanged by modifications of the function and its derivatives on null
subsets of `U`. -/
theorem IsW2p.congr_ae {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    {D2u D2u' : Fin d → Vec d → Vec d} (h : IsW2p U p u Du D2u)
    (hu : u =ᵐ[volume.restrict U] u') (hDu : Du =ᵐ[volume.restrict U] Du')
    (hD2u : ∀ k, D2u k =ᵐ[volume.restrict U] D2u' k) : IsW2p U p u' Du' D2u' :=
  ⟨h.1.congr_ae hu hDu, fun k => (h.2 k).congr_ae (hDu.mono fun _ hx => congrFun hx k) (hD2u k)⟩

/-- `W^{2,p}(U)` is a vector space. -/
theorem IsW2p.linearCombination {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    {D2u D2v : Fin d → Vec d → Vec d} (hu : IsW2p U p u Du D2u) (hv : IsW2p U p v Dv D2v)
    (a b : ℝ) :
    IsW2p U p (fun x => a * u x + b * v x) (fun x => a • Du x + b • Dv x)
      (fun k x => a • D2u k x + b • D2v k x) :=
  ⟨hu.1.linearCombination hv.1 a b, fun k => (hu.2 k).linearCombination (hv.2 k) a b⟩

/-- The sum of two functions of `W^{2,p}(U)`. -/
theorem IsW2p.add {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d} {D2u D2v : Fin d → Vec d → Vec d}
    (hu : IsW2p U p u Du D2u) (hv : IsW2p U p v Dv D2v) :
    IsW2p U p (fun x => u x + v x) (fun x => Du x + Dv x) (fun k x => D2u k x + D2v k x) :=
  (hu.linearCombination hv 1 1).congr_ae (Filter.Eventually.of_forall fun x => by simp)
    (Filter.Eventually.of_forall fun x => by simp) fun k =>
      Filter.Eventually.of_forall fun x => by simp

/-- A scalar multiple of a function of `W^{2,p}(U)`. -/
theorem IsW2p.const_mul {u : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p U p u Du D2u) (c : ℝ) :
    IsW2p U p (fun x => c * u x) (fun x => c • Du x) (fun k x => c • D2u k x) :=
  (hu.linearCombination hu c 0).congr_ae (Filter.Eventually.of_forall fun x => by simp)
    (Filter.Eventually.of_forall fun x => by simp) fun k =>
      Filter.Eventually.of_forall fun x => by simp

/-- **Product with a smooth compactly supported function** (Leibniz rule): `ζ u ∈ W^{2,p}(U)`
with `∇(ζ u) = ζ ∇u + u ∇ζ` and
`∇∂_k(ζ u) = ζ ∇∂_k u + ∂_k u ∇ζ + ∂_k ζ ∇u + u ∇∂_k ζ`. -/
theorem IsW2p.smooth_mul {u ζ : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p U p u Du D2u) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    IsW2p U p (fun x => ζ x * u x) (fun x => ζ x • Du x + u x • gradient ζ x)
      (fun k x => ζ x • D2u k x + Du x k • gradient ζ x +
        (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) := by
  refine ⟨hu.1.smooth_mul hζ hζc, fun k => ?_⟩
  refine (((hu.2 k).smooth_mul hζ hζc).add (hu.1.smooth_mul (contDiff_top_coordinateDerivative hζ k)
    (HasCompactSupport.coordinateDerivative hζc k))).congr_ae ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradient]
    ring

/-! ### The norm -/

/-- The summand `‖u‖_{L^p(U)}` of the norm. -/
theorem eLpNorm_le_w2pNorm (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) : eLpNorm u p (volume.restrict U) ≤ w2pNorm U p u Du D2u := by
  unfold w2pNorm
  exact le_self_add.trans le_self_add

/-- The norm of `W^{1,p}(U)` is bounded by that of `W^{2,p}(U)`. -/
theorem w1pNorm_le_w2pNorm (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) : w1pNorm U p u Du ≤ w2pNorm U p u Du D2u := by
  unfold w2pNorm w1pNorm
  exact le_self_add

/-- The summand `‖∂_k u‖_{L^p(U)}` of the norm. -/
theorem eLpNorm_apply_gradient_le_w2pNorm (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ)
    (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d) (k : Fin d) :
    eLpNorm (fun x => Du x k) p (volume.restrict U) ≤ w2pNorm U p u Du D2u :=
  (eLpNorm_apply_le_w1pNorm U p u Du k).trans (w1pNorm_le_w2pNorm U p u Du D2u)

/-- The summand `‖∂_j ∂_k u‖_{L^p(U)}` of the norm. -/
theorem eLpNorm_apply_hessian_le_w2pNorm (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ)
    (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d) (k j : Fin d) :
    eLpNorm (fun x => D2u k x j) p (volume.restrict U) ≤ w2pNorm U p u Du D2u := by
  unfold w2pNorm
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k => ∑ j, eLpNorm (fun x => D2u k x j) p (volume.restrict U))
    (fun _ _ => zero_le) (Finset.mem_univ k))
  exact Finset.single_le_sum (f := fun j => eLpNorm (fun x => D2u k x j) p (volume.restrict U))
    (fun _ _ => zero_le) (Finset.mem_univ j)

/-- `w2pNorm` is monotone in the domain. -/
theorem w2pNorm_mono (hVU : V ⊆ U) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) : w2pNorm V p u Du D2u ≤ w2pNorm U p u Du D2u := by
  have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  unfold w2pNorm
  exact add_le_add (add_le_add (eLpNorm_mono_measure _ hμ)
    (Finset.sum_le_sum fun k _ => eLpNorm_mono_measure _ hμ))
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => eLpNorm_mono_measure _ hμ)

/-- `w2pNorm` depends only on the almost-everywhere classes in `U`. -/
theorem w2pNorm_congr_ae {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    {D2u D2u' : Fin d → Vec d → Vec d} (hu : u =ᵐ[volume.restrict U] u')
    (hDu : Du =ᵐ[volume.restrict U] Du') (hD2u : ∀ k, D2u k =ᵐ[volume.restrict U] D2u' k) :
    w2pNorm U p u Du D2u = w2pNorm U p u' Du' D2u' := by
  unfold w2pNorm
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (eLpNorm_congr_ae hu)
    (Finset.sum_congr rfl fun k _ => eLpNorm_congr_ae (hDu.mono fun _ hx => congrFun hx k)))
    (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      eLpNorm_congr_ae ((hD2u k).mono fun _ hx => congrFun hx j))

/-- **Subadditivity** of `w2pNorm` for `p ≥ 1`. -/
theorem w2pNorm_add_le (hp : 1 ≤ p) (u v : Vec d → ℝ) (Du Dv : Vec d → Vec d)
    (D2u D2v : Fin d → Vec d → Vec d) :
    w2pNorm U p (fun x => u x + v x) (fun x => Du x + Dv x) (fun k x => D2u k x + D2v k x) ≤
      w2pNorm U p u Du D2u + w2pNorm U p v Dv D2v := by
  have hadd : ∀ f g : Vec d → ℝ, eLpNorm (fun x => f x + g x) p (volume.restrict U) ≤
      eLpNorm f p (volume.restrict U) + eLpNorm g p (volume.restrict U) :=
    fun f g => eLpNorm_add_le (f := f) (g := g) hp
  simp only [w2pNorm]
  calc _ ≤ (eLpNorm u p (volume.restrict U) + eLpNorm v p (volume.restrict U)) +
        ∑ k, (eLpNorm (fun x => Du x k) p (volume.restrict U) +
          eLpNorm (fun x => Dv x k) p (volume.restrict U)) +
        ∑ k, ∑ j, (eLpNorm (fun x => D2u k x j) p (volume.restrict U) +
          eLpNorm (fun x => D2v k x j) p (volume.restrict U)) :=
        add_le_add (add_le_add (hadd u v) (Finset.sum_le_sum fun k _ => hadd _ _))
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hadd _ _)
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        ring

/-- **Homogeneity** of `w2pNorm`. -/
theorem w2pNorm_const_mul (c : ℝ) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) :
    w2pNorm U p (fun x => c * u x) (fun x => c • Du x) (fun k x => c • D2u k x) =
      ‖c‖ₑ * w2pNorm U p u Du D2u := by
  have hc : ∀ f : Vec d → ℝ, eLpNorm (fun x => c * f x) p (volume.restrict U) =
      ‖c‖ₑ * eLpNorm f p (volume.restrict U) := fun f => eLpNorm_const_smul c f p _
  simp only [w2pNorm, Pi.smul_apply, smul_eq_mul, hc, mul_add, Finset.mul_sum]

/-- **The norm of a product with a smooth compactly supported `ζ`**: there is `C(ζ, d)` with
`‖ζ u‖_{W^{2,p}(U)} ≤ C ‖u‖_{W^{2,p}(U)}` for every `U`, `p ≥ 1` and `u ∈ W^{2,p}(U)`, the
derivatives of `ζ u` being those of `IsW2p.smooth_mul`. -/
theorem exists_w2pNorm_smooth_mul_le {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (Vec d)) (p : ℝ≥0∞), 1 ≤ p →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
        IsW2p U p u Du D2u →
        w2pNorm U p (fun x => ζ x * u x) (fun x => ζ x • Du x + u x • gradient ζ x)
          (fun k x => ζ x • D2u k x + Du x k • gradient ζ x +
            (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) ≤
          ENNReal.ofReal C * w2pNorm U p u Du D2u := by
  have hcd := contDiff_top_coordinateDerivative hζ
  obtain ⟨M0, hM0, hb0⟩ := exists_forall_norm_le_of_hasCompactSupport (F := fun _ : Unit => ζ)
    (fun _ => hζ.continuous) (fun _ => hζc)
  obtain ⟨M1, hM1, hb1⟩ := exists_forall_norm_le_of_hasCompactSupport
    (F := fun k : Fin d => coordinateDerivative k ζ) (fun k => (hcd k).continuous)
    (fun k => HasCompactSupport.coordinateDerivative hζc k)
  obtain ⟨M2, hM2, hb2⟩ := exists_forall_norm_le_of_hasCompactSupport
    (F := fun kj : Fin d × Fin d => coordinateDerivative kj.2 (coordinateDerivative kj.1 ζ))
    (fun kj => (contDiff_top_coordinateDerivative (hcd kj.1) kj.2).continuous)
    (fun kj => HasCompactSupport.coordinateDerivative
      (HasCompactSupport.coordinateDerivative hζc kj.1) kj.2)
  obtain ⟨M, hM, h0, h1, h2⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖ζ x‖ ≤ M) ∧
      (∀ k x, ‖coordinateDerivative k ζ x‖ ≤ M) ∧
      ∀ k j x, ‖coordinateDerivative j (coordinateDerivative k ζ) x‖ ≤ M :=
    ⟨M0 + M1 + M2, by linarith, fun x => (hb0 () x).trans (by linarith),
      fun k x => (hb1 k x).trans (by linarith), fun k j x => (hb2 (k, j) x).trans (by linarith)⟩
  refine ⟨M * (1 + 2 * (d : ℝ) + 4 * (d : ℝ) ^ 2), mul_nonneg hM (by positivity),
    fun U p hp u Du D2u hu => ?_⟩
  set W := w2pNorm U p u Du D2u
  set m := ENNReal.ofReal M * W with hm
  have hu0 : eLpNorm u p (volume.restrict U) ≤ W := eLpNorm_le_w2pNorm U p u Du D2u
  have hu1 : ∀ k, eLpNorm (fun x => Du x k) p (volume.restrict U) ≤ W := fun k =>
    eLpNorm_apply_gradient_le_w2pNorm U p u Du D2u k
  have hu2 : ∀ k j, eLpNorm (fun x => D2u k x j) p (volume.restrict U) ≤ W := fun k j =>
    eLpNorm_apply_hessian_le_w2pNorm U p u Du D2u k j
  have mu : AEStronglyMeasurable u (volume.restrict U) := hu.1.1.aestronglyMeasurable
  have mDu : ∀ k, AEStronglyMeasurable (fun x => Du x k) (volume.restrict U) := fun k =>
    (hu.1.2.1.eval k).aestronglyMeasurable
  have mD2u : ∀ k j, AEStronglyMeasurable (fun x => D2u k x j) (volume.restrict U) := fun k j =>
    ((hu.2 k).2.1.eval j).aestronglyMeasurable
  have P : ∀ f g : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict U) → Continuous g →
      (∀ x, ‖g x‖ ≤ M) → eLpNorm f p (volume.restrict U) ≤ W →
      eLpNorm (fun x => g x * f x) p (volume.restrict U) ≤ m := fun f g hf hg hgM hfW =>
    (eLpNorm_mul_le_of_forall_norm_le hf hg hgM).trans (by rw [hm]; gcongr)
  have P' : ∀ f g : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict U) → Continuous g →
      (∀ x, ‖g x‖ ≤ M) → eLpNorm f p (volume.restrict U) ≤ W →
      eLpNorm (fun x => f x * g x) p (volume.restrict U) ≤ m := fun f g hf hg hgM hfW =>
    (eLpNorm_mul_le_of_forall_norm_le' hf hg hgM).trans (by rw [hm]; gcongr)
  have T0 : eLpNorm (fun x => ζ x * u x) p (volume.restrict U) ≤ m :=
    P u ζ mu hζ.continuous h0 hu0
  have T1 : ∀ k, eLpNorm (fun x => (ζ x • Du x + u x • gradient ζ x) k) p (volume.restrict U) ≤
      2 * m := fun k =>
    (eLpNorm_add_le (f := fun x => ζ x * Du x k) (g := fun x => u x * coordinateDerivative k ζ x)
      hp).trans (by
        rw [two_mul]
        exact add_le_add (P _ _ (mDu k) hζ.continuous h0 (hu1 k))
          (P' _ _ mu (hcd k).continuous (h1 k) hu0))
  have T2 : ∀ k j, eLpNorm (fun x => (ζ x • D2u k x + Du x k • gradient ζ x +
      (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) j) p
      (volume.restrict U) ≤ 4 * m := fun k j => by
    have A : eLpNorm (fun x => ζ x * D2u k x j + Du x k * coordinateDerivative j ζ x) p
        (volume.restrict U) ≤ m + m :=
      (eLpNorm_add_le (f := fun x => ζ x * D2u k x j)
        (g := fun x => Du x k * coordinateDerivative j ζ x) hp).trans
        (add_le_add (P _ _ (mD2u k j) hζ.continuous h0 (hu2 k j))
          (P' _ _ (mDu k) (hcd j).continuous (h1 j) (hu1 k)))
    have B : eLpNorm (fun x => coordinateDerivative k ζ x * Du x j +
        u x * coordinateDerivative j (coordinateDerivative k ζ) x) p (volume.restrict U) ≤
        m + m :=
      (eLpNorm_add_le (f := fun x => coordinateDerivative k ζ x * Du x j)
        (g := fun x => u x * coordinateDerivative j (coordinateDerivative k ζ) x) hp).trans
        (add_le_add (P _ _ (mDu j) (hcd k).continuous (h1 k) (hu1 j))
          (P' _ _ mu (contDiff_top_coordinateDerivative (hcd k) j).continuous (h2 k j) hu0))
    calc _ ≤ (m + m) + (m + m) :=
          (eLpNorm_add_le (f := fun x => ζ x * D2u k x j + Du x k * coordinateDerivative j ζ x)
            (g := fun x => coordinateDerivative k ζ x * Du x j +
              u x * coordinateDerivative j (coordinateDerivative k ζ) x) hp).trans
            (add_le_add A B)
      _ = 4 * m := by ring
  have e : ENNReal.ofReal (1 + 2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) =
      1 + 2 * (d : ℝ≥0∞) + 4 * (d : ℝ≥0∞) ^ 2 := by
    rw [show (1 + 2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) = ((1 + 2 * d + 4 * d ^ 2 : ℕ) : ℝ) by
      norm_cast, ENNReal.ofReal_natCast]
    norm_cast
  refine le_trans (add_le_add (add_le_add T0 (Finset.sum_le_sum fun k _ => T1 k))
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => T2 k j)) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hm, ENNReal.ofReal_mul hM, e]
  ring

/-! ### Comparison with `sobolevOnePlusNorm 1 2` on `ℝ^d` -/

private theorem sobolevSeminorm_one_univ (p : ℝ≥0∞) (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    sobolevSeminorm 1 p Set.univ g Dg = eLpNorm (fun x => euclideanNorm (Dg x)) p volume := by
  simp [sobolevSeminorm]

/-- On `ℝ^d`, `w2pNorm Set.univ 2 ≤ (d + 1) sobolevOnePlusNorm 1 2`. -/
theorem w2pNorm_univ_le_sobolevOnePlusNorm {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hD2u : ∀ k, AEStronglyMeasurable (D2u k) volume) :
    w2pNorm Set.univ 2 u Du D2u ≤ ((d : ℝ≥0∞) + 1) * sobolevOnePlusNorm 1 2 u Du D2u := by
  have hk : ∀ k, ∑ j, eLpNorm (fun x => D2u k x j) 2 volume ≤
      (d : ℝ≥0∞) * eLpNorm (fun x => euclideanNorm (D2u k x)) 2 volume := by
    intro k
    calc ∑ j, eLpNorm (fun x => D2u k x j) 2 volume ≤
          ∑ _j : Fin d, eLpNorm (fun x => euclideanNorm (D2u k x)) 2 volume :=
          Finset.sum_le_sum fun j _ =>
            eLpNorm_mono_real ((continuous_apply j).comp_aestronglyMeasurable (hD2u k))
              fun x => norm_apply_le_euclideanNorm (D2u k x) j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [w2pNorm, sobolevOnePlusNorm, sobolevSeminorm_one_univ, Measure.restrict_univ]
  set a := eLpNorm u 2 volume
  set b := ∑ k : Fin d, eLpNorm (fun x => Du x k) 2 volume
  set c := ∑ k : Fin d, eLpNorm (fun x => euclideanNorm (D2u k x)) 2 volume with hc
  calc a + b + ∑ k, ∑ j, eLpNorm (fun x => D2u k x j) 2 volume ≤ a + b + (d : ℝ≥0∞) * c := by
        rw [hc, Finset.mul_sum]
        exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => hk k)
    _ ≤ (a + b + c) + (d : ℝ≥0∞) * (a + b + c) :=
        add_le_add le_self_add (by gcongr; exact le_add_self)
    _ = ((d : ℝ≥0∞) + 1) * (a + b + c) := by ring

/-- On `ℝ^d`, `sobolevOnePlusNorm 1 2 ≤ w2pNorm Set.univ 2`. -/
theorem sobolevOnePlusNorm_le_w2pNorm_univ {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hD2u : ∀ k, AEStronglyMeasurable (D2u k) volume) :
    sobolevOnePlusNorm 1 2 u Du D2u ≤ w2pNorm Set.univ 2 u Du D2u := by
  simp only [w2pNorm, sobolevOnePlusNorm, sobolevSeminorm_one_univ, Measure.restrict_univ]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hm : ∀ j, AEStronglyMeasurable (fun x => D2u k x j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable (hD2u k)
  calc eLpNorm (fun x => euclideanNorm (D2u k x)) 2 volume ≤
        eLpNorm (∑ j, fun x => ‖D2u k x j‖) 2 volume := by
        refine eLpNorm_mono_real (continuous_euclideanNorm_aux.comp_aestronglyMeasurable (hD2u k))
          fun x => ?_
        rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (D2u k x) from Real.sqrt_nonneg _),
          Finset.sum_apply]
        simpa only [Real.norm_eq_abs] using euclideanNorm_le_sum_abs_apply (D2u k x)
    _ ≤ ∑ j, eLpNorm (fun x => ‖D2u k x j‖) 2 volume := eLpNorm_sum_le one_le_two
    _ = ∑ j, eLpNorm (fun x => D2u k x j) 2 volume :=
        Finset.sum_congr rfl fun j _ => eLpNorm_norm _ (hm j)

end W2p

end QSH
