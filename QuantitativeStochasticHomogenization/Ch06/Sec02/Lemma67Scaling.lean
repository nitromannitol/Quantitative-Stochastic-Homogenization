import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec04.AffineHighContrastTransport
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientCentering
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof

/-!
# The rescaled corrector equations of Lemma 6.7

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, (6.17)-(6.18) and the computation (6.30): the rescaled corrector
`φ^ε(x) = φ(x / ε) - (φ ∗ Φ_{1/ε})(0)` and the rescaled flux corrector
`S^ε(x) = S(x / ε) - (S ∗ Φ_{1/ε})(0)` satisfy, for a corrector datum `D : CorrectorData a aBar`,
a unit slope `e` and `ε > 0`:

* `ε ∇φ^ε_e = Dφ_e(· / ε)`, that is `HasWeakGradient univ (ε φ^ε_e) (Dφ_e(· / ε))`
  (the additive constant has zero weak gradient);
* the weak gradient of every entry of `ε S^ε_e` is `DS_e(· / ε)`;
* the rows of `ε S^ε_e` have weak divergence `(a^ε (e + Dφ_e(· / ε)))_j - (ā e)_j`, the rescaled
  identity (6.6), `a^ε = a(· / ε)`;
* the field `a^ε (e + Dφ_e(· / ε))` is weakly divergence free (the rescaled corrector equation).

The general ingredients are the rescaling of weak gradients and of weak divergences with a right
side, `x ↦ ε f(x / ε)` and `x ↦ ε F(x / ε)`, and the fact that `H¹_loc` functions are locally
integrable.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem continuous_euclideanNorm_aux : Continuous (euclideanNorm : Vec d → ℝ) := by
  have h : Continuous fun x : Vec d => ∑ i, x i * x i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  exact Real.continuous_sqrt.comp h

/-- A function in `H¹_loc(ℝ^d)` is locally integrable. -/
theorem IsH1Loc.locallyIntegrableOn {u : Vec d → ℝ} {Du : Vec d → Vec d} (h : IsH1Loc u Du) :
    LocallyIntegrableOn u Set.univ volume := by
  intro x _
  have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have hR : 0 < euclideanNorm x + 1 := by linarith
  have hopen : IsOpen (ball (0 : Vec d) (euclideanNorm x + 1)) :=
    isOpen_lt (continuous_euclideanNorm_aux.comp (continuous_id.sub continuous_const))
      continuous_const
  have hmem : x ∈ ball (0 : Vec d) (euclideanNorm x + 1) := by
    show euclideanNorm (x - 0) < euclideanNorm x + 1
    rw [sub_zero]
    linarith
  refine ⟨ball (0 : Vec d) (euclideanNorm x + 1), ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact hopen.mem_nhds hmem
  · have hfin := isFiniteMeasure_restrict.mpr (measure_ball_zero_lt_top (d := d)
      (euclideanNorm x + 1)).ne
    exact ((h.1 _ hR).1.integrable one_le_two)

private theorem locallyIntegrableOn_univ_comp_smul {f : Vec d → ℝ}
    (hf : LocallyIntegrableOn f Set.univ volume) {c : ℝ} (hc : 0 < c) :
    LocallyIntegrableOn (fun x => f (c • x)) Set.univ volume := by
  simpa using LocallyIntegrableOn.comp_smul_preimage hc hf

/-- **Weak gradient of a rescaled function.** If `f ∈ L¹_loc(ℝ^d)` has weak gradient `Df`, then
`x ↦ ε f(x / ε)` has weak gradient `x ↦ Df(x / ε)`. -/
theorem hasWeakGradient_mul_comp_inv_smul {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : HasWeakGradient Set.univ f Df) (hfl : LocallyIntegrableOn f Set.univ volume)
    {ε : ℝ} (hε : 0 < ε) :
    HasWeakGradient Set.univ (fun x => ε * f (ε⁻¹ • x)) (fun x => Df (ε⁻¹ • x)) := by
  have hw := hasWeakGradientOn_comp_smul_add (inv_pos.2 hε) 0 (V := Set.univ)
    (fun x _ => Set.mem_univ _) hf
  simp only [add_zero, inv_inv] at hw
  refine hasWeakGradient_of_hasWeakGradientOn' hw
    ((locallyIntegrableOn_univ_comp_smul hfl (inv_pos.2 hε)).smul ε)
    fun i => locallyIntegrableOn_univ_comp_smul (hf i).2.1 (inv_pos.2 hε)

private theorem hasWeakDivergence_inv_smul_comp_smul {F : Vec d → Vec d} {h : Vec d → ℝ}
    (H : HasWeakDivergence Set.univ F h) {c : ℝ} (hc : 0 < c) :
    HasWeakDivergence Set.univ (fun x => c⁻¹ • F (c • x)) (fun x => h (c • x)) := by
  have hc0 : c ≠ 0 := hc.ne'
  refine ⟨fun i => ?_, locallyIntegrableOn_univ_comp_smul H.2.1 hc, fun φ hφl => ?_⟩
  · exact (locallyIntegrableOn_univ_comp_smul (H.1 i) hc).smul c⁻¹
  · obtain ⟨hφ, hcs, -⟩ := hφl
    set ψ : Vec d → ℝ := fun x' => φ (c⁻¹ • (x' - 0)) with hψdef
    have hψ : IsSpatialTest Set.univ ψ :=
      isSpatialTest_comp_affineInv hc0 0 (fun x _ => Set.mem_univ _) hφ hcs (Set.subset_univ _)
    have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hgrad : ∀ x', gradient ψ x' = c⁻¹ • gradient φ (c⁻¹ • (x' - 0)) := fun x' => by
      funext i
      simp only [gradient, Pi.smul_apply, smul_eq_mul]
      exact fderiv_comp_affineInv_apply hdiff c 0 x' _
    have hmain := H.2.2 ψ hψ
    simp only [Measure.restrict_univ] at hmain ⊢
    have e1 : ∀ x, dot (c⁻¹ • F (c • x)) (gradient φ x) =
        dot (F (c • x)) (gradient ψ (c • x)) := by
      intro x
      rw [hgrad (c • x), sub_zero, inv_smul_smul₀ hc0]
      simp only [dot, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ x, h (c • x) * φ x = h (c • x) * ψ (c • x) := fun x => by
      simp [hψdef, inv_smul_smul₀ hc0]
    have hL : ∫ x, dot (c⁻¹ • F (c • x)) (gradient φ x) =
        |c ^ d|⁻¹ * ∫ x, dot (F x) (gradient ψ x) := by
      simp_rw [e1]
      simpa only [add_zero] using
        integral_comp_smul_add (fun x' => dot (F x') (gradient ψ x')) c 0
    have hR : ∫ x, h (c • x) * φ x = |c ^ d|⁻¹ * ∫ x, h x * ψ x := by
      simp_rw [e2]
      simpa only [add_zero] using integral_comp_smul_add (fun x' => h x' * ψ x') c 0
    rw [hL, hR, hmain, mul_neg]

/-- **Weak divergence of a rescaled field.** If `∇·F = h` weakly in `ℝ^d`, then
`∇·(ε F(· / ε)) = h(· / ε)` weakly in `ℝ^d`. -/
theorem hasWeakDivergence_smul_comp_inv_smul {F : Vec d → Vec d} {h : Vec d → ℝ}
    (H : HasWeakDivergence Set.univ F h) {ε : ℝ} (hε : 0 < ε) :
    HasWeakDivergence Set.univ (fun x => ε • F (ε⁻¹ • x)) (fun x => h (ε⁻¹ • x)) := by
  simpa only [inv_inv] using hasWeakDivergence_inv_smul_comp_smul H (inv_pos.2 hε)

/-- **`ε φ^ε` has weak gradient `Dφ(· / ε)`.** For `φ ∈ H¹_loc(ℝ^d)` with weak gradient `Dφ` and
`ε > 0`, the rescaled corrector `φ^ε = φ(· / ε) - (φ ∗ Φ_{1/ε})(0)` of (6.17) satisfies
`∇(ε φ^ε) = Dφ(· / ε)` weakly in `ℝ^d`. -/
theorem hasWeakGradient_mul_rescaledCorrector {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (h : IsH1Loc φ Dφ) {ε : ℝ} (hε : 0 < ε) :
    HasWeakGradient Set.univ (fun x => ε * rescaledCorrector ε φ x) (fun x => Dφ (ε⁻¹ • x)) := by
  have h1 := hasWeakGradient_sub_const Set.univ
    (hasWeakGradient_mul_comp_inv_smul h.2 h.locallyIntegrableOn hε)
    (ε * ∫ y, heatKernel 0 ε⁻¹ y * φ y)
  have e : (fun x => ε * rescaledCorrector ε φ x) =
      fun x => ε * φ (ε⁻¹ • x) - ε * ∫ y, heatKernel 0 ε⁻¹ y * φ y := by
    funext x
    simp only [rescaledCorrector]
    ring
  rw [e]
  exact h1

/-- **The rescaled corrector (6.17) has weak gradient `ε⁻¹ Dφ(· / ε)`.** -/
theorem hasWeakGradient_rescaledCorrector {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (h : IsH1Loc φ Dφ) {ε : ℝ} (hε : 0 < ε) :
    HasWeakGradient Set.univ (rescaledCorrector ε φ) (fun x => ε⁻¹ • Dφ (ε⁻¹ • x)) := by
  have h1 := (hasWeakGradient_mul_rescaledCorrector h hε).const_mul ε⁻¹
  have e : (fun x => ε⁻¹ * (ε * rescaledCorrector ε φ x)) = rescaledCorrector ε φ := by
    funext x
    rw [inv_mul_cancel_left₀ hε.ne']
  rw [e] at h1
  exact h1

/-- **Entries of the rescaled flux corrector.** For `S_{ij} ∈ H¹_loc(ℝ^d)` with weak gradient
`DS_{ij}`, the entry `(i, j)` of the rescaled flux corrector `S^ε = S(· / ε) - (S ∗ Φ_{1/ε})(0)`
of (6.18) satisfies: `ε S^ε_{ij}` has weak gradient `DS_{ij}(· / ε)`. -/
theorem hasWeakGradient_mul_rescaledFluxCorrector_apply {S : Vec d → Mat d} {i j : Fin d}
    {DSij : Vec d → Vec d} (h : IsH1Loc (fun x => S x i j) DSij) {ε : ℝ} (hε : 0 < ε) :
    HasWeakGradient Set.univ (fun x => ε * rescaledFluxCorrector ε S x i j)
      (fun x => DSij (ε⁻¹ • x)) := by
  have h1 := hasWeakGradient_sub_const Set.univ
    (hasWeakGradient_mul_comp_inv_smul h.2 h.locallyIntegrableOn hε)
    (ε * ∫ y, heatKernel 0 ε⁻¹ y * S y i j)
  have e : (fun x => ε * rescaledFluxCorrector ε S x i j) =
      fun x => ε * S (ε⁻¹ • x) i j - ε * ∫ y, heatKernel 0 ε⁻¹ y * S y i j := by
    funext x
    simp only [rescaledFluxCorrector, Matrix.of_apply]
    ring
  rw [e]
  exact h1

/-- **The rows of the rescaled flux corrector.** If row `j` of `S` has weak divergence `h` in
`ℝ^d`, then row `j` of `ε S^ε` has weak divergence `h(· / ε)`, `S^ε` being the rescaled flux
corrector (6.18) (the constant matrix `(S ∗ Φ_{1/ε})(0)` is weakly divergence free). -/
theorem hasWeakDivergence_mul_rescaledFluxCorrector_row {S : Vec d → Mat d} {j : Fin d}
    {h : Vec d → ℝ} (H : HasWeakDivergence Set.univ (fun x k => S x j k) h) {ε : ℝ}
    (hε : 0 < ε) :
    HasWeakDivergence Set.univ (fun x k => ε * rescaledFluxCorrector ε S x j k)
      (fun x => h (ε⁻¹ • x)) := by
  have H1 := hasWeakDivergence_smul_comp_inv_smul H hε
  have H2 := hasWeakDivergence_add H1
    (hasWeakDivergence_const (d := d) (fun k => -(ε * ∫ y, heatKernel 0 ε⁻¹ y * S y j k)))
  convert H2 using 1
  · funext x k
    simp only [rescaledFluxCorrector, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · funext x
    simp

/-- The potential `φ^ε_e` of a corrector datum: `ε φ^ε_e` has weak gradient `Dφ_e(· / ε)`. -/
theorem CorrectorData.hasWeakGradient_mul_rescaledCorrector {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {e : Vec d} (he : euclideanNorm e = 1) {ε : ℝ}
    (hε : 0 < ε) :
    HasWeakGradient Set.univ (fun x => ε * rescaledCorrector ε (D.φ e) x)
      (fun x => D.Dφ e (ε⁻¹ • x)) :=
  QSH.hasWeakGradient_mul_rescaledCorrector (D.corrector_h1 e he) hε

/-- The entries of the flux corrector of a corrector datum: `ε S^ε_{e, ij}` has weak gradient
`DS_{e, ij}(· / ε)`. -/
theorem CorrectorData.hasWeakGradient_mul_rescaledFluxCorrector {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {e : Vec d} (he : euclideanNorm e = 1) {ε : ℝ}
    (hε : 0 < ε) (i j : Fin d) :
    HasWeakGradient Set.univ (fun x => ε * rescaledFluxCorrector ε (D.S e) x i j)
      (fun x => D.DS e i j (ε⁻¹ • x)) :=
  QSH.hasWeakGradient_mul_rescaledFluxCorrector_apply (D.flux_h1 e he i j) hε

/-- **The rescaled identity (6.6).** For a corrector datum, a unit slope `e` and `ε > 0`, row `j`
of `ε S^ε_e` has weak divergence `(a^ε (e + Dφ_e(· / ε)))_j - (ā e)_j` in `ℝ^d`, where
`a^ε = a(· / ε)`. -/
theorem CorrectorData.hasWeakDivergence_mul_rescaledFluxCorrector_row
    {a : CoefficientField d Λ} {aBar : Mat d} (D : CorrectorData a aBar) {e : Vec d}
    (he : euclideanNorm e = 1) {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    HasWeakDivergence Set.univ (fun x k => ε * rescaledFluxCorrector ε (D.S e) x j k)
      (fun x => ((a (ε⁻¹ • x)).mulVec (e + D.Dφ e (ε⁻¹ • x))) j - (aBar.mulVec e) j) :=
  QSH.hasWeakDivergence_mul_rescaledFluxCorrector_row (D.flux_divergence e he j) hε

/-- **The rescaled corrector equation.** For a corrector datum, a unit slope `e` and `ε > 0`, the
field `a^ε (e + Dφ_e(· / ε))` is weakly divergence free in `ℝ^d`. -/
theorem CorrectorData.hasWeakDivergence_rescaled_flux {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {e : Vec d} (he : euclideanNorm e = 1) {ε : ℝ}
    (hε : 0 < ε) :
    HasWeakDivergence Set.univ (fun x => (a (ε⁻¹ • x)).mulVec (e + D.Dφ e (ε⁻¹ • x)))
      (fun _ => 0) := by
  simpa using HasWeakDivergence.comp_smul_left (inv_pos.2 hε) (D.corrector_divergence e he)

end QSH
