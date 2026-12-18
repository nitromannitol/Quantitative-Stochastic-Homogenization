import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68a

/-!
# Theorem 6.4: the quantitative two-scale expansion

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, Theorem 6.4, (6.24).

`theorem_6_4_of_lemma_6_9` proves `theorem_6_4_statement` from Lemma 6.7 (`lemma_6_7`, through
`hasWeakDivergence_twoScale` and the bound (6.29)), the first bound (6.31) of Lemma 6.8
(`lemma_6_8_first`) and Lemma 6.9 (`lemma_6_9_statement`, taken as a hypothesis).

The proof follows the print:

* by Lemma 6.7, `a^ε ∇w^ε - ā ∇u` is `F^ε` plus a weakly divergence free field, so its
  `H̲⁻¹(B₁)` norm is at most `‖F^ε‖_{L̲²(B₁)}`;
* `|F^ε|` is bounded pointwise by `2Λd ∑_j |∂_j u - ζ_ε ∗ ∂_j u|` (using `|a^ε_{ij}| ≤ Λ` and
  `|ā_{ij}| ≤ Λ`) plus `ε ∑_k f_k |∇(ζ_ε ∗ ∂_k u)|`, where `f_k = ∑_{ij} (|S^ε_{e_k, ij}| +
  Λ |φ^ε_{e_k}|)` and `∂_j ∂_k (ζ_ε ∗ u) = ∂_j (ζ_ε ∗ ∂_k u)`;
* the first part is bounded by `C ε^α [∂_j u]_{W^{α,p}}` by Lemma 6.8 with `q = 2`, `U = B₁`
  (no factor `X_{ε,p}`, the erratum of the statement);
* the second part is bounded by Lemma 6.9 with `U = B₁`, `f = f_k`, `g = ∂_k u`, and the lattice
  norm of `f_k` is bounded by `(1 + d² Λ)` times the lattice norm of `‖S^ε_{e_k}‖_{L̲²} +
  ‖φ^ε_{e_k}‖_{L̲²}`, which is at most `X_{ε,p}`.

The hypothesis `ε ≤ 1/2` of the statement is not needed.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Entries of a symmetric elliptic matrix -/

private theorem euclideanSq_unitVector_aux (i : Fin d) :
    euclideanSq (unitVector i : Vec d) = 1 := by
  simp [euclideanSq, dot, unitVector, Pi.single_apply]

private theorem dot_unitVector_mulVec_aux (A : Mat d) (i j : Fin d) :
    dot (unitVector i) (A.mulVec (unitVector j)) = A i j := by
  simp [dot, unitVector, Pi.single_apply, Matrix.mulVec, dotProduct]

private theorem euclideanNorm_nonneg_aux (v : Vec d) : 0 ≤ euclideanNorm v :=
  Real.sqrt_nonneg _

private theorem abs_apply_le_euclideanNorm_aux (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

/-- The entries of a symmetric matrix `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` are bounded by `Λ`. -/
private theorem abs_apply_le_of_symm_elliptic {A : Mat d} (hA : A.transpose = A)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧
      dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (i j : Fin d) : |A i j| ≤ Λ := by
  have hsq := dot_mulVec_sq_le hA (fun ξ => (hell ξ).1) (unitVector i) (unitVector j)
  rw [dot_unitVector_mulVec_aux] at hsq
  have hi := hell (unitVector i)
  have hj := hell (unitVector j)
  rw [euclideanSq_unitVector_aux] at hi hj
  have hΛ : 0 ≤ Λ := by linarith [hi.1, hi.2]
  have h1 : dot (unitVector i) (A.mulVec (unitVector i)) *
      dot (unitVector j) (A.mulVec (unitVector j)) ≤ Λ * Λ :=
    mul_le_mul (by linarith [hi.2]) (by linarith [hj.2]) (by linarith [hj.1]) hΛ
  refine le_of_not_gt fun h => ?_
  have h2 := mul_self_lt_mul_self hΛ h
  nlinarith [sq_abs (A i j)]

/-! ## `W^{1,p}` functions and measurability -/

/-- `W^{1,p}(ℝ^d) ⊆ H¹_loc(ℝ^d)` for `p ≥ 2`. -/
private theorem isH1Loc_of_isW1p {p : ℝ≥0∞} (hp : 2 ≤ p) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1p Set.univ p u Du) : IsH1Loc u Du := by
  refine ⟨fun R _ => ?_, h.2.2⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_zero_lt_top R).ne
  have hu := h.1
  have hD := h.2.1
  rw [Measure.restrict_univ] at hu hD
  exact ⟨(hu.mono_measure Measure.restrict_le_self).mono_exponent hp,
    (hD.mono_measure Measure.restrict_le_self).mono_exponent hp⟩

private theorem aestronglyMeasurable_comp_smul_aux {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {c : ℝ} (hc : 0 < c) :
    AEStronglyMeasurable (fun x => f (c • x)) volume := by
  have hm : Measure.map (fun x : Vec d => c • x) volume =
      ENNReal.ofReal |(c ^ d)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun]
  have hf' : AEStronglyMeasurable f (Measure.map (fun x : Vec d => c • x) volume) := by
    rw [hm]
    exact hf.smul_measure _
  exact hf'.comp_aemeasurable (measurable_const_smul c).aemeasurable

theorem aestronglyMeasurable_rescaledCorrector_of_corrector_h1 {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {e : Vec d} (he : euclideanNorm e = 1) {ε : ℝ}
    (hε : 0 < ε) (i : Fin d) : AEStronglyMeasurable (rescaledCorrector ε (D.φ e)) volume :=
  (locallyIntegrableOn_univ.1
    ((hasWeakGradient_rescaledCorrector (D.corrector_h1 e he) hε i).1)).aestronglyMeasurable

theorem aestronglyMeasurable_rescaledFluxCorrector_of_flux_h1 {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {e : Vec d} (he : euclideanNorm e = 1) {ε : ℝ}
    (hε : 0 < ε) (i j : Fin d) :
    AEStronglyMeasurable (fun x => rescaledFluxCorrector ε (D.S e) x i j) volume := by
  have h := (locallyIntegrableOn_univ.1
    ((D.hasWeakGradient_mul_rescaledFluxCorrector he hε i j i).1)).aestronglyMeasurable
  have h2 := h.const_mul ε⁻¹
  simpa only [inv_mul_cancel_left₀ hε.ne'] using h2

/-- The Euclidean length of `F^ε` is measurable. -/
theorem aestronglyMeasurable_euclideanNorm_twoScaleFlux {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : HasWeakGradient Set.univ u Du)
    (hDu : ∀ j, AEStronglyMeasurable (fun x => Du x j) volume) :
    AEStronglyMeasurable (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x))
      volume := by
  have hDuLoc : ∀ j, LocallyIntegrable (fun x => Du x j) volume := fun j =>
    locallyIntegrableOn_univ.1 (hu j).2.1
  have hD1 : ∀ j, Continuous (coordinateDerivative j (mollifierConv ε u)) := fun j => by
    rw [coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu j]
    exact (contDiff_mollifierConv hε (hDuLoc j)).continuous
  have hD2 : ∀ j k, Continuous
      (coordinateDerivative j (coordinateDerivative k (mollifierConv ε u))) := fun j k => by
    rw [coordinateDerivative_coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu j k]
    exact continuous_coordinateDerivative
      ((contDiff_mollifierConv hε (hDuLoc k)).of_le (by simp)) j
  have hA : ∀ i j, AEStronglyMeasurable (fun x => a (ε⁻¹ • x) i j) volume := fun i j =>
    aestronglyMeasurable_comp_smul_aux (f := fun x => a x i j)
      (a.locally_integrable i j).aestronglyMeasurable (inv_pos.2 hε)
  have hφ : ∀ k, AEStronglyMeasurable (rescaledCorrector ε (D.φ (unitVector k))) volume :=
    fun k => aestronglyMeasurable_rescaledCorrector_of_corrector_h1 D (euclideanNorm_unitVector k) hε ⟨0, hd⟩
  have hS : ∀ k i j, AEStronglyMeasurable
      (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) volume := fun k i j =>
    aestronglyMeasurable_rescaledFluxCorrector_of_flux_h1 D (euclideanNorm_unitVector k) hε i j
  have hFi : ∀ i, AEStronglyMeasurable
      (fun x => twoScaleFlux a aBar ε u Du D.φ D.S x i) volume := by
    intro i
    simp only [twoScaleFlux]
    refine AEStronglyMeasurable.add ?_ (aestronglyMeasurable_const.mul ?_)
    · refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      exact ((hA i j).sub aestronglyMeasurable_const).mul
        ((hDu j).sub (hD1 j).aestronglyMeasurable)
    · refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      exact (hD2 j k).aestronglyMeasurable.mul ((hS k i j).neg.add ((hA i j).mul (hφ k)))
  have hsq : AEStronglyMeasurable (fun x => ∑ i, twoScaleFlux a aBar ε u Du D.φ D.S x i *
      twoScaleFlux a aBar ε u Du D.φ D.S x i) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hFi i).mul (hFi i)
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq

/-! ## The pointwise bound for `|F^ε|` -/

/-- **Pointwise bound for `|F^ε|`**, with `|a^ε_{ij}| ≤ Λ` and `|ā_{ij}| ≤ Λ`. -/
theorem euclideanNorm_twoScaleFlux_le {a : CoefficientField d Λ} {aBar : Mat d}
    (hbS : aBar.transpose = aBar)
    (hbE : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : HasWeakGradient Set.univ u Du) (x : Vec d) :
    euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x) ≤
      2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ +
        ε * ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) := by
  have hfirst : ∀ j, coordinateDerivative j (mollifierConv ε u) x =
      mollifierConv ε (fun y => Du y j) x := fun j => by
    rw [coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu j]
  have hsecond : ∀ j k, |coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x| ≤
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) := fun j k => by
    rw [coordinateDerivative_coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu j k]
    exact abs_apply_le_euclideanNorm_aux (gradient (mollifierConv ε fun y => Du y k) x) j
  have hi : ∀ i, |twoScaleFlux a aBar ε u Du D.φ D.S x i| ≤
      2 * Λ * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ +
        ε * ∑ k, euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) *
          ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
            Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖) := by
    intro i
    simp only [twoScaleFlux, hfirst]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · calc |∑ j, (a (ε⁻¹ • x) i j - aBar i j) *
            (Du x j - mollifierConv ε (fun y => Du y j) x)|
          ≤ ∑ j, |(a (ε⁻¹ • x) i j - aBar i j) *
            (Du x j - mollifierConv ε (fun y => Du y j) x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, 2 * Λ * ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have ha := abs_le.1 (abs_apply_le_of_symm_elliptic (a.symmetric (ε⁻¹ • x))
              (a.elliptic (ε⁻¹ • x)) i j)
            have hb := abs_le.1 (abs_apply_le_of_symm_elliptic hbS hbE i j)
            exact abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
        _ = 2 * Λ * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ := by
            rw [Finset.mul_sum]
    · have hterm : ∀ j k, |coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x *
          (-rescaledFluxCorrector ε (D.S (unitVector k)) x i j +
            a (ε⁻¹ • x) i j * rescaledCorrector ε (D.φ (unitVector k)) x)| ≤
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) *
            (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
              Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖) := by
        intro j k
        rw [abs_mul]
        refine mul_le_mul (hsecond j k) ?_ (abs_nonneg _) (euclideanNorm_nonneg_aux _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hα : |a (ε⁻¹ • x) i j| ≤ Λ :=
          abs_apply_le_of_symm_elliptic (a.symmetric _) (a.elliptic _) i j
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (abs_nonneg _))
      rw [abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hterm j k)).trans ?_
      rw [Finset.sum_comm]
      exact le_of_eq (Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm)
  have e1 : ∑ i : Fin d, ∑ k : Fin d, euclideanNorm (gradient (mollifierConv ε
        (fun y => Du y k)) x) * ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖) =
      ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
        euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_comm _ _
  have e2 := (Finset.mul_sum Finset.univ (fun i => ∑ k : Fin d, euclideanNorm (gradient
    (mollifierConv ε (fun y => Du y k)) x) * ∑ j, (‖rescaledFluxCorrector ε
      (D.S (unitVector k)) x i j‖ + Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) ε).symm
  calc euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)
      ≤ ∑ i, |twoScaleFlux a aBar ε u Du D.φ D.S x i| := euclideanNorm_le_sum_abs_apply _
    _ ≤ ∑ i, (2 * Λ * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ +
        ε * ∑ k, euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) *
          ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
            Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = d * (2 * Λ * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖) +
        ε * ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← e1, e2]
    _ = _ := by ring

/-! ## Lattice norms and normalized cube norms -/

private theorem dualExponent_pos {p : ℝ≥0∞} (hp : 2 < p) : 0 < dualExponent p := by
  unfold dualExponent
  split_ifs with h
  · norm_num
  · have h2 : (2 : ℝ) < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by norm_num) h).2 hp
      simpa using this
    exact div_pos (by linarith) (by linarith)

theorem latticeLqNorm_mono {ε : ℝ} {U : Set (Vec d)} {q : ℝ} (hq : 0 ≤ q)
    {A B : Vec d → ℝ≥0∞} (h : ∀ z, A z ≤ B z) :
    latticeLqNorm ε U q A ≤ latticeLqNorm ε U q B := by
  unfold latticeLqNorm
  refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun z => ?_))
    (by positivity)
  exact ENNReal.rpow_le_rpow (h _) hq

theorem latticeLqNorm_const_mul {ε : ℝ} {U : Set (Vec d)} {q : ℝ} (hq : 0 < q)
    (c : ℝ≥0∞) (A : Vec d → ℝ≥0∞) :
    latticeLqNorm ε U q (fun z => c * A z) = c * latticeLqNorm ε U q A := by
  simp only [latticeLqNorm]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [ENNReal.tsum_mul_left, mul_left_comm,
    ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / q by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem eLpNorm_const_mul_eq {μ : Measure (Vec d)} {c : ℝ} (hc : 0 ≤ c)
    (f : Vec d → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => c * f x) p μ = ENNReal.ofReal c * eLpNorm f p μ := by
  have h := eLpNorm_const_smul c f p μ
  rw [Real.enorm_eq_ofReal hc] at h
  exact h

theorem eLpNorm_finset_sum_le_sum_eLpNorm {ι : Type*} (s : Finset ι) (f : ι → Vec d → ℝ)
    {μ : Measure (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have h := eLpNorm_sum_le (μ := μ) (s := s) (f := f) hp
  have e : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by
    funext x
    simp [Finset.sum_apply]
  rw [e]
  exact h

private theorem aestronglyMeasurable_normalizedVolumeOn {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) (U : Set (Vec d)) :
    AEStronglyMeasurable f (PDE.normalizedVolumeOn U) := by
  unfold PDE.normalizedVolumeOn
  exact (hf.mono_measure Measure.restrict_le_self).smul_measure _

/-- The `L²(ν)` norm of `∑_{ij} (|S_{ij}| + Λ |φ|)`. -/
private theorem eLpNorm_sumNorm_le_mul {ν : Measure (Vec d)} (hΛ : 0 ≤ Λ) {S : Vec d → Mat d}
    {φ : Vec d → ℝ} (hS : ∀ i j, AEStronglyMeasurable (fun x => S x i j) ν)
    (hφ : AEStronglyMeasurable φ ν) :
    eLpNorm (fun x => ∑ i, ∑ j, (‖S x i j‖ + Λ * ‖φ x‖)) 2 ν ≤
      ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
        ((∑ i, ∑ j, eLpNorm (fun x => S x i j) 2 ν) + eLpNorm φ 2 ν) := by
  have hij : ∀ i j, eLpNorm (fun x => ‖S x i j‖ + Λ * ‖φ x‖) 2 ν ≤
      eLpNorm (fun x => S x i j) 2 ν + ENNReal.ofReal Λ * eLpNorm φ 2 ν := by
    intro i j
    refine (eLpNorm_add_le (f := fun x => ‖S x i j‖) (g := fun x => Λ * ‖φ x‖)
      one_le_two).trans ?_
    rw [eLpNorm_const_mul_eq hΛ, eLpNorm_norm _ (hS i j), eLpNorm_norm _ hφ]
  have hsum : eLpNorm (fun x => ∑ i, ∑ j, (‖S x i j‖ + Λ * ‖φ x‖)) 2 ν ≤
      (∑ i, ∑ j, eLpNorm (fun x => S x i j) 2 ν) +
        ENNReal.ofReal ((d : ℝ) * d * Λ) * eLpNorm φ 2 ν := by
    calc eLpNorm (fun x => ∑ i, ∑ j, (‖S x i j‖ + Λ * ‖φ x‖)) 2 ν
        ≤ ∑ i, eLpNorm (fun x => ∑ j, (‖S x i j‖ + Λ * ‖φ x‖)) 2 ν :=
          eLpNorm_finset_sum_le_sum_eLpNorm _ _ one_le_two
      _ ≤ ∑ i, ∑ j, eLpNorm (fun x => ‖S x i j‖ + Λ * ‖φ x‖) 2 ν :=
          Finset.sum_le_sum fun i _ => eLpNorm_finset_sum_le_sum_eLpNorm _ _ one_le_two
      _ ≤ ∑ i, ∑ j, (eLpNorm (fun x => S x i j) 2 ν + ENNReal.ofReal Λ * eLpNorm φ 2 ν) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
      _ = (∑ i, ∑ j, eLpNorm (fun x => S x i j) 2 ν) +
          ENNReal.ofReal ((d : ℝ) * d * Λ) * eLpNorm φ 2 ν := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d)),
            ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
          ring
  refine hsum.trans ?_
  have hc : 0 ≤ (d : ℝ) * d * Λ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d)) hΛ
  rw [ENNReal.ofReal_add zero_le_one hc, ENNReal.ofReal_one]
  generalize ENNReal.ofReal ((d : ℝ) * d * Λ) = c
  generalize (∑ i, ∑ j, eLpNorm (fun x => S x i j) 2 ν) = M
  generalize eLpNorm φ 2 ν = P
  calc M + c * P ≤ (M + P) + (c * M + c * P) := add_le_add le_self_add le_add_self
    _ = (1 + c) * (M + P) := by ring

/-- The normalized `L²(z + 2ε □₀)` norm of `∑_{ij} (|S_{ij}| + Λ |φ|)`. -/
theorem cubeMeanL2_sumNorm_le_mul {ε : ℝ} (z : Vec d) (hΛ : 0 ≤ Λ) {S : Vec d → Mat d}
    {φ : Vec d → ℝ} (hS : ∀ i j, AEStronglyMeasurable (fun x => S x i j) volume)
    (hφ : AEStronglyMeasurable φ volume) :
    cubeMeanL2 ε (fun x => ∑ i, ∑ j, (‖S x i j‖ + Λ * ‖φ x‖)) z ≤
      ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
        (cubeMeanL2Matrix ε S z + cubeMeanL2 ε φ z) := by
  simp only [cubeMeanL2Matrix, cubeMeanL2, PDE.eLpMeanNormOn]
  exact eLpNorm_sumNorm_le_mul hΛ (fun i j => aestronglyMeasurable_normalizedVolumeOn (hS i j) _)
    (aestronglyMeasurable_normalizedVolumeOn hφ _)

/-! ## The final bookkeeping -/

theorem twoScaleFlux_bound_algebra_ennreal (K a b c e m N X E1 ε' Eα : ℝ≥0∞) (hE : E1 * ε' = Eα) :
    K * (a * (m * (b * Eα * N)) + ε' * (m * (c * E1 * (e * X) * N))) ≤
      K * (a * m * b + m * c * e) * Eα * (1 + X) * N := by
  subst hE
  calc K * (a * (m * (b * (E1 * ε') * N)) + ε' * (m * (c * E1 * (e * X) * N)))
      ≤ K * (a * (m * (b * (E1 * ε') * N)) + ε' * (m * (c * E1 * (e * X) * N))) +
        (K * a * m * b * (E1 * ε') * X * N + K * m * c * e * (E1 * ε') * N) := le_self_add
    _ = K * (a * m * b + m * c * e) * (E1 * ε') * (1 + X) * N := by ring

theorem twoScaleFlux_bound_algebra {k0 c1 C1 C9 c3 ε Eα Eα1 : ℝ} (m : ℕ) (N X : ℝ≥0∞)
    (hk0 : 0 ≤ k0) (hc1 : 0 ≤ c1) (hC1 : 0 ≤ C1) (hC9 : 0 ≤ C9) (hc3 : 0 ≤ c3)
    (hEα1 : 0 ≤ Eα1) (hE : Eα1 * ε = Eα) :
    ENNReal.ofReal k0 * (ENNReal.ofReal c1 * ((m : ℝ≥0∞) * (ENNReal.ofReal (C1 * Eα) * N)) +
        ENNReal.ofReal ε * ((m : ℝ≥0∞) *
          (ENNReal.ofReal (C9 * Eα1) * (ENNReal.ofReal c3 * X) * N))) ≤
      ENNReal.ofReal (k0 * (c1 * m * C1 + m * C9 * c3) * Eα) * (1 + X) * N := by
  have key : ENNReal.ofReal Eα1 * ENNReal.ofReal ε = ENNReal.ofReal Eα := by
    rw [← ENNReal.ofReal_mul hEα1, hE]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA1 : 0 ≤ c1 * m * C1 := mul_nonneg (mul_nonneg hc1 hm) hC1
  have hA2 : 0 ≤ (m : ℝ) * C9 * c3 := mul_nonneg (mul_nonneg hm hC9) hc3
  have e1 : ENNReal.ofReal (k0 * (c1 * m * C1 + m * C9 * c3) * Eα) =
      ENNReal.ofReal k0 * (ENNReal.ofReal c1 * (m : ℝ≥0∞) * ENNReal.ofReal C1 +
        (m : ℝ≥0∞) * ENNReal.ofReal C9 * ENNReal.ofReal c3) * ENNReal.ofReal Eα := by
    rw [ENNReal.ofReal_mul (mul_nonneg hk0 (add_nonneg hA1 hA2)), ENNReal.ofReal_mul hk0,
      ENNReal.ofReal_add hA1 hA2, ENNReal.ofReal_mul (mul_nonneg hc1 hm),
      ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul (mul_nonneg hm hC9), ENNReal.ofReal_mul hm,
      ENNReal.ofReal_natCast]
  rw [e1, ENNReal.ofReal_mul hC1, ENNReal.ofReal_mul hC9]
  exact twoScaleFlux_bound_algebra_ennreal _ _ _ _ _ _ _ _ _ _ _ key

/-! ## Theorem 6.4 -/

/-- Departure from the printed proof (erratum E-b): (6.24) (p. 252) prints the right side
`C ε^α X_{ε,p} ‖u‖_{W^{1+α,p}(ℝ^d)}`, but the proof (pp. 257–258) bounds the term
`(a^ε − ā)∇(u − ζ_ε ∗ u)` of (6.28) by `C ε^α ‖u‖` with no factor `X_{ε,p}`; for a laminate with small
period `X_{ε,p}` tends to `0` while this term does not (CORRESPONDENCE, Section 6.2). Replacement: the
factor `1 + X_{ε,p}`, which is what the printed proof gives.

**Theorem 6.4** (6.24), from Lemma 6.7 (6.27)-(6.29), the first bound (6.31) of Lemma 6.8 and
Lemma 6.9 (6.34). -/
theorem theorem_6_4_of_lemma_6_9 (h69 : lemma_6_9_statement) : theorem_6_4_statement := by
  classical
  intro d Λ α p hd hα hα1 hp
  have hd0 : 0 < d := by omega
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  have hp2 : (2 : ℝ≥0∞) ≤ p := hp.le
  obtain ⟨C8, hC8, h8⟩ := lemma_6_8_first d p α α hd0 hp1 hα le_rfl hα1
  obtain ⟨C9, hC9, h9⟩ := h69 d p α hd0 hp hα.le hα1
  -- the unit ball
  have hBopen : IsOpen (originBall d 1) :=
    isOpen_lt mollifier_continuous_euclideanNorm continuous_const
  have hBb : Bornology.IsBounded (originBall d 1) :=
    (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun x hx =>
      mem_closedBall_zero_iff.2 ((mollifier_norm_le_euclideanNorm x).trans
        (le_of_lt (show euclideanNorm x < 1 from hx)))
  have hVfin : volume (originBall d 1) < ⊤ := hBb.measure_lt_top
  have hVpos : 0 < volume (originBall d 1) :=
    hBopen.measure_pos volume ⟨0, by simp [originBall, euclideanNorm, euclideanSq, dot]⟩
  have hk0ne : (volume (originBall d 1))⁻¹ ^ ((1 / (2 : ℝ≥0∞)).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hVpos.ne')
  have hk0pos : 0 < (volume (originBall d 1))⁻¹ ^ ((1 / (2 : ℝ≥0∞)).toReal) :=
    ENNReal.rpow_pos (ENNReal.inv_pos.2 hVfin.ne) (ENNReal.inv_ne_top.2 hVpos.ne')
  obtain ⟨k0, hk0def⟩ : ∃ k0 : ℝ,
      k0 = ((volume (originBall d 1))⁻¹ ^ ((1 / (2 : ℝ≥0∞)).toReal)).toReal := ⟨_, rfl⟩
  have hk0 : 0 < k0 := by
    rw [hk0def]
    exact ENNReal.toReal_pos hk0pos.ne' hk0ne
  have hmean : ∀ f : Vec d → ℝ, PDE.eLpMeanNormOn (originBall d 1) 2 f =
      ENNReal.ofReal k0 * eLpNorm f 2 (volume.restrict (originBall d 1)) := by
    intro f
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hVfin 2 f, hk0def,
      ENNReal.ofReal_toReal hk0ne]
    rfl
  have hCvol : 0 < (volume (originBall d 1)).toReal ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hVpos.ne' hVfin.ne) _
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = C8 *
      (volume (originBall d 1)).toReal ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) := ⟨_, rfl⟩
  have hC1 : 0 < C1 := by
    rw [hC1def]
    exact mul_pos hC8 hCvol
  refine ⟨k0 * (2 * |Λ| * d * d * C1 + d * C9 * (1 + d * d * |Λ|)), ?_, ?_⟩
  · have h3 : 0 < 1 + (d : ℝ) * d * |Λ| := by positivity
    have h4 : 0 < (d : ℝ) * C9 * (1 + d * d * |Λ|) := by positivity
    have h5 : 0 ≤ 2 * |Λ| * (d : ℝ) * d * C1 := by positivity
    exact mul_pos hk0 (add_pos_of_nonneg_of_pos h5 h4)
  intro a aBar hsym hell D ε hε _ u Du D2u hW hW2 Dw hDw
  have hΛ1 : 1 ≤ Λ := by
    have h := hell (unitVector ⟨0, hd0⟩)
    rw [euclideanSq_unitVector_aux] at h
    linarith [h.1, h.2]
  have hΛ0 : 0 ≤ Λ := by linarith
  rw [abs_of_nonneg hΛ0]
  -- Lemma 6.7
  have hH1 : IsH1Loc u Du := isH1Loc_of_isW1p hp2 hW
  have hdiv := hasWeakDivergence_twoScale D hε hH1 hDw
  refine (negativeSobolevOneNorm_two_le_eLpMeanNormOn_of_univ (U := originBall d 1) hdiv).trans ?_
  rw [hmean]
  -- integrability facts on the data
  have hDuMem : MemLp Du p volume := by
    have h := hW.2.1
    rwa [Measure.restrict_univ] at h
  have hDuk : ∀ k, MemLp (fun x => Du x k) p volume := fun k =>
    hDuMem.of_le ((continuous_apply k).comp_aestronglyMeasurable hDuMem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_le_pi_norm (Du x) k)
  have hDuAE : ∀ k, AEStronglyMeasurable (fun x => Du x k) volume := fun k =>
    (hDuk k).aestronglyMeasurable
  have hDuLoc : ∀ k, LocallyIntegrable (fun x => Du x k) volume := fun k =>
    locallyIntegrableOn_univ.1 (hW.2.2 k).2.1
  have hgmem : ∀ k, MemLp (fun x => Du x k) p
      (volume.restrict (cubeThickening (originBall d 1) (3 * ε))) := fun k =>
    (hDuk k).mono_measure Measure.restrict_le_self
  have hgw : ∀ k, α = 1 → HasWeakGradient (cubeThickening (originBall d 1) (3 * ε))
      (fun x => Du x k) (D2u k) := fun k h1 => (hW2 h1 k).2.2.mono (Set.subset_univ _)
  -- the seminorms are bounded by the norm
  have hT : ∀ k, sobolevSeminorm α p (cubeThickening (originBall d 1) (3 * ε))
      (fun x => Du x k) (D2u k) ≤ sobolevOnePlusNorm α p u Du D2u := fun k => by
    unfold sobolevOnePlusNorm
    exact (sobolevSeminorm_mono (Set.subset_univ _) _ _).trans
      ((Finset.single_le_sum (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k))
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self)
  -- the lattice norms are bounded by `X`
  have hX : ∀ k, latticeLqNorm ε (cubeThickening (originBall d 1) ε) (dualExponent p)
      (fun z => cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
        cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z) ≤
      twoScaleX ε p D.φ D.S := fun k => by
    unfold twoScaleX
    exact le_iSup (fun e : {e : Vec d // euclideanNorm e = 1} =>
      latticeLqNorm ε (cubeThickening (originBall d 1) ε) (dualExponent p) fun z =>
        cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S e.1)) z +
          cubeMeanL2 ε (rescaledCorrector ε (D.φ e.1)) z) ⟨unitVector k, euclideanNorm_unitVector k⟩
  have hφ : ∀ k, AEStronglyMeasurable (rescaledCorrector ε (D.φ (unitVector k))) volume :=
    fun k => aestronglyMeasurable_rescaledCorrector_of_corrector_h1 D (euclideanNorm_unitVector k) hε
      ⟨0, hd0⟩
  have hS : ∀ k i j, AEStronglyMeasurable
      (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) volume := fun k i j =>
    aestronglyMeasurable_rescaledFluxCorrector_of_flux_h1 D (euclideanNorm_unitVector k) hε i j
  have hLQ : ∀ k, latticeLqNorm ε (cubeThickening (originBall d 1) ε) (dualExponent p)
      (cubeMeanL2 ε (fun x => ∑ i, ∑ j,
        (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖))) ≤
      ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleX ε p D.φ D.S := fun k =>
    calc _ ≤ latticeLqNorm ε (cubeThickening (originBall d 1) ε) (dualExponent p)
          (fun z => ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
            (cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
              cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z)) :=
          latticeLqNorm_mono (dualExponent_pos hp).le fun z =>
            cubeMeanL2_sumNorm_le_mul (S := rescaledFluxCorrector ε (D.S (unitVector k)))
              (φ := rescaledCorrector ε (D.φ (unitVector k))) z hΛ0 (hS k) (hφ k)
      _ = ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
          latticeLqNorm ε (cubeThickening (originBall d 1) ε) (dualExponent p)
            (fun z => cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
              cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z) :=
          latticeLqNorm_const_mul (dualExponent_pos hp) _ _
      _ ≤ _ := mul_le_mul' le_rfl (hX k)
  -- Lemma 6.8 for the terms `∂_j u - ζ_ε ∗ ∂_j u`
  have hA : ∀ j, eLpNorm (fun x => Du x j - mollifierConv ε (fun y => Du y j) x) 2
      (volume.restrict (originBall d 1)) ≤
      ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u := fun j =>
    ((h8 2 one_le_two hp2 (originBall d 1) hBopen hBb ε hε (fun y => Du y j) (D2u j)
      (hgmem j) (hgw j)).trans (by
        rw [hC1def]
        exact mul_le_mul' le_rfl (hT j)))
  -- Lemma 6.9 for the corrector terms
  have hB : ∀ k, eLpNorm (fun x => (∑ i, ∑ j,
      (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) 2
      (volume.restrict (originBall d 1)) ≤
      ENNReal.ofReal (C9 * ε ^ (α - 1)) *
        (ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleX ε p D.φ D.S) *
          sobolevOnePlusNorm α p u Du D2u := fun k =>
    ((h9 (originBall d 1) hBopen hBb ε hε
      (fun x => ∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) (fun y => Du y k) (D2u k)).2
      (hgmem k) (hgw k)).trans (mul_le_mul' (mul_le_mul' le_rfl (hLQ k)) (hT k))
  -- the pointwise bound and the triangle inequality
  have hFmeas := aestronglyMeasurable_euclideanNorm_twoScaleFlux D hd0 hε hW.2.2 hDuAE
  have hgm : ∀ j, AEStronglyMeasurable
      (fun x => Du x j - mollifierConv ε (fun y => Du y j) x)
      (volume.restrict (originBall d 1)) := fun j =>
    ((hDuAE j).sub (contDiff_mollifierConv hε (hDuLoc j)).continuous.aestronglyMeasurable
      ).mono_measure Measure.restrict_le_self
  have hE1 : eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
      (volume.restrict (originBall d 1)) ≤
      eLpNorm (fun x => 2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ +
        ε * ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) 2
        (volume.restrict (originBall d 1)) :=
    eLpNorm_mono_real (hFmeas.mono_measure Measure.restrict_le_self) fun x => by
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg_aux _)]
      exact euclideanNorm_twoScaleFlux_le hsym hell D hε hW.2.2 x
  have hE2 := eLpNorm_add_le
    (f := fun x => 2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖)
    (g := fun x => ε * ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x))
    (p := 2) (μ := volume.restrict (originBall d 1)) one_le_two
  have hE3 : eLpNorm (fun x => 2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖)
      2 (volume.restrict (originBall d 1)) ≤
      ENNReal.ofReal (2 * Λ * d) * ((d : ℝ≥0∞) *
        (ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u)) := by
    rw [eLpNorm_const_mul_eq (show (0 : ℝ) ≤ 2 * Λ * d by positivity)]
    refine mul_le_mul' le_rfl ?_
    refine (eLpNorm_finset_sum_le_sum_eLpNorm Finset.univ
      (fun j x => ‖Du x j - mollifierConv ε (fun y => Du y j) x‖) one_le_two).trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u) fun j _ => ?_).trans ?_
    · exact (eLpNorm_norm _ (hgm j)).trans_le (hA j)
    · exact le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hE4 : eLpNorm (fun x => ε * ∑ k, (∑ i, ∑ j,
      (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) 2
      (volume.restrict (originBall d 1)) ≤
      ENNReal.ofReal ε * ((d : ℝ≥0∞) * (ENNReal.ofReal (C9 * ε ^ (α - 1)) *
        (ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleX ε p D.φ D.S) *
          sobolevOnePlusNorm α p u Du D2u)) := by
    rw [eLpNorm_const_mul_eq hε.le]
    refine mul_le_mul' le_rfl ?_
    refine (eLpNorm_finset_sum_le_sum_eLpNorm Finset.univ (fun k x => (∑ i, ∑ j,
      (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) one_le_two).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hB k).trans ?_
    exact le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hrpow : ε ^ (α - 1) * ε = ε ^ α := by
    rw [Real.rpow_sub_one hε.ne', div_mul_cancel₀ _ hε.ne']
  calc ENNReal.ofReal k0 * eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x))
        2 (volume.restrict (originBall d 1))
      ≤ ENNReal.ofReal k0 * (ENNReal.ofReal (2 * Λ * d) * ((d : ℝ≥0∞) *
          (ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u)) +
        ENNReal.ofReal ε * ((d : ℝ≥0∞) * (ENNReal.ofReal (C9 * ε ^ (α - 1)) *
          (ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleX ε p D.φ D.S) *
            sobolevOnePlusNorm α p u Du D2u))) :=
        mul_le_mul' le_rfl (hE1.trans (hE2.trans (add_le_add hE3 hE4)))
    _ ≤ _ := twoScaleFlux_bound_algebra d (sobolevOnePlusNorm α p u Du D2u) (twoScaleX ε p D.φ D.S) hk0.le
        (by positivity) hC1.le hC9.le (by positivity) (Real.rpow_nonneg hε.le _) hrpow

end QSH
