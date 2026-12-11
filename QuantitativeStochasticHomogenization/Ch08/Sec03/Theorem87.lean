import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma89
import QuantitativeStochasticHomogenization.Ch08.Sec03.Remark88
import QuantitativeStochasticHomogenization.Ch03.Sec02.Theorem33

/-!
# Theorem 8.7 and Remark 8.8 from the caloric approximation

Reduction: the caloric approximation (plan T8, `section_8_3_caloric_approximation_statement`) is a
hypothesis.

The book gives no proof of Theorem 8.7 beyond "The proof of Theorem 8.7 requires the following
parabolic version of Lemma 3.4" (AKM 19589); the route is that of Theorem 3.3 ("a consequence of
Proposition 3.2 and the following lemma", AKM 5529, `theorem_3_3`), with the caloric approximation
in place of Proposition 3.2 and Lemma 8.9 (`lemma_8_9_halfCylinder`) in place of Lemma 3.4. As in
`theorem_3_3`, the random scale is `2 X`, `X` that of the caloric approximation, so that `2X ≤ R`
holds above the scale. The exponent of Lemma 8.9 is `α(d - s) > 0`, the constant `max C 1`.

Remark 8.8 is Theorem 8.7 followed by the deterministic step `remark_8_8_of_estimate` (AKM
19517-19588), applied to the restriction to `B_R × (-R², 0)` of a solution on `B_R × (-R², 0]`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The `L²` norm on `Q_R = B_R × (-R², 0]` of a parabolic energy function on `B_R × (-R², 0)`:
the two cylinders differ by a null set. -/
theorem memLp_parabolicCylinder_of_parH1 {R : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0)) :
    MemLp u.toFun 2 (volume.restrict (parabolicCylinder d R)) := by
  have hmeas : volume.restrict (ball (0 : Vec d) R ×ˢ Ioo (-(R ^ 2)) (0 : ℝ)) =
      volume.restrict (parabolicCylinder d R) := by
    apply Measure.restrict_congr_set
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Ioc
  rw [← hmeas]
  exact u.memL2

/-- **Theorem 8.7**, (8.22)-(8.24), AKM 19483-19500, given the caloric approximation.
Reduction: the caloric approximation (plan T8) is a hypothesis.

The route of Theorem 3.3 (`theorem_3_3`): the caloric approximation at every scale
`ρ ∈ [X, R/2]` (restricting `u` to `B_ρ × (-ρ², 0)`) is the hypothesis of
`lemma_8_9_halfCylinder` with exponent `α(d - s)` and constant `max C 1`; the random scale of
(8.22) is `2X`, which is `O_s(2C)`. -/
theorem theorem_8_7_of_caloric (h : section_8_3_caloric_approximation_statement) :
    theorem_8_7_statement := by
  intro d Λ hd hΛ s hs hsd
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  obtain ⟨α, hα, hcal⟩ := h d Λ hd hΛ
  obtain ⟨CP, hCP, hP⟩ := hcal s hs hsd
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨C₄, hC₄, h89⟩ := lemma_8_9_halfCylinder (d := d) hΛ.le (mul_pos hα hds)
    (le_max_right CP 1)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (2 * CP) C₄ := ⟨_, rfl⟩
  have hC2 : 2 * CP ≤ C := by rw [hCdef]; exact le_max_left _ _
  have hC4 : C₄ ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun P hPlaw => ?_⟩
  obtain ⟨X, hXos, hX1, hXae⟩ := hP P hPlaw
  refine ⟨fun a => 2 * X a, (hXos.const_mul two_pos).mono_scale hC2,
    fun a => by linarith [hX1 a], ?_⟩
  filter_upwards [hXae] with a ha
  intro R hXR u hu r hXr hrR
  have hsym := homogenizedMatrix_transpose hPlaw hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hPlaw hΛ0 ξ, (homogenizedMatrix_dot_bounds hPlaw hΛ0 ξ).2⟩
  have hX1a := hX1 a
  have hR : 0 < R := by linarith
  have h824 := h89 (homogenizedMatrix P) hsym hbd (X a) R hX1a hXR u.toFun
    (memLp_parabolicCylinder_of_parH1 u) (fun ρ h1 h2 => by
      have hρR : ρ ≤ R := by linarith
      have hsub : ball (0 : Vec d) ρ ⊆ ball 0 R := ball_zero_subset_ball_zero hρR
      have hJ : Ioo (-(ρ ^ 2)) (0 : ℝ) ⊆ Ioo (-(R ^ 2)) 0 := fun t ht =>
        ⟨lt_of_le_of_lt (neg_le_neg (pow_le_pow_left₀ (by linarith) hρR 2)) ht.1, ht.2⟩
      obtain ⟨w, hw, hbound⟩ := ha ρ h1 (PDE.Parabolic.NashLower.restrictParH1 hsub hJ u)
        (isParabolicSolution_restrict a hsub hJ hu)
      refine ⟨w, hw, ?_⟩
      simp only [PDE.Parabolic.NashLower.restrictParH1_toFun] at hbound
      refine hbound.trans ?_
      have hosc : 0 ≤ scalarRms volume (parabolicCylinder d ρ)
          (fun z => u.toFun z - ⨍ y in parabolicCylinder d ρ, u.toFun y) := Real.sqrt_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _)) hosc)
    r (by linarith) hrR
  refine h824.trans ?_
  have hoscR : 0 ≤ scalarRms volume (parabolicCylinder d R)
      (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC4 hR.le) hoscR

/-- **Remark 8.8**, (8.24) and (8.25), AKM 19502-19588, given Theorem 8.7.
Reduction: the caloric approximation (plan T8) is a hypothesis, through
`theorem_8_7_of_caloric`.

The scale is that of Theorem 8.7. (8.24) is Theorem 8.7 with the larger constant. (8.25) is the
deterministic step `remark_8_8_of_estimate` (AKM 19517-19588), whose hypothesis (8.24) for a
solution on `B_R × (-R², 0]` is Theorem 8.7 for its restriction to `B_R × (-R², 0)` (same
function). -/
theorem remark_8_8_of_theorem_8_7 (h : theorem_8_7_statement) : remark_8_8_statement := by
  intro d Λ hd hΛ s hs hsd
  obtain ⟨C₀, hC₀, h87⟩ := h d Λ hd hΛ s hs hsd
  obtain ⟨C₁, hC₁, hrem⟩ := remark_8_8_of_estimate d Λ (by omega) hΛ.le C₀ hC₀
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₀ C₁ := ⟨_, rfl⟩
  have hC0 : C₀ ≤ C := by rw [hCdef]; exact le_max_left _ _
  have hC1 : C₁ ≤ C := by rw [hCdef]; exact le_max_right _ _
  refine ⟨C, hC₀.trans_le hC0, fun P hPlaw => ?_⟩
  obtain ⟨X, hXos, hX1, hXae⟩ := h87 P hPlaw
  refine ⟨X, hXos.mono_scale hC0, hX1, ?_⟩
  filter_upwards [hXae] with a ha
  intro R hXR
  have hR : 0 < R := by linarith [hX1 a]
  refine ⟨fun u hu r hXr hrR => (ha R hXR u hu r hXr hrR).trans ?_, fun u hu r hXr hrR => ?_⟩
  · have hoscR : 0 ≤ scalarRms volume (parabolicCylinder d R)
        (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y) := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC0 hR.le) hoscR
  · have h824 := ha R hXR
      (PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Ioc_self u)
      (isParabolicSolution_restrict a subset_rfl Ioo_subset_Ioc_self hu)
    simp only [PDE.Parabolic.NashLower.restrictParH1_toFun] at h824
    filter_upwards [hrem a (X a) R (hX1 a) hXR u hu h824 r hXr hrR] with t ht
    have hg : 0 ≤ vectorRms volume (parabolicCylinder d R) u.grad := Real.sqrt_nonneg _
    exact ht.trans (mul_le_mul_of_nonneg_right hC1 hg)

end QSH
