import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff

/-!
# The boundary cutoff `η_r`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, the cutoff `η_r` of (11.77). For an open bounded set `U`
and `r > 0` we construct a smooth compactly supported `η` with `0 ≤ η ≤ 1`, `η = 1` on
`{x | dist(x, Uᶜ) > 3 r}`, `η = 0` outside `{x | dist(x, Uᶜ) ≥ 2 r}`, `|∇η| ≤ C / r` and
`|∇²η| ≤ C / r²`, with `C` depending only on the dimension.

The cutoff is the mollified indicator of `{x | dist(x, Uᶜ) > 5 r / 2}` at scale `r / 4`
(`QSH.TwoScale.mollifiedIndicator`). The distance is the one of the supremum norm on `Vec d`,
which is dominated by the Euclidean norm used for the mollification.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma norm_le_euclideanNorm_boundaryCutoff (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs]
    unfold euclideanSq dot
    apply Real.abs_le_sqrt
    calc v i ^ 2 = v i * v i := sq _
      _ ≤ ∑ j, v j * v j :=
        Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)

/-- **The cutoff `η_r` of (11.77)**: for an open bounded `U` and `r > 0`, a smooth `η` with
`0 ≤ η ≤ 1`, `η = 1` where `dist(·, Uᶜ) > 3r`, supported where `dist(·, Uᶜ) ≥ 2r`, and
`|∇η| ≤ C/r`, `|∇²η| ≤ C/r²` with `C` depending only on `d`. -/
theorem exists_boundaryCutoff (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), Bornology.IsBounded U → ∀ r : ℝ, 0 < r →
      ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, 3 * r < Metric.infDist x Uᶜ → η x = 1) ∧
        (∀ x ∈ tsupport η, 2 * r ≤ Metric.infDist x Uᶜ) ∧
        (∀ i x, |coordinateDerivative i η x| ≤ C / r) ∧
        (∀ i j x, |coordinateDerivative j (coordinateDerivative i η) x| ≤ C / r ^ 2) := by
  set K1 : ℝ := ∑ i : Fin d, ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|
    with hK1
  set K2 : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y| with hK2
  have hK1n : 0 ≤ K1 := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _
  have hK2n : 0 ≤ K2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun _ => abs_nonneg _
  refine ⟨4 * K1 + 4 ^ 2 * K2 + 1, by positivity, fun U hUb r hr => ?_⟩
  set t : ℝ := r / 4 with ht
  have ht0 : 0 < t := by positivity
  set A : Set (Vec d) := {x | 5 * r / 2 < Metric.infDist x Uᶜ} with hA
  have hAo : IsOpen A :=
    isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  have hAm : MeasurableSet A := hAo.measurableSet
  -- the infimum distance moves by at most the Euclidean distance
  have hmove : ∀ x y : Vec d,
      Metric.infDist x Uᶜ ≤ Metric.infDist y Uᶜ + euclideanNorm (y - x) := by
    intro x y
    refine (Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)).trans ?_
    rw [dist_eq_norm]
    have h1 := norm_le_euclideanNorm_boundaryCutoff (x - y)
    have h2 : euclideanNorm (x - y) = euclideanNorm (y - x) := PDE.vecEuclideanNorm_sub_comm x y
    linarith
  have hsub : ∀ x ∈ tsupport (TwoScale.mollifiedIndicator t A), 2 * r ≤ Metric.infDist x Uᶜ := by
    intro x hx
    obtain ⟨y, hyA, hxy⟩ := TwoScale.exists_mem_of_mem_tsupport_mollifiedIndicator ht0 hx
    have h1 := hmove y x
    have hyA' : 5 * r / 2 < Metric.infDist y Uᶜ := hyA
    rw [ht] at hxy
    linarith
  refine ⟨TwoScale.mollifiedIndicator t A, TwoScale.contDiff_mollifiedIndicator ht0 hAm, ?_,
    fun x => ⟨TwoScale.mollifiedIndicator_nonneg ht0 A x,
      TwoScale.mollifiedIndicator_le_one ht0 hAm x⟩, ?_, hsub, ?_, ?_⟩
  · refine (hUb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) ?_)
    intro x hx
    refine subset_closure ?_
    by_contra hxU
    have := hsub x hx
    rw [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hxU)] at this
    linarith
  · intro x hx
    refine TwoScale.mollifiedIndicator_eq_one ht0 fun y hy => ?_
    have h1 := hmove x y
    show 5 * r / 2 < Metric.infDist y Uᶜ
    rw [ht] at hy
    linarith
  · intro i x
    refine (TwoScale.abs_coordinateDerivative_mollifiedIndicator_le ht0 hAm i x).trans ?_
    have hle : ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y| ≤ K1 :=
      Finset.single_le_sum (f := fun i =>
        ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|)
        (fun i _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)
    have htinv : t⁻¹ = 4 / r := by rw [ht]; field_simp
    rw [htinv]
    calc 4 / r * ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|
        ≤ 4 / r * K1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (4 * K1 + 4 ^ 2 * K2 + 1) / r := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hr.le
        nlinarith
  · intro i j x
    refine (TwoScale.abs_coordinateDerivative_coordinateDerivative_mollifiedIndicator_le ht0 hAm
      i j x).trans ?_
    have hle : ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y| ≤ K2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j : Fin d,
        ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|)
        (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun _ => abs_nonneg _)
        (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j =>
        ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|)
        (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
    have htinv : t⁻¹ = 4 / r := by rw [ht]; field_simp
    rw [htinv]
    calc 4 / r * (4 / r) *
          ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|
        ≤ 4 / r * (4 / r) * K2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (4 * K1 + 4 ^ 2 * K2 + 1) / r ^ 2 := by
        have : 4 / r * (4 / r) * K2 = 4 ^ 2 * K2 / r ^ 2 := by ring
        rw [this]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith

end QSH
