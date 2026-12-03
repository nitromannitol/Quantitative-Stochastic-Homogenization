import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.AppB.TheoremB10
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleWeightBound

/-!
# A cutoff for the unit caloric cylinder

The spatial derivatives are supported away from the interior centers, and the
time derivative is supported before the interior terminal times.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace QSH

open TwoScale

/-- Spatial cutoff for interior estimates in the unit cylinder. -/
def caloricUnitSpatialCutoff {d : ℕ} : Vec d → ℝ :=
  mollifiedIndicator (1 / 32) (ball 0 (3 / 4))

/-- Temporal cutoff for interior estimates in the unit cylinder. -/
def caloricUnitTimeCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (8 * (s + 7 / 8)) * Real.smoothTransition (2 - 4 * s)

/-- Product cutoff used with the compact-test terminal identity. -/
def caloricUnitCutoff {d : ℕ} (p : Vec d × ℝ) : ℝ :=
  caloricUnitSpatialCutoff p.1 * caloricUnitTimeCutoff p.2

theorem contDiff_caloricUnitSpatialCutoff {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (caloricUnitSpatialCutoff : Vec d → ℝ) :=
  contDiff_mollifiedIndicator (by norm_num) (measurableSet_ball_zero _)

theorem caloricUnitSpatialCutoff_nonneg_le_one {d : ℕ} (x : Vec d) :
    0 ≤ caloricUnitSpatialCutoff x ∧ caloricUnitSpatialCutoff x ≤ 1 :=
  ⟨mollifiedIndicator_nonneg (by norm_num) _ _,
    mollifiedIndicator_le_one (by norm_num) (measurableSet_ball_zero _) _⟩

theorem caloricUnitSpatialCutoff_eq_one {d : ℕ} {x : Vec d}
    (hx : x ∈ ball 0 (5 / 8)) : caloricUnitSpatialCutoff x = 1 := by
  apply mollifiedIndicator_eq_one (by norm_num)
  intro y hy
  have hx' : euclideanNorm x < 5 / 8 := by simpa only [ball, sub_zero, mem_ofPred_eq] using hx
  have htri := euclideanNorm_add_le (y - x) x
  rw [sub_add_cancel] at htri
  show euclideanNorm (y - 0) < 3 / 4
  rw [sub_zero]
  linarith

theorem tsupport_caloricUnitSpatialCutoff_subset {d : ℕ} :
    tsupport (caloricUnitSpatialCutoff : Vec d → ℝ) ⊆ ball 0 (7 / 8) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_mem_of_mem_tsupport_mollifiedIndicator
    (show (0 : ℝ) < 1 / 32 by norm_num) hx
  have hy' : euclideanNorm y < 3 / 4 := by simpa only [ball, sub_zero, mem_ofPred_eq] using hy
  have htri := euclideanNorm_add_le (x - y) y
  rw [sub_add_cancel] at htri
  show euclideanNorm (x - 0) < 7 / 8
  rw [sub_zero]
  linarith

theorem hasCompactSupport_caloricUnitSpatialCutoff {d : ℕ} :
    HasCompactSupport (caloricUnitSpatialCutoff : Vec d → ℝ) :=
  IsCompact.of_isClosed_subset
    (isBounded_ball_of_pos (0 : Vec d) (show (0 : ℝ) < 7 / 8 by norm_num)).isCompact_closure
    (isClosed_tsupport _) (tsupport_caloricUnitSpatialCutoff_subset.trans subset_closure)

theorem contDiff_caloricUnitTimeCutoff : ContDiff ℝ (⊤ : ℕ∞) caloricUnitTimeCutoff := by
  unfold caloricUnitTimeCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem caloricUnitTimeCutoff_nonneg_le_one (s : ℝ) :
    0 ≤ caloricUnitTimeCutoff s ∧ caloricUnitTimeCutoff s ≤ 1 := by
  unfold caloricUnitTimeCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem caloricUnitTimeCutoff_eq_one {s : ℝ} (hl : -(3 / 4 : ℝ) ≤ s) (hr : s ≤ 1 / 4) :
    caloricUnitTimeCutoff s = 1 := by
  unfold caloricUnitTimeCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith),
    one_mul]

theorem tsupport_caloricUnitTimeCutoff_subset :
    tsupport caloricUnitTimeCutoff ⊆ Icc (-(7 / 8 : ℝ)) (1 / 2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro s hs
  refine ⟨le_of_not_gt fun h => hs ?_, le_of_not_gt fun h => hs ?_⟩
  · unfold caloricUnitTimeCutoff
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · unfold caloricUnitTimeCutoff
    rw [Real.smoothTransition.zero_of_nonpos (show 2 - 4 * s ≤ 0 by linarith), mul_zero]

theorem hasCompactSupport_caloricUnitTimeCutoff : HasCompactSupport caloricUnitTimeCutoff :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) tsupport_caloricUnitTimeCutoff_subset

theorem contDiff_caloricUnitCutoff {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (caloricUnitCutoff : Vec d × ℝ → ℝ) :=
  (contDiff_caloricUnitSpatialCutoff.comp contDiff_fst).mul
    (contDiff_caloricUnitTimeCutoff.comp contDiff_snd)

private theorem tsupport_caloricUnitCutoff_subset_product {d : ℕ} :
    tsupport (caloricUnitCutoff : Vec d × ℝ → ℝ) ⊆
      tsupport caloricUnitSpatialCutoff ×ˢ tsupport caloricUnitTimeCutoff := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro p hp
  change caloricUnitSpatialCutoff p.1 * caloricUnitTimeCutoff p.2 ≠ 0 at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem hasCompactSupport_caloricUnitCutoff {d : ℕ} :
    HasCompactSupport (caloricUnitCutoff : Vec d × ℝ → ℝ) :=
  IsCompact.of_isClosed_subset (show IsCompact (tsupport (caloricUnitSpatialCutoff : Vec d → ℝ) ×ˢ
    tsupport caloricUnitTimeCutoff) from
      (show IsCompact (tsupport (caloricUnitSpatialCutoff : Vec d → ℝ)) from
        hasCompactSupport_caloricUnitSpatialCutoff).prod hasCompactSupport_caloricUnitTimeCutoff)
    (isClosed_tsupport _) tsupport_caloricUnitCutoff_subset_product

theorem tsupport_caloricUnitCutoff_subset {d : ℕ} :
    tsupport (caloricUnitCutoff : Vec d × ℝ → ℝ) ⊆ ball 0 1 ×ˢ Ioi (-1 : ℝ) := by
  intro p hp
  obtain ⟨hspace, htime⟩ := tsupport_caloricUnitCutoff_subset_product hp
  have hsp := tsupport_caloricUnitSpatialCutoff_subset hspace
  have htm := (tsupport_caloricUnitTimeCutoff_subset htime).1
  change euclideanNorm (p.1 - 0) < 7 / 8 at hsp
  constructor
  · exact hsp.trans (by norm_num : (7 / 8 : ℝ) < 1)
  · change (-1 : ℝ) < p.2
    linarith [htm]

theorem caloricUnitCutoff_eq_spatial_of_terminal {d : ℕ} {τ : ℝ}
    (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0) :
    ∃ η > 0, ∀ (y : Vec d) s, s ∈ Icc (τ - η) τ →
      caloricUnitCutoff (y, s) = caloricUnitSpatialCutoff y := by
  refine ⟨1 / 4, by norm_num, fun y s hs => ?_⟩
  have h₁ : -(3 / 4 : ℝ) ≤ s := by linarith [hs.1, hτ.1]
  have h₂ : s ≤ 1 / 4 := by linarith [hs.2, hτ.2]
  simp only [caloricUnitCutoff, caloricUnitTimeCutoff_eq_one h₁ h₂, mul_one]

private theorem isOpen_caloricUnitSpatialPlateau (d : ℕ) :
    IsOpen (ball (0 : Vec d) (5 / 8)) :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem coordinateDerivative_caloricUnitSpatialCutoff_eq_zero {d : ℕ} (i : Fin d) {y : Vec d}
    (hy : y ∈ ball 0 (5 / 8)) : coordinateDerivative i caloricUnitSpatialCutoff y = 0 := by
  have he : (caloricUnitSpatialCutoff : Vec d → ℝ) =ᶠ[𝓝 y] fun _ => 1 :=
    by
      filter_upwards [(isOpen_caloricUnitSpatialPlateau d).mem_nhds hy] with x hx
      exact caloricUnitSpatialCutoff_eq_one hx
  simp only [coordinateDerivative, he.fderiv_eq, fderiv_const_apply, zero_apply]

theorem coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero
    {d : ℕ} (i j : Fin d) {y : Vec d} (hy : y ∈ ball 0 (5 / 8)) :
    coordinateDerivative j (coordinateDerivative i caloricUnitSpatialCutoff) y = 0 := by
  have he : coordinateDerivative i caloricUnitSpatialCutoff =ᶠ[𝓝 y] fun _ : Vec d => 0 :=
    by
      filter_upwards [(isOpen_caloricUnitSpatialPlateau d).mem_nhds hy] with x hx
      exact coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i hx
  simp only [coordinateDerivative, he.fderiv_eq, fderiv_const_apply, zero_apply]

/-- Any nonzero spatial commutator coefficient is separated from an inner center. -/
theorem caloricUnitSpatialCutoff_derivative_gap {d : ℕ} {x y : Vec d} (hx : x ∈ ball 0 (1 / 2))
    (hy : y ∉ ball 0 (5 / 8)) : (1 / 8 : ℝ) ≤ euclideanNorm (y - x) := by
  have hx' : euclideanNorm x < 1 / 2 := by simpa only [ball, sub_zero, mem_ofPred_eq] using hx
  have hy' : 5 / 8 ≤ euclideanNorm y := by simpa only [ball, sub_zero, mem_ofPred_eq, not_lt] using hy
  have htri := euclideanNorm_add_le (y - x) x
  rw [sub_add_cancel] at htri
  linarith

/-- A nonzero time-commutator coefficient is separated from the interior terminal times. -/
theorem caloricUnitTimeCutoff_derivative_gap {s τ : ℝ} (hs : s ≤ τ)
    (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0) (hd : deriv caloricUnitTimeCutoff s ≠ 0) :
    (1 / 2 : ℝ) ≤ τ - s := by
  by_contra! h
  have h₁ : -(3 / 4 : ℝ) < s := by linarith [hτ.1]
  have h₂ : s < 1 / 4 := by linarith [hτ.2]
  have he : caloricUnitTimeCutoff =ᶠ[𝓝 s] fun _ : ℝ => 1 :=
    by
      filter_upwards [Ioo_mem_nhds h₁ h₂] with x hx
      exact caloricUnitTimeCutoff_eq_one hx.1.le hx.2.le
  exact hd (by rw [he.deriv_eq, deriv_const])

/-- Uniform spatial derivative bounds for the fixed unit cutoff. -/
theorem exists_caloricUnitSpatialCutoff_derivative_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (i : Fin d) x, |coordinateDerivative i caloricUnitSpatialCutoff x| ≤ C) ∧
      (∀ (i j : Fin d) x,
        |coordinateDerivative j (coordinateDerivative i caloricUnitSpatialCutoff) x| ≤ C) := by
  let F₁ (i : Fin d) := ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|
  let F₂ (i j : Fin d) :=
    ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|
  let M₁ := ∑ i, F₁ i
  let M₂ := ∑ i, ∑ j, F₂ i j
  have hF₁ (i : Fin d) : 0 ≤ F₁ i := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  have hF₂ (i j : Fin d) : 0 ≤ F₂ i j := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun i _ => hF₁ i
  have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF₂ i j
  refine ⟨32 * M₁ + 32 ^ 2 * M₂, by positivity, ?_, ?_⟩
  · intro i x
    have hi : F₁ i ≤ M₁ :=
      Finset.single_le_sum (fun i _ => hF₁ i) (Finset.mem_univ i)
    have hh := abs_coordinateDerivative_mollifiedIndicator_le
      (show (0 : ℝ) < 1 / 32 by norm_num)
      (measurableSet_ball_zero (d := d) (3 / 4)) i x
    change |coordinateDerivative i caloricUnitSpatialCutoff x| ≤ (1 / 32 : ℝ)⁻¹ * F₁ i at hh
    exact hh.trans (by norm_num; linarith)
  · intro i j x
    have hij : F₂ i j ≤ M₂ :=
      (Finset.single_le_sum (fun j _ => hF₂ i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hF₂ i j) (Finset.mem_univ i))
    have hh := abs_coordinateDerivative_coordinateDerivative_mollifiedIndicator_le
      (show (0 : ℝ) < 1 / 32 by norm_num)
      (measurableSet_ball_zero (d := d) (3 / 4)) i j x
    change |coordinateDerivative j (coordinateDerivative i caloricUnitSpatialCutoff) x| ≤
      (1 / 32 : ℝ)⁻¹ * (1 / 32 : ℝ)⁻¹ * F₂ i j at hh
    exact hh.trans (by norm_num; linarith)

/-- A uniform bound on the derivative of the temporal cutoff. -/
theorem exists_caloricUnitTimeCutoff_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv caloricUnitTimeCutoff s| ≤ C := by
  obtain ⟨M, hM, hbound⟩ := exists_smoothTransition_deriv_bound
  refine ⟨12 * M, by positivity, fun s => ?_⟩
  have hS (q : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition q) q :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have h₁ : HasDerivAt (fun q : ℝ => 8 * (q + 7 / 8)) 8 s := by
    simpa using ((hasDerivAt_id s).add_const (7 / 8)).const_mul (8 : ℝ)
  have h₂ : HasDerivAt (fun q : ℝ => 2 - 4 * q) (-4) s := by
    convert (hasDerivAt_const s (2 : ℝ)).sub ((hasDerivAt_id s).const_mul (4 : ℝ)) using 1 <;> norm_num
    ext q
    rfl
  have hleft := (hS (8 * (s + 7 / 8))).comp s h₁
  have hright := (hS (2 - 4 * s)).comp s h₂
  have hform := (hleft.mul hright).deriv
  change deriv caloricUnitTimeCutoff s = _ at hform
  rw [hform]
  refine (abs_add_le _ _).trans ?_
  dsimp only [Function.comp_apply]
  simp only [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num), abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
  have hle₁ : |deriv Real.smoothTransition (8 * (s + 7 / 8))| * 8 *
      Real.smoothTransition (2 - 4 * s) ≤ M * 8 := by
    exact (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)).trans
      (mul_le_mul_of_nonneg_right (hbound _) (by norm_num))
  have hle₂ : Real.smoothTransition (8 * (s + 7 / 8)) *
      (|deriv Real.smoothTransition (2 - 4 * s)| * 4) ≤ M * 4 := by
    exact (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans
      (mul_le_mul_of_nonneg_right (hbound _) (by norm_num))
  dsimp only [Function.comp_apply] at *
  linarith

end QSH
