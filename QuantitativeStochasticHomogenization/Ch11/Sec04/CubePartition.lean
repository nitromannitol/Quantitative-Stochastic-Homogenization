import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff

/-!
# The partition of unity `ψ_z` subordinate to cubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, the functions `ψ_z` of (11.78). For `ρ > 0` we construct a
smooth compactly supported `ψ` with `0 ≤ ψ ≤ 1`, supported in the cube `[-ρ, ρ]^d`, such that the
translates `ψ(· - ρ n)`, `n ∈ ℤᵈ`, sum to `1`, with `|∇ψ| ≤ C / ρ` and `|∇²ψ| ≤ C / ρ²`, where `C`
depends only on the dimension.

The function is the mollified indicator (`QSH.TwoScale.mollifiedIndicator`) at scale `ρ / 4` of the
half-open cube `[-ρ/2, ρ/2)^d`. The translates of this cube by `ρ n` partition `Vec d`, and the
mollifier has integral `1`, which gives the partition of unity.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma abs_apply_le_euclideanNorm_cube (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  apply Real.abs_le_sqrt
  calc v i ^ 2 = v i * v i := sq _
    _ ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

/-- The half-open cube `[-ρ/2, ρ/2)^d`. -/
private def halfOpenCube (d : ℕ) (ρ : ℝ) : Set (Vec d) :=
  Set.pi Set.univ fun _ => Set.Ico (-ρ / 2) (ρ / 2)

private lemma measurableSet_halfOpenCube (ρ : ℝ) : MeasurableSet (halfOpenCube d ρ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma mem_halfOpenCube {ρ : ℝ} {z : Vec d} :
    z ∈ halfOpenCube d ρ ↔ ∀ i, -ρ / 2 ≤ z i ∧ z i < ρ / 2 := by
  simp [halfOpenCube]

/-- The lattice index of the unique translate `ρ n + [-ρ/2, ρ/2)^d` containing `z`. -/
private def cubeIndex (ρ : ℝ) (z : Vec d) : Fin d → ℤ := fun i => ⌊z i / ρ + 1 / 2⌋

private lemma sub_smul_cubeIndex_mem {ρ : ℝ} (hρ : 0 < ρ) (z : Vec d) :
    z - ρ • (fun i => ((cubeIndex ρ z i : ℤ) : ℝ)) ∈ halfOpenCube d ρ := by
  rw [mem_halfOpenCube]
  intro i
  have h1 := Int.floor_le (z i / ρ + 1 / 2)
  have h2 := Int.lt_floor_add_one (z i / ρ + 1 / 2)
  have h1' : ((cubeIndex ρ z i : ℤ) : ℝ) * ρ ≤ (z i / ρ + 1 / 2) * ρ :=
    mul_le_mul_of_nonneg_right h1 hρ.le
  have h2' : (z i / ρ + 1 / 2) * ρ < (((cubeIndex ρ z i : ℤ) : ℝ) + 1) * ρ :=
    mul_lt_mul_of_pos_right h2 hρ
  have e : (z i / ρ + 1 / 2) * ρ = z i + ρ / 2 := by field_simp
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

private lemma eq_cubeIndex_of_mem {ρ : ℝ} (hρ : 0 < ρ) {z : Vec d} {n : Fin d → ℤ}
    (h : z - ρ • (fun i => (n i : ℝ)) ∈ halfOpenCube d ρ) : n = cubeIndex ρ z := by
  rw [mem_halfOpenCube] at h
  funext i
  obtain ⟨h1, h2⟩ := h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  refine ((Int.floor_eq_iff).2 ⟨?_, ?_⟩).symm
  · rw [← sub_nonneg]
    have : z i / ρ + 1 / 2 - n i = (z i - ρ * n i + ρ / 2) / ρ := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) hρ.le
  · rw [← sub_pos]
    have : (n i : ℝ) + 1 - (z i / ρ + 1 / 2) = (ρ / 2 - (z i - ρ * n i)) / ρ := by
      field_simp
      ring
    rw [this]
    exact div_pos (by linarith) hρ

/-- The finite set of lattice indices `n` with `|x i - ρ n i| ≤ ρ` for all `i`. -/
private def indexBox (ρ : ℝ) (x : Vec d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (⌊x i / ρ⌋ - 1) (⌈x i / ρ⌉ + 1)

private lemma mem_indexBox {ρ : ℝ} (hρ : 0 < ρ) {x : Vec d} {n : Fin d → ℤ}
    (h : ∀ i, |x i - ρ * n i| ≤ ρ) : n ∈ indexBox ρ x := by
  rw [indexBox, Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := abs_le.1 (h i)
  have h3 : x i / ρ - 1 ≤ n i := by
    rw [sub_le_iff_le_add, div_le_iff₀ hρ]; nlinarith
  have h4 : (n i : ℝ) ≤ x i / ρ + 1 := by
    rw [← sub_nonneg]
    have : x i / ρ + 1 - n i = (x i - ρ * n i + ρ) / ρ := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) hρ.le
  rw [Finset.mem_Icc]
  constructor
  · have := Int.floor_le (x i / ρ)
    have : ((⌊x i / ρ⌋ - 1 : ℤ) : ℝ) ≤ n i := by push_cast; linarith
    exact_mod_cast this
  · have := Int.le_ceil (x i / ρ)
    have : (n i : ℝ) ≤ ((⌈x i / ρ⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

private lemma sum_indexBox_eq_one {ρ : ℝ} (hρ : 0 < ρ) (x : Vec d) :
    ∑ n ∈ indexBox ρ x, TwoScale.mollifiedIndicator (ρ / 4) (halfOpenCube d ρ)
      (x - ρ • (fun i => (n i : ℝ))) = 1 := by
  have ht0 : 0 < ρ / 4 := by positivity
  have hQm := measurableSet_halfOpenCube (d := d) ρ
  have hconv : ∀ n : Fin d → ℤ, TwoScale.mollifiedIndicator (ρ / 4) (halfOpenCube d ρ)
      (x - ρ • (fun i => (n i : ℝ))) = ∫ y, PDE.harmonicKernelScaled (ρ / 4) y *
        (halfOpenCube d ρ).indicator (fun _ => (1 : ℝ)) (x - ρ • (fun i => (n i : ℝ)) - y) :=
    fun n => TwoScale.convolution_indicator_apply _ _ _
  rw [Finset.sum_congr rfl fun n _ => hconv n,
    ← integral_finsetSum _ fun n _ =>
      TwoScale.integrable_harmonicKernelScaled_mul_indicator ht0 hQm
        (x - ρ • (fun i => (n i : ℝ)))]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans
    (PDE.harmonicKernelScaled_integral_eq_one (d := d) ht0)
  rw [← Finset.mul_sum]
  by_cases hy : PDE.harmonicKernelScaled (d := d) (ρ / 4) y = 0
  · simp [hy]
  have hyn := TwoScale.mem_ball_of_harmonicKernelScaled_ne_zero ht0 hy
  set z : Vec d := x - y with hz
  set n₀ := cubeIndex ρ z with hn₀
  have hmem := sub_smul_cubeIndex_mem hρ z
  have hshift : ∀ n : Fin d → ℤ,
      x - ρ • (fun i => (n i : ℝ)) - y = z - ρ • (fun i => (n i : ℝ)) :=
    fun n => sub_right_comm _ _ _
  have hn₀B : n₀ ∈ indexBox ρ x := by
    refine mem_indexBox hρ fun i => ?_
    have h1 := (mem_halfOpenCube.1 hmem) i
    have h2 := abs_apply_le_euclideanNorm_cube y i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz] at h1
    have h3 : |y i| ≤ ρ / 4 := h2.trans hyn.le
    have h4 := abs_le.1 h3
    exact abs_le.2 ⟨by linarith [h4.1, h4.2], by linarith [h4.1, h4.2]⟩
  have hsum : ∑ n ∈ indexBox ρ x, (halfOpenCube d ρ).indicator (fun _ => (1 : ℝ))
      (x - ρ • (fun i => (n i : ℝ)) - y) = 1 := by
    rw [Finset.sum_eq_single n₀]
    · rw [hshift]
      exact Set.indicator_of_mem hmem _
    · intro n _ hne
      rw [hshift]
      have : z - ρ • (fun i => (n i : ℝ)) ∉ halfOpenCube d ρ := fun h =>
        hne (eq_cubeIndex_of_mem hρ h)
      simp [this]
    · intro h
      exact absurd hn₀B h
  rw [hsum, mul_one]

/-- **A smooth partition of unity subordinate to the cubes `ρ n + [-ρ, ρ]^d`, `n ∈ ℤᵈ`**, with
`|∇ψ| ≤ C/ρ` and `|∇²ψ| ≤ C/ρ²` (the functions `ψ_z` of the proof of Theorem 11.10, (11.78)). -/
theorem exists_cubePartition (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∃ ψ : Vec d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x ∈ tsupport ψ, ∀ i, |x i| ≤ ρ) ∧
      (∀ (x : Vec d) (S : Finset (Fin d → ℤ)),
        (∀ n : Fin d → ℤ, ψ (x - ρ • (fun i => (n i : ℝ))) ≠ 0 → n ∈ S) →
        ∑ n ∈ S, ψ (x - ρ • (fun i => (n i : ℝ))) = 1) ∧
      (∀ i x, |coordinateDerivative i ψ x| ≤ C / ρ) ∧
      (∀ i j x, |coordinateDerivative j (coordinateDerivative i ψ) x| ≤ C / ρ ^ 2) := by
  set K1 : ℝ := ∑ i : Fin d, ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|
    with hK1
  set K2 : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y| with hK2
  have hK1n : 0 ≤ K1 := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _
  have hK2n : 0 ≤ K2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun _ => abs_nonneg _
  refine ⟨4 * K1 + 4 ^ 2 * K2 + 1, by positivity, fun ρ hρ => ?_⟩
  set t : ℝ := ρ / 4 with ht
  have ht0 : 0 < t := by positivity
  set Q : Set (Vec d) := halfOpenCube d ρ with hQ
  have hQm : MeasurableSet Q := measurableSet_halfOpenCube ρ
  have hsub : ∀ x ∈ tsupport (TwoScale.mollifiedIndicator t Q), ∀ i, |x i| ≤ ρ := by
    intro x hx i
    obtain ⟨y, hyQ, hxy⟩ := TwoScale.exists_mem_of_mem_tsupport_mollifiedIndicator ht0 hx
    have h1 := abs_apply_le_euclideanNorm_cube (x - y) i
    have h2 := (mem_halfOpenCube.1 hyQ) i
    rw [ht] at hxy
    simp only [Pi.sub_apply] at h1
    have h3 : |y i| ≤ ρ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |x i| = |y i + (x i - y i)| := by ring_nf
      _ ≤ |y i| + |x i - y i| := abs_add_le _ _
      _ ≤ ρ := by linarith
  refine ⟨TwoScale.mollifiedIndicator t Q, TwoScale.contDiff_mollifiedIndicator ht0 hQm, ?_,
    fun x => ⟨TwoScale.mollifiedIndicator_nonneg ht0 Q x,
      TwoScale.mollifiedIndicator_le_one ht0 hQm x⟩, hsub, ?_, ?_, ?_⟩
  · refine (isCompact_univ_pi
      (fun _ : Fin d => isCompact_Icc (a := -ρ) (b := ρ))).of_isClosed_subset
      (isClosed_tsupport _) fun x hx i _ => abs_le.1 (hsub x hx i)
  · intro x S hS
    have hB := sum_indexBox_eq_one hρ x
    rw [← hB]
    have e1 : ∑ n ∈ S, TwoScale.mollifiedIndicator t Q (x - ρ • (fun i => (n i : ℝ))) =
        ∑ n ∈ S ∪ indexBox ρ x, TwoScale.mollifiedIndicator t Q
          (x - ρ • (fun i => (n i : ℝ))) := by
      refine Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_
      by_contra hne
      exact hn (hS n hne)
    have e2 : ∑ n ∈ indexBox ρ x, TwoScale.mollifiedIndicator t Q
          (x - ρ • (fun i => (n i : ℝ))) =
        ∑ n ∈ S ∪ indexBox ρ x, TwoScale.mollifiedIndicator t Q
          (x - ρ • (fun i => (n i : ℝ))) := by
      refine Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_
      by_contra hne
      refine hn (mem_indexBox hρ fun i => ?_)
      have := hsub _ (subset_tsupport _ hne) i
      simpa using this
    rw [e1, ← e2]
  · intro i x
    refine (TwoScale.abs_coordinateDerivative_mollifiedIndicator_le ht0 hQm i x).trans ?_
    have hle : ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y| ≤ K1 :=
      Finset.single_le_sum (f := fun i =>
        ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|)
        (fun i _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)
    have htinv : t⁻¹ = 4 / ρ := by rw [ht]; field_simp
    rw [htinv]
    calc 4 / ρ * ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|
        ≤ 4 / ρ * K1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (4 * K1 + 4 ^ 2 * K2 + 1) / ρ := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hρ.le
        nlinarith
  · intro i j x
    refine (TwoScale.abs_coordinateDerivative_coordinateDerivative_mollifiedIndicator_le ht0 hQm
      i j x).trans ?_
    have hle : ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y| ≤ K2 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j : Fin d,
        ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|)
        (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun _ => abs_nonneg _)
        (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j =>
        ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|)
        (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
    have htinv : t⁻¹ = 4 / ρ := by rw [ht]; field_simp
    rw [htinv]
    calc 4 / ρ * (4 / ρ) *
          ∫ y, |PDE.euclideanCoordSecondDeriv i j (PDE.harmonicKernel (d := d)) y|
        ≤ 4 / ρ * (4 / ρ) * K2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (4 * K1 + 4 ^ 2 * K2 + 1) / ρ ^ 2 := by
        have : 4 / ρ * (4 / ρ) * K2 = 4 ^ 2 * K2 / ρ ^ 2 := by ring
        rw [this]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith

end QSH
