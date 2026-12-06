import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound

/-!
# Translation invariance of the solutions on balls and of the growth space

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 for `k = 1`, at a centre `x`.

The translation `T_x a = a(x + ·)` of (0.9) acts on functions by `u ↦ u(x + ·)`. A function `u`
solves `-∇·(a∇u) = 0` in the ball `B_R(x)` if and only if `u(x + ·)` solves the equation for
`T_x a` in `B_R(0)` (`isSolutionBall_translate_iff`), and the normalized `L²` norms on the balls
correspond (`scalarRms_translate_ball`). The statements of Theorem 3.8 at the origin applied to
`T_x a` therefore give the statements at the centre `x`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `u` is a weak solution of `-∇·(a∇u) = 0` in the ball `B_R(z)`, with `u` and the gradient in
`L²(B_R(z))`. At `z = 0` this is `IsSolutionBall`. -/
def IsSolutionBallAt (a : CoefficientField d Λ) (z : Vec d) (R : ℝ) (u : Vec d → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (ball z R)) ∧ ∃ g : Vec d → Vec d,
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball z R))) ∧
    HasWeakGradient (ball z R) u g ∧
    HasWeakDivergence (ball z R) (fun x => (a x).mulVec (g x)) (fun _ => 0)

theorem isSolutionBallAt_zero_iff (a : CoefficientField d Λ) (R : ℝ) (u : Vec d → ℝ) :
    IsSolutionBallAt a 0 R u ↔ IsSolutionBall a R u := Iff.rfl

/-- The normalized `L²` norm of `u(x + ·)` on `B_R(0)` is that of `u` on `B_R(x)`. -/
theorem scalarRms_translate_ball (x : Vec d) (R : ℝ) (u : Vec d → ℝ) :
    scalarRms volume (ball 0 R) (fun y => u (x + y)) = scalarRms volume (ball x R) u := by
  unfold scalarRms
  congr 1
  exact setAverage_ball_add (c := x) (z := x) (z' := 0) (by simp) R (fun y => u y ^ 2)

private theorem hasWeakGradient_ball_shift_iff {x : Vec d} {R : ℝ} {u : Vec d → ℝ}
    {g : Vec d → Vec d} :
    HasWeakGradient (ball x R) u g ↔
      HasWeakGradient (ball 0 R) (fun y => u (x + y)) (fun y => g (x + y)) := by
  constructor
  · intro h
    have h' := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali x R)
      (isOpen_ball_vitali 0 R) (w := x) (fun y hy => by
        have : euclideanNorm (y - 0) < R := hy
        show euclideanNorm (y + x - x) < R
        rwa [add_sub_cancel_right, ← sub_zero y]) h
    simpa only [add_comm _ x] using h'
  · intro h
    have h' := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali 0 R)
      (isOpen_ball_vitali x R) (w := -x) (fun y hy => by
        have : euclideanNorm (y - x) < R := hy
        show euclideanNorm (y + -x - 0) < R
        rwa [sub_zero, ← sub_eq_add_neg]) h
    simpa using h'

private theorem hasWeakDivergence_ball_shift_iff {x : Vec d} {R : ℝ} {F : Vec d → Vec d} :
    HasWeakDivergence (ball x R) F (fun _ => 0) ↔
      HasWeakDivergence (ball 0 R) (fun y => F (x + y)) (fun _ => 0) := by
  constructor
  · intro h
    have h' := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali x R)
      (isOpen_ball_vitali 0 R) (w := x) (fun y hy => by
        have : euclideanNorm (y - 0) < R := hy
        show euclideanNorm (y + x - x) < R
        rwa [add_sub_cancel_right, ← sub_zero y]) h
    simpa only [add_comm _ x] using h'
  · intro h
    have h' := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali 0 R)
      (isOpen_ball_vitali x R) (w := -x) (fun y hy => by
        have : euclideanNorm (y - x) < R := hy
        show euclideanNorm (y + -x - 0) < R
        rwa [sub_zero, ← sub_eq_add_neg]) h
    simpa using h'

private theorem memLp_ball_shift_iff {x : Vec d} {R : ℝ} {f : Vec d → ℝ} :
    MemLp f 2 (volume.restrict (ball x R)) ↔
      MemLp (fun y => f (x + y)) 2 (volume.restrict (ball 0 R)) := by
  constructor
  · intro h
    exact MemLp.ball_add (c := x) (z := x) (z' := 0) (by simp) h
  · intro h
    have h' := MemLp.ball_add (c := -x) (z := 0) (z' := x) (by simp) h
    simpa using h'

/-- **Translation of the solutions on balls**: `u` solves `-∇·(a∇u) = 0` in `B_R(x)` if and only
if `u(x + ·)` solves the equation for `T_x a` in `B_R(0)`. -/
theorem isSolutionBall_translate_iff (a : CoefficientField d Λ) (x : Vec d) (R : ℝ)
    (u : Vec d → ℝ) :
    IsSolutionBall (translate x a) R (fun y => u (x + y)) ↔ IsSolutionBallAt a x R u := by
  constructor
  · rintro ⟨hu, g', hg', hgrad, hdiv⟩
    set G : Vec d → Vec d := fun y => g' (-x + y) with hG
    have e : (fun y => G (x + y)) = g' := funext fun y => by simp [hG]
    refine ⟨memLp_ball_shift_iff.2 hu, G, fun i => ?_, ?_, ?_⟩
    · refine memLp_ball_shift_iff.2 ?_
      have := hg' i
      rwa [← e] at this
    · refine hasWeakGradient_ball_shift_iff.2 ?_
      rwa [e]
    · refine hasWeakDivergence_ball_shift_iff.2 ?_
      have h2 : (fun y => (a (x + y)).mulVec (G (x + y))) =
          fun y => ((translate x a) y).mulVec (g' y) := funext fun y => by
          have h3 : G (x + y) = g' y := congrFun e y
          rw [h3]
          rfl
      exact h2 ▸ hdiv
  · rintro ⟨hu, g, hg, hgrad, hdiv⟩
    refine ⟨memLp_ball_shift_iff.1 hu, fun y => g (x + y), fun i => memLp_ball_shift_iff.1 (hg i),
      hasWeakGradient_ball_shift_iff.1 hgrad, ?_⟩
    exact hasWeakDivergence_ball_shift_iff.1 hdiv

/-- A solution in a ball is a solution in every smaller ball. -/
theorem IsSolutionBallAt.mono {a : CoefficientField d Λ} {z z' : Vec d} {r ρ : ℝ} {u : Vec d → ℝ}
    (h : IsSolutionBallAt a z' ρ u) (hsub : ball z r ⊆ ball z' ρ) : IsSolutionBallAt a z r u := by
  obtain ⟨hu, g, hg, hgrad, hdiv⟩ := h
  have hle : volume.restrict (ball z r) ≤ volume.restrict (ball z' ρ) :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨hu.mono_measure hle, g, fun i => (hg i).mono_measure hle, ?_, ?_⟩
  · simpa using hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali z' ρ)
      (isOpen_ball_vitali z r) (w := 0) (fun y hy => by simpa using hsub hy) hgrad
  · simpa using hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali z' ρ)
      (isOpen_ball_vitali z r) (w := 0) (fun y hy => by simpa using hsub hy) hdiv

/-- The normalized `L²` norm on a ball is at most `√(ρ^d / r^d)` times that on a larger ball of
radius `ρ`. -/
theorem scalarRms_ball_le_of_subset {z z' : Vec d} {r ρ : ℝ} (hr : 0 < r)
    (hsub : ball z r ⊆ ball z' ρ) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball z' ρ))) :
    scalarRms volume (ball z r) f ≤
      Real.sqrt (ρ ^ d / r ^ d) * scalarRms volume (ball z' ρ) f := by
  have hρ : 0 < ρ := by
    have hz : z ∈ ball z r := by
      show euclideanNorm (z - z) < r
      simpa [euclideanNorm, euclideanSq, dot] using hr
    have hz' : euclideanNorm (z - z') < ρ := hsub hz
    exact lt_of_le_of_lt (euclideanNorm_nonneg _) hz'
  have hvr := volume_real_ball_pos z hr
  have hvρ := volume_real_ball_pos z' hρ
  have hratio : volume.real (ball z' ρ) / volume.real (ball z r) = ρ ^ d / r ^ d := by
    rw [volume_real_ball_eq_mul z' hρ, volume_real_ball_eq_mul z hr]
    have : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos 0 one_pos
    field_simp
  have hint : IntegrableOn (fun y => f y ^ 2) (ball z' ρ) := hf.integrable_sq
  have hmono : ∫ y in ball z r, f y ^ 2 ≤ ∫ y in ball z' ρ, f y ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
  unfold scalarRms
  rw [← hratio, ← Real.sqrt_mul (div_nonneg hvρ.le hvr.le)]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have h0 : 0 ≤ ∫ y in ball z' ρ, f y ^ 2 := setIntegral_nonneg (measurableSet_ball' z' ρ)
    fun _ _ => sq_nonneg _
  calc (volume.real (ball z r))⁻¹ * ∫ y in ball z r, f y ^ 2
      ≤ (volume.real (ball z r))⁻¹ * ∫ y in ball z' ρ, f y ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hvr.le)
    _ = volume.real (ball z' ρ) / volume.real (ball z r) *
        ((volume.real (ball z' ρ))⁻¹ * ∫ y in ball z' ρ, f y ^ 2) := by
        field_simp

theorem translate_neg_translate (x : Vec d) (a : CoefficientField d Λ) :
    translate (-x) (translate x a) = a := by
  rcases a with ⟨f, h1, h2, h3⟩
  simp only [translate, add_neg_cancel_left]

/-- **Translation of the growth space, one direction**: if `u ∈ A_k` for `a`, then
`u(x + ·) ∈ A_k` for `T_x a`. -/
theorem comp_add_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ} {u : Vec d → ℝ}
    (hu : u ∈ solutionGrowthSpace a k) (x : Vec d) :
    (fun y => u (x + y)) ∈ solutionGrowthSpace (translate x a) k := by
  obtain ⟨hsol, hgrow⟩ := hu
  have hcx := euclideanNorm_nonneg x
  have hbig : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 (R + euclideanNorm x))) :=
    fun R hR => (hsol _ (by linarith)).1
  refine ⟨fun R hR => ?_, ?_⟩
  · have h1 : IsSolutionBallAt a 0 (R + euclideanNorm x) u := hsol _ (by linarith)
    have hsub : ball x R ⊆ ball (0 : Vec d) (R + euclideanNorm x) := fun y hy => by
      have hy' : euclideanNorm (y - x) < R := hy
      show euclideanNorm (y - 0) < R + euclideanNorm x
      have := euclideanNorm_add_le (y - x) x
      rw [sub_add_cancel] at this
      rw [sub_zero]
      linarith
    exact (isSolutionBall_translate_iff a x R u).2 (h1.mono hsub)
  · set c := euclideanNorm x with hc
    have hshift : Tendsto (fun r : ℝ => ((r + c) ^ (k + 1))⁻¹ *
        scalarRms volume (ball 0 (r + c)) u) atTop (nhds 0) :=
      hgrow.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
    have hlim := hshift.const_mul (Real.sqrt (2 ^ d) * 2 ^ (k + 1))
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact mul_nonneg (inv_nonneg.2 (pow_nonneg (by linarith) _)) (scalarRms_nonneg _ _)
    · filter_upwards [eventually_ge_atTop (max c 1)] with r hr
      have hrc : c ≤ r := (le_max_left _ _).trans hr
      have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
      have hr0 : 0 < r := by linarith
      have hrc0 : 0 < r + c := by linarith
      rw [scalarRms_translate_ball]
      have hsub : ball x r ⊆ ball (0 : Vec d) (r + c) := fun y hy => by
        have hy' : euclideanNorm (y - x) < r := hy
        show euclideanNorm (y - 0) < r + c
        have := euclideanNorm_add_le (y - x) x
        rw [sub_add_cancel] at this
        rw [sub_zero]
        linarith
      have h1 := scalarRms_ball_le_of_subset hr0 hsub (hbig r hr0)
      have h2 : Real.sqrt ((r + c) ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ (pow_pos hr0 d), ← mul_pow]
        exact pow_le_pow_left₀ hrc0.le (by linarith) d
      have h3 : scalarRms volume (ball x r) u ≤
          Real.sqrt (2 ^ d) * scalarRms volume (ball 0 (r + c)) u :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (scalarRms_nonneg _ _))
      have hp : (r + c) ^ (k + 1) ≤ 2 ^ (k + 1) * r ^ (k + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hrc0.le (by linarith) _
      have h4 : (r ^ (k + 1))⁻¹ ≤ 2 ^ (k + 1) * ((r + c) ^ (k + 1))⁻¹ := by
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hrc0 _)]
        linarith
      calc (r ^ (k + 1))⁻¹ * scalarRms volume (ball x r) u
          ≤ (2 ^ (k + 1) * ((r + c) ^ (k + 1))⁻¹) *
            (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 (r + c)) u) :=
            mul_le_mul h4 h3 (scalarRms_nonneg _ _) (by positivity)
        _ = Real.sqrt (2 ^ d) * 2 ^ (k + 1) *
            (((r + c) ^ (k + 1))⁻¹ * scalarRms volume (ball 0 (r + c)) u) := by ring

/-- **Translation of the growth space**: `u ∈ A_k` for `a` if and only if `u(x + ·) ∈ A_k`
for `T_x a`. -/
theorem comp_add_mem_solutionGrowthSpace_iff (a : CoefficientField d Λ) (k : ℕ) (x : Vec d)
    (u : Vec d → ℝ) :
    (fun y => u (x + y)) ∈ solutionGrowthSpace (translate x a) k ↔ u ∈ solutionGrowthSpace a k := by
  refine ⟨fun h => ?_, fun h => comp_add_mem_solutionGrowthSpace h x⟩
  have h' := comp_add_mem_solutionGrowthSpace h (-x)
  rw [translate_neg_translate] at h'
  simpa using h'

/-- **Translation of the harmonic polynomials**: if `p` is an `A`-harmonic polynomial of degree at
most `k`, so is `p(x + ·)`. -/
theorem comp_add_mem_harmonicPolys {A : Mat d} {k : ℕ} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A k) (x : Vec d) : (fun y => p (x + y)) ∈ harmonicPolys A k := by
  obtain ⟨⟨P, hP, hPe⟩, hharm⟩ := hp
  refine ⟨?_, fun ρ hρ => ?_⟩
  · refine ⟨MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (x i)) P, ?_,
      fun v => ?_⟩
    · refine (totalDegree_bind₁_le _ (fun i => ?_) P).trans hP
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_C]; omega
    · have e : (fun i => MvPolynomial.eval v (MvPolynomial.X i + MvPolynomial.C (x i))) =
          v + x := by
        funext i; simp
      rw [eval_bind₁', e, ← hPe, add_comm]
  · have hcx := euclideanNorm_nonneg x
    obtain ⟨hu, g, hg, hgrad, hdiv⟩ := hharm (ρ + euclideanNorm x) (by linarith)
    have hsub : ball x ρ ⊆ ball (0 : Vec d) (ρ + euclideanNorm x) := fun y hy => by
      have hy' : euclideanNorm (y - x) < ρ := hy
      show euclideanNorm (y - 0) < ρ + euclideanNorm x
      have := euclideanNorm_add_le (y - x) x
      rw [sub_add_cancel] at this
      rw [sub_zero]
      linarith
    have hle : volume.restrict (ball x ρ) ≤
        volume.restrict (ball (0 : Vec d) (ρ + euclideanNorm x)) :=
      Measure.restrict_mono hsub le_rfl
    have hmem : ∀ y : Vec d, y ∈ ball x ρ → y + 0 ∈ ball (0 : Vec d) (ρ + euclideanNorm x) :=
      fun y hy => by simpa using hsub hy
    have hgrad' := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali 0 _)
      (isOpen_ball_vitali x ρ) (w := 0) hmem hgrad
    have hdiv' := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali 0 _)
      (isOpen_ball_vitali x ρ) (w := 0) hmem hdiv
    simp only [add_zero] at hgrad' hdiv'
    refine ⟨memLp_ball_shift_iff.1 (hu.mono_measure hle), fun y => g (x + y),
      fun i => memLp_ball_shift_iff.1 ((hg i).mono_measure hle),
      hasWeakGradient_ball_shift_iff.1 hgrad', hasWeakDivergence_ball_shift_iff.1 hdiv'⟩

end QSH
