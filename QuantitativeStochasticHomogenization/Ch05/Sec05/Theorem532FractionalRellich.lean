import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532FractionalInterpolation
import QuantitativeStochasticHomogenization.Ch03.Sec03.RellichBall

/-!
# Fractional Rellich compactness for the test functions of Theorem 5.32

The disjoint cubes in the Rellich construction also work at fractional order.
The fractional Poincaré estimate bounds the error to their step averages;
its square sums over the cubes because each cube pair integral is bounded
by the integral with the second variable on the full ball.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Sum of squared fractional seminorms on the disjoint cubes. -/
theorem sum_fractionalSeminormOn_two_rpow_two_rellichCubes_le {R s θ : ℝ}
    (hs : 0 < s) (f : Vec d → ℝ) :
    ∑ n ∈ rellichCubes (d := d) R s, fractionalSeminormOn θ 2 (cube (s • latticeShift n) s) f ^ (2 : ℝ) ≤
      fractionalSeminormOn θ 2 (ball 0 R) f ^ (2 : ℝ) := by
  let Z := rellichCubes (d := d) R s
  let Q : LatticeIndex d → Set (Vec d) := fun n => cube (s • latticeShift n) s
  let I (x y : Vec d) := ENNReal.ofReal (|f x - f y| ^ (2 : ℝ) /
    euclideanNorm (x - y) ^ ((d : ℝ) + θ * 2))
  have hQm (n : LatticeIndex d) : MeasurableSet (Q n) := measurableSet_cube_eq _ _
  have hQsub : ∀ n ∈ Z, Q n ⊆ ball 0 R := fun n hn => cube_subset_ball_of_mem_rellichCubes hn
  have hdisj := pairwiseDisjoint_rellichCubes (d := d) (R := R) hs
  change ∑ n ∈ Z, fractionalSeminormOn θ 2 (Q n) f ^ (2 : ℝ) ≤ _
  simp_rw [fractionalSeminormOn_two_rpow_two]
  rw [← Finset.mul_sum]
  apply mul_le_mul' le_rfl
  calc ∑ n ∈ Z, ∫⁻ x in Q n, ∫⁻ y in Q n, I x y
      ≤ ∑ n ∈ Z, ∫⁻ x in Q n, ∫⁻ y in ball 0 R, I x y := by
        refine Finset.sum_le_sum fun n hn => lintegral_mono fun x => ?_
        exact lintegral_mono' (Measure.restrict_mono (hQsub n hn) le_rfl) le_rfl
    _ = ∫⁻ x in ⋃ n ∈ Z, Q n, ∫⁻ y in ball 0 R, I x y :=
      (lintegral_biUnion_finset hdisj (fun n _ => hQm n) _).symm
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono (iUnion₂_subset hQsub) le_rfl) le_rfl

/-- Error to the step function, measured on the interior ball. -/
theorem eLpNorm_sub_rellichStep_le_fractional {R s θ : ℝ} (hs : 0 < s)
    (hsR : Real.sqrt d * s ≤ R / 2) (hθ : 0 < θ) (hθ1 : θ < 1)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    eLpNorm (fun x => f x - rellichStep R s f x) 2 (volume.restrict (ball 0 (R / 2))) ≤
      ENNReal.ofReal ((Real.sqrt d ^ ((d : ℝ) + θ * 2) / (1 - θ)) ^ (1 / (2 : ℝ)) * s ^ θ) *
        fractionalSeminormOn θ 2 (ball 0 R) f := by
  let Z := rellichCubes (d := d) R s
  let Q : LatticeIndex d → Set (Vec d) := fun n => cube (s • latticeShift n) s
  let K := ENNReal.ofReal ((Real.sqrt d ^ ((d : ℝ) + θ * 2) / (1 - θ)) ^ (1 / (2 : ℝ)) * s ^ θ)
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => measurableSet_cube_eq _ _
  have hQsub : ∀ n ∈ Z, Q n ⊆ ball 0 R := fun n hn => cube_subset_ball_of_mem_rellichCubes hn
  have hdisj := pairwiseDisjoint_rellichCubes (d := d) (R := R) hs
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsub : ball (0 : Vec d) (R / 2) ⊆ ball 0 R := by
    have hR : 0 ≤ R := by nlinarith [Real.sqrt_nonneg (d : ℝ), hsR]
    exact ball_zero_subset_ball_zero (by linarith)
  have hfm : AEStronglyMeasurable (fun x => f x - rellichStep R s f x)
      (volume.restrict (ball 0 (R / 2))) :=
    (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
      (measurable_rellichStep R s f).aestronglyMeasurable
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  have hfmPower := eLpNorm_toReal_rpow_eq_lintegral hp hfm
  rw [h2] at hfmPower
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hfmPower]
  calc ∫⁻ x in ball 0 (R / 2), ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in ⋃ n ∈ Z, Q n, ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono' (Measure.restrict_mono_ae (ball_ae_le_iUnion_rellichCubes hs hsR)) le_rfl
    _ = ∑ n ∈ Z, ∫⁻ x in Q n, ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ) :=
        lintegral_biUnion_finset hdisj (fun n _ => hQm n) _
    _ = ∑ n ∈ Z, eLpNorm (fun x => f x - ⨍ y in Q n, f y) 2 (volume.restrict (Q n)) ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hfQ := hf.mono_measure (Measure.restrict_mono (hQsub n hn) le_rfl)
        have hm : AEStronglyMeasurable (fun x => f x - ⨍ y in Q n, f y)
            (volume.restrict (Q n)) := hfQ.aestronglyMeasurable.sub aestronglyMeasurable_const
        have hmPower := eLpNorm_toReal_rpow_eq_lintegral hp hm
        rw [h2] at hmPower
        rw [hmPower]
        exact setLIntegral_congr_fun (hQm n) fun x hx => by rw [rellichStep_eq_of_mem hs f hn hx]
    _ ≤ ∑ n ∈ Z, K ^ (2 : ℝ) * fractionalSeminormOn θ 2 (Q n) f ^ (2 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hfQ := hf.mono_measure (Measure.restrict_mono (hQsub n hn) le_rfl)
        have hP := eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top hθ hθ1
          (p := 2) (by norm_num) (by norm_num) hs hfQ
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.rpow_le_rpow (by simpa only [h2, K] using hP) (by norm_num)
    _ ≤ K ^ (2 : ℝ) * fractionalSeminormOn θ 2 (ball 0 R) f ^ (2 : ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul' le_rfl (sum_fractionalSeminormOn_two_rpow_two_rellichCubes_le hs f)

/-- Uniformly bounded fractional seminorms give total boundedness in L² on the interior ball. -/
theorem totallyBounded_range_toLp_ball_fractional {ι : Type*} {R M θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ1 : θ < 1) {f : ι → Vec d → ℝ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 (R / 2))))
    (hfR : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 R)))
    (hfM : ∀ n, eLpNorm (f n) 2 (volume.restrict (ball 0 (R / 2))) ≤ ENNReal.ofReal M)
    (hgM : ∀ n, fractionalSeminormOn θ 2 (ball 0 R) (f n) ≤ ENNReal.ofReal M) :
    TotallyBounded (Set.range fun n => (hf n).toLp (f n)) := by
  set μ := volume.restrict (ball (0 : Vec d) (R / 2))
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set C : ℝ := (Real.sqrt d ^ ((d : ℝ) + θ * 2) / (1 - θ)) ^ (1 / (2 : ℝ)) + 1
  have hC0 : 0 < C := by dsimp [C]; positivity
  let a := (ε / (4 * C * (M' + 1))) ^ θ⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  set s : ℝ := min (R / (2 * (Real.sqrt d + 1))) a with hsdef
  have hs : 0 < s := lt_min (by positivity) ha
  have hsR : Real.sqrt d * s ≤ R / 2 := by
    have h1 : s ≤ R / (2 * (Real.sqrt d + 1)) := min_le_left _ _
    have h2 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hCsM : C * s ^ θ * M' < ε / 2 := by
    have h1 : s ^ θ ≤ a ^ θ := Real.rpow_le_rpow hs.le (min_le_right _ _) hθ.le
    have he : a ^ θ = ε / (4 * C * (M' + 1)) := by
      dsimp [a]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
    rw [he, le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the step functions, their distance to `f n` and their norm
  choose v hvV hv using fun n => exists_rellichStepSpace_coeFn (d := d) R s (f n)
  have hdist : ∀ n, dist ((hf n).toLp (f n)) (v n) < ε / 2 := by
    intro n
    rw [Lp.dist_def]
    have hae : (fun x => f n x - rellichStep R s (f n) x) =ᵐ[μ]
        ⇑((hf n).toLp (f n)) - ⇑(v n) := by
      filter_upwards [(hf n).coeFn_toLp, hv n] with x h1 h2
      rw [Pi.sub_apply, h1, h2]
    rw [← eLpNorm_congr_ae hae]
    have hle := eLpNorm_sub_rellichStep_le_fractional hs hsR hθ hθ1 (hfR n)
    have hgM' : fractionalSeminormOn θ 2 (ball 0 R) (f n) ≤ ENNReal.ofReal M' := (hgM n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h3 : eLpNorm (fun x => f n x - rellichStep R s (f n) x) 2 μ ≤
        ENNReal.ofReal (C * s ^ θ * M') := by
      refine hle.trans ?_
      have e : ENNReal.ofReal (C * s ^ θ * M') = ENNReal.ofReal (C * s ^ θ) * ENNReal.ofReal M' :=
        ENNReal.ofReal_mul (by positivity)
      rw [e]
      gcongr
      dsimp [C]
      exact le_add_of_nonneg_right zero_le_one
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.toReal_ofReal (by positivity)] at h4
    linarith
  have hnorm : ∀ n, ‖v n‖ ≤ M' + ε := by
    intro n
    have h1 : ‖(hf n).toLp (f n)‖ ≤ M' := by
      rw [Lp.norm_toLp]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hfM n).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
      rwa [ENNReal.toReal_ofReal hM'0] at this
    have h3 := hdist n
    rw [dist_eq_norm] at h3
    have h4 : ‖v n‖ ≤ ‖(hf n).toLp (f n)‖ + ‖(hf n).toLp (f n) - v n‖ := by
      have := norm_sub_norm_le (v n) ((hf n).toLp (f n))
      rw [norm_sub_rev] at this
      linarith
    linarith
  -- the compact set of step functions of norm at most `M' + ε`
  set V := rellichStepSpace (d := d) R s
  set K : Set (Lp ℝ 2 μ) := Subtype.val '' Metric.closedBall (0 : V) (M' + ε)
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_subtype_val
  obtain ⟨t, ht, hKt⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hvK : v n ∈ K := ⟨⟨v n, hvV n⟩, by simpa using hnorm n, rfl⟩
  obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.1 (hKt hvK)
  refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [Metric.mem_ball] at hvy ⊢
  calc dist ((hf n).toLp (f n)) y ≤ dist ((hf n).toLp (f n)) (v n) + dist (v n) y :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdist n) hvy
    _ = ε := by ring

end QSH
