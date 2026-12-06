import QuantitativeStochasticHomogenization.AppC.ReverseHolderRatio

/-!
# The covering argument for the reverse Hölder inequality with a dual-norm term

The covering argument of `reverseHolder_half_of_eighth`, for a function `f` vanishing outside a
measurable set `U` and for a second term `D y ρ` (the normalized dual norm of `H` on
`B_ρ(y) ∩ U` in Corollary C.9) which is not a mean norm of a function. The balls `B_{r/16}(x_j)`
cover `B_{r/2}(z) ∩ U`, with centres `x_j ∈ U`, so that the hypothesis on `D` is only needed
for balls centred in `U`: `D y (r/2) ≤ M D z r` for `B_{r/2}(y) ⊆ B_r(z)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **From the balls `B_{ρ/8}(y) ⊆ B_ρ(y)` to the balls `B_{r/2}(z) ⊆ B_r(z)`, with a second term
`D`.** If `f = 0` outside `U`, `‖f‖_{L̲²(B_{ρ/8}(y))} ≤ K (‖f‖_{L̲^q(B_ρ(y))} + D y ρ)` for the
balls `B_ρ(y) ⊆ B_R` centred in `U`, and `D y (r/2) ≤ M D z r` for `y ∈ U` and
`B_{r/2}(y) ⊆ B_r(z) ⊆ B_R` (with `2^d ≤ M`), then
`‖f‖_{L̲²(B_{r/2}(z))} ≤ 10^d M K (‖f‖_{L̲^q(B_r(z))} + D z r)` for every ball `B_r(z) ⊆ B_R`. -/
theorem reverseHolder_half_of_eighth_dual {R K q M : ℝ} (hK : 0 ≤ K) (hq : 1 ≤ q)
    (hM : 2 ^ d ≤ M) {U : Set (Vec d)} (hUm : MeasurableSet U) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) (hf0 : ∀ x, x ∉ U → f x = 0)
    (D : Vec d → ℝ → ℝ≥0∞)
    (h8 : ∀ y ∈ U, ∀ ρ : ℝ, 0 < ρ → ball y ρ ⊆ ball 0 R →
      PDE.eLpMeanNormOn (ball y (ρ / 8)) 2 f ≤ ENNReal.ofReal K *
        (PDE.eLpMeanNormOn (ball y ρ) (ENNReal.ofReal q) f + D y ρ))
    (hD : ∀ (z j : Vec d) (r : ℝ), 0 < r → j ∈ U → ball j (r / 2) ⊆ ball z r →
      ball z r ⊆ ball 0 R → D j (r / 2) ≤ ENNReal.ofReal M * D z r) :
    ∀ (z : Vec d) (r : ℝ), 0 < r → ball z r ⊆ ball 0 R →
      PDE.eLpMeanNormOn (ball z (r / 2)) 2 f ≤ ENNReal.ofReal (10 ^ d * M * K) *
        (PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) f + D z r) := by
  intro z r hr hzR
  have hr2 : 0 < r / 2 := by linarith
  have hr16 : 0 < r / 16 := by linarith
  have hr80 : 0 < r / 80 := by linarith
  set A := PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) f + D z r with hAdef
  -- the Vitali covering
  obtain ⟨J, hJc, hJd, hJcov⟩ := lemma_C_5 (ι := (ball z (r / 2) ∩ U : Set (Vec d))) (fun x => x.1)
    (fun _ => r / 80) (r / 80) (fun _ => le_rfl)
  have hcov : ball z (r / 2) ∩ U ⊆ ⋃ j ∈ J, ball j.1 (r / 16) := by
    intro x hx
    have h := hJcov (mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self_of_pos x hr80⟩)
    rwa [show 5 * (r / 80) = r / 16 by ring] at h
  have hsubj : ∀ j : (ball z (r / 2) ∩ U : Set (Vec d)), ball j.1 (r / 2) ⊆ ball z r := by
    intro j y hy
    have hj : euclideanNorm (j.1 - z) < r / 2 := j.2.1
    have hy' : euclideanNorm (y - j.1) < r / 2 := hy
    change euclideanNorm (y - z) < r
    have := euclideanNorm_sub_le_add y j.1 z
    linarith
  have hsub80 : ∀ j : (ball z (r / 2) ∩ U : Set (Vec d)), ball j.1 (r / 80) ⊆ ball z r := fun j =>
    (ball_subset_ball_of_norm (by
      have hj : euclideanNorm (j.1 - z) < r / 2 := j.2.1
      have : euclideanNorm (j.1 - j.1) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      linarith)).trans (hsubj j)
  -- the bound on each covering ball
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hbound : ∀ j : (ball z (r / 2) ∩ U : Set (Vec d)),
      PDE.eLpMeanNormOn (ball j.1 (r / 16)) 2 f ≤ ENNReal.ofReal (M * K) * A := by
    intro j
    have hjU : j.1 ∈ U := j.2.2
    have h := h8 j.1 hjU (r / 2) hr2 ((hsubj j).trans hzR)
    rw [show r / 2 / 8 = r / 16 by ring] at h
    refine h.trans ?_
    have hf' := eLpMeanNormOn_half_ball_le hr (hsubj j) hq1 f
    have hD' := hD z j.1 r hr hjU (hsubj j) hzR
    have hMge : ENNReal.ofReal (2 ^ d) ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hM
    calc ENNReal.ofReal K * (PDE.eLpMeanNormOn (ball j.1 (r / 2)) (ENNReal.ofReal q) f +
          D j.1 (r / 2))
        ≤ ENNReal.ofReal K * (ENNReal.ofReal M *
            PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) f + ENNReal.ofReal M * D z r) := by
          gcongr
          exact hf'.trans (by gcongr)
      _ = ENNReal.ofReal (M * K) * A := by
          rw [ENNReal.ofReal_mul hM0, hAdef]
          ring
  -- summation
  have hJcount : Countable J := hJc.to_subtype
  have hfm : ∀ V : Set (Vec d), AEStronglyMeasurable f (volume.restrict V) := fun V =>
    hf.restrict
  have hvol16 : ∀ j : (ball z (r / 2) ∩ U : Set (Vec d)), volume (ball j.1 (r / 16)) =
      ENNReal.ofReal (5 ^ d) * volume (ball j.1 (r / 80)) := by
    intro j
    rw [show r / 16 = 5 * (r / 80) by ring, volume_ball_mul j.1 (by norm_num) hr80]
  set T := ENNReal.ofReal (M * K) * A with hTdef
  have hSU : ∫⁻ x in ball z (r / 2), ‖f x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x in ball z (r / 2) ∩ U, ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_inter_add_sdiff (fun x => ‖f x‖ₑ ^ (2 : ℝ)) (ball z (r / 2)) hUm,
      setLIntegral_eq_zero ((isOpen_ball z _).measurableSet.diff hUm) (fun x hx => ?_), add_zero]
    show ‖f x‖ₑ ^ (2 : ℝ) = 0
    rw [hf0 x hx.2]
    simp
  have hint : ∫⁻ x in ball z (r / 2), ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) * volume (ball z r) := by
    calc ∫⁻ x in ball z (r / 2), ‖f x‖ₑ ^ (2 : ℝ)
        = ∫⁻ x in ball z (r / 2) ∩ U, ‖f x‖ₑ ^ (2 : ℝ) := hSU
      _ ≤ ∫⁻ x in ⋃ j : J, ball j.1.1 (r / 16), ‖f x‖ₑ ^ (2 : ℝ) := by
          refine lintegral_mono_set ?_
          intro x hx
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcov hx)
          exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
      _ ≤ ∑' j : J, ∫⁻ x in ball j.1.1 (r / 16), ‖f x‖ₑ ^ (2 : ℝ) :=
          lintegral_iUnion_le _ _
      _ = ∑' j : J, volume (ball j.1.1 (r / 16)) *
            PDE.eLpMeanNormOn (ball j.1.1 (r / 16)) 2 f ^ (2 : ℝ) := by
          refine tsum_congr fun j => ?_
          exact lintegral_ball_eq_volume_mul j.1.1 hr16 (hfm _)
      _ ≤ ∑' j : J, volume (ball j.1.1 (r / 16)) * T ^ (2 : ℝ) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          gcongr
          exact hbound j.1
      _ = ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) * ∑' j : J, volume (ball j.1.1 (r / 80)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [hvol16 j.1]
          ring
      _ = ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) * volume (⋃ j ∈ J, ball j.1 (r / 80)) := by
          rw [measure_biUnion hJc hJd fun j _ => (isOpen_ball_vitali j.1 (r / 80)).measurableSet]
      _ ≤ ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) * volume (ball z r) := by
          gcongr
          exact iUnion₂_subset fun j _ => hsub80 j
  -- the normalized norm on `B_{r/2}(z)`
  have hvol2 : volume (ball z r) = ENNReal.ofReal (2 ^ d) * volume (ball z (r / 2)) := by
    rw [show r = 2 * (r / 2) by ring, volume_ball_mul z (by norm_num : (0 : ℝ) < 2) hr2,
      show 2 * (r / 2) / 2 = r / 2 by ring]
  have hsq : PDE.eLpMeanNormOn (ball z (r / 2)) 2 f ^ (2 : ℝ) ≤
      (ENNReal.ofReal (10 ^ d * M * K) * A) ^ (2 : ℝ) := by
    have e := lintegral_ball_eq_volume_mul z hr2 (hfm (ball z (r / 2)))
    have hB0 := volume_ball_ne_zero' z hr2
    have hBt := volume_ball_ne_top' z (r / 2)
    have h1 : PDE.eLpMeanNormOn (ball z (r / 2)) 2 f ^ (2 : ℝ) ≤
        ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) * ENNReal.ofReal (2 ^ d) := by
      have h0 : volume (ball z (r / 2)) * PDE.eLpMeanNormOn (ball z (r / 2)) 2 f ^ (2 : ℝ) ≤
          volume (ball z (r / 2)) * (ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) *
            ENNReal.ofReal (2 ^ d)) := by
        calc volume (ball z (r / 2)) * PDE.eLpMeanNormOn (ball z (r / 2)) 2 f ^ (2 : ℝ)
            = ∫⁻ x in ball z (r / 2), ‖f x‖ₑ ^ (2 : ℝ) := e.symm
          _ ≤ ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) * volume (ball z r) := hint
          _ = volume (ball z (r / 2)) * (ENNReal.ofReal (5 ^ d) * T ^ (2 : ℝ) *
              ENNReal.ofReal (2 ^ d)) := by
            rw [hvol2]
            ring
      exact (ENNReal.mul_le_mul_iff_right hB0 hBt).mp h0
    refine h1.trans ?_
    rw [hTdef, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have hMK0 : 0 ≤ M * K := mul_nonneg hM0 hK
    have hK2 : ENNReal.ofReal (5 ^ d) * ENNReal.ofReal (M * K) ^ (2 : ℝ) *
        ENNReal.ofReal (2 ^ d) ≤ ENNReal.ofReal (10 ^ d * M * K) ^ (2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hMK0 (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by have := hMK0; positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, Real.rpow_two]
      have h10 : (10 : ℝ) ^ d = 5 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
      have h10' : (1 : ℝ) ≤ 10 ^ d := one_le_pow₀ (by norm_num)
      have hMK : 0 ≤ (M * K) ^ 2 := sq_nonneg _
      calc (5 : ℝ) ^ d * (M * K) ^ 2 * 2 ^ d = 10 ^ d * (M * K) ^ 2 := by rw [h10]; ring
        _ ≤ 10 ^ d * 10 ^ d * (M * K) ^ 2 := by
          have h10'' : (0 : ℝ) ≤ 10 ^ d := by positivity
          nlinarith [mul_nonneg (sub_nonneg.2 h10') (mul_nonneg h10'' hMK)]
        _ = (10 ^ d * M * K) ^ 2 := by ring
    calc ENNReal.ofReal (5 ^ d) * (ENNReal.ofReal (M * K) ^ (2 : ℝ) * A ^ (2 : ℝ)) *
          ENNReal.ofReal (2 ^ d)
        = ENNReal.ofReal (5 ^ d) * ENNReal.ofReal (M * K) ^ (2 : ℝ) *
            ENNReal.ofReal (2 ^ d) * A ^ (2 : ℝ) := by ring
      _ ≤ ENNReal.ofReal (10 ^ d * M * K) ^ (2 : ℝ) * A ^ (2 : ℝ) := by gcongr
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq

end QSH
