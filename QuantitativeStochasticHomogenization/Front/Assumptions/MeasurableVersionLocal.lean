import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion

/-!
# Locality of the measurable version of the coefficient field

Library lemma (no book step). On the ball `B_R(z)` the measurable version
`coefficientVersion a y` depends on `a` only through `F(B_{R+1}(z))`: the mollification at `y`
uses `a` on the ball of radius `1/(n+1)` around `y`. A continuous gate in `y` keeps the
mollifications whose kernel lies in `B_{R+1}(z)`; for `y ∈ B_R(z)` it is eventually `1`, so the
`liminf` of the gated mollifications is `coefficientVersion a y` there.

The gate and its lemmas are private copies of those of `ballGate` in
`Ch04/Sec04/LocalCoefficientRepresentative.lean`, which `Front` does not import.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem continuous_euclideanNorm_mv : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp (by show Continuous fun x : Vec d => ∑ i, x i * x i; fun_prop)

private theorem measurableSet_ball_mv (z : Vec d) (T : ℝ) : MeasurableSet (ball z T) :=
  (isOpen_lt (continuous_euclideanNorm_mv.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

private theorem euclideanNorm_sub_le_sub_add_mv (x y z : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm (x - z) + euclideanNorm (z - y) := by
  have h (v : Vec d) : euclideanNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold euclideanNorm euclideanSq dot
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq]
  rw [h, h, h, ← sub_add_sub_cancel x z y, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem euclideanNorm_le_mul_norm_mv (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  have hsum : euclideanSq v ≤ d * ‖v‖ ^ 2 := by
    show ∑ i, v i * v i ≤ _
    calc ∑ i, v i * v i ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          calc v i * v i = |v i| ^ 2 := by rw [sq_abs, sq]
            _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) 2
      _ = d * ‖v‖ ^ 2 := by simp
  refine (Real.sqrt_le_sqrt hsum).trans ((Real.sqrt_le_left (by positivity)).2 ?_)
  have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith
  calc (d : ℝ) * ‖v‖ ^ 2 ≤ (d : ℝ) ^ 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = ((d : ℝ) * ‖v‖) ^ 2 := by ring

/-- The gate keeping the mollifications whose kernel lies in `B_T(z)`. -/
private def ballGateMv (z : Vec d) (T : ℝ) (n : ℕ) (x : Vec d) : ℝ :=
  max 0 (min 1 ((T - euclideanNorm (x - z) - d * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1)))

private theorem continuous_ballGateMv (z : Vec d) (T : ℝ) (n : ℕ) :
    Continuous (ballGateMv z T n) :=
  continuous_const.max (continuous_const.min
    (((continuous_const.sub (continuous_euclideanNorm_mv.comp
      (continuous_id.sub continuous_const))).sub continuous_const).mul continuous_const))

private theorem closedBall_subset_ball_of_ballGateMv_ne_zero {z : Vec d} {T : ℝ} {n : ℕ}
    {x : Vec d} (hx : ballGateMv z T n x ≠ 0) :
    Metric.closedBall x (1 / ((n : ℝ) + 1)) ⊆ ball z T := by
  have hpos : 0 < T - euclideanNorm (x - z) - d * (1 / ((n : ℝ) + 1)) := by
    by_contra hle
    push Not at hle
    apply hx
    have : (T - euclideanNorm (x - z) - d * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
    simp only [ballGateMv]
    exact max_eq_left (min_le_of_right_le this)
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  show euclideanNorm (y - z) < T
  have h1 := euclideanNorm_sub_le_sub_add_mv y z x
  have h2 := euclideanNorm_le_mul_norm_mv (y - x)
  have h3 : (d : ℝ) * ‖y - x‖ ≤ d * (1 / ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg d)
  linarith

private theorem ballGateMv_eventually_eq_one {z : Vec d} {T : ℝ} {x : Vec d}
    (hx : x ∈ ball z T) : ∀ᶠ n : ℕ in atTop, ballGateMv z T n x = 1 := by
  have hx' : 0 < T - euclideanNorm (x - z) := sub_pos.2 hx
  set δ := T - euclideanNorm (x - z)
  have hlim : Tendsto (fun n : ℕ => (δ - d * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1)) atTop
      atTop := by
    have h1 : Tendsto (fun n : ℕ => δ * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hx'
    refine (tendsto_atTop_add_const_right _ (-(d : ℝ)) h1).congr fun n => ?_
    field_simp
    ring
  filter_upwards [hlim.eventually_ge_atTop 1] with n hn
  simp only [ballGateMv]
  rw [min_eq_left (by simpa [δ] using hn)]
  norm_num

private theorem tsupport_mollifierTest_subset (x : Vec d) (n : ℕ) :
    tsupport (mollifierTest n x).toFun ⊆ Metric.closedBall x (1 / ((n : ℝ) + 1)) := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  have h : x - y ∈ Function.support ((mollifierBump d n).normed volume) := hy
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
  exact h.le

private theorem measurable_testIntegral_localSigma_mv {U : Set (Vec d)}
    (u : SmoothCompactTest d) (hu : tsupport u.toFun ⊆ U) (i j : Fin d) :
    @Measurable (CoefficientField d Λ) ℝ (localSigma U) _ fun a => testIntegral a u i j := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le ⟨u, hu⟩ (le_iSup_of_le i (le_iSup_of_le j le_rfl))

/-- The gated mollified entry `gₙ(y) (φₙ ∗ a_{ij})(y)`. -/
private def gatedMollifiedEntry (z : Vec d) (T : ℝ) (i j : Fin d) (n : ℕ) (x : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  ballGateMv z T n x * mollifiedEntry n i j a x

private theorem measurable_gatedMollifiedEntry (z : Vec d) (T : ℝ) (i j : Fin d) (n : ℕ)
    (x : Vec d) : @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z T)) _
      (gatedMollifiedEntry z T i j n x) := by
  by_cases hx : ballGateMv z T n x = 0
  · have : gatedMollifiedEntry (Λ := Λ) z T i j n x = fun _ => 0 := by
      funext a; simp [gatedMollifiedEntry, hx]
    rw [this]
    exact @measurable_const _ _ _ (localSigma (ball z T)) _
  · have : gatedMollifiedEntry (Λ := Λ) z T i j n x =
        fun a => ballGateMv z T n x * testIntegral a (mollifierTest n x) i j := by
      funext a; simp only [gatedMollifiedEntry, mollifiedEntry_eq_testIntegral]
    rw [this]
    exact (measurable_testIntegral_localSigma_mv (mollifierTest n x)
      ((tsupport_mollifierTest_subset x n).trans
        (closedBall_subset_ball_of_ballGateMv_ne_zero hx)) i j).const_mul _

/-- Library lemma (no book step): locality of the measurable version, used for the
`F(B)`-measurability of the cube integrals in Step 2 of Lemma 9.10 (AKM 22704-22790, erratum
L910-S2). Entrywise: `(a, y) ↦ 1_{B_R(z)}(y) coefficientVersionEntry i j a y` is
`F(B_{R+1}(z)) ⊗ Borel`-measurable. -/
theorem measurable_coefficientVersionEntry_local (z : Vec d) (R : ℝ) (i j : Fin d) :
    @Measurable (CoefficientField d Λ × Vec d) ℝ
      ((localSigma (ball z (R + 1))).prod inferInstance) _
      (fun p => (ball z R).indicator (fun y => coefficientVersionEntry i j p.1 y) p.2) := by
  let m : MeasurableSpace (CoefficientField d Λ) := localSigma (ball z (R + 1))
  have hn : ∀ n, @Measurable (Vec d × CoefficientField d Λ) ℝ
      (@Prod.instMeasurableSpace _ _ _ m) _
      (Function.uncurry (gatedMollifiedEntry z (R + 1) i j n)) := fun n =>
    measurable_uncurry_of_continuous_of_measurable (m := m)
      (fun a => (continuous_ballGateMv z (R + 1) n).mul (continuous_mollifiedEntry n i j a))
      (fun x => measurable_gatedMollifiedEntry z (R + 1) i j n x)
  have hlim := (Measurable.liminf (mδ := @Prod.instMeasurableSpace _ _ _ m) hn).comp
    (@measurable_swap (CoefficientField d Λ) (Vec d) m _)
  have hset : @MeasurableSet (CoefficientField d Λ × Vec d) (m.prod inferInstance)
      (Prod.snd ⁻¹' ball z R) :=
    (@measurable_snd _ _ m _) (measurableSet_ball_mv z R)
  have key : (fun p : CoefficientField d Λ × Vec d =>
      (ball z R).indicator (fun y => coefficientVersionEntry i j p.1 y) p.2) =
      (Prod.snd ⁻¹' ball z R).indicator (fun p : CoefficientField d Λ × Vec d =>
        liminf (fun n => Function.uncurry (gatedMollifiedEntry z (R + 1) i j n) p.swap)
          atTop) := by
    funext p
    by_cases hp : p.2 ∈ ball z R
    · have hp' : p.2 ∈ ball z (R + 1) := by
        have h0 : euclideanNorm (p.2 - z) < R := hp
        show euclideanNorm (p.2 - z) < R + 1
        linarith
      rw [Set.indicator_of_mem hp,
        Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' ball z R from hp)]
      refine (Filter.liminf_congr ?_).symm
      filter_upwards [ballGateMv_eventually_eq_one hp'] with n hn
      simp [gatedMollifiedEntry, hn, Function.uncurry]
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' ball z R from hp)]
  rw [key]
  exact hlim.indicator hset

/-- Library lemma (no book step): locality of the measurable version, used for the
`F(B)`-measurability of the cube integrals in Step 2 of Lemma 9.10 (AKM 22704-22790, erratum
L910-S2): `(a, y) ↦ 1_{B_R(z)}(y) coefficientVersion a y` is
`F(B_{R+1}(z)) ⊗ Borel`-measurable. -/
theorem measurable_coefficientVersion_local (z : Vec d) (R : ℝ) :
    @Measurable (CoefficientField d Λ × Vec d) (Mat d)
      ((localSigma (ball z (R + 1))).prod inferInstance) _
      (fun p => (ball z R).indicator (fun y => coefficientVersion p.1 y) p.2) := by
  let m : MeasurableSpace (CoefficientField d Λ × Vec d) :=
    (localSigma (ball z (R + 1))).prod inferInstance
  refine (@measurable_pi_iff _ _ _ m _ _).mpr fun i =>
    (@measurable_pi_iff _ _ _ m _ _).mpr fun j => ?_
  have key : (fun p : CoefficientField d Λ × Vec d =>
      (ball z R).indicator (fun y => coefficientVersion p.1 y) p.2 i j) =
      fun p => (ball z R).indicator (fun y => coefficientVersionEntry i j p.1 y) p.2 := by
    funext p
    by_cases hp : p.2 ∈ ball z R
    · simp [Set.indicator_of_mem hp, coefficientVersion]
    · simp [Set.indicator_of_notMem hp]
  rw [key]
  exact measurable_coefficientVersionEntry_local z R i j

end QSH
