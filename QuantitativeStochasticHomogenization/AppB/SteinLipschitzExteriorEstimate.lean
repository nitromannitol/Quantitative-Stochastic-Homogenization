import QuantitativeStochasticHomogenization.AppB.SteinLipschitzExteriorIntegral
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzPoincare
import QuantitativeStochasticHomogenization.AppD.LiftingSchurTest
import QuantitativeStochasticHomogenization.AppB.FractionalEmbedding

/-!
# Exterior Sobolev estimates

Polynomial reproduction eliminates all derivatives below the selected
order in the kernel estimate. The resulting averaging kernel has two
bounded marginals by the geometric counting lemma. Apply the existing
Schur estimate with constant weights to obtain the Lᵖ estimates.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

theorem smooth_family {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) :
    IsWkp U p k f (fun l => listDerivative l f) := by
  refine ⟨rfl,fun l _ => ?_,fun l i _ => ?_⟩
  · obtain ⟨hs,hc,_⟩ := listDerivative_smooth hf hfc l
    exact (hs.continuous.memLp_of_hasCompactSupport hc).restrict _
  · obtain ⟨hs,_,_⟩ := listDerivative_smooth hf hfc l
    exact hasWeakGradient_of_contDiff (U := U) hs i

private theorem cube_diameter (H : Depth d) {y : Vec d} (_hy : y ∈ H.exterior) :
    PDE.HasEuclideanDiameterLE (H.sampleCube y) (2*d*H.sampleRadius y) := by
  intro x hx z hz
  have h := dist_triangle x (H.sampleCenter y) z
  rw [dist_comm (H.sampleCenter y) z] at h
  have hx' : dist x (H.sampleCenter y) < H.sampleRadius y := hx
  have hz' : dist z (H.sampleCenter y) < H.sampleRadius y := hz
  calc PDE.vecEuclideanNorm (x-z) ≤ d * ‖x-z‖ := euclideanNorm_le_mul_norm _
    _ ≤ 2*d*H.sampleRadius y := by
      rw [← dist_eq_norm]
      nlinarith [mul_le_mul_of_nonneg_left (h.trans (by linarith : dist x (H.sampleCenter y) +
        dist z (H.sampleCenter y) ≤ 2 * H.sampleRadius y)) (show 0 ≤ (d:ℝ) from by positivity)]

theorem exteriorIntegral_sub (H : Depth d) (k : ℕ) {f g : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) {y : Vec d} (hy : y ∈ H.exterior) :
    exteriorIntegral H k (fun x => f x-g x) y = exteriorIntegral H k f y - exteriorIntegral H k g y := by
  have h1 := exteriorIntegral_integrable H k hf hy
  have h2 := exteriorIntegral_integrable H k hg hy
  unfold exteriorIntegral
  simp_rw [sub_mul]
  exact integral_sub h1 h2

theorem polynomial_iteratedFDeriv_zero {P : MvPolynomial (Fin d) ℝ} {j : ℕ}
    (hP : P.totalDegree < j) (y : Vec d) :
    iteratedFDeriv ℝ j (fun x => MvPolynomial.eval x P) y = 0 := by
  apply norm_eq_zero.mp
  refine le_antisymm ((norm_iteratedFDeriv_le_sum_listDerivative (contDiff_eval_mvPolynomial P) j y).trans_eq ?_)
    (norm_nonneg _)
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [listDerivative_eval, listPderiv_zero_of_degree_lt P _ (by simpa using hP)]
  simp

/-- The estimate at each exact order uses only derivatives of that order. -/
theorem exteriorIntegral_deriv_bound_smooth (H : Depth d) (k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ y ∈ H.exterior, ‖iteratedFDeriv ℝ j (exteriorIntegral H k f) y‖ ≤
      C * (H.h y)⁻¹ ^ d * ∫ z in H.sampleCube y,
        ∑ w : Fin j → Fin d, |listDerivative (List.ofFn w) f z| := by
  obtain ⟨C,hC,hb⟩ := exteriorIntegral_deriv_bound H k j
  rcases j with _ | j
  · refine ⟨C,hC,fun {f} hf _ y hy => ?_⟩
    simpa [listDerivative] using hb hf.continuous.locallyIntegrable y hy
  let M := (2:ℝ)^d * d
  have hM : 0 ≤ M := by positivity
  refine ⟨C * M^(j+1),by positivity,fun {f} hf hfc y hy => ?_⟩
  let U := H.sampleCube y
  let b := H.h y
  have hb0 : 0 < b := hy
  have hr : 0 < H.sampleRadius y := H.sampleRadius_pos hy
  have hU : IsOpen U := Metric.isOpen_ball
  have hUb : Bornology.IsBounded U := Metric.isBounded_ball
  have hU0 : 0 < volume U := hU.measure_pos volume ⟨H.sampleCenter y,Metric.mem_ball_self hr⟩
  let g := fun l => listDerivative l f
  have hg := smooth_family hf hfc U 1 (j+1)
  obtain ⟨P,hP,hPi⟩ := exists_polynomial_poincare hU hUb (convex_ball _ _) hU0
    (D := 2*d*H.sampleRadius y) (by positivity) (cube_diameter H hy) (Nat.succ_pos j) hg
  let p := fun x => MvPolynomial.eval x P
  have hp : Continuous p := MvPolynomial.continuous_eval P
  have hE : exteriorIntegral H k (fun x => f x-p x) =ᶠ[𝓝 y]
      fun x => exteriorIntegral H k f x-p x := by
    filter_upwards [H.exterior_open.mem_nhds hy] with x hx
    rw [exteriorIntegral_sub H k hf.continuous.locallyIntegrable hp.locallyIntegrable hx,
      exteriorIntegral_polynomial H P (hP.trans_le hj) x hx]
  have he := (hE.iteratedFDeriv ℝ (j+1)).eq_of_nhds
  rw [fun_iteratedFDeriv_sub_apply (((exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.contDiffAt
    (H.exterior_open.mem_nhds hy)).of_le (by exact_mod_cast le_top))
    ((contDiff_eval_mvPolynomial P).contDiffAt.of_le (by exact_mod_cast le_top)),
    polynomial_iteratedFDeriv_zero hP,sub_zero] at he
  rw [← he]
  have hsub := hb (hf.continuous.sub hp).locallyIntegrable y hy
  have hF : IntegrableOn (fun x => f x-p x) U :=
    memLp_one_iff_integrable.mp (memLp_restrict_of_continuous_of_isBounded (hf.continuous.sub hp) hUb 1)
  have hnorm : ∫ x in U, |f x-p x| ≤ ((2:ℝ)^d * (2*d*H.sampleRadius y))^(j+1) *
      ∫ x in U, ∑ w : Fin (j+1) → Fin d, |g (List.ofFn w) x| := by
    rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hF] at hPi
    unfold derivativeL1Sum at hPi
    have hI (w : Fin (j+1) → Fin d) : Integrable (g (List.ofFn w)) (volume.restrict U) :=
      memLp_one_iff_integrable.mp (hg.memLp _ (by simp))
    have he (w : Fin (j+1) → Fin d) : eLpNorm (g (List.ofFn w)) 1 (volume.restrict U) =
        ENNReal.ofReal (∫ x in U, |g (List.ofFn w) x|) := by
      rw [eLpNorm_one_eq_lintegral_enorm (hI w).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hI w)]
      rfl
    change _ ≤ ENNReal.ofReal ((2^d * (2*d*H.sampleRadius y))^(j+1)) *
      ∑ w : Fin (j+1) → Fin d, eLpNorm (g (List.ofFn w)) 1 (volume.restrict U) at hPi
    simp_rw [he] at hPi
    have hsum : (∫ x in U, ∑ w : Fin (j+1) → Fin d, |g (List.ofFn w) x|) =
        ∑ w : Fin (j+1) → Fin d, ∫ x in U, |g (List.ofFn w) x| :=
      integral_finsetSum _ (fun w _ => (hI w).norm)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)),
      ← hsum, ← ENNReal.ofReal_mul (by positivity)] at hPi
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa only [Real.norm_eq_abs] using hPi
  have hdiam : (2:ℝ)^d * (2*d*H.sampleRadius y) ≤ M*b := by
    dsimp [M,b,Depth.sampleRadius]
    have hL : 0 ≤ (H.L : ℝ) := NNReal.zero_le_coe
    have hden : 0 < 2 * ((H.L : ℝ)+1) := by positivity
    have h := (div_le_iff₀ hden).mpr (show H.h y ≤ (H.h y/2) * (2 * ((H.L:ℝ)+1)) by
      nlinarith [mul_nonneg hb0.le hL])
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^d * (2*d) from by positivity)]
  calc _ ≤ C * b⁻¹ ^ (d+(j+1)) * ∫ z in U, |f z-p z| := hsub
    _ ≤ C * b⁻¹ ^ (d+(j+1)) * ((M*b)^(j+1) * ∫ x in U, ∑ w : Fin (j+1) → Fin d, |g (List.ofFn w) x|) := by
      refine mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hdiam _) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))) (by positivity)
    _ = _ := by
      have hcancel : b⁻¹ ^ (j+1) * b^(j+1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
      have he : C * b⁻¹ ^ (d+(j+1)) * (M*b)^(j+1) = C*M^(j+1)*b⁻¹^d := by
        rw [pow_add, mul_pow]
        calc
          C * (b⁻¹^d * b⁻¹^(j+1)) * (M^(j+1) * b^(j+1)) =
            C*M^(j+1)*b⁻¹^d * (b⁻¹^(j+1)*b^(j+1)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      change C * b⁻¹ ^ (d+(j+1)) * ((M*b)^(j+1) * _) = C*M^(j+1)*b⁻¹^d * _
      rw [← mul_assoc, he]

/-- Positive averaging kernel for the Lᵖ estimates. -/
def cubeKernel (H : Depth d) (y z : Vec d) : ℝ≥0∞ := by
  classical
  exact if y ∈ H.exterior ∧ z ∈ H.sampleCube y then ENNReal.ofReal ((H.h y)⁻¹ ^ d) else 0

theorem cubeKernel_measurable (H : Depth d) : Measurable (Function.uncurry (cubeKernel H)) := by
  have hc : Continuous H.sampleCenter :=
    continuous_id.add ((continuous_const.mul H.lip.continuous).smul continuous_const)
  have hr : Continuous H.sampleRadius := H.lip.continuous.div_const _
  have hS : MeasurableSet {p : Vec d × Vec d | p.1 ∈ H.exterior ∧ p.2 ∈ H.sampleCube p.1} :=
    (H.exterior_open.measurableSet.preimage measurable_fst).inter
      ((isOpen_lt (continuous_snd.dist (hc.comp continuous_fst)) (hr.comp continuous_fst)).measurableSet)
  classical
  let S := {p : Vec d × Vec d | p.1 ∈ H.exterior ∧ p.2 ∈ H.sampleCube p.1}
  have he : Function.uncurry (cubeKernel H) = S.indicator (fun p => ENNReal.ofReal ((H.h p.1)⁻¹ ^ d)) := by
    funext p
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      exact ite_eq_left hp
    · rw [indicator_of_notMem hp]
      exact ite_eq_right hp
  rw [he]
  exact (ENNReal.measurable_ofReal.comp
    ((H.lip.continuous.measurable.comp measurable_fst).inv.pow_const d)).indicator hS

private theorem cubeKernel_col (H : Depth d) (z : Vec d) :
    ∫⁻ y, cubeKernel H y z ≤ ENNReal.ofReal (18^d) := by
  rw [show (fun y => cubeKernel H y z) = (H.incident z).indicator
    (fun y => ENNReal.ofReal ((H.h y)⁻¹^d)) from by
      classical
      funext y
      by_cases hy : y ∈ H.incident z
      · rw [indicator_of_mem hy]; exact ite_eq_left hy
      · rw [indicator_of_notMem hy]; exact ite_eq_right hy,
    lintegral_indicator (H.incident_measurable z)]
  exact H.incident_count z

private theorem cubeKernel_row (H : Depth d) (y : Vec d) : ∫⁻ z, cubeKernel H y z ≤ 1 := by
  classical
  by_cases hy : y ∈ H.exterior
  · have hh : 0 < H.h y := hy
    have hr := H.sampleRadius_pos hy
    have he : (fun z => cubeKernel H y z) =
        (H.sampleCube y).indicator (fun _ => ENNReal.ofReal ((H.h y)⁻¹^d)) := by
      funext z
      by_cases hz : z ∈ H.sampleCube y <;> simp [cubeKernel,hy,hz]
    rw [he,lintegral_indicator (s := H.sampleCube y) Metric.isOpen_ball.measurableSet]
    have hrad : 2*H.sampleRadius y ≤ H.h y := by
      unfold Depth.sampleRadius
      rw [← mul_div_assoc]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have hL : 0 ≤ (H.L : ℝ) := NNReal.zero_le_coe
      nlinarith [mul_nonneg hh.le hL]
    have hbound : (∫⁻ _z in Metric.closedBall (H.sampleCenter y) (H.sampleRadius y),
        ENNReal.ofReal ((H.h y)⁻¹^d)) ≤ 1 := by
      rw [setLIntegral_const, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
        ← measureReal_def, volume_real_metric_closedBall _ hr.le,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      refine (ENNReal.ofReal_le_ofReal (pow_le_one₀ (by positivity) ?_)).trans_eq ENNReal.ofReal_one
      exact (inv_mul_le_iff₀ hh).mpr (by simpa using hrad)
    exact (lintegral_mono_set Metric.ball_subset_closedBall).trans hbound
  · have he : (fun z => cubeKernel H y z) = fun _ => 0 := by
      funext z
      simp [cubeKernel,hy]
    rw [he,lintegral_zero]
    exact zero_le

/-- Unweighted Schur bound for averaging over the sampling cubes. -/
theorem cubeKernel_schur (H : Depth d) {p : ℝ} (hp : 1 < p) {a : Vec d → ℝ≥0∞} (ha : Measurable a) :
    ∫⁻ y, (∫⁻ z, cubeKernel H y z * a z)^p ≤ ENNReal.ofReal (18^d) * ∫⁻ z, a z ^ p := by
  have h := lintegral_schur_le (μ := (volume : Measure (Vec d))) (ν := volume)
    (Real.HolderConjugate.conjExponent hp) (cubeKernel_measurable H) (g := fun _ => 1) (h := fun _ => 1)
    measurable_const measurable_const (Eventually.of_forall fun _ => ⟨one_ne_zero,ENNReal.one_ne_top⟩)
    (A := 1) (B := ENNReal.ofReal (18^d)) (Eventually.of_forall fun y => by simpa using cubeKernel_row H y)
    (Eventually.of_forall fun z => by simpa using cubeKernel_col H z) ha
  simpa only [ENNReal.one_rpow,one_mul] using h

end QSH.SteinLipschitz
