import QuantitativeStochasticHomogenization.AppC.VanishingSobolevPoincare
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup
import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalSetup
import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreenSteps

/-!
# The Poincaré inequality in a boundary layer, for `H¹₀` of a bounded Lipschitz domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix E, proof of Proposition E.3 (AKM.txt 30267–30289): near the lateral boundary the De Giorgi
argument tests the equation with functions that cross `∂U`, and the zero extension of an `H¹₀(U)`
function is controlled in the layer `{dist(·, ∂U) < h}` by its gradient. Filled gap: the book uses
this without proof.

For a bounded Lipschitz domain `U` (Definition B.1) of `ℝ^d`, `d ≥ 1`, there is `C(U)` with
`∫_{U ∩ {dist(·, ∂U) < h}} u² ≤ C h² ∫_U |∇u|²` for `u ∈ H¹₀(U)` and `0 < h ≤ 1`
(`exists_layerPoincare`); `dist` is the distance of the norm of `Vec d`.

The proof uses the exterior density of `U` at its boundary (`hasBoundaryDensity_of_isLipschitzDomain`):

* For `w = 0` on a set `E ⊆ B` with `|E| ≥ θ |B|` and every constant `m`,
  `∫_B w² ≤ (2 + 2/θ) ∫_B (w - m)²` (`setIntegral_sq_le_of_eq_zero_on`); with the Poincaré
  inequality on balls (`PDE.centeredPoincare_sq_on_boundedConvexDomain`) this gives
  `∫_{B_R(x)} ũ² ≤ (2 + 2/θ) (2^d · 2R)² ∫_{B_R(x)} |∇ũ|²` for the zero extension `ũ` of `u` when
  `|B_R(x) \ U| ≥ θ |B_R(x)|` (`setIntegral_indicator_sq_ball_le`).
* If `dist(x, ∂U) < 2h`, then with `a = 2(d + 1)` and `R = (a + 1) h` the ball `B_R(x)` contains
  `B_h(z)` for a point `z ∈ ∂U`, so `|B_R(x) \ U| ≥ c (a + 1)^{-d} |B_R(x)|`.
* Averaging (Tonelli): every point `y` of the layer `L_h = {dist(·, ∂U) < h}` lies in `B_R(x)` for
  all `x ∈ B_h(y) ⊆ L_{2h}`, so
  `|B_h| ∫_{L_h} ũ² ≤ ∫_{L_{2h}} ∫_{B_R(x)} ũ² dx ≤ K h² ∫_{L_{2h}} ∫_{B_R(x)} |∇ũ|² dx
  ≤ K h² |B_R| ∫ |∇ũ|²`.

CORRESPONDENCE: no line of AKM states these lemmas; they are an input of the De Giorgi–Nash–Moser
theory behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- If `w = 0` on `E ⊆ B` with `|E| ≥ θ |B|`, then for every constant `m`,
`∫_B w² ≤ (2 + 2/θ) ∫_B (w - m)²`. -/
theorem setIntegral_sq_le_of_eq_zero_on {B E : Set (Vec d)} (hBt : volume B ≠ ⊤)
    (hEB : E ⊆ B) (hEm : MeasurableSet E) {θ : ℝ} (hθ : 0 < θ)
    (hE : θ * volume.real B ≤ volume.real E) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict B)) (hw0 : ∀ x ∈ E, w x = 0) (m : ℝ) :
    ∫ x in B, w x ^ 2 ≤ (2 + 2 / θ) * ∫ x in B, (w x - m) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
  have hwm : MemLp (fun x => w x - m) 2 (volume.restrict B) := hw.sub (memLp_const m)
  have hI2 : Integrable (fun x => (w x - m) ^ 2) (volume.restrict B) := hwm.integrable_sq
  set I := ∫ x in B, (w x - m) ^ 2 with hIdef
  have hI0 : 0 ≤ I := setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => sq_nonneg _)
  -- `m² |E| ≤ I`
  have hmE : m ^ 2 * volume.real E ≤ I := by
    have h1 : ∫ x in E, (w x - m) ^ 2 = m ^ 2 * volume.real E := by
      rw [setIntegral_congr_fun hEm (g := fun _ => m ^ 2) fun x hx => by
        simp only [hw0 x hx, zero_sub, neg_sq]]
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact setIntegral_mono_set hI2 (ae_of_all _ fun x => sq_nonneg _)
      (Eventually.of_forall hEB)
  have hmB : m ^ 2 * volume.real B ≤ I / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith [sq_nonneg m]
  -- `w² ≤ 2 (w - m)² + 2 m²`
  have hpt : ∀ x, w x ^ 2 ≤ 2 * (w x - m) ^ 2 + 2 * m ^ 2 := fun x => by
    nlinarith [sq_nonneg (w x - 2 * m)]
  have hmono : ∫ x in B, w x ^ 2 ≤ ∫ x in B, (2 * (w x - m) ^ 2 + 2 * m ^ 2) :=
    integral_mono hw.integrable_sq ((hI2.const_mul 2).add (integrable_const _)) hpt
  rw [integral_add (hI2.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hmono
  have : 2 / θ * I = 2 * (I / θ) := by ring
  nlinarith

/-- **The Poincaré inequality on a ball with a large exterior part**, for the zero extension of
`u ∈ H¹₀(U)`: if `θ |B_R(x)| ≤ |B_R(x) \ U|`, then
`∫_{B_R(x)} ũ² ≤ (2 + 2/θ) (2^d · 2R)² ∫_{B_R(x)} |∇ũ|²`. -/
theorem setIntegral_indicator_sq_ball_le {U : Set (Vec d)} (hUo : IsOpen U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H01 U u g) (x : Vec d) {R : ℝ} (hR : 0 < R)
    {θ : ℝ} (hθ : 0 < θ) (hθB : θ * volume.real (ball x R) ≤ volume.real (ball x R \ U)) :
    ∫ y in ball x R, U.indicator u y ^ 2 ≤
      (2 + 2 / θ) * ((2 : ℝ) ^ d * (2 * R)) ^ 2 *
        ∫ y in ball x R, euclideanSq (U.indicator g y) := by
  set B := ball x R with hBdef
  have hBe : B = PDE.euclideanBall x R := ball_eq_euclideanBall x hR
  have hconv : PDE.IsOpenBoundedConvexDomain B := by
    rw [hBe]
    exact PDE.isOpenBoundedConvexDomain_euclideanBall x hR
  have hBt : volume B ≠ ⊤ := by
    rw [hBe]
    exact PDE.volume_euclideanBall_ne_top x hR.le
  have hne : B.Nonempty := by
    rw [hBe]
    exact PDE.euclideanBall_nonempty x hR
  have hdiam : PDE.HasEuclideanDiameterLE B (2 * R) := by
    rw [hBe]
    exact PDE.hasEuclideanDiameterLE_euclideanBall x hR
  set w : PDE.H1Function B := (hu.toH10Function.zeroExtendToH1 isOpen_univ hUo
    (subset_univ U)).restrict hconv.isOpen (subset_univ B) with hwdef
  have hwf : w.toFun = U.indicator u := rfl
  have hwg : w.grad = U.indicator g := rfl
  have hP := PDE.centeredPoincare_sq_on_boundedConvexDomain hconv hdiam (by positivity) hne w
  have hEm : MeasurableSet (B \ U) := hconv.isOpen.measurableSet.diff hUo.measurableSet
  have hw0 : ∀ y ∈ B \ U, w.toFun y = 0 := fun y hy => by
    rw [hwf]
    exact indicator_of_notMem hy.2 _
  have hvan := setIntegral_sq_le_of_eq_zero_on hBt sdiff_subset hEm hθ hθB w.memL2 hw0
    (PDE.integralAverage B w)
  have hθ0 : 0 ≤ 2 + 2 / θ := by positivity
  calc ∫ y in B, U.indicator u y ^ 2
      ≤ (2 + 2 / θ) * ∫ y in B, (w y - PDE.integralAverage B w) ^ 2 := hvan
    _ ≤ (2 + 2 / θ) * (((2 : ℝ) ^ d * (2 * R)) ^ 2 * ∫ y in B, PDE.vecNormSq (w.grad y)) :=
        mul_le_mul_of_nonneg_left hP hθ0
    _ = (2 + 2 / θ) * ((2 : ℝ) ^ d * (2 * R)) ^ 2 *
          ∫ y in B, euclideanSq (U.indicator g y) := by
        rw [hwg, mul_assoc]
        rfl

/-- The supremum norm of `Vec d` is at most the Euclidean norm. -/
private theorem norm_le_euclideanNorm_layer (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h := sq_apply_le_vecNormSq v i
  exact h

/-- `|x - y| = |y - x|` for the Euclidean norm. -/
private theorem euclideanNorm_sub_comm_layer (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [← neg_sub, show euclideanNorm (-(y - x)) = euclideanNorm (y - x) from
    PDE.vecEuclideanNorm_neg _]

/-- The triangle inequality for the Euclidean norm. -/
private theorem euclideanNorm_sub_le_layer (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have h := PDE.vecEuclideanNorm_add_le (x - y) (y - z)
  rw [sub_add_sub_cancel] at h
  exact h

/-- **The layer Poincaré inequality.** For a bounded Lipschitz domain `U ⊆ ℝ^d`, `d ≥ 1`, there are
`C < ∞` and `h₀ > 0` with `∫_{U ∩ {dist(·, ∂U) < h}} u² ≤ C h² ∫_U |∇u|²` for every
`u ∈ H¹₀(U)` and `0 < h ≤ h₀`. -/
theorem exists_layerPoincare (hd : 1 ≤ d) {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∫ x in U ∩ {x | Metric.infDist x (frontier U) < h}, u x ^ 2 ≤
          C * h ^ 2 * ∫ x in U, euclideanSq (g x) := by
  obtain ⟨c, hc, -, hdens⟩ := hasBoundaryDensity_of_isLipschitzDomain hU hUb 1
  have hUo : IsOpen U := hU.1
  -- the frontier is nonempty
  have hfr : (frontier U).Nonempty := by
    have : Nontrivial (Vec d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    refine nonempty_frontier_iff.2 ⟨hU.2.1.nonempty, fun h => ?_⟩
    rw [h] at hUb
    exact NormedSpace.unbounded_univ ℝ (Vec d) hUb
  set a : ℝ := 2 * ((d : ℝ) + 1) with hadef
  have ha : 0 < a := by positivity
  set θ : ℝ := c / (a + 1) ^ d with hθdef
  have hθ : 0 < θ := by positivity
  set K : ℝ := (2 + 2 / θ) * ((2 : ℝ) ^ d * (2 * (a + 1))) ^ 2 with hKdef
  have hK : 0 < K := by positivity
  refine ⟨K * (a + 1) ^ d, 1, by positivity, one_pos, fun u g hu h hh hh1 => ?_⟩
  set R : ℝ := (a + 1) * h with hRdef
  have hR : 0 < R := by positivity
  have hhR : h ≤ R := by rw [hRdef]; nlinarith
  set ũ := U.indicator u with hũ
  set G : Vec d → ℝ := fun y => euclideanSq (U.indicator g y) with hGdef
  set L₁ := {x : Vec d | Metric.infDist x (frontier U) < h} with hL₁
  set L₂ := {x : Vec d | Metric.infDist x (frontier U) < 2 * h} with hL₂
  have hcont : Continuous fun x : Vec d => Metric.infDist x (frontier U) :=
    Metric.continuous_infDist_pt _
  have hL₁m : MeasurableSet L₁ := measurableSet_lt hcont.measurable measurable_const
  have hL₂m : MeasurableSet L₂ := measurableSet_lt hcont.measurable measurable_const
  -- the per-ball estimate
  have hball : ∀ x ∈ L₂, ∫ y in ball x R, ũ y ^ 2 ≤ K * h ^ 2 * ∫ y in ball x R, G y := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hfr).1 hx
    have hxz' : euclideanNorm (x - z) < a * h := by
      have h1 := WhiteNoise.euclideanNorm_le_succ_mul_norm (x - z)
      rw [← dist_eq_norm] at h1
      rw [hadef]
      nlinarith
    have hsub : ball z h ⊆ ball x R := fun y hy => by
      have hy' : euclideanNorm (y - z) < h := hy
      show euclideanNorm (y - x) < R
      have := euclideanNorm_sub_le_layer y z x
      rw [euclideanNorm_sub_comm_layer z x] at this
      rw [hRdef]
      nlinarith
    have hzd := (hdens z hz h hh hh1).2
    have hvolx : volume.real (ball x R) = (a + 1) ^ d * volume.real (ball z h) := by
      rw [volume_real_ball_eq_pow_mul x hR, volume_real_ball_eq_pow_mul z hh, hRdef, mul_pow,
        mul_assoc]
    have hθB : θ * volume.real (ball x R) ≤ volume.real (ball x R \ U) := by
      rw [hvolx, hθdef, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      refine hzd.trans (measureReal_mono (sdiff_subset_sdiff_left hsub) ?_)
      exact ne_top_of_le_ne_top (volume_ball_ne_top' x R) (measure_mono sdiff_subset)
    have hb := setIntegral_indicator_sq_ball_le hUo hu x hR hθ hθB
    calc ∫ y in ball x R, ũ y ^ 2 ≤ _ := hb
      _ = K * h ^ 2 * ∫ y in ball x R, G y := by
        rw [hKdef, hRdef]
        ring
  -- integrability on balls and measurability
  have hFint : ∀ x, IntegrableOn (fun y => ũ y ^ 2) (ball x R) := fun x =>
    (hu.h1_ball_indicator hUo hUb x R).1.integrable_sq
  have hGint : ∀ x, IntegrableOn G (ball x R) := fun x =>
    integrable_euclideanSq_of_memLp (hu.h1_ball_indicator hUo hUb x R).2.1
  set Fe : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (ũ y ^ 2) with hFe
  set Ge : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (G y) with hGe
  have hũm : AEStronglyMeasurable ũ volume :=
    (aestronglyMeasurable_indicator_iff hUo.measurableSet).2 hu.1.aestronglyMeasurable
  have hFem : AEMeasurable Fe volume := (hũm.aemeasurable.pow_const 2).ennreal_ofReal
  have hgim : AEStronglyMeasurable (U.indicator g) volume :=
    (aestronglyMeasurable_indicator_iff hUo.measurableSet).2 hu.2.1.aestronglyMeasurable
  have hsq : Continuous (euclideanSq : Vec d → ℝ) := by
    unfold euclideanSq dot
    fun_prop
  have hGem : AEMeasurable Ge volume :=
    (hsq.measurable.comp_aemeasurable hgim.aemeasurable).ennreal_ofReal
  -- the per-ball estimate, for lower integrals
  have hballe : ∀ x ∈ L₂, ∫⁻ y in ball x R, Fe y ≤
      ENNReal.ofReal (K * h ^ 2) * ∫⁻ y in ball x R, Ge y := by
    intro x hx
    rw [← ofReal_integral_eq_lintegral_ofReal (hFint x) (ae_of_all _ fun y => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hGint x)
        (ae_of_all _ fun y => PDE.vecNormSq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hball x hx)
  -- the sets of the averaging argument
  set T : Set (Vec d × Vec d) := {p | euclideanNorm (p.2 - p.1) < R} with hT
  set S : Set (Vec d × Vec d) := Prod.fst ⁻¹' L₂ ∩ T with hS
  have hcn : Continuous fun p : Vec d × Vec d => euclideanNorm (p.2 - p.1) :=
    euclideanNorm_continuous.comp (continuous_snd.sub continuous_fst)
  have hTm : MeasurableSet T := measurableSet_lt hcn.measurable measurable_const
  have hSm : MeasurableSet S := (hL₂m.preimage measurable_fst).inter hTm
  -- every point of `L₁` is covered by the balls `B_R(x)`, `x ∈ B_h(y) ⊆ L₂`
  have hstep1 : ∀ y, L₁.indicator Fe y * volume (ball (0 : Vec d) h) ≤
      ∫⁻ x, S.indicator (fun p => Fe p.2) (x, y) := by
    intro y
    by_cases hy : y ∈ L₁
    · rw [indicator_of_mem hy]
      have hpre : ∀ x, S.indicator (fun p => Fe p.2) (x, y) =
          ((fun x => (x, y)) ⁻¹' S).indicator (fun _ => Fe y) x := fun x => by
        by_cases hx : (x, y) ∈ S
        · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (fun x => (x, y)) ⁻¹' S from hx)]
        · rw [indicator_of_notMem hx,
            indicator_of_notMem (show x ∉ (fun x => (x, y)) ⁻¹' S from hx)]
      simp_rw [hpre]
      rw [lintegral_indicator_const (hSm.preimage measurable_prodMk_right),
        ← volume_ball_eq_zero_center y h]
      refine mul_le_mul' le_rfl (measure_mono fun x hx => ?_)
      have hx' : euclideanNorm (x - y) < h := hx
      have hy' : Metric.infDist y (frontier U) < h := hy
      refine ⟨?_, ?_⟩
      · show Metric.infDist x (frontier U) < 2 * h
        have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier U)
        have h2 : dist x y ≤ euclideanNorm (x - y) := by
          rw [dist_eq_norm]
          exact norm_le_euclideanNorm_layer _
        linarith
      · show euclideanNorm (y - x) < R
        rw [← euclideanNorm_sub_comm_layer]
        linarith
    · rw [indicator_of_notMem hy, zero_mul]
      exact zero_le
  have hstep2 : ∫⁻ y, ∫⁻ x, S.indicator (fun p => Fe p.2) (x, y) =
      ∫⁻ x, L₂.indicator (fun x => ∫⁻ y in ball x R, Fe y) x := by
    rw [← lintegral_lintegral_swap (show AEMeasurable
      (Function.uncurry fun x y => S.indicator (fun p => Fe p.2) (x, y)) (volume.prod volume)
      from hFem.comp_snd.indicator hSm)]
    congr 1
    ext x
    by_cases hx : x ∈ L₂
    · rw [indicator_of_mem hx, ← lintegral_indicator (measurableSet_ball x R)]
      congr 1
      ext y
      by_cases hy : y ∈ ball x R
      · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ S from ⟨hx, hy⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (show (x, y) ∉ S from fun h => hy h.2)]
    · rw [indicator_of_notMem hx]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      exact indicator_of_notMem (show (x, y) ∉ S from fun h => hx h.1) _
  have hstep3 : ∫⁻ x, L₂.indicator (fun x => ∫⁻ y in ball x R, Fe y) x ≤
      ENNReal.ofReal (K * h ^ 2) * ∫⁻ x, ∫⁻ y, T.indicator (fun p => Ge p.2) (x, y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ L₂
    · rw [indicator_of_mem hx]
      refine (hballe x hx).trans (le_of_eq ?_)
      rw [← lintegral_indicator (measurableSet_ball x R)]
      rfl
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hstep4 : ∫⁻ x, ∫⁻ y, T.indicator (fun p => Ge p.2) (x, y) =
      volume (ball (0 : Vec d) R) * ∫⁻ y, Ge y := by
    rw [lintegral_lintegral_swap (show AEMeasurable
      (Function.uncurry fun x y => T.indicator (fun p => Ge p.2) (x, y)) (volume.prod volume)
      from hGem.comp_snd.indicator hTm),
      ← lintegral_const_mul' _ _ (volume_ball_ne_top' 0 R)]
    congr 1
    ext y
    have hpre : ∀ x, T.indicator (fun p => Ge p.2) (x, y) =
        (ball y R).indicator (fun _ => Ge y) x := fun x => by
      by_cases hx : x ∈ ball y R
      · have hT' : (x, y) ∈ T := by
          show euclideanNorm (y - x) < R
          rw [← euclideanNorm_sub_comm_layer]
          exact hx
        rw [indicator_of_mem hx, indicator_of_mem hT']
      · have hT' : (x, y) ∉ T := fun h => hx (by
          show euclideanNorm (x - y) < R
          rw [euclideanNorm_sub_comm_layer]
          exact h)
        rw [indicator_of_notMem hx, indicator_of_notMem hT']
    simp_rw [hpre]
    rw [lintegral_indicator_const (measurableSet_ball y R), volume_ball_eq_zero_center, mul_comm]
  -- cancel `|B_h|`
  have hBh0 : volume (ball (0 : Vec d) h) ≠ 0 := (volume_ball_pos 0 hh).ne'
  have hBht : volume (ball (0 : Vec d) h) ≠ ⊤ := volume_ball_ne_top' 0 h
  have hBR : volume (ball (0 : Vec d) R) =
      ENNReal.ofReal ((a + 1) ^ d) * volume (ball (0 : Vec d) h) := by
    rw [hRdef]
    exact volume_ball_zero_mul (by positivity) h
  have hmain : ∫⁻ y in L₁, Fe y ≤
      ENNReal.ofReal (K * h ^ 2) * ENNReal.ofReal ((a + 1) ^ d) * ∫⁻ y, Ge y := by
    have h1 : (∫⁻ y in L₁, Fe y) * volume (ball (0 : Vec d) h) ≤
        (ENNReal.ofReal (K * h ^ 2) * ENNReal.ofReal ((a + 1) ^ d) * ∫⁻ y, Ge y) *
          volume (ball (0 : Vec d) h) := by
      calc (∫⁻ y in L₁, Fe y) * volume (ball (0 : Vec d) h)
          = ∫⁻ y, L₁.indicator Fe y * volume (ball (0 : Vec d) h) := by
            rw [lintegral_mul_const' _ _ hBht, lintegral_indicator hL₁m]
        _ ≤ ∫⁻ y, ∫⁻ x, S.indicator (fun p => Fe p.2) (x, y) := lintegral_mono hstep1
        _ ≤ ENNReal.ofReal (K * h ^ 2) * ∫⁻ x, ∫⁻ y, T.indicator (fun p => Ge p.2) (x, y) := by
            rw [hstep2]
            exact hstep3
        _ = _ := by
            rw [hstep4, hBR]
            ring
    exact (ENNReal.mul_le_mul_iff_left hBh0 hBht).1 h1
  -- back to Bochner integrals
  have hGU : ∫⁻ y, Ge y = ENNReal.ofReal (∫ x in U, euclideanSq (g x)) := by
    have hpt : Ge = U.indicator fun y => ENNReal.ofReal (euclideanSq (g y)) := by
      ext y
      by_cases hy : y ∈ U
      · simp only [hGe, hGdef, indicator_of_mem hy]
      · simp only [hGe, hGdef, indicator_of_notMem hy]
        simp [euclideanSq, dot]
    rw [hpt, lintegral_indicator hUo.measurableSet,
      ofReal_integral_eq_lintegral_ofReal (integrable_euclideanSq_of_memLp hu.2.1)
        (ae_of_all _ fun y => PDE.vecNormSq_nonneg _)]
  have hUL : MeasurableSet (U ∩ L₁) := hUo.measurableSet.inter hL₁m
  have hum : AEStronglyMeasurable (fun x => u x ^ 2) (volume.restrict (U ∩ L₁)) :=
    (hu.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hum]
  have hle : ∫⁻ x in U ∩ L₁, ENNReal.ofReal (u x ^ 2) ≤
      ENNReal.ofReal (K * h ^ 2) * ENNReal.ofReal ((a + 1) ^ d) *
        ENNReal.ofReal (∫ x in U, euclideanSq (g x)) := by
    rw [← hGU]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hUL fun x hx => ?_))
      ((lintegral_mono_set inter_subset_right).trans hmain)
    simp only [hFe, hũ, indicator_of_mem hx.1]
  have hI0 : 0 ≤ ∫ x in U, euclideanSq (g x) :=
    setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun y => PDE.vecNormSq_nonneg _)
  refine (ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hI0]
  ring

end QSH
