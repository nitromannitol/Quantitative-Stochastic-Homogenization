import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import PDEFoundation.FunctionalInequalities.SobolevSharpOneProof

/-!
# The Poincaré inequality in `H¹₀(V)` with the constant `C(d) |V|^{1/d}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, proof of Lemma C.2 (lines 28714-28717 of the text), used again in the proof of (C.18)
of Lemma C.8: "by the Poincaré inequality and (C.5), `‖φ²u‖_{H̲¹(V)} ⩽ C ‖∇(φ²u)‖_{L̲²(V)}`".
With the normalized norm (0.26) this is, for `w ∈ H¹₀(V)` and every set `V` of finite positive
measure, `|V|^{-1/d} ‖w‖_{L̲²(V)} ⩽ C(d) ∑_i ‖∂_i w‖_{L̲²(V)}`.

This file is a fill: the book uses the inequality without proof. The proof: for a smooth `ψ`
supported in `V`, the sharp Sobolev inequality for `p = 1` (`PDE.SobolevSharpOneProof.result`,
every `d ≥ 1`) applied to `ψ²` gives `‖ψ²‖_{L^{d/(d-1)}} ⩽ c_d ‖2 ψ ∇ψ‖_{L¹} ⩽ 2 c_d ‖ψ‖_{L²}
‖∇ψ‖_{L²}`; Hölder's inequality on `V` gives
`‖ψ‖_{L²}² = ‖ψ²‖_{L¹(V)} ⩽ |V|^{1/d} ‖ψ²‖_{L^{d/(d-1)}}`; dividing,
`‖ψ‖_{L²(V)} ⩽ 2 c_d |V|^{1/d} ‖∇ψ‖_{L²(V)}`. The inequality passes to `H¹₀(V)` along the smooth
approximants carried by `PDE.H10Function`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The constant `2 c_d = 2 (d |B₁|^{1/d})⁻¹` of the Poincaré inequality in `H¹₀(V)`. -/
def h10VolumePoincareConstant (d : ℕ) : ℝ :=
  2 * ((d : ℝ) * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal ^ ((1 : ℝ) / d))⁻¹

theorem h10VolumePoincareConstant_nonneg (d : ℕ) : 0 ≤ h10VolumePoincareConstant d := by
  unfold h10VolumePoincareConstant
  positivity

/-- The exponent identity of Hölder's inequality on `V`: `1 - 1/(d/(d-1)) = 1/d`. -/
private theorem one_sub_inv_sobolevOneExponent (hd : 1 ≤ d) :
    1 / (1 : ℝ≥0∞).toReal - 1 / ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)).toReal = 1 / (d : ℝ) := by
  rcases Nat.eq_or_lt_of_le hd with h | h
  · subst h
    simp
  · have hd1 : (1 : ℝ) < d := by exact_mod_cast h
    have e : ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)).toReal = (d : ℝ) / ((d : ℝ) - 1) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le (by exact_mod_cast hd) (by simp)]
      simp
    rw [e, ENNReal.toReal_one, div_one, one_div_div]
    have h1 : (d : ℝ) ≠ 0 := by linarith
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring

private theorem one_le_sobolevOneExponent (hd : 1 ≤ d) :
    (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1) := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [ENNReal.le_div_iff_mul_le (Or.inr hd0) (Or.inr (by simp)), one_mul]
  exact tsub_le_self

/-- **The Poincaré inequality for smooth functions supported in `V`** (fill):
`‖ψ‖_{L²(V)} ⩽ 2 c_d |V|^{1/d} ∑_i ‖∂_i ψ‖_{L²(V)}`. -/
theorem eLpNorm_two_le_volume_rpow_mul_of_tsupport_subset (hd : 1 ≤ d) {V : Set (Vec d)}
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V) :
    eLpNorm ψ 2 (volume.restrict V) ≤
      ENNReal.ofReal (h10VolumePoincareConstant d) * volume V ^ ((1 : ℝ) / d) *
        ∑ i : Fin d, eLpNorm (fun x => fderiv ℝ ψ x (PDE.basisVec i)) 2 (volume.restrict V) := by
  set q : ℝ≥0∞ := (d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1) with hq
  set c : ℝ := ((d : ℝ) * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal ^ ((1 : ℝ) / d))⁻¹
    with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set G : Vec d → Vec d := fun x i => fderiv ℝ ψ x (PDE.basisVec i) with hG
  set N : Vec d → ℝ := fun x => PDE.vecEuclideanNorm (G x) with hN
  have hψcont : Continuous ψ := hψ.continuous
  have hGi : ∀ i : Fin d, Continuous fun x => G x i := fun i =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : Continuous G := continuous_pi hGi
  have hNc : Continuous N := by
    simp only [hN, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (hGi i).mul (hGi i))
  have hψs : Function.support ψ ⊆ V := (subset_tsupport _).trans hψV
  have hGs : ∀ i : Fin d, Function.support (fun x => G x i) ⊆ V := by
    intro i x hx
    refine hψV (support_fderiv_subset (𝕜 := ℝ) (f := ψ) ?_)
    intro h
    apply hx
    simp [hG, h]
  -- the sharp Sobolev inequality for `ψ²`
  have hP : ContDiff ℝ 1 (fun x => ψ x * ψ x) := (hψ.mul hψ).of_le (by simp)
  have hPc : HasCompactSupport (fun x => ψ x * ψ x) := hψc.mul_left
  set W := PDE.W1pFunction.ofContDiff isOpen_univ hP hPc 1 with hW
  have hSob := PDE.SobolevSharpOneProof.result d hd W
  have hWgrad : ∀ x, PDE.vecEuclideanNorm (W.grad x) = 2 * (|ψ x| * N x) := by
    intro x
    have e : W.grad x = (2 * ψ x) • G x := by
      funext i
      have hψd : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
      change fderiv ℝ (fun y => ψ y * ψ y) x (PDE.basisVec i) = _
      rw [fderiv_fun_mul hψd hψd]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Pi.smul_apply, hG]
      ring
    rw [e, PDE.vecEuclideanNorm_smul, abs_mul, abs_two, mul_assoc]
  -- Hölder: `‖|ψ| N‖_{L¹} ⩽ ‖ψ‖_{L²} ‖N‖_{L²}`
  have hHol : eLpNorm (fun x => |ψ x| * N x) 1 volume ≤
      eLpNorm ψ 2 volume * eLpNorm N 2 volume := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
      (μ := volume) (fun a b : ℝ => |a| * b) 1
      ((continuous_abs.comp continuous_fst).mul continuous_snd)
      hψcont.aestronglyMeasurable hNc.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [one_mul, nnnorm_mul, Real.nnnorm_abs])
    simpa using h
  have hW1 : eLpNorm (fun x => PDE.vecEuclideanNorm (W.grad x)) 1 volume ≤
      2 * (eLpNorm ψ 2 volume * eLpNorm N 2 volume) := by
    simp_rw [hWgrad]
    rw [show (fun x => 2 * (|ψ x| * N x)) = (2 : ℝ) • fun x => |ψ x| * N x from rfl,
      eLpNorm_const_smul]
    simp only [Real.enorm_eq_ofReal_abs, abs_two, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hHol 2
  -- `‖ψ‖_{L²}² = ‖ψ²‖_{L¹(V)}`
  have hsq : eLpNorm ψ 2 volume ^ (2 : ℝ) = eLpNorm (fun x => ψ x * ψ x) 1 volume := by
    have h := eLpNorm_norm_rpow ψ hψcont.aestronglyMeasurable (p := 1) (μ := volume)
      (show (0 : ℝ) < 2 by norm_num)
    rw [one_mul, ENNReal.ofReal_ofNat] at h
    rw [← h]
    refine eLpNorm_congr_norm_ae ((hψcont.norm.rpow_const fun _ => Or.inr (by norm_num)
      ).aestronglyMeasurable) (hψcont.mul hψcont).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, sq_abs, ← sq, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  have hPs : Function.support (fun x => ψ x * ψ x) ⊆ V := fun x hx =>
    hψs (left_ne_zero_of_mul hx)
  have hPm : AEStronglyMeasurable (fun x => ψ x * ψ x) volume :=
    (hψcont.mul hψcont).aestronglyMeasurable
  have hHolV : eLpNorm (fun x => ψ x * ψ x) 1 volume ≤
      eLpNorm (fun x => ψ x * ψ x) q volume * volume V ^ ((1 : ℝ) / d) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hPm hPs]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (one_le_sobolevOneExponent hd)
      hPm.restrict).trans ?_
    rw [one_sub_inv_sobolevOneExponent hd, Measure.restrict_apply_univ]
    exact mul_le_mul_left (eLpNorm_restrict_le _ _ _ _) _
  -- combine and divide by `‖ψ‖_{L²}`
  set X := eLpNorm ψ 2 volume with hX
  set Y := eLpNorm N 2 volume with hY
  have hXt : X ≠ ⊤ := (hψcont.memLp_of_hasCompactSupport hψc).eLpNorm_ne_top
  have hmain : X * X ≤ X * (ENNReal.ofReal (h10VolumePoincareConstant d) *
      volume V ^ ((1 : ℝ) / d) * Y) := by
    have e1 : X * X = X ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
    rw [e1, hsq]
    refine hHolV.trans ?_
    refine (mul_le_mul_left (hSob.trans (mul_le_mul_right hW1 _)) _).trans (le_of_eq ?_)
    have e2 : ENNReal.ofReal (h10VolumePoincareConstant d) = 2 * ENNReal.ofReal c := by
      rw [h10VolumePoincareConstant, ← hc, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [e2]
    change ENNReal.ofReal c * (2 * (X * Y)) * volume V ^ ((1 : ℝ) / d) = _
    ring
  have hXY : X ≤ ENNReal.ofReal (h10VolumePoincareConstant d) * volume V ^ ((1 : ℝ) / d) * Y := by
    by_cases hX0 : X = 0
    · rw [hX0]
      exact zero_le
    exact (ENNReal.mul_le_mul_iff_right hX0 hXt).mp hmain
  -- `‖N‖_{L²} ⩽ ∑_i ‖∂_i ψ‖_{L²}`
  have hYsum : Y ≤ ∑ i : Fin d, eLpNorm (fun x => G x i) 2 volume := by
    have hfs : (fun x => ∑ i : Fin d, |G x i|) = ∑ i : Fin d, fun x => |G x i| := by
      funext x
      simp [Finset.sum_apply]
    calc Y ≤ eLpNorm (fun x => ∑ i : Fin d, |G x i|) 2 volume := by
          refine eLpNorm_mono_real hNc.aestronglyMeasurable fun x => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
          exact PDE.vecEuclideanNorm_le_sum_abs _
      _ ≤ ∑ i : Fin d, eLpNorm (fun x => |G x i|) 2 volume := by
          rw [hfs]
          exact eLpNorm_sum_le (by norm_num)
      _ = ∑ i : Fin d, eLpNorm (fun x => G x i) 2 volume := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact eLpNorm_congr_norm_ae (hGi i).abs.aestronglyMeasurable
            (hGi i).aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  rw [eLpNorm_restrict_eq_of_support_subset hψcont.aestronglyMeasurable hψs]
  refine hXY.trans (mul_le_mul_right (hYsum.trans (le_of_eq ?_)) _)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (eLpNorm_restrict_eq_of_support_subset (hGi i).aestronglyMeasurable (hGs i)).symm

/-- **The Poincaré inequality in `H¹₀(V)`** (fill; the Poincaré step of the proof of Lemma C.2,
used for (C.18) of Lemma C.8): for `V` of finite positive measure and `w ∈ H¹₀(V)`,
`|V|^{-1/d} ‖w‖_{L̲²(V)} ⩽ C(d) ∑_i ‖∂_i w‖_{L̲²(V)}`. -/
theorem h10_volume_poincare (hd : 1 ≤ d) {V : Set (Vec d)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) (v : PDE.H10Function V) :
    (volume V).toReal ^ (-(1 : ℝ) / d) * (PDE.eLpMeanNormOn V 2 v.toH1Function.toFun).toReal ≤
      h10VolumePoincareConstant d *
        ∑ i : Fin d, (PDE.eLpMeanNormOn V 2 (fun x => v.toH1Function.grad x i)).toReal := by
  set A : ℝ≥0∞ := ENNReal.ofReal (h10VolumePoincareConstant d) * volume V ^ ((1 : ℝ) / d)
    with hA
  have hAt : A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt)
  -- the raw inequality, from the smooth approximants
  have hraw : eLpNorm v.toH1Function.toFun 2 (volume.restrict V) ≤
      A * ∑ i : Fin d, eLpNorm (fun x => v.toH1Function.grad x i) 2 (volume.restrict V) := by
    have hl : Tendsto (fun n => eLpNorm (v.approx n) 2 (volume.restrict V)) atTop
        (𝓝 (eLpNorm v.toH1Function.toFun 2 (volume.restrict V))) :=
      PDE.tendsto_eLpNorm_of_tendsto_sub (by norm_num)
        (fun n => (v.approx_smooth n).continuous.aestronglyMeasurable)
        v.toH1Function.memL2.aestronglyMeasurable v.toH1Function.memL2.eLpNorm_ne_top
        v.tendsto_approx
    have hr : Tendsto (fun n => A * ∑ i : Fin d,
        eLpNorm (fun x => fderiv ℝ (v.approx n) x (PDE.basisVec i)) 2 (volume.restrict V))
        atTop (𝓝 (A * ∑ i : Fin d,
          eLpNorm (fun x => v.toH1Function.grad x i) 2 (volume.restrict V))) := by
      refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun i _ => ?_) (Or.inr hAt)
      exact PDE.tendsto_eLpNorm_of_tendsto_sub (by norm_num)
        (fun n => (((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable)
        (v.toH1Function.gradMemL2 i).aestronglyMeasurable
        (v.toH1Function.gradMemL2 i).eLpNorm_ne_top (v.tendsto_approx_grad i)
    exact le_of_tendsto_of_tendsto' hl hr fun n =>
      eLpNorm_two_le_volume_rpow_mul_of_tsupport_subset hd (v.approx_smooth n)
        (v.approx_hasCompactSupport n) (v.approx_support_subset n)
  -- normalized norms
  set k : ℝ≥0∞ := (volume V)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal with hk
  have hkt : k ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hV0)
  have hmean : ∀ f : Vec d → ℝ, PDE.eLpMeanNormOn V 2 f = k * eLpNorm f 2 (volume.restrict V) :=
    fun f => PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hVt.lt_top 2 f
  have hit : ∀ i : Fin d, PDE.eLpMeanNormOn V 2 (fun x => v.toH1Function.grad x i) ≠ ⊤ :=
    fun i => by
      rw [hmean]
      exact ENNReal.mul_ne_top hkt (v.toH1Function.gradMemL2 i).eLpNorm_ne_top
  have hE : PDE.eLpMeanNormOn V 2 v.toH1Function.toFun ≤
      A * ∑ i : Fin d, PDE.eLpMeanNormOn V 2 (fun x => v.toH1Function.grad x i) := by
    simp_rw [hmean]
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_right hraw k
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt
    (ENNReal.sum_ne_top.mpr fun i _ => hit i)) hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => hit i, hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (h10VolumePoincareConstant_nonneg d), ← ENNReal.toReal_rpow] at hR
  have hVpos : 0 < (volume V).toReal := ENNReal.toReal_pos hV0 hVt
  have hcancel : (volume V).toReal ^ (-(1 : ℝ) / d) * (volume V).toReal ^ ((1 : ℝ) / d) = 1 := by
    rw [← Real.rpow_add hVpos, neg_div, neg_add_cancel, Real.rpow_zero]
  calc (volume V).toReal ^ (-(1 : ℝ) / d) * (PDE.eLpMeanNormOn V 2 v.toH1Function.toFun).toReal
      ≤ (volume V).toReal ^ (-(1 : ℝ) / d) * (h10VolumePoincareConstant d *
          (volume V).toReal ^ ((1 : ℝ) / d) * ∑ i : Fin d,
            (PDE.eLpMeanNormOn V 2 (fun x => v.toH1Function.grad x i)).toReal) :=
        mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hVpos.le _)
    _ = h10VolumePoincareConstant d * ∑ i : Fin d,
          (PDE.eLpMeanNormOn V 2 (fun x => v.toH1Function.grad x i)).toReal := by
        rw [show ∀ a b c e : ℝ, a * (b * c * e) = b * (a * c) * e by intros; ring, hcancel,
          mul_one]

end QSH
