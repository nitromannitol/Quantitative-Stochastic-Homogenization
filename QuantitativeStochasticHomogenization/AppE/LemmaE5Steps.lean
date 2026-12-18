import QuantitativeStochasticHomogenization.AppE.LemmaE4
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolevSmooth
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import EllipticRegularity.Parabolic.NashLower.Restrict
import EllipticRegularity.Parabolic.WeakSlice.Ramp
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.AppE.ReverseHolderImprovement

/-!
# Steps of the proof of Lemma E.5

Armstrong–Kuusi–Mourrat, Appendix E, proof of Lemma E.5 (pp. 503–504).

* The Sobolev inequality used in the Hölder–Sobolev step, with the exponent
  `2_* = 2d/(d-2)` for `d > 2` and `2_* = 4` otherwise, for `H¹₀` functions on a ball `B_R`:
  `(∫_{B_R} |v|^{2_*})^{2/2_*} ≤ C R^κ ∫_{B_R} |∇v|²` (`κ = 2 - d + 2d/2_*`).
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E5

variable {d : ℕ}

/-! ### The exponent `2_*` -/

/-- The exponent `2_*` of the proof of Lemma E.5: `2d/(d-2)` for `d > 2`, `4` otherwise. -/
def sobExp (d : ℕ) : ℝ := if d ≤ 2 then 4 else 2 * d / ((d : ℝ) - 2)

/-- The power `2 - d + 2d/2_*` of the radius in the Sobolev inequality on `B_R` with `2_*`. -/
def sobPow (d : ℕ) : ℝ := if d = 1 then 3 / 2 else if d = 2 then 1 else 0

private theorem sobExp_gt_two (d : ℕ) : 2 < sobExp d := by
  unfold sobExp
  split_ifs with h
  · norm_num
  · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    rw [lt_div_iff₀ (by linarith)]
    linarith

private theorem sobExp_pos (d : ℕ) : 0 < sobExp d := lt_trans two_pos (sobExp_gt_two d)

private theorem sobPow_nonneg (d : ℕ) : 0 ≤ sobPow d := by
  unfold sobPow; split_ifs <;> norm_num

/-! ### Elementary facts on test functions -/

private theorem norm_fderiv_sq_le (φ : Vec d → ℝ) (x : Vec d) :
    ‖fderiv ℝ φ x‖ ^ 2 ≤ d * euclideanSq (gradient φ x) := by
  have h1 := PDE.norm_clm_le_sum_basisVec (fderiv ℝ φ x)
  have h2 : (∑ i : Fin d, ‖fderiv ℝ φ x (PDE.basisVec i)‖) ^ 2 ≤
      d * ∑ i : Fin d, ‖fderiv ℝ φ x (PDE.basisVec i)‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i : Fin d => ‖fderiv ℝ φ x (PDE.basisVec i)‖)
    simpa using this
  have h3 : ∑ i : Fin d, ‖fderiv ℝ φ x (PDE.basisVec i)‖ ^ 2 = euclideanSq (gradient φ x) := by
    show _ = ∑ i, gradient φ x i * gradient φ x i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  calc ‖fderiv ℝ φ x‖ ^ 2 ≤ (∑ i, ‖fderiv ℝ φ x (PDE.basisVec i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by rw [← h3]; exact h2

/-- A squared coordinate is at most the squared Euclidean norm. Used by Lemma E.7. -/
theorem sq_apply_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)
  simpa [sq, euclideanSq, dot] using this

private theorem ball_subset_cube {R : ℝ} : ball (0 : Vec d) R ⊆ cube 0 (2 * R) := by
  intro x hx i
  simp only [ball, Set.mem_ofPred_eq, sub_zero] at hx
  have h := Real.abs_le_sqrt (sq_apply_le_euclideanSq x i)
  simp only [Pi.zero_apply, sub_zero]
  have : euclideanNorm x = Real.sqrt (euclideanSq x) := rfl
  linarith

/-- `eLpNorm` of a continuous compactly supported function as a Bochner integral. -/
private theorem eLpNorm_eq_integral {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : Continuous f) (hc : HasCompactSupport f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p) ^ (1 / p)) := by
  rw [(hf.memLp_of_hasCompactSupport hc).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, one_div]

/-- Cauchy–Schwarz, squared. -/
private theorem integral_mul_sq_le {f g : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0) (by rw [h2]; exact hf)
    (by rw [h2]; exact hg)
  have e : ∀ F : Vec d → ℝ, (∫ x, F x ^ (2 : ℝ)) = ∫ x, F x ^ 2 := fun F => by
    simp_rw [Real.rpow_two]
  rw [e, e] at h
  have hA : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hI : 0 ≤ ∫ x, f x * g x := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc (∫ x, f x * g x) ^ 2 ≤ (Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hI h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

section Test

variable {φ : Vec d → ℝ}

/-- For a test function, `∫ ‖D(φ²)‖ ≤ 2 (∫ φ²)^{1/2} (d ∫ |∇φ|²)^{1/2}`, squared. -/
private theorem integral_norm_fderiv_sq_sq_le (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖) ^ 2 ≤
      4 * (∫ x, φ x ^ 2) * (d * ∫ x, euclideanSq (gradient φ x)) := by
  have hd1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdiff : ∀ x, DifferentiableAt ℝ φ x := fun x =>
    (hd1.differentiable one_ne_zero) x
  have hD : ∀ x, fderiv ℝ (fun y => φ y * φ y) x = φ x • fderiv ℝ φ x + φ x • fderiv ℝ φ x :=
    fun x => ((hdiff x).hasFDerivAt.mul (hdiff x).hasFDerivAt).fderiv
  have hpt : ∀ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖ ≤ 2 * (|φ x| * ‖fderiv ℝ φ x‖) := by
    intro x
    rw [hD x]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith
  have hφc : Continuous φ := hd1.continuous
  have hDc : Continuous (fderiv ℝ φ) := hd1.continuous_fderiv one_ne_zero
  have hDcs : HasCompactSupport (fderiv ℝ φ) := (HasCompactSupport.fderiv (𝕜 := ℝ) hc)
  have hm1 : MemLp (fun x => |φ x|) 2 volume :=
    (hφc.abs).memLp_of_hasCompactSupport hc.abs
  have hm2 : MemLp (fun x => ‖fderiv ℝ φ x‖) 2 volume :=
    hDc.norm.memLp_of_hasCompactSupport hDcs.norm
  have hCS := integral_mul_sq_le (fun x => abs_nonneg (φ x)) (fun x => norm_nonneg (fderiv ℝ φ x))
    hm1 hm2
  have hint1 : Integrable fun x => ‖fderiv ℝ (fun y => φ y * φ y) x‖ := by
    have hw : ContDiff ℝ 1 (fun y => φ y * φ y) := hd1.mul hd1
    exact (hw.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.fderiv (𝕜 := ℝ) (hc.mul_left)).norm
  have hint2 : Integrable fun x => |φ x| * ‖fderiv ℝ φ x‖ :=
    (hφc.abs.mul hDc.norm).integrable_of_hasCompactSupport (hc.abs.mul_right)
  have hle : ∫ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖ ≤ 2 * ∫ x, |φ x| * ‖fderiv ℝ φ x‖ := by
    rw [← integral_const_mul]
    exact integral_mono hint1 (hint2.const_mul 2) hpt
  have h0 : 0 ≤ ∫ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖ := integral_nonneg fun x => norm_nonneg _
  have hsq : ∀ x, |φ x| ^ 2 = φ x ^ 2 := fun x => sq_abs _
  simp only [hsq] at hCS
  have hG : ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ≤ d * ∫ x, euclideanSq (gradient φ x) := by
    rw [← integral_const_mul]
    refine integral_mono (hm2.integrable_sq) ?_ (norm_fderiv_sq_le φ)
    have hgc : Continuous fun x => euclideanSq (gradient φ x) := by
      have : Continuous (gradient φ) := by
        refine continuous_pi fun i => ?_
        exact (hDc.clm_apply continuous_const)
      exact EnergyE4.continuous_euclideanSq'.comp this
    refine (hgc.integrable_of_hasCompactSupport ?_).const_mul _
    refine HasCompactSupport.intro hc.isCompact fun x hx => ?_
    have : gradient φ x = 0 := EnergyE4.gradient_eq_zero_of_notMem_tsupport' hx
    simp [this, euclideanSq, dot]
  have hA : 0 ≤ ∫ x, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  calc (∫ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖) ^ 2
      ≤ (2 * ∫ x, |φ x| * ‖fderiv ℝ φ x‖) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = 4 * (∫ x, |φ x| * ‖fderiv ℝ φ x‖) ^ 2 := by ring
    _ ≤ 4 * ((∫ x, φ x ^ 2) * ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by gcongr
    _ ≤ 4 * ((∫ x, φ x ^ 2) * (d * ∫ x, euclideanSq (gradient φ x))) := by gcongr
    _ = _ := by ring

end Test

/-! ### Sobolev's inequality for test functions -/

private theorem hasCompactSupport_pow {φ : Vec d → ℝ} (hc : HasCompactSupport φ) (n : ℕ) (hn : n ≠ 0) :
    HasCompactSupport fun x => φ x ^ n :=
  HasCompactSupport.intro hc fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_pow hn]

private theorem integrable_gradSq {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable fun x => euclideanSq (gradient φ x) := by
  have hd1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hgc : Continuous fun x => euclideanSq (gradient φ x) :=
    EnergyE4.continuous_euclideanSq'.comp
      (continuous_pi fun i => (hd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  refine hgc.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact fun x hx => ?_)
  have : gradient φ x = 0 := EnergyE4.gradient_eq_zero_of_notMem_tsupport' hx
  simp [this, euclideanSq, dot]

/-- The square of a `rpow` with exponent `1/s`. -/
private theorem rpow_one_div_sq {X s : ℝ} (hX : 0 ≤ X) :
    (X ^ (1 / s)) ^ 2 = X ^ (2 / s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  congr 1
  push_cast
  ring

/-- Sobolev, `d ≥ 3`, test functions: `(∫ |φ|^{2_*})^{2/2_*} ≤ C ∫ |∇φ|²`. -/
private theorem sobolev_test_ge3 (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x, |φ x| ^ sobExp d) ^ (2 / sobExp d) ≤ C * ∫ x, euclideanSq (gradient φ x) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : sobExp d = 2 * d / ((d : ℝ) - 2) := by
    simp [sobExp, show ¬ d ≤ 2 by omega]
  have hs0 := sobExp_pos d
  set K := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Vec d)) (2 : ℝ≥0)
  refine ⟨(K : ℝ) ^ 2 * d, by positivity, fun φ hφ hc => ?_⟩
  have hd1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hfin : Module.finrank ℝ (Vec d) = d := Module.finrank_fin_fun ℝ
  obtain ⟨p', hp'def⟩ : ∃ p' : ℝ≥0, (p' : ℝ) = sobExp d := ⟨⟨sobExp d, hs0.le⟩, rfl⟩
  have hp' : (p' : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (Module.finrank ℝ (Vec d) : ℝ)⁻¹ := by
    rw [hp'def, hfin, hs]
    have : (d : ℝ) - 2 ≠ 0 := by linarith
    have : (d : ℝ) ≠ 0 := by linarith
    push_cast
    field_simp
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := volume) hd1 hc (p := 2) (p' := p')
    (by norm_num) (by rw [hfin]; omega) (by simpa using hp')
  have e1 : (p' : ℝ≥0∞) = ENNReal.ofReal (sobExp d) := by
    rw [← hp'def, ENNReal.ofReal_coe_nnreal]
  have e2 : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e1, e2, eLpNorm_eq_integral hd1.continuous hc hs0,
    eLpNorm_eq_integral (hd1.continuous_fderiv one_ne_zero)
      (HasCompactSupport.fderiv (𝕜 := ℝ) hc) two_pos,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [Real.norm_eq_abs] at h
  have hA : 0 ≤ ∫ x, |φ x| ^ sobExp d := integral_nonneg fun x => by positivity
  have hB : 0 ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ (2 : ℝ) := integral_nonneg fun x => by positivity
  have hB' : ∫ x, ‖fderiv ℝ φ x‖ ^ (2 : ℝ) ≤ d * ∫ x, euclideanSq (gradient φ x) := by
    rw [← integral_const_mul]
    refine integral_mono ?_ ((integrable_gradSq hφ hc).const_mul _) fun x => ?_
    · simp_rw [Real.rpow_two]
      exact ((hd1.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (HasCompactSupport.fderiv (𝕜 := ℝ) hc) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx])
    · rw [Real.rpow_two]; exact norm_fderiv_sq_le φ x
  calc (∫ x, |φ x| ^ sobExp d) ^ (2 / sobExp d)
      = ((∫ x, |φ x| ^ sobExp d) ^ (1 / sobExp d)) ^ 2 := (rpow_one_div_sq hA).symm
    _ ≤ (K * (∫ x, ‖fderiv ℝ φ x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = K ^ 2 * ∫ x, ‖fderiv ℝ φ x‖ ^ (2 : ℝ) := by
        rw [mul_pow, rpow_one_div_sq hB, div_self two_ne_zero, Real.rpow_one]
    _ ≤ K ^ 2 * (d * ∫ x, euclideanSq (gradient φ x)) := by gcongr
    _ = _ := by ring

/-- For a test function `φ`, `w = φ²` satisfies `‖w‖_{L²} ≤ K ‖Dw‖_{L¹}` when `d = 2`. -/
private theorem sobolev_test_two (hd : d = 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, φ x ^ 4 ≤ C * (∫ x, φ x ^ 2) * ∫ x, euclideanSq (gradient φ x) := by
  set K := eLpNormLESNormFDerivOneConst (volume : Measure (Vec d)) (2 : ℝ≥0)
  refine ⟨(K : ℝ) ^ 2 * 4 * d, by positivity, fun φ hφ hc => ?_⟩
  have hd1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hw : ContDiff ℝ 1 (fun y => φ y * φ y) := hd1.mul hd1
  have hwc : HasCompactSupport (fun y => φ y * φ y) := hc.mul_left
  have hfin : Module.finrank ℝ (Vec d) = d := Module.finrank_fin_fun ℝ
  have h := eLpNorm_le_eLpNorm_fderiv_one (μ := volume) hw hwc (p := 2)
    (by rw [hfin, hd]; exact_mod_cast NNReal.HolderConjugate.two_two)
  have e2 : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have e1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [e2, e1, eLpNorm_eq_integral hw.continuous hwc two_pos,
    eLpNorm_eq_integral (hw.continuous_fderiv one_ne_zero)
      (HasCompactSupport.fderiv (𝕜 := ℝ) hwc) one_pos,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [Real.rpow_one, div_one] at h
  have e4 : ∀ x, ‖φ x * φ x‖ ^ (2 : ℝ) = φ x ^ 4 := fun x => by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; ring
  simp only [e4] at h
  have hA : 0 ≤ ∫ x, φ x ^ 4 := integral_nonneg fun x => by positivity
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [rpow_one_div_sq hA, div_self two_ne_zero, Real.rpow_one, mul_pow] at hsq
  have hD := integral_norm_fderiv_sq_sq_le hφ hc
  calc ∫ x, φ x ^ 4 ≤ K ^ 2 * (∫ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖) ^ 2 := hsq
    _ ≤ K ^ 2 * (4 * (∫ x, φ x ^ 2) * (d * ∫ x, euclideanSq (gradient φ x))) := by gcongr
    _ = _ := by ring

/-- One-dimensional fundamental theorem of calculus: `|u(x)| ≤ ∫ ‖Du‖`. -/
private theorem enorm_le_lintegral_fderiv_one {u : Vec 1 → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (x : Vec 1) :
    ‖u x‖ₑ ≤ ∫⁻ z, ‖fderiv ℝ u z‖ₑ := by
  have h1 : ‖u x‖ₑ ≤ ∫⁻ y in Iic (x 0), ‖deriv (u ∘ update x 0) y‖ₑ := by
    apply le_trans (by simp) (HasCompactSupport.enorm_le_lintegral_Ici_deriv _ _ _)
    · exact hu.comp (by convert! contDiff_update 1 x (0 : Fin 1))
    · exact hc.comp_isClosedEmbedding (isClosedEmbedding_update x 0)
  have h2 : ∀ y, ‖deriv (u ∘ update x 0) y‖ₑ ≤ ‖fderiv ℝ u (update x 0 y)‖ₑ := fun y => by
    calc ‖deriv (u ∘ update x 0) y‖ₑ =
          ‖fderiv ℝ u (update x 0 y) (deriv (update x 0) y)‖ₑ := by
          rw [fderiv_comp_deriv _ ((hu.differentiable one_ne_zero) _)
            (hasDerivAt_update x 0 y).differentiableAt]
      _ ≤ ‖fderiv ℝ u (update x 0 y)‖ₑ * ‖deriv (update x 0) y‖ₑ :=
          ContinuousLinearMap.le_opENorm _ _
      _ ≤ ‖fderiv ℝ u (update x 0 y)‖ₑ := by simp [deriv_update, Pi.enorm_single]
  have h3 : ∫⁻ y, ‖fderiv ℝ u (update x 0 y)‖ₑ = ∫⁻ z, ‖fderiv ℝ u z‖ₑ := by
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
    have e : ∀ y : ℝ, update x 0 y = (MeasurableEquiv.funUnique (Fin 1) ℝ).symm y := fun y => by
      funext j
      rw [Subsingleton.elim j 0]
      simp
    simp_rw [e]
    convert hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun z : Vec 1 => ‖fderiv ℝ u z‖ₑ) using 1
    rfl
  calc ‖u x‖ₑ ≤ ∫⁻ y in Iic (x 0), ‖deriv (u ∘ update x 0) y‖ₑ := h1
    _ ≤ ∫⁻ y, ‖deriv (u ∘ update x 0) y‖ₑ := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ y, ‖fderiv ℝ u (update x 0 y)‖ₑ := lintegral_mono h2
    _ = _ := h3

/-- `d = 1`, test functions: `(∫ φ⁴)² ≤ 4 (∫ φ²)³ ∫ |∇φ|²`. -/
private theorem sobolev_test_one (hd : d = 1) (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ x, φ x ^ 4) ^ 2 ≤ 4 * (∫ x, φ x ^ 2) ^ 3 * ∫ x, euclideanSq (gradient φ x) := by
  subst hd
  have hd1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hw : ContDiff ℝ 1 (fun y => φ y * φ y) := hd1.mul hd1
  have hwc : HasCompactSupport (fun y => φ y * φ y) := hc.mul_left
  set A := ∫ x, ‖fderiv ℝ (fun y => φ y * φ y) x‖ with hAdef
  have hA0 : 0 ≤ A := integral_nonneg fun x => norm_nonneg _
  have hfi : Integrable (fderiv ℝ (fun y => φ y * φ y)) :=
    (hw.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (HasCompactSupport.fderiv (𝕜 := ℝ) hwc)
  have hpt : ∀ x, φ x ^ 2 ≤ A := fun x => by
    have h := enorm_le_lintegral_fderiv_one hw hwc x
    rw [← ofReal_integral_norm_eq_lintegral_enorm hfi, ← hAdef, Real.enorm_eq_ofReal_abs] at h
    have := (ENNReal.ofReal_le_ofReal_iff hA0).1 h
    nlinarith [le_abs_self (φ x * φ x)]
  have hP : 0 ≤ ∫ x, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h4 : ∫ x, φ x ^ 4 ≤ A * ∫ x, φ x ^ 2 := by
    rw [← integral_const_mul]
    have hc2 : Continuous fun x => φ x ^ 2 := hd1.continuous.pow 2
    refine integral_mono ((hd1.continuous.pow 4).integrable_of_hasCompactSupport
        (hasCompactSupport_pow hc 4 (by norm_num)))
      ((hc2.integrable_of_hasCompactSupport (hasCompactSupport_pow hc 2 (by norm_num))).const_mul _)
      fun x => ?_
    have := hpt x
    nlinarith [sq_nonneg (φ x)]
  have hD := integral_norm_fderiv_sq_sq_le hφ hc
  simp only [Nat.cast_one, one_mul] at hD
  have h40 : 0 ≤ ∫ x, φ x ^ 4 := integral_nonneg fun x => by positivity
  calc (∫ x, φ x ^ 4) ^ 2 ≤ (A * ∫ x, φ x ^ 2) ^ 2 := pow_le_pow_left₀ h40 h4 2
    _ = A ^ 2 * (∫ x, φ x ^ 2) ^ 2 := by ring
    _ ≤ 4 * (∫ x, φ x ^ 2) * (∫ x, euclideanSq (gradient φ x)) * (∫ x, φ x ^ 2) ^ 2 := by
        gcongr
    _ = _ := by ring

/-! ### Sobolev's inequality on a ball -/

private theorem integral_sq_le_of_test_ball [NeZero d] {R : ℝ} (hR : 0 < R) {φ : Vec d → ℝ}
    (hφ : IsSpatialTest (ball (0 : Vec d) R) φ) :
    ∫ x, φ x ^ 2 ≤ testPoincareConstant d * (2 * R) ^ 2 * ∫ x, euclideanSq (gradient φ x) := by
  have h := setIntegral_sq_le_of_isSpatialTest (0 : Vec d) (by positivity : 0 < 2 * R)
    ball_subset_cube hφ
  have e1 : ∫ x in ball (0 : Vec d) R, φ x ^ 2 = ∫ x, φ x ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))]; ring
  have e2 : ∫ x in ball (0 : Vec d) R, euclideanSq (gradient φ x) =
      ∫ x, euclideanSq (gradient φ x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [EnergyE4.gradient_eq_zero_of_notMem_tsupport' (fun h => hx (hφ.2.2 h))]
      simp [euclideanSq, dot]
  rwa [e1, e2] at h

private theorem abs_rpow_four (y : ℝ) : |y| ^ (4 : ℝ) = y ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
    abs_of_nonneg (by positivity)]

private theorem sobExp_of_le_two (hd : d ≤ 2) : sobExp d = 4 := by
  simp [sobExp, hd]

/-- **Sobolev's inequality with `2_*` on a ball**, test functions. -/
private theorem sobolev_test_ball (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
    ∀ φ : Vec d → ℝ, IsSpatialTest (ball (0 : Vec d) R) φ →
    (∫ x, |φ x| ^ sobExp d) ^ (2 / sobExp d) ≤
      C * R ^ sobPow d * ∫ x, euclideanSq (gradient φ x) := by
  have : NeZero d := ⟨hd.ne'⟩
  set cP := testPoincareConstant d
  have hcP : 0 ≤ cP := testPoincareConstant_nonneg d
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with h1 | h2 | h3
  · -- `d = 1`
    have hs := sobExp_of_le_two (d := d) (by omega)
    have hk : sobPow d = 3 / 2 := by simp [sobPow, h1]
    refine ⟨(4 * (4 * cP) ^ 3) ^ (1 / 4 : ℝ), by positivity, fun R hR φ hφ => ?_⟩
    rw [hs, hk]
    simp only [abs_rpow_four]
    set X := ∫ x, φ x ^ 4
    set P := ∫ x, φ x ^ 2
    set E := ∫ x, euclideanSq (gradient φ x)
    have hX : 0 ≤ X := integral_nonneg fun x => by positivity
    have hP : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
    have hE : 0 ≤ E := integral_nonneg fun x => EnergyE4.euclideanSq_nonneg' _
    have h := sobolev_test_one h1 φ hφ.1 hφ.2.1
    have hPo : P ≤ cP * (2 * R) ^ 2 * E := integral_sq_le_of_test_ball hR hφ
    have hX2 : X ^ 2 ≤ 4 * (4 * cP) ^ 3 * (R ^ 6 * E ^ 4) := by
      calc X ^ 2 ≤ 4 * P ^ 3 * E := h
        _ ≤ 4 * (cP * (2 * R) ^ 2 * E) ^ 3 * E := by gcongr
        _ = _ := by ring
    have hXe : X ^ (2 / (4 : ℝ)) = (X ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
    rw [hXe]
    calc (X ^ 2) ^ (1 / 4 : ℝ) ≤ (4 * (4 * cP) ^ 3 * (R ^ 6 * E ^ 4)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hX2 (by norm_num)
      _ = (4 * (4 * cP) ^ 3) ^ (1 / 4 : ℝ) * R ^ (3 / 2 : ℝ) * E := by
          have hb : (R ^ 6 * E ^ 4) ^ (1 / 4 : ℝ) = R ^ (3 / 2 : ℝ) * E := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast R 6,
              ← Real.rpow_mul hR.le, ← Real.rpow_natCast E 4, ← Real.rpow_mul hE]
            norm_num
          rw [Real.mul_rpow (by positivity) (by positivity), hb]
          ring
  · -- `d = 2`
    have hs := sobExp_of_le_two (d := d) (by omega)
    have hk : sobPow d = 1 := by simp [sobPow, h2]
    obtain ⟨C, hC, hCφ⟩ := sobolev_test_two h2
    refine ⟨Real.sqrt (C * (cP * 4)), by positivity, fun R hR φ hφ => ?_⟩
    rw [hs, hk, Real.rpow_one]
    simp only [abs_rpow_four]
    set X := ∫ x, φ x ^ 4
    set P := ∫ x, φ x ^ 2
    set E := ∫ x, euclideanSq (gradient φ x)
    have hX : 0 ≤ X := integral_nonneg fun x => by positivity
    have hE : 0 ≤ E := integral_nonneg fun x => EnergyE4.euclideanSq_nonneg' _
    have hPo : P ≤ cP * (2 * R) ^ 2 * E := integral_sq_le_of_test_ball hR hφ
    have hX2 : X ≤ C * (cP * 4) * (R * E) ^ 2 := by
      calc X ≤ C * P * E := hCφ φ hφ.1 hφ.2.1
        _ ≤ C * (cP * (2 * R) ^ 2 * E) * E := by gcongr
        _ = _ := by ring
    rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc Real.sqrt X ≤ Real.sqrt (C * (cP * 4) * (R * E) ^ 2) := Real.sqrt_le_sqrt hX2
      _ = Real.sqrt (C * (cP * 4)) * R * E := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
  · -- `d ≥ 3`
    have hk : sobPow d = 0 := by
      simp [sobPow, show d ≠ 1 by omega, show d ≠ 2 by omega]
    obtain ⟨C, hC, hCφ⟩ := sobolev_test_ge3 h3
    refine ⟨C, hC, fun R hR φ hφ => ?_⟩
    rw [hk, Real.rpow_zero, mul_one]
    exact hCφ φ hφ.1 hφ.2.1

/-- **Sobolev's inequality with `2_*` on a ball** for `v ∈ H¹₀(B_R)` (with gradient `g`):
`|v|^{2_*}` is integrable and `(∫_{B_R} |v|^{2_*})^{2/2_*} ≤ C R^κ ∫_{B_R} |g|²`. -/
theorem sobolev_H01 (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
    ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), H01 (ball (0 : Vec d) R) v g →
    IntegrableOn (fun x => |v x| ^ sobExp d) (ball (0 : Vec d) R) ∧
    (∫ x in ball (0 : Vec d) R, |v x| ^ sobExp d) ^ (2 / sobExp d) ≤
      C * R ^ sobPow d * ∫ x in ball (0 : Vec d) R, euclideanSq (g x) := by
  obtain ⟨C, hC, hCφ⟩ := sobolev_test_ball hd
  refine ⟨C, hC, fun R hR v g hv => ?_⟩
  set U := ball (0 : Vec d) R with hU
  set s := sobExp d with hsdef
  have hs0 : 0 < s := sobExp_pos d
  obtain ⟨hv2, hg2, -, w, hw, hconv, hgconv⟩ := hv
  have hdwU : ∀ n, MemLp (gradient (w n)) 2 (volume.restrict U) := fun n =>
    (hw n).memLp_gradient _
  -- the energies of the approximations converge
  have hcoord : ∀ i, Tendsto (fun n => ∫ x in U, gradient (w n) x i ^ 2) atTop
      (𝓝 (∫ x in U, g x i ^ 2)) := by
    intro i
    refine tendsto_integral_sq_of_tendsto_integral_sq_sub (MemLp.eval hg2 i)
      (fun n => MemLp.eval (hdwU n) i) ?_
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hgconv
    refine integral_mono ((MemLp.eval ((hdwU n).sub hg2) i).integrable_sq)
      (integrable_euclideanSq_of_memLp ((hdwU n).sub hg2)) fun x => ?_
    simp only [euclideanSq, dot]
    have := Finset.single_le_sum (f := fun j => (gradient (w n) x - g x) j *
      (gradient (w n) x - g x) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [pow_two] using this
  have hsum : ∀ (G : Vec d → Vec d), MemLp G 2 (volume.restrict U) →
      ∫ x in U, euclideanSq (G x) = ∑ i, ∫ x in U, G x i ^ 2 := by
    intro G hG
    rw [← integral_finsetSum _ fun i _ => (MemLp.eval hG i).integrable_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [euclideanSq, dot, pow_two]
  have t2 : Tendsto (fun n => ∫ x in U, euclideanSq (gradient (w n) x)) atTop
      (𝓝 (∫ x in U, euclideanSq (g x))) := by
    rw [hsum g hg2]
    refine (tendsto_finsetSum _ fun i _ => hcoord i).congr fun n => ?_
    rw [hsum _ (hdwU n)]
  -- the bound for the approximations
  have hbound : ∀ n, eLpNorm (w n) (ENNReal.ofReal s) (volume.restrict U) ≤
      ENNReal.ofReal ((C * R ^ sobPow d * ∫ x in U, euclideanSq (gradient (w n) x)) ^
        (1 / 2 : ℝ)) := by
    intro n
    have hm : MemLp (w n) (ENNReal.ofReal s) (volume.restrict U) :=
      (hw n).1.continuous.memLp_of_hasCompactSupport (hw n).2.1
    rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ∫ x in U, ‖w n x‖ ^ s = ∫ x, |w n x| ^ s := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp only [Real.norm_eq_abs]
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((hw n).2.2 h)), norm_zero,
          Real.zero_rpow hs0.ne']
    have e2 : ∫ x in U, euclideanSq (gradient (w n) x) = ∫ x, euclideanSq (gradient (w n) x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [EnergyE4.gradient_eq_zero_of_notMem_tsupport' (fun h => hx ((hw n).2.2 h))]
        simp [euclideanSq, dot]
    rw [e1, e2]
    have h := hCφ R hR (w n) (hw n)
    have hY : 0 ≤ ∫ x, |w n x| ^ s := integral_nonneg fun x => by positivity
    calc (∫ x, |w n x| ^ s) ^ s⁻¹ = ((∫ x, |w n x| ^ s) ^ (2 / s)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hY]; congr 1; field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)
  -- an a.e. convergent subsequence
  have hL2 : Tendsto (fun n => eLpNorm (w n - v) 2 (volume.restrict U)) atTop (𝓝 0) := by
    have e : ∀ n, eLpNorm (w n - v) 2 (volume.restrict U) =
        ENNReal.ofReal ((∫ x in U, (w n x - v x) ^ 2) ^ (1 / 2 : ℝ)) := fun n => by
      have hm : MemLp (w n - v) 2 (volume.restrict U) := ((hw n).memLp_two _).sub hv2
      rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs,
        one_div]
    simp only [e]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := hconv.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2).exists_seq_tendsto_ae
  -- Fatou
  set M : ℝ := (C * R ^ sobPow d * ∫ x in U, euclideanSq (g x)) ^ (1 / 2 : ℝ) with hMdef
  have hG0 : 0 ≤ ∫ x in U, euclideanSq (g x) :=
    integral_nonneg fun x => EnergyE4.euclideanSq_nonneg' _
  have hbase : 0 ≤ C * R ^ sobPow d * ∫ x in U, euclideanSq (g x) :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hR.le _)) hG0
  have hM0 : 0 ≤ M := Real.rpow_nonneg hbase _
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal s)
    (fun k => ((hw (ns k)).1.continuous.aestronglyMeasurable : AEStronglyMeasurable (w (ns k))
      (volume.restrict U))) v hv2.aestronglyMeasurable hae
  have hlim : Tendsto (fun k => ENNReal.ofReal ((C * R ^ sobPow d *
      ∫ x in U, euclideanSq (gradient (w (ns k)) x)) ^ (1 / 2 : ℝ))) atTop (𝓝 (ENNReal.ofReal M)) :=
    ENNReal.tendsto_ofReal
      (((t2.comp hns.tendsto_atTop).const_mul (C * R ^ sobPow d)).rpow_const (Or.inr (by norm_num)))
  have hle : eLpNorm v (ENNReal.ofReal s) (volume.restrict U) ≤ ENNReal.ofReal M :=
    hfat.trans ((liminf_le_liminf (Eventually.of_forall fun k => hbound (ns k))).trans
      (le_of_eq hlim.liminf_eq))
  have hm : MemLp v (ENNReal.ofReal s) (volume.restrict U) :=
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · have := hm.integrable_norm_rpow (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hs0.le, Real.norm_eq_abs] at this
    exact this
  · rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs0.le, ENNReal.ofReal_le_ofReal_iff hM0] at hle
    simp only [Real.norm_eq_abs] at hle
    have hY : 0 ≤ ∫ x in U, |v x| ^ s := integral_nonneg fun x => by positivity
    calc (∫ x in U, |v x| ^ s) ^ (2 / s) = ((∫ x in U, |v x| ^ s) ^ (1 / s)) ^ 2 :=
          (rpow_one_div_sq hY).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (by rwa [one_div]) 2
      _ = _ := by rw [hMdef, rpow_one_div_sq hbase, div_self two_ne_zero, Real.rpow_one]

/-! ### Restriction to the open time interval -/

private theorem prod_Ioo_ae_eq_prod_Ioc (U : Set (Vec d)) (t₁ t₂ : ℝ) :
    (U ×ˢ Ioo t₁ t₂ : Set (Vec d × ℝ)) =ᵐ[volume] U ×ˢ Ioc t₁ t₂ := by
  have hnull : volume (U ×ˢ ({t₂} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 (prod_mono subset_rfl Ioo_subset_Ioc_self)]
    exact measure_empty
  · refine measure_mono_null (fun z hz => ?_) hnull
    obtain ⟨⟨hzU, hzI⟩, hn⟩ := hz
    refine ⟨hzU, ?_⟩
    by_contra h
    exact hn ⟨hzU, ⟨hzI.1, lt_of_le_of_ne hzI.2 h⟩⟩

/-- A solution in `(t₁, t₂] × U` restricted to `(t₁, t₂) × U`. -/
theorem isParabolicSolution_restrict_Ioo {Λ : ℝ} {a : CoefficientField d Λ} {U : Set (Vec d)}
    {t₁ t₂ : ℝ} {u : PDE.ParH1Function U (Ioc t₁ t₂)}
    (hu : IsParabolicSolution a U (Ioc t₁ t₂) u (fun _ => 0)) :
    IsParabolicSolution a U (Ioo t₁ t₂)
      (PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Ioc_self u) (fun _ => 0) := by
  intro φ
  have hsub : tsupport φ.toFun ⊆ U ×ˢ interior (Ioc t₁ t₂) := by
    rw [interior_Ioc]; simpa only [interior_Ioo] using φ.tsupport_subset
  obtain ⟨hi, he⟩ := hu ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hsub⟩
  exact ⟨hi.mono_set (prod_mono subset_rfl Ioo_subset_Ioc_self),
    (setIntegral_congr_set (prod_Ioo_ae_eq_prod_Ioc U t₁ t₂)).trans he⟩

/-! ### The slices `u(t)ψ(t)` are in `H¹₀` -/

private theorem gradient_slice_eq {ψ : Vec d × ℝ → ℝ} (hψ : Differentiable ℝ ψ) (x : Vec d) (t : ℝ) :
    gradient (fun y => ψ (y, t)) x = PDE.parSpaceGrad ψ (x, t) := by
  funext i
  have h : HasFDerivAt (fun y => ψ (y, t))
      ((fderiv ℝ ψ (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) x :=
    (hψ (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  simp only [gradient, coordinateDerivative, h.fderiv, PDE.parSpaceGrad,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rfl

private theorem volume_ball_zero_ne_top (r : ℝ) : volume (ball (0 : Vec d) r) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Vec d)) (r := |r|)).ne
    (measure_mono fun x hx => ?_)
  simp only [ball, Set.mem_ofPred_eq, sub_zero] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  intro i
  have h := Real.abs_le_sqrt (sq_apply_le_euclideanSq x i)
  rw [Real.norm_eq_abs]
  have : euclideanNorm x = Real.sqrt (euclideanSq x) := rfl
  linarith [le_abs_self r]

/-- For a smooth `ψ` vanishing for `x` outside a compact `K ⊆ B_r`, the slices
`u(t)ψ(t)` of `u ∈ H¹_par` are in `H¹₀(B_r)` for almost every `t`. -/
private theorem ae_H01_slice {r : ℝ} (hr : 0 < r) {I : Set ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) r) I) {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : Vec d) r) (hψK : ∀ x t, x ∉ K → ψ (x, t) = 0) :
    ∀ᵐ t ∂(volume.restrict I), H01 (ball (0 : Vec d) r) (fun x => u.toFun (x, t) * ψ (x, t))
      (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)) := by
  have hUo := EnergyE4.isOpen_ball_zero (d := d) hr
  have hUm := hUo.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.2 (volume_ball_zero_ne_top r)
  have h1 := ae_slice_memLp_restrict hUm u.memL2
  have h2 := ae_all_iff.2 fun i => ae_slice_memLp_restrict hUm (u.gradMemL2 i)
  filter_upwards [h1, h2, u.sliceWeakGradient] with t ht1 ht2 ht3
  have hη : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ (y, t)) :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have hηK : ∀ x, x ∉ K → (fun y => ψ (y, t)) x = 0 := fun x hx => hψK x t hx
  have hηc : HasCompactSupport (fun y => ψ (y, t)) := HasCompactSupport.intro hK hηK
  have hts : tsupport (fun y => ψ (y, t)) ⊆ K :=
    closure_minimal (fun x hx => by_contra fun h => hx (hηK x h)) hK.isClosed
  have hloc : ∀ {f : Vec d → ℝ}, MemLp f 2 (volume.restrict (ball (0 : Vec d) r)) →
      LocallyIntegrableOn f (ball (0 : Vec d) r) volume := fun {f} hf =>
    (IntegrableOn.locallyIntegrableOn (hf.integrable one_le_two))
  have hw : HasWeakGradient (ball (0 : Vec d) r) (fun x => u.toFun (x, t))
      (fun x => u.grad (x, t)) :=
    hasWeakGradient_of_pdeHasWeakGradientOn ht3 (hloc ht1) fun i => hloc (ht2 i)
  have h := h01_cutoff_mul_of_isOpen hUo ht1 ht2 hw hη hηc (hts.trans hKU)
  have hg : ∀ x, gradient (fun y => ψ (y, t)) x = PDE.parSpaceGrad ψ (x, t) := fun x =>
    gradient_slice_eq (hψ.differentiable (by simp)) x t
  convert h using 1
  · funext x; ring
  · funext x; rw [hg x]

/-! ### The cylinders `σV` and the cutoff `η` of (E.17) -/

/-- `σV = (-εσr², 0) × B_{σr}`. -/
def cylSet (r ε σ : ℝ) : Set (Vec d × ℝ) := ball (0 : Vec d) (σ * r) ×ˢ Ioo (-(ε * σ * r ^ 2)) 0

/-- A bound for the derivative of the smooth transition profile. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |deriv Real.smoothTransition s| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (PDE.Parabolic.WeakSlice.rampDeriv_continuous.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have h := hB s hs
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have h : deriv Real.smoothTransition s = 0 :=
      PDE.Parabolic.WeakSlice.rampDeriv_eq_zero_of_notMem hs
    rw [h, abs_zero]
    exact le_max_right _ _

/-- The time ramp `ϑ(t) = smoothTransition((t - T - δ)/δ)`. -/
def timeRamp (T δ t : ℝ) : ℝ := Real.smoothTransition ((t - T - δ) / δ)

/-- The product cutoff `ξ(x) ϑ(t)`, `ξ` one on `B_ρ'` and supported in `B_ρ`. -/
def prodCutoff (ρ' ρ T δ : ℝ) (z : Vec d × ℝ) : ℝ :=
  PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ z.1 * timeRamp T δ z.2

private theorem timeRamp_contDiff (T δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (timeRamp T δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem prodCutoff_contDiff {ρ' ρ : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' < ρ) (T δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (prodCutoff (d := d) ρ' ρ T δ) :=
  ((PDE.canonicalBallCutoff_smooth (0 : Vec d) h0 hρ).comp contDiff_fst).mul
    ((timeRamp_contDiff T δ).comp contDiff_snd)

private theorem abs_parTimeDeriv_prodCutoff_le {ρ' ρ : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' < ρ) {T δ : ℝ}
    (hδ : 0 < δ) {B : ℝ} (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B) (z : Vec d × ℝ) :
    |PDE.parTimeDeriv (prodCutoff ρ' ρ T δ) z| ≤ B / δ := by
  obtain ⟨x, t⟩ := z
  have hdiff : Differentiable ℝ (prodCutoff (d := d) ρ' ρ T δ) :=
    (prodCutoff_contDiff h0 hρ T δ).differentiable (by simp)
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Vec d), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h2 : HasDerivAt (fun t : ℝ => (t - T - δ) / δ) (1 / δ) t := by
    simpa using (((hasDerivAt_id t).sub_const T).sub_const δ).div_const δ
  have h3 : HasDerivAt (timeRamp T δ) (deriv Real.smoothTransition ((t - T - δ) / δ) * (1 / δ))
      t := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp t h2
  have h4 : HasDerivAt (fun s => PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ x * timeRamp T δ s)
      (PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ x *
        (deriv Real.smoothTransition ((t - T - δ) / δ) * (1 / δ))) t :=
    h3.const_mul _
  have e : PDE.parTimeDeriv (prodCutoff (d := d) ρ' ρ T δ) (x, t) =
      PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ x *
        (deriv Real.smoothTransition ((t - T - δ) / δ) * (1 / δ)) := by
    unfold PDE.parTimeDeriv
    rw [← ((hdiff (x, t)).hasFDerivAt.comp_hasDerivAt t h1).deriv]
    exact h4.deriv
  rw [e, abs_mul, abs_mul, abs_of_nonneg (PDE.canonicalBallCutoff_nonneg _ _ _ _),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / δ)]
  calc PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ x *
        (|deriv Real.smoothTransition ((t - T - δ) / δ)| * (1 / δ))
      ≤ 1 * (B * (1 / δ)) := by
        gcongr
        · exact PDE.canonicalBallCutoff_le_one _ _ _ _
        · exact hB _
    _ = B / δ := by ring

private theorem euclideanSq_parSpaceGrad_prodCutoff_le {ρ' ρ : ℝ} (h0 : 0 ≤ ρ') (hρ : ρ' < ρ)
    (T δ : ℝ) (z : Vec d × ℝ) :
    euclideanSq (PDE.parSpaceGrad (prodCutoff ρ' ρ T δ) z) ≤ 1024 / (ρ - ρ') ^ 2 := by
  obtain ⟨x, t⟩ := z
  have hdiff : Differentiable ℝ (prodCutoff (d := d) ρ' ρ T δ) :=
    (prodCutoff_contDiff h0 hρ T δ).differentiable (by simp)
  have hξ : DifferentiableAt ℝ (PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ) x :=
    ((PDE.canonicalBallCutoff_smooth (0 : Vec d) h0 hρ).differentiable (by simp)) x
  set c := timeRamp T δ t
  set g := PDE.classicalGradient (PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ) x
  have hi : ∀ i, PDE.parSpaceGrad (prodCutoff (d := d) ρ' ρ T δ) (x, t) i = c * g i := by
    intro i
    rw [← gradient_slice_eq hdiff x t]
    show fderiv ℝ (fun y => PDE.canonicalBallCutoff (0 : Vec d) ρ' ρ y * c) x (unitVector i) =
      c * g i
    rw [fderiv_mul_const hξ]
    simp [g, PDE.classicalGradient_apply, unitVector, PDE.basisVec]
  have e : euclideanSq (PDE.parSpaceGrad (prodCutoff (d := d) ρ' ρ T δ) (x, t)) =
      c ^ 2 * PDE.vecNormSq g := by
    simp only [euclideanSq, dot, PDE.vecNormSq, PDE.vecDot, hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc0 : 0 ≤ c := Real.smoothTransition.nonneg _
  have hc1 : c ≤ 1 := Real.smoothTransition.le_one _
  have hsq : PDE.vecNormSq g ≤ (32 / (ρ - ρ')) ^ 2 := by
    rw [← PDE.vecEuclideanNorm_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (PDE.canonicalBallCutoff_gradient_bound (x₀ := (0 : Vec d)) h0 hρ x) 2
  have hg0 : 0 ≤ PDE.vecNormSq g := PDE.vecNormSq_nonneg _
  rw [e]
  calc c ^ 2 * PDE.vecNormSq g ≤ 1 * (32 / (ρ - ρ')) ^ 2 := by
        gcongr
        nlinarith
    _ = 1024 / (ρ - ρ') ^ 2 := by rw [div_pow]; ring

/-- The cutoff `η` of (E.17): `1` on `σ'V`, vanishing near the parabolic boundary of `σV`. -/
def cylEta (r ε σ' σ : ℝ) : Vec d × ℝ → ℝ :=
  prodCutoff (σ' * r) (σ * r) (-(ε * σ * r ^ 2)) (ε * (σ - σ') * r ^ 2 / 2)

/-- The factor `max(1, 1/ε) / (r²(σ - σ')²)` of the cutoff bound (erratum E5-2). -/
def cylM (r ε σ' σ : ℝ) : ℝ := max 1 (1 / ε) / (r ^ 2 * (σ - σ') ^ 2)

private theorem fderiv_eq_zero_of_eventuallyEq_zero {η : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (h : η =ᶠ[𝓝 z] fun _ => 0) :
    PDE.parSpaceGrad η z = 0 ∧ PDE.parTimeDeriv η z = 0 := by
  have hf : fderiv ℝ η z = 0 := by rw [h.fderiv_eq]; simp
  refine ⟨?_, ?_⟩
  · funext i; simp [PDE.parSpaceGrad, hf]
  · simp [PDE.parTimeDeriv, hf]

private theorem ball_zero_subset_ball_zero' {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    ball (0 : Vec d) ρ ⊆ ball (0 : Vec d) ρ' := fun x hx => by
  simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith

private theorem euclideanBall_subset_ball {ρ : ℝ} (hρ : 0 < ρ) :
    PDE.euclideanBall (0 : Vec d) ρ ⊆ ball (0 : Vec d) ρ := fun _ hx =>
  (EnergyE4.mem_ball_zero_iff_sq hρ).2 (EnergyE4.mem_euclideanBall_zero_iff.1 hx)

/-- The ball of `Vec d` is contained in the Euclidean ball of the same radius. Used by Lemma E.7. -/
theorem ball_subset_euclideanBall {ρ : ℝ} (hρ : 0 < ρ) :
    ball (0 : Vec d) ρ ⊆ PDE.euclideanBall (0 : Vec d) ρ := fun _ hx =>
  EnergyE4.mem_euclideanBall_zero_iff.2 ((EnergyE4.mem_ball_zero_iff_sq hρ).1 hx)

section Cutoff

variable {r ε σ' σ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hσ' : 0 < σ') (hσσ : σ' < σ) (hσ1 : σ ≤ 1)
include hr hε hσ' hσσ hσ1

omit hε hσ1 in
/-- The cutoff `η` of (E.17) is smooth. -/
theorem cylEta_contDiff : ContDiff ℝ (⊤ : ℕ∞) (cylEta (d := d) r ε σ' σ) :=
  prodCutoff_contDiff (by positivity) (mul_lt_mul_of_pos_right hσσ hr) _ _

omit hr hε in
private theorem cylEta_mem_Icc (z : Vec d × ℝ) : 0 ≤ cylEta (d := d) r ε σ' σ z ∧
    cylEta (d := d) r ε σ' σ z ≤ 1 := by
  have a0 := PDE.canonicalBallCutoff_nonneg (0 : Vec d) (σ' * r) (σ * r) z.1
  have a1 := PDE.canonicalBallCutoff_le_one (0 : Vec d) (σ' * r) (σ * r) z.1
  have b0 := Real.smoothTransition.nonneg
    ((z.2 - -(ε * σ * r ^ 2) - ε * (σ - σ') * r ^ 2 / 2) / (ε * (σ - σ') * r ^ 2 / 2))
  have b1 := Real.smoothTransition.le_one
    ((z.2 - -(ε * σ * r ^ 2) - ε * (σ - σ') * r ^ 2 / 2) / (ε * (σ - σ') * r ^ 2 / 2))
  simp only [cylEta, prodCutoff, timeRamp]
  exact ⟨mul_nonneg a0 b0, by nlinarith⟩

omit hε hσ1 in
private theorem cylEta_tsupport_subset :
    tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r)) ⊆ ball (0 : Vec d) (σ * r) :=
  (PDE.canonicalBallCutoff_tsupport_subset_outer (by positivity)
    (mul_lt_mul_of_pos_right hσσ hr)).trans
      (euclideanBall_subset_ball (mul_pos (hσ'.trans hσσ) hr))

omit hr hε hσ' hσσ hσ1 in
private theorem cylEta_eq_zero_of_notMem {x : Vec d}
    (hx : x ∉ tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r))) (t : ℝ) :
    cylEta (d := d) r ε σ' σ (x, t) = 0 := by
  simp [cylEta, prodCutoff, image_eq_zero_of_notMem_tsupport hx]

omit hσ' hσ1 in
private theorem cylEta_eq_zero_of_le {x : Vec d} {t : ℝ} (ht : t ≤ -(ε * ((σ + σ') / 2) * r ^ 2)) :
    cylEta (d := d) r ε σ' σ (x, t) = 0 := by
  have hδ : 0 < ε * (σ - σ') * r ^ 2 / 2 := by
    have := sub_pos.2 hσσ; positivity
  have : timeRamp (-(ε * σ * r ^ 2)) (ε * (σ - σ') * r ^ 2 / 2) t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hδ.le
  simp [cylEta, prodCutoff, this]

omit hσ1 in
/-- The cutoff `η` of (E.17) is `1` on `σ'V`. -/
theorem cylEta_eq_one {x : Vec d} (hx : x ∈ ball (0 : Vec d) (σ' * r)) {t : ℝ}
    (ht : -(ε * σ' * r ^ 2) ≤ t) : cylEta (d := d) r ε σ' σ (x, t) = 1 := by
  have hδ : 0 < ε * (σ - σ') * r ^ 2 / 2 := by
    have := sub_pos.2 hσσ; positivity
  have : timeRamp (-(ε * σ * r ^ 2)) (ε * (σ - σ') * r ^ 2 / 2) t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hδ]
    nlinarith
  simp [cylEta, prodCutoff, this, PDE.canonicalBallCutoff_eq_one_on_inner (by positivity)
    (mul_lt_mul_of_pos_right hσσ hr) (ball_subset_euclideanBall (by positivity) hx)]

omit hσ1 in
/-- Off `σV` (for negative times), `η` vanishes near the point. -/
private theorem cylEta_eventually_zero {z : Vec d × ℝ} (hz0 : z.2 < 0)
    (hz : z ∉ cylSet (d := d) r ε σ) : cylEta (d := d) r ε σ' σ =ᶠ[𝓝 z] fun _ => 0 := by
  simp only [cylSet, Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with hx | ht | ht
  · have hxs : z.1 ∉ tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r)) :=
      fun h => hx (cylEta_tsupport_subset hr hσ' hσσ h)
    have ho : IsOpen ((tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r)))ᶜ ×ˢ
        (univ : Set ℝ)) := (isClosed_tsupport _).isOpen_compl.prod isOpen_univ
    filter_upwards [ho.mem_nhds ⟨hxs, mem_univ _⟩] with w hw
    exact cylEta_eq_zero_of_notMem hw.1 w.2
  · have hlt : z.2 < -(ε * ((σ + σ') / 2) * r ^ 2) := by
      nlinarith [mul_pos hε (pow_pos hr 2)]
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with w hw
    exact cylEta_eq_zero_of_le hr hε hσσ (le_of_lt hw)
  · exact absurd hz0 (not_lt.2 ht)

omit hε hσ' hσ1 in
private theorem cylM_pos : 0 < cylM r ε σ' σ := by
  unfold cylM
  have : 0 < σ - σ' := sub_pos.2 hσσ
  have : 0 < max 1 (1 / ε) := lt_max_of_lt_left one_pos
  positivity

omit hε hσ1 in
/-- `|∇η|² ≤ 1024 M`. -/
theorem euclideanSq_grad_cylEta_le (z : Vec d × ℝ) :
    euclideanSq (PDE.parSpaceGrad (cylEta (d := d) r ε σ' σ) z) ≤ 1024 * cylM r ε σ' σ := by
  have h := euclideanSq_parSpaceGrad_prodCutoff_le (d := d) (by positivity)
    (mul_lt_mul_of_pos_right hσσ hr) (-(ε * σ * r ^ 2)) (ε * (σ - σ') * r ^ 2 / 2) z
  have hδ : 0 < σ - σ' := sub_pos.2 hσσ
  have e : σ * r - σ' * r = (σ - σ') * r := by ring
  rw [e] at h
  refine le_trans h ?_
  unfold cylM
  rw [show ((σ - σ') * r) ^ 2 = r ^ 2 * (σ - σ') ^ 2 by ring]
  calc 1024 / (r ^ 2 * (σ - σ') ^ 2) = 1024 * (1 / (r ^ 2 * (σ - σ') ^ 2)) := by ring
    _ ≤ 1024 * (max 1 (1 / ε) / (r ^ 2 * (σ - σ') ^ 2)) := by
      gcongr
      exact le_max_left _ _

/-- `|∂ₜη| ≤ 2 B M` (erratum E5-2: the factor `max(1, 1/ε)`). -/
theorem abs_timeDeriv_cylEta_le {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B) (z : Vec d × ℝ) :
    |PDE.parTimeDeriv (cylEta (d := d) r ε σ' σ) z| ≤ 2 * B * cylM r ε σ' σ := by
  have hδ : 0 < σ - σ' := sub_pos.2 hσσ
  have h := abs_parTimeDeriv_prodCutoff_le (d := d) (ρ' := σ' * r) (ρ := σ * r)
    (by positivity) (mul_lt_mul_of_pos_right hσσ hr) (T := -(ε * σ * r ^ 2))
    (δ := ε * (σ - σ') * r ^ 2 / 2) (by positivity) hB z
  refine le_trans h ?_
  unfold cylM
  have h1 : (1 / ε) / (r ^ 2 * (σ - σ') ^ 2) ≤ max 1 (1 / ε) / (r ^ 2 * (σ - σ') ^ 2) := by
    gcongr; exact le_max_right _ _
  have h2 : 1 / (ε * (σ - σ') * r ^ 2) ≤ (1 / ε) / (r ^ 2 * (σ - σ') ^ 2) := by
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    have : (σ - σ') ^ 2 ≤ σ - σ' := by nlinarith
    nlinarith [mul_pos hε (pow_pos hr 2)]
  calc B / (ε * (σ - σ') * r ^ 2 / 2) = 2 * B * (1 / (ε * (σ - σ') * r ^ 2)) := by
        field_simp
    _ ≤ 2 * B * (max 1 (1 / ε) / (r ^ 2 * (σ - σ') ^ 2)) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)

end Cutoff

/-! ### From `(s, t]` to `(s, 0)` -/

private theorem setIntegral_le_of_Ioc {U : Set (Vec d)} (hU : MeasurableSet U) {t₁ s : ℝ}
    (hs1 : t₁ ≤ s) (hs : s < 0) {f : Vec d × ℝ → ℝ} (hf : IntegrableOn f (U ×ˢ Ioo t₁ 0))
    (hf0 : ∀ z, 0 ≤ f z) (hfs : ∀ z : Vec d × ℝ, z.2 ≤ s → f z = 0) {T : Set ℝ}
    (hT : volume (Ioo t₁ 0 \ T) = 0) {b : ℝ}
    (hb : ∀ t ∈ T, s < t → t < 0 → ∫ z in U ×ˢ Ioc s t, f z ≤ b) :
    ∫ z in U ×ˢ Ioo t₁ 0, f z ≤ b := by
  have hsub : U ×ˢ Ioo s 0 ⊆ U ×ˢ Ioo t₁ 0 :=
    prod_mono subset_rfl (Ioo_subset_Ioo_left hs1)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.prod measurableSet_Ioo) hsub
    fun z hz => hfs z (by
      obtain ⟨⟨hzU, hz1⟩, hz2⟩ := hz
      by_contra h
      exact hz2 ⟨hzU, ⟨lt_of_not_ge h, hz1.2⟩⟩)]
  have hex : ∀ n : ℕ, ∃ t ∈ T, max s (-(1 / ((n : ℝ) + 1))) < t ∧ t < 0 := by
    intro n
    by_contra h
    push Not at h
    have hm : max s (-(1 / ((n : ℝ) + 1))) < 0 :=
      max_lt hs (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                    linarith)
    have hsub' : Ioo (max s (-(1 / ((n : ℝ) + 1)))) 0 ⊆ Ioo t₁ 0 \ T := fun t ht =>
      ⟨⟨hs1.trans_lt ((le_max_left _ _).trans_lt ht.1), ht.2⟩,
        fun hT' => (not_le.2 ht.2) (h t hT' ht.1)⟩
    have h0 := measure_mono_null hsub' hT
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  choose t ht using hex
  have hfs' : IntegrableOn f (U ×ˢ Ioo s 0) := hf.mono_set hsub
  have hlim : Tendsto (fun n => ∫ z in U ×ˢ Ioc s (t n), f z) atTop
      (𝓝 (∫ z in U ×ˢ Ioo s 0, f z)) := by
    have hsubn : ∀ n, U ×ˢ Ioc s (t n) ⊆ U ×ˢ Ioo s 0 := fun n =>
      prod_mono subset_rfl fun τ hτ => ⟨hτ.1, hτ.2.trans_lt (ht n).2.2⟩
    have e : ∀ n, ∫ z in U ×ˢ Ioc s (t n), f z =
        ∫ z in U ×ˢ Ioo s 0, (U ×ˢ Ioc s (t n)).indicator f z := fun n => by
      rw [setIntegral_indicator (hU.prod measurableSet_Ioc), inter_eq_right.2 (hsubn n)]
    simp only [e]
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (hfs'.indicator (hU.prod measurableSet_Ioc)).aestronglyMeasurable) hfs'
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun z _ => hf0 z) z)]
      exact indicator_le_self' (fun z _ => hf0 z) z
    · rw [ae_restrict_iff' (hU.prod measurableSet_Ioo)]
      refine Eventually.of_forall fun z hz => ?_
      have hn : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
        rwa [neg_zero] at h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn.eventually (lt_mem_nhds hz.2.2)] with n hn'
      rw [indicator_of_mem (show z ∈ U ×ˢ Ioc s (t n) from ⟨hz.1, ⟨hz.2.1,
        (hn'.trans ((le_max_right _ _).trans_lt (ht n).2.1)).le⟩⟩)]
  exact le_of_tendsto' hlim fun n =>
    hb _ (ht n).1 ((le_max_left _ _).trans_lt (ht n).2.1) (ht n).2.2

/-! ### (E.17): the energy estimate on `σV` from Lemma E.4 -/

/-- The energy density `|∇u|²` of `u ∈ H¹_par(I × U)` is integrable on `U × I`. -/
theorem integrable_euclideanSq_grad {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I) :
    Integrable (fun z => euclideanSq (u.grad z)) (volume.restrict (U ×ˢ I)) := by
  simp only [euclideanSq, dot, ← sq]
  exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_sq

theorem measurableSet_ball_zero (ρ : ℝ) : MeasurableSet (ball (0 : Vec d) ρ) := by
  show MeasurableSet {y : Vec d | Real.sqrt (euclideanSq (y - 0)) < ρ}
  exact (isOpen_lt ((Real.continuous_sqrt.comp EnergyE4.continuous_euclideanSq').comp
    (continuous_id.sub continuous_const)) continuous_const).measurableSet

private theorem measurableSet_cylSet (r ε σ : ℝ) : MeasurableSet (cylSet (d := d) r ε σ) :=
  (measurableSet_ball_zero _).prod measurableSet_Ioo

private theorem euclideanSq_zero' : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]

section E17

variable {r ε σ' σ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hσ' : 0 < σ') (hσσ : σ' < σ) (hσ1 : σ ≤ 1)
include hr hε hσ' hσσ hσ1

omit hσ' hσσ in
private theorem cylSet_subset : cylSet (d := d) r ε σ ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 := by
  refine prod_mono (ball_zero_subset_ball_zero' (by nlinarith)) fun t ht => ⟨?_, ht.2⟩
  have : ε * σ * r ^ 2 ≤ ε * r ^ 2 := by
    have := mul_pos hε (pow_pos hr 2); nlinarith
  linarith [ht.1]

/-- The right-hand side of (E.13) for `ψ = η` and Young's `ε = 1/4`, pointwise. -/
private theorem rhs_E13_le {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (Λ : ℝ) (f : Vec d × ℝ → ℝ) {z : Vec d × ℝ} (hz0 : z.2 < 0) :
    f z ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad (cylEta r ε σ' σ) z) +
        cylEta r ε σ' σ z * PDE.parTimeDeriv (cylEta r ε σ' σ) z) ≤
      (cylSet (d := d) r ε σ).indicator
        (fun z => (4 / 3 * |Λ| * 1024 + 2 * B) * cylM r ε σ' σ * f z ^ 2) z := by
  by_cases hz : z ∈ cylSet (d := d) r ε σ
  · rw [indicator_of_mem hz]
    have hg := euclideanSq_grad_cylEta_le (d := d) (ε := ε) hr hσ' hσσ z
    have ht := abs_timeDeriv_cylEta_le (d := d) hr hε hσ' hσσ hσ1 hB0 hB z
    obtain ⟨e0, e1⟩ := cylEta_mem_Icc (d := d) (r := r) (ε := ε) hσ' hσσ hσ1 z
    have hM := cylM_pos (r := r) (ε := ε) hr hσσ
    have hE0 : 0 ≤ euclideanSq (PDE.parSpaceGrad (cylEta (d := d) r ε σ' σ) z) :=
      EnergyE4.euclideanSq_nonneg' _
    have h1 : Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad (cylEta (d := d) r ε σ' σ) z) ≤
        4 / 3 * |Λ| * (1024 * cylM r ε σ' σ) := by
      rw [show Λ / (1 - 1 / 4) = 4 / 3 * Λ by ring]
      calc 4 / 3 * Λ * euclideanSq (PDE.parSpaceGrad (cylEta (d := d) r ε σ' σ) z)
          ≤ 4 / 3 * |Λ| * euclideanSq (PDE.parSpaceGrad (cylEta (d := d) r ε σ' σ) z) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self Λ]) hE0
        _ ≤ 4 / 3 * |Λ| * (1024 * cylM r ε σ' σ) := by gcongr
    have h2 : cylEta (d := d) r ε σ' σ z * PDE.parTimeDeriv (cylEta (d := d) r ε σ' σ) z ≤
        2 * B * cylM r ε σ' σ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg e0]
      calc cylEta (d := d) r ε σ' σ z * |PDE.parTimeDeriv (cylEta (d := d) r ε σ' σ) z|
          ≤ 1 * |PDE.parTimeDeriv (cylEta (d := d) r ε σ' σ) z| := by gcongr
        _ ≤ 2 * B * cylM r ε σ' σ := by rw [one_mul]; exact ht
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (f z))
    refine h3.trans (le_of_eq ?_)
    ring
  · rw [indicator_of_notMem hz]
    have hev := cylEta_eventually_zero (d := d) hr hε hσ' hσσ hz0 hz
    obtain ⟨hgz, htz⟩ := fderiv_eq_zero_of_eventuallyEq_zero hev
    have hηz : cylEta (d := d) r ε σ' σ z = 0 := hev.self_of_nhds
    rw [hgz, htz, hηz, euclideanSq_zero']
    simp

/-- **(E.17)** in the form used below: with `K = (4/3 |Λ| 1024 + 2B) M`, for almost every `t`,
`∫_{B_r} (u η)²(t) ≤ 2K ∫_{σV} u²`, and `∫∫ |∇u|² η² ≤ 4K ∫_{σV} u²`. -/
theorem energy_E17 {Λ : ℝ} (a : CoefficientField d Λ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0))
    (hu : IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0)) :
    ∃ T : Set ℝ, T ⊆ Ioo (-(ε * r ^ 2)) 0 ∧ volume (Ioo (-(ε * r ^ 2)) 0 \ T) = 0 ∧
      (∀ t ∈ T, ∫ x in ball (0 : Vec d) r, (u.toFun (x, t) * cylEta r ε σ' σ (x, t)) ^ 2 ≤
        2 * ((4 / 3 * |Λ| * 1024 + 2 * B) * cylM r ε σ' σ) *
          ∫ z in cylSet (d := d) r ε σ, u.toFun z ^ 2) ∧
      ∫ z in ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0,
          euclideanSq (u.grad z) * cylEta r ε σ' σ z ^ 2 ≤
        4 * ((4 / 3 * |Λ| * 1024 + 2 * B) * cylM r ε σ' σ) *
          ∫ z in cylSet (d := d) r ε σ, u.toFun z ^ 2 := by
  set η := cylEta (d := d) r ε σ' σ with hηdef
  set K := (4 / 3 * |Λ| * 1024 + 2 * B) * cylM r ε σ' σ with hKdef
  set I := ∫ z in cylSet (d := d) r ε σ, u.toFun z ^ 2 with hIdef
  have hM := cylM_pos (r := r) (ε := ε) hr hσσ
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have hUo := EnergyE4.isOpen_ball_zero (d := d) hr
  have hUm := hUo.measurableSet
  have hJsub : Ioo (-(ε * r ^ 2)) 0 ⊆ Ioc (-(ε * r ^ 2)) 0 := Ioo_subset_Ioc_self
  let v := PDE.Parabolic.NashLower.restrictParH1 (subset_rfl : ball (0 : Vec d) r ⊆ _) hJsub u
  have hv := isParabolicSolution_restrict_Ioo hu
  have hηs := cylEta_contDiff (d := d) (ε := ε) hr hσ' hσσ
  have hKc : IsCompact (tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r))) :=
    PDE.canonicalBallCutoff_hasCompactSupport (by positivity) (mul_lt_mul_of_pos_right hσσ hr)
  have hKU : tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r)) ⊆
      ball (0 : Vec d) r :=
    (cylEta_tsupport_subset hr hσ' hσσ).trans (ball_zero_subset_ball_zero' (by nlinarith))
  have hH := ae_H01_slice hr v hηs hKc hKU fun x t hx => cylEta_eq_zero_of_notMem hx t
  obtain ⟨T, hTJ, hTnull, hT⟩ := lemma_E_4_closedBall d Λ a r (-(ε * r ^ 2)) 0 v η univ hv
    isOpen_univ (subset_univ _) hηs.contDiffOn hH (1 / 4) (by norm_num) (by norm_num)
  have hm1 : -(ε * r ^ 2) < -(ε * ((σ + σ') / 2) * r ^ 2) := by
    have := mul_pos hε (pow_pos hr 2); nlinarith
  have hm2 : -(ε * ((σ + σ') / 2) * r ^ 2) < 0 := by
    have := mul_pos hε (pow_pos hr 2); nlinarith
  obtain ⟨s, hsT, hsle⟩ : ∃ s ∈ T, s ≤ -(ε * ((σ + σ') / 2) * r ^ 2) := by
    by_contra h
    push Not at h
    have hsub : Ioo (-(ε * r ^ 2)) (-(ε * ((σ + σ') / 2) * r ^ 2)) ⊆
        Ioo (-(ε * r ^ 2)) 0 \ T := fun t ht =>
      ⟨⟨ht.1, ht.2.trans hm2⟩, fun htT => (not_le.2 (h t htT)) ht.2.le⟩
    have h0 := measure_mono_null hsub hTnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hsJ := hTJ hsT
  have hηle : ∀ z : Vec d × ℝ, z.2 ≤ s → η z = 0 := fun z hz =>
    cylEta_eq_zero_of_le hr hε hσσ (hz.trans hsle)
  -- integrability of `u²` on `B_r × (-εr², 0)`
  have hu2 : Integrable (fun z => u.toFun z ^ 2)
      (volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0)) :=
    (u.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl hJsub) le_rfl)).integrable_sq
  have hind : Integrable ((cylSet (d := d) r ε σ).indicator (fun z => K * u.toFun z ^ 2))
      (volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0)) :=
    (hu2.const_mul K).indicator (measurableSet_cylSet r ε σ)
  have hindI : ∫ z in ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0,
      (cylSet (d := d) r ε σ).indicator (fun z => K * u.toFun z ^ 2) z = K * I := by
    rw [setIntegral_indicator (measurableSet_cylSet r ε σ),
      inter_eq_right.2 (cylSet_subset hr hε hσ1), integral_const_mul]
  -- the right-hand side of (E.13)
  have hR : ∀ t ∈ T, s ≤ t → ∫ z in ball (0 : Vec d) r ×ˢ Ioc s t, u.toFun z ^ 2 *
      (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad η z) + η z * PDE.parTimeDeriv η z) ≤
        K * I := by
    intro t htT hst
    have ht0 : t < 0 := (hTJ htT).2
    have hsub : ball (0 : Vec d) r ×ˢ Ioc s t ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 :=
      prod_mono subset_rfl fun τ hτ => ⟨hsJ.1.trans hτ.1, hτ.2.trans_lt ht0⟩
    by_cases hint : IntegrableOn (fun z => u.toFun z ^ 2 *
        (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad η z) + η z * PDE.parTimeDeriv η z))
        (ball (0 : Vec d) r ×ˢ Ioc s t)
    · calc _ ≤ ∫ z in ball (0 : Vec d) r ×ˢ Ioc s t,
              (cylSet (d := d) r ε σ).indicator (fun z => K * u.toFun z ^ 2) z :=
            setIntegral_mono_on hint (IntegrableOn.mono_set hind hsub) (hUm.prod measurableSet_Ioc)
              fun z hz => by
                have h := rhs_E13_le hr hε hσ' hσσ hσ1 hB0 hB Λ u.toFun
                  (show z.2 < 0 from hz.2.2.trans_lt ht0)
                simpa only [hKdef, mul_comm, mul_assoc, mul_left_comm] using h
        _ ≤ ∫ z in ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0,
              (cylSet (d := d) r ε σ).indicator (fun z => K * u.toFun z ^ 2) z :=
            setIntegral_mono_set hind
              (Eventually.of_forall fun z => indicator_nonneg
                (fun z _ => mul_nonneg hK0 (sq_nonneg _)) z) (Eventually.of_forall hsub)
        _ = K * I := hindI
    · rw [integral_undef hint]; positivity
  have hG0 : ∀ s' t', 0 ≤ ∫ z in ball (0 : Vec d) r ×ˢ Ioc s' t',
      euclideanSq (u.grad z) * η z ^ 2 := fun s' t' =>
    integral_nonneg fun z => mul_nonneg (EnergyE4.euclideanSq_nonneg' _) (sq_nonneg _)
  have hA0 : ∀ t', 0 ≤ ∫ x in ball (0 : Vec d) r, (u.toFun (x, t') * η (x, t')) ^ 2 :=
    fun t' => integral_nonneg fun x => sq_nonneg _
  have hAs : ∫ x in ball (0 : Vec d) r, (u.toFun (x, s) * η (x, s)) ^ 2 = 0 := by
    simp [hηle (_, s) le_rfl]
  refine ⟨T, hTJ, hTnull, fun t htT => ?_, ?_⟩
  · rcases le_total s t with hst | hts
    · have h := hT s hsT t htT hst
      have h' := hR t htT hst
      have := hG0 s t
      simp only [v, PDE.Parabolic.NashLower.restrictParH1_toFun,
        PDE.Parabolic.NashLower.restrictParH1_grad] at h
      rw [hAs] at h
      linarith
    · have : ∫ x in ball (0 : Vec d) r, (u.toFun (x, t) * η (x, t)) ^ 2 = 0 := by
        simp [hηle (_, t) hts]
      rw [this]; positivity
  · have hf : IntegrableOn (fun z => euclideanSq (u.grad z) * η z ^ 2)
        (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) := by
      refine ((integrable_euclideanSq_grad u).mono_measure
        (Measure.restrict_mono (prod_mono subset_rfl hJsub) le_rfl)).mul_bdd
        ((hηs.continuous.pow 2).aestronglyMeasurable) (c := 1) (Eventually.of_forall fun z => ?_)
      obtain ⟨e0, e1⟩ := cylEta_mem_Icc (d := d) (r := r) (ε := ε) hσ' hσσ hσ1 z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    refine setIntegral_le_of_Ioc hUm hsJ.1.le (hsJ.2) hf
      (fun z => mul_nonneg (EnergyE4.euclideanSq_nonneg' _) (sq_nonneg _))
      (fun z hz => by simp [hηle z hz]) hTnull fun t htT hst ht0 => ?_
    have h := hT s hsT t htT hst.le
    have h' := hR t htT hst.le
    have := hA0 t
    simp only [v, PDE.Parabolic.NashLower.restrictParH1_toFun,
      PDE.Parabolic.NashLower.restrictParH1_grad] at h
    rw [hAs] at h
    linarith

end E17

/-! ### Hölder's and Sobolev's inequalities on a time slice -/

/-- The exponent `4 - 4/2_*` of the Hölder–Sobolev step; `p(d) = 2(1 + (2_* - 2)/2_*)`. -/
def pE (d : ℕ) : ℝ := 4 - 4 / sobExp d

private theorem two_lt_pE (d : ℕ) : 2 < pE d := by
  have h := sobExp_gt_two d
  unfold pE
  have : 4 / sobExp d < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

private theorem enorm_rpow_eq_ofReal {f : Vec d → ℝ} {s : ℝ} (hs : 0 ≤ s) (x : Vec d) :
    ‖f x‖ₑ ^ s = ENNReal.ofReal (|f x| ^ s) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs]

/-- For `v ∈ H¹₀(B_R)` with gradient `g`:
`∫ |v|^p ≤ (C R^{sobPow} ∫ |g|²) (∫ v²)^{1 - 2/2_*}` (Hölder, then Sobolev). -/
theorem holder_sobolev_slice (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
    ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), H01 (ball (0 : Vec d) R) v g →
    ∫⁻ x in ball (0 : Vec d) R, ‖v x‖ₑ ^ pE d ≤
      ENNReal.ofReal (C * R ^ sobPow d * ∫ x in ball (0 : Vec d) R, euclideanSq (g x)) *
        (∫⁻ x in ball (0 : Vec d) R, ‖v x‖ₑ ^ (2 : ℝ)) ^ (1 - 2 / sobExp d) := by
  obtain ⟨C, hC, hS⟩ := sobolev_H01 hd
  refine ⟨C, hC, fun R hR v g hv => ?_⟩
  obtain ⟨hint, hineq⟩ := hS R hR v g hv
  set s := sobExp d with hsdef
  have hs2 : 2 < s := sobExp_gt_two d
  have hs0 : 0 < s := by linarith
  have hpE : pE d = 2 + (2 - 4 / s) := by rw [pE, ← hsdef]; ring
  have hq0 : 0 ≤ 2 - 4 / s := by
    have : 4 / s < 2 := by rw [div_lt_iff₀ hs0]; linarith
    linarith
  have hm : AEMeasurable (fun x => ‖v x‖ₑ) (volume.restrict (ball (0 : Vec d) R)) :=
    hv.1.aestronglyMeasurable.enorm
  have hsplit : ∀ x, ‖v x‖ₑ ^ pE d = ‖v x‖ₑ ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 - 4 / s) := fun x => by
    rw [hpE, ENNReal.rpow_add_of_nonneg 2 (2 - 4 / s) (by norm_num) hq0]
  have hconj : (s / 2).HolderConjugate (s / (s - 2)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ two_pos]; linarith, ?_⟩
    have : s - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : Vec d) R)) hconj
    (hm.pow_const (2 : ℝ)) (hm.pow_const (2 - 4 / s))
  simp only [Pi.mul_apply, ← hsplit] at hH
  have e1 : ∀ x, (‖v x‖ₑ ^ (2 : ℝ)) ^ (s / 2) = ‖v x‖ₑ ^ s := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  have e2 : ∀ x, (‖v x‖ₑ ^ (2 - 4 / s)) ^ (s / (s - 2)) = ‖v x‖ₑ ^ (2 : ℝ) := fun x => by
    rw [← ENNReal.rpow_mul]
    congr 1
    have : s - 2 ≠ 0 := by linarith
    field_simp
    ring
  simp only [e1, e2] at hH
  have hlin : ∫⁻ x in ball (0 : Vec d) R, ‖v x‖ₑ ^ s =
      ENNReal.ofReal (∫ x in ball (0 : Vec d) R, |v x| ^ s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun x => enorm_rpow_eq_ofReal hs0.le x
  have hI0 : 0 ≤ ∫ x in ball (0 : Vec d) R, |v x| ^ s :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : (∫⁻ x in ball (0 : Vec d) R, ‖v x‖ₑ ^ s) ^ (1 / (s / 2)) ≤
      ENNReal.ofReal (C * R ^ sobPow d * ∫ x in ball (0 : Vec d) R, euclideanSq (g x)) := by
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg hI0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 1 / (s / 2) = 2 / s by field_simp]
    exact hineq
  have h2 : (1 : ℝ) / (s / (s - 2)) = 1 - 2 / s := by
    have : s - 2 ≠ 0 := by linarith
    field_simp
  rw [h2] at hH
  exact hH.trans (mul_le_mul' h1 le_rfl)

/-! ### Integration in time: (E.16) before normalization -/

private theorem euclideanSq_smul_add_smul_le (α β : ℝ) (x y : Vec d) :
    euclideanSq (α • x + β • y) ≤ 2 * α ^ 2 * euclideanSq x + 2 * β ^ 2 * euclideanSq y := by
  have h : ∀ i, (α * x i + β * y i) * (α * x i + β * y i) ≤
      2 * α ^ 2 * (x i * x i) + 2 * β ^ 2 * (y i * y i) := fun i => by
    nlinarith [sq_nonneg (α * x i - β * y i)]
  simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

private theorem volume_restrict_prod (U : Set (Vec d)) (J : Set ℝ) :
    volume.restrict (U ×ˢ J) = (volume.restrict U).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem enorm_rpow_two_eq (w : ℝ) : ‖w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (w ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

private theorem pE_div_two (d : ℕ) : pE d / 2 = 1 + (1 - 2 / sobExp d) := by unfold pE; ring

/-- (E.16) before normalization: for `1/2 ≤ σ' < σ ≤ 1` (here `0 < σ' < σ ≤ 1`),
`∫_{σ'V} |u|^p ≤ C r^{sobPow} M^{p/2} (∫_{σV} u²)^{p/2}`, `M = max(1, 1/ε)/(r²(σ - σ')²)`. -/
theorem E16_raw (hd : 0 < d) (Λ : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s, |deriv Real.smoothTransition s| ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : CoefficientField d Λ) {r ε σ' σ : ℝ}, 0 < r → 0 < ε → 0 < σ' → σ' < σ → σ ≤ 1 →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0),
      IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0) →
      ∫⁻ z in cylSet (d := d) r ε σ', ‖u.toFun z‖ₑ ^ pE d ≤
        ENNReal.ofReal (C * r ^ sobPow d * cylM r ε σ' σ ^ (pE d / 2) *
          (∫ z in cylSet (d := d) r ε σ, u.toFun z ^ 2) ^ (pE d / 2)) := by
  obtain ⟨Cs, hCs, hHS⟩ := holder_sobolev_slice hd
  set K0 := 4 / 3 * |Λ| * 1024 + 2 * B with hK0def
  have hK00 : 0 ≤ K0 := by positivity
  set e := 1 - 2 / sobExp d with hedef
  have he0 : 0 ≤ e := by
    have h := sobExp_gt_two d
    have : 2 / sobExp d < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  refine ⟨Cs * (2 * K0) ^ e * (8 * K0 + 2048), by positivity, ?_⟩
  intro a r ε σ' σ hr hε hσ' hσσ hσ1 u hu
  set M := cylM r ε σ' σ with hMdef
  have hM := cylM_pos (r := r) (ε := ε) hr hσσ
  set I := ∫ z in cylSet (d := d) r ε σ, u.toFun z ^ 2 with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  set η := cylEta (d := d) r ε σ' σ with hηdef
  set J := Ioo (-(ε * r ^ 2)) 0 with hJdef
  have hUm : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball_zero r
  have hJsub : J ⊆ Ioc (-(ε * r ^ 2)) 0 := Ioo_subset_Ioc_self
  obtain ⟨T, hTJ, hTnull, hTA, hTG⟩ := energy_E17 hr hε hσ' hσσ hσ1 a hB0 hB u hu
  have hηs := cylEta_contDiff (d := d) (ε := ε) hr hσ' hσσ
  -- the bound `h` for `|∇(uη)|²`
  set h : Vec d × ℝ → ℝ := fun z => 2 * (euclideanSq (u.grad z) * η z ^ 2) +
    2048 * M * (cylSet (d := d) r ε σ).indicator (fun z => u.toFun z ^ 2) z with hhdef
  have hmU : volume.restrict ((ball (0 : Vec d) r) ×ˢ J) ≤
      volume.restrict ((ball (0 : Vec d) r) ×ˢ Ioc (-(ε * r ^ 2)) 0) :=
    Measure.restrict_mono (prod_mono subset_rfl hJsub) le_rfl
  have hu2 : Integrable (fun z => u.toFun z ^ 2) (volume.restrict ((ball (0 : Vec d) r) ×ˢ J)) :=
    (u.memL2.mono_measure hmU).integrable_sq
  have hGint : Integrable (fun z => euclideanSq (u.grad z) * η z ^ 2)
      (volume.restrict ((ball (0 : Vec d) r) ×ˢ J)) := by
    refine ((integrable_euclideanSq_grad u).mono_measure hmU).mul_bdd
      ((hηs.continuous.pow 2).aestronglyMeasurable) (c := 1) (Eventually.of_forall fun z => ?_)
    obtain ⟨e0, e1⟩ := cylEta_mem_Icc (d := d) (r := r) (ε := ε) hσ' hσσ hσ1 z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hh_int : Integrable h (volume.restrict ((ball (0 : Vec d) r) ×ˢ J)) :=
    (hGint.const_mul 2).add ((hu2.indicator (measurableSet_cylSet r ε σ)).const_mul _)
  have hh0 : ∀ z, 0 ≤ h z := fun z => by
    have := indicator_nonneg (fun z _ => sq_nonneg (u.toFun z)) z
      (s := cylSet (d := d) r ε σ)
    have := mul_nonneg (EnergyE4.euclideanSq_nonneg' (u.grad z)) (sq_nonneg (η z))
    simp only [hhdef]; positivity
  have hh_le : ∫ z in (ball (0 : Vec d) r) ×ˢ J, h z ≤ (8 * K0 + 2048) * M * I := by
    have e1 : ∫ z in (ball (0 : Vec d) r) ×ˢ J, h z =
        2 * (∫ z in (ball (0 : Vec d) r) ×ˢ J, euclideanSq (u.grad z) * η z ^ 2) +
        2048 * M * ∫ z in (ball (0 : Vec d) r) ×ˢ J,
          (cylSet (d := d) r ε σ).indicator (fun z => u.toFun z ^ 2) z := by
      rw [integral_add (hGint.const_mul 2)
        ((hu2.indicator (measurableSet_cylSet r ε σ)).const_mul _), integral_const_mul,
        integral_const_mul]
    have e2 : ∫ z in (ball (0 : Vec d) r) ×ˢ J,
        (cylSet (d := d) r ε σ).indicator (fun z => u.toFun z ^ 2) z = I := by
      rw [setIntegral_indicator (measurableSet_cylSet r ε σ),
        inter_eq_right.2 (cylSet_subset hr hε hσ1)]
    rw [e1, e2]
    have : 2 * (∫ z in (ball (0 : Vec d) r) ×ˢ J, euclideanSq (u.grad z) * η z ^ 2) ≤
        2 * (4 * (K0 * M) * I) := by
      have := hTG; simp only [← hK0def, ← hMdef, ← hIdef] at this; linarith
    nlinarith
  -- pointwise: `|∇(uη)|² ≤ h` at negative times
  have hpt : ∀ z : Vec d × ℝ, z.2 < 0 →
      euclideanSq (η z • u.grad z + u.toFun z • PDE.parSpaceGrad η z) ≤ h z := by
    intro z hz0
    refine (euclideanSq_smul_add_smul_le _ _ _ _).trans ?_
    have h2 : 2 * u.toFun z ^ 2 * euclideanSq (PDE.parSpaceGrad η z) ≤
        2048 * M * (cylSet (d := d) r ε σ).indicator (fun z => u.toFun z ^ 2) z := by
      by_cases hz : z ∈ cylSet (d := d) r ε σ
      · rw [indicator_of_mem hz]
        have := euclideanSq_grad_cylEta_le (d := d) (ε := ε) hr hσ' hσσ z
        have := sq_nonneg (u.toFun z)
        nlinarith
      · rw [indicator_of_notMem hz]
        have hev := cylEta_eventually_zero (d := d) hr hε hσ' hσσ hz0 hz
        rw [(fderiv_eq_zero_of_eventuallyEq_zero hev).1, euclideanSq_zero']
        simp
    simp only [hhdef]
    linarith [h2]
  -- measurability
  have huJ : AEStronglyMeasurable u.toFun (volume.restrict ((ball (0 : Vec d) r) ×ˢ J)) :=
    (u.memL2.mono_measure hmU).aestronglyMeasurable
  have hFm : AEMeasurable (fun z => ‖u.toFun z * η z‖ₑ ^ pE d)
      (volume.restrict ((ball (0 : Vec d) r) ×ˢ J)) :=
    ((huJ.mul hηs.continuous.aestronglyMeasurable).enorm).pow_const _
  have hhm : AEMeasurable (fun z => ENNReal.ofReal (h z))
      (volume.restrict ((ball (0 : Vec d) r) ×ˢ J)) :=
    hh_int.aemeasurable.ennreal_ofReal
  rw [volume_restrict_prod] at hFm hhm hh_int
  -- step 1: `η = 1` on `σ'V`
  have hstep1 : ∫⁻ z in cylSet (d := d) r ε σ', ‖u.toFun z‖ₑ ^ pE d ≤
      ∫⁻ z in (ball (0 : Vec d) r) ×ˢ J, ‖u.toFun z * η z‖ₑ ^ pE d := by
    have hsub : cylSet (d := d) r ε σ' ⊆ (ball (0 : Vec d) r) ×ˢ J := by
      refine prod_mono (ball_zero_subset_ball_zero' (by nlinarith)) fun t ht => ⟨?_, ht.2⟩
      have : ε * σ' * r ^ 2 ≤ ε * r ^ 2 := by
        have := mul_pos hε (pow_pos hr 2); nlinarith
      linarith [ht.1]
    rw [setLIntegral_congr_fun (measurableSet_cylSet r ε σ') (g := fun z =>
      ‖u.toFun z * η z‖ₑ ^ pE d) fun z hz => by
        simp only
        rw [show η z = 1 from cylEta_eq_one hr hε hσ' hσσ hz.1 hz.2.1.le, mul_one]]
    exact lintegral_mono_set hsub
  -- the slices
  have hTae : ∀ᵐ t ∂(volume.restrict J), t ∈ T := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine (ae_iff).2 (measure_mono_null (fun t ht => ?_) hTnull)
    exact ⟨(not_imp.1 ht).1, (not_imp.1 ht).2⟩
  have hKc : IsCompact (tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r))) :=
    PDE.canonicalBallCutoff_hasCompactSupport (by positivity) (mul_lt_mul_of_pos_right hσσ hr)
  have hKU : tsupport (PDE.canonicalBallCutoff (0 : Vec d) (σ' * r) (σ * r)) ⊆
      (ball (0 : Vec d) r) :=
    (cylEta_tsupport_subset hr hσ' hσσ).trans (ball_zero_subset_ball_zero' (by nlinarith))
  have hH := ae_restrict_of_ae_restrict_of_subset hJsub
    (ae_H01_slice hr u hηs hKc hKU fun x t hx => cylEta_eq_zero_of_notMem hx t)
  set c := ENNReal.ofReal (Cs * r ^ sobPow d) * ENNReal.ofReal (2 * (K0 * M) * I) ^ e with hcdef
  have hslice : ∀ᵐ t ∂(volume.restrict J),
      ∫⁻ x in (ball (0 : Vec d) r), ‖u.toFun (x, t) * η (x, t)‖ₑ ^ pE d ≤
      c * ∫⁻ x in (ball (0 : Vec d) r), ENNReal.ofReal (h (x, t)) := by
    filter_upwards [hTae, hH, hh_int.prod_left_ae, ae_restrict_mem measurableSet_Ioo]
      with t htT htH hti htJ
    have hS := hHS r hr _ _ htH
    have hA : ∫⁻ x in (ball (0 : Vec d) r), ‖u.toFun (x, t) * η (x, t)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * (K0 * M) * I) := by
      rw [show (fun x => ‖u.toFun (x, t) * η (x, t)‖ₑ ^ (2 : ℝ)) =
          fun x => ENNReal.ofReal ((u.toFun (x, t) * η (x, t)) ^ 2) from
          funext fun x => enorm_rpow_two_eq _,
        ← ofReal_integral_eq_lintegral_ofReal htH.1.integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hTA t htT)
    have hG : ∫ x in (ball (0 : Vec d) r), euclideanSq (η (x, t) • u.grad (x, t) +
        u.toFun (x, t) • PDE.parSpaceGrad η (x, t)) ≤ ∫ x in (ball (0 : Vec d) r), h (x, t) :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => EnergyE4.euclideanSq_nonneg' _) hti
        (Eventually.of_forall fun x => hpt (x, t) htJ.2)
    have hGc : ENNReal.ofReal (Cs * r ^ sobPow d *
        ∫ x in (ball (0 : Vec d) r), euclideanSq (η (x, t) •
        u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad η (x, t))) ≤
        ENNReal.ofReal (Cs * r ^ sobPow d) *
          ∫⁻ x in (ball (0 : Vec d) r), ENNReal.ofReal (h (x, t)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hti (Eventually.of_forall fun x => hh0 _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG (by positivity))
    calc ∫⁻ x in (ball (0 : Vec d) r), ‖u.toFun (x, t) * η (x, t)‖ₑ ^ pE d
        ≤ _ := hS
      _ ≤ ENNReal.ofReal (Cs * r ^ sobPow d) *
            (∫⁻ x in (ball (0 : Vec d) r), ENNReal.ofReal (h (x, t))) *
            ENNReal.ofReal (2 * (K0 * M) * I) ^ e :=
          mul_le_mul' hGc (ENNReal.rpow_le_rpow hA he0)
      _ = c * ∫⁻ x in (ball (0 : Vec d) r), ENNReal.ofReal (h (x, t)) := by rw [hcdef]; ring
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he0 ENNReal.ofReal_ne_top)
  have hmain : ∫⁻ z in cylSet (d := d) r ε σ', ‖u.toFun z‖ₑ ^ pE d ≤
      c * ENNReal.ofReal ((8 * K0 + 2048) * M * I) := by
    refine hstep1.trans ?_
    rw [volume_restrict_prod, lintegral_prod_symm _ hFm]
    refine (lintegral_mono_ae hslice).trans ?_
    rw [lintegral_const_mul' _ _ hc, ← lintegral_prod_symm _ hhm,
      ← ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh0),
      ← volume_restrict_prod]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hh_le)
  refine hmain.trans (le_of_eq ?_)
  rw [hcdef, ENNReal.ofReal_rpow_of_nonneg (by positivity) he0, ← ENNReal.ofReal_mul
    (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsplit : (2 * (K0 * M) * I) ^ e = (2 * K0) ^ e * M ^ e * I ^ e := by
    rw [show 2 * (K0 * M) * I = 2 * K0 * M * I by ring, Real.mul_rpow (by positivity) hI0,
      Real.mul_rpow (by positivity) hM.le]
  have hM' : M ^ (1 + e) = M * M ^ e := by rw [Real.rpow_add' hM.le (by linarith), Real.rpow_one]
  have hI' : I ^ (1 + e) = I * I ^ e := by rw [Real.rpow_add' hI0 (by linarith), Real.rpow_one]
  rw [pE_div_two, ← hedef, hsplit, hM', hI']
  ring

/-! ### (E.16) in normalized norms -/

/-- The powers of `r` cancel: `sobPow - p + (d + 2)(p/2 - 1) = 0`. -/
private theorem exponent_cancel (hd : 0 < d) :
    sobPow d + 2 * (-(pE d / 2)) + ((d + 2 : ℕ) : ℝ) * (pE d / 2 - 1) = 0 := by
  unfold pE sobPow sobExp
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · interval_cases d <;> norm_num
  · have hd1 : d ≠ 1 := by omega
    have hd2 : d ≠ 2 := by omega
    have hd3 : ¬ d ≤ 2 := by omega
    have hr : ((d : ℝ) - 2) ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast h3
      linarith
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    simp only [hd1, hd2, hd3, ite_false]
    push_cast
    field_simp
    ring

private theorem r_cancel (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    r ^ sobPow d * (r ^ 2) ^ (-(pE d / 2)) * (r ^ (d + 2)) ^ (pE d / 2 - 1) = 1 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_natCast r (d + 2), ← Real.rpow_mul hr.le,
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
  push_cast
  rw [show sobPow d + 2 * -(pE d / 2) + ((d : ℝ) + 2) * (pE d / 2 - 1) = 0 by
    have := exponent_cancel (d := d) hd; push_cast at this; linarith]
  exact Real.rpow_zero r

/-- The volume of the ball `B_r(0)` is `r^d |B_1|`. Used by Lemma E.7. -/
theorem volume_ball_zero_eq (r : ℝ) (hr : 0 < r) :
    volume (ball (0 : Vec d) r) =
      ENNReal.ofReal (r ^ d * (volume (ball (0 : Vec d) 1)).toReal) := by
  have h := volume_ball_zero_mul (d := d) hr 1
  rw [mul_one] at h
  rw [h, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (volume_ball_zero_ne_top 1)]

/-- The unit ball has positive volume. Used by Lemma E.7. -/
theorem volume_ball_one_pos : 0 < (volume (ball (0 : Vec d) 1)).toReal := by
  refine ENNReal.toReal_pos ?_ (volume_ball_zero_ne_top 1)
  refine (EnergyE4.isOpen_ball_zero (d := d) one_pos).measure_ne_zero volume ⟨0, ?_⟩
  simp [ball, euclideanNorm, euclideanSq, dot]

/-- The volume of the cylinder `B_r × (−εr², 0)`. Used by Lemma E.7. -/
theorem volume_cyl_eq {r ε : ℝ} (hr : 0 < r) :
    volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) =
      ENNReal.ofReal ((volume (ball (0 : Vec d) 1)).toReal * ε * r ^ (d + 2)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_ball_zero_eq r hr, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by have := volume_ball_one_pos (d := d); positivity)]
  congr 1
  ring

/-- The normalized measure `|V|⁻¹ dx dt` on `V = (-εr², 0) × B_r`. -/
def muV (r ε : ℝ) : Measure (Vec d × ℝ) :=
  (volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0))⁻¹ •
    volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0)

private theorem muV_restrict {r ε : ℝ} {S : Set (Vec d × ℝ)} (hS : MeasurableSet S)
    (hSV : S ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) :
    (muV r ε).restrict S =
      (volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0))⁻¹ • volume.restrict S := by
  rw [muV, Measure.restrict_smul, Measure.restrict_restrict hS, inter_eq_left.2 hSV]

private theorem cylSet_mono {r ε a b : ℝ} (hr : 0 < r) (hε : 0 < ε) (hab : a ≤ b) :
    cylSet (d := d) r ε a ⊆ cylSet (d := d) r ε b := by
  refine prod_mono (ball_zero_subset_ball_zero' (by nlinarith)) fun t ht => ⟨?_, ht.2⟩
  have : ε * a * r ^ 2 ≤ ε * b * r ^ 2 := by
    have := mul_pos hε (pow_pos hr 2); nlinarith
  linarith [ht.1]

private theorem cylSet_subset_V {r ε a : ℝ} (hr : 0 < r) (hε : 0 < ε) (ha : a ≤ 1) :
    cylSet (d := d) r ε a ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 := by
  have h := cylSet_mono (d := d) hr hε ha
  simpa [cylSet] using h

/-- The `L²(S; μ)` norm, `S ⊆ V`, as a real expression. -/
private theorem eLpNorm_two_muV {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {S : Set (Vec d × ℝ)}
    (hS : MeasurableSet S) (hSV : S ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict S)) :
    eLpNorm f 2 ((muV r ε).restrict S) = ENNReal.ofReal ((∫ z in S, f z ^ 2) /
      ((volume (ball (0 : Vec d) 1)).toReal * ε * r ^ (d + 2))) ^ (1 / 2 : ℝ) := by
  have hW : 0 < (volume (ball (0 : Vec d) 1)).toReal * ε * r ^ (d + 2) := by
    have := volume_ball_one_pos (d := d); positivity
  rw [muV_restrict hS hSV, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hf.aestronglyMeasurable.smul_measure _),
    lintegral_smul_measure, volume_cyl_eq hr, ← ENNReal.ofReal_inv_of_pos hW]
  simp only [ENNReal.toReal_ofNat]
  rw [show (fun z => ‖f z‖ₑ ^ (2 : ℝ)) = fun z => ENNReal.ofReal (f z ^ 2) from
      funext fun z => enorm_rpow_two_eq _,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun z => sq_nonneg _), smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  exact (div_eq_inv_mul _ _).symm

/-- **(E.16)**: `‖u‖_{L^p(σ'V; μ)} ≤ A (σ - σ')⁻¹ ‖u‖_{L²(σV; μ)}` with `p = p(d) > 2`. -/
theorem E16 (hd : 0 < d) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧
    ∀ (a : CoefficientField d Λ) {r σ' σ : ℝ}, 0 < r → 0 < σ' → σ' < σ → σ ≤ 1 →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0),
      IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0) →
      eLpNorm u.toFun (ENNReal.ofReal (pE d)) ((muV r ε).restrict (cylSet (d := d) r ε σ')) ≤
        ENNReal.ofReal (A * (σ - σ') ^ (-(1 : ℝ))) *
          eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε σ)) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨C, hC, hE⟩ := E16_raw hd Λ hB0 hB
  set p := pE d with hpdef
  have hp2 : 2 < p := two_lt_pE d
  have hp0 : 0 < p := by linarith
  set P := p / 2 with hPdef
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := volume_ball_one_pos
  set mx := max 1 (1 / ε) with hmxdef
  have hmx : 0 < mx := lt_max_of_lt_left one_pos
  set A0 := C * mx ^ P * (ω * ε) ^ (P - 1) + 1 with hA0def
  have hA0 : 0 < A0 := by positivity
  refine ⟨A0 ^ (1 / p), by positivity, ?_⟩
  intro a r σ' σ hr hσ' hσσ hσ1 u hu
  set δ := σ - σ' with hδdef
  have hδ : 0 < δ := sub_pos.2 hσσ
  set W := ω * ε * r ^ (d + 2) with hWdef
  have hW : 0 < W := by positivity
  set I := ∫ z in cylSet (d := d) r ε σ, u.toFun z ^ 2 with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have hsubV : cylSet (d := d) r ε σ ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 :=
    cylSet_subset_V hr hε hσ1
  have hsubV' : cylSet (d := d) r ε σ' ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 :=
    cylSet_subset_V hr hε (hσσ.le.trans hσ1)
  have hmem : MemLp u.toFun 2 (volume.restrict (cylSet (d := d) r ε σ)) :=
    u.memL2.mono_measure (Measure.restrict_mono (hsubV.trans
      (prod_mono subset_rfl Ioo_subset_Ioc_self)) le_rfl)
  rw [eLpNorm_two_muV hr hε (measurableSet_cylSet r ε σ) hsubV hmem]
  rw [muV_restrict (measurableSet_cylSet r ε σ') hsubV',
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
      ((u.memL2.mono_measure (Measure.restrict_mono (hsubV'.trans
        (prod_mono subset_rfl Ioo_subset_Ioc_self)) le_rfl)).aestronglyMeasurable.smul_measure _),
    lintegral_smul_measure, volume_cyl_eq hr, ← ENNReal.ofReal_inv_of_pos hW,
    ENNReal.toReal_ofReal hp0.le]
  have hraw := hE a hr hε hσ' hσσ hσ1 u hu
  set Y := C * r ^ sobPow d * cylM r ε σ' σ ^ P * I ^ P with hYdef
  have hY0 : 0 ≤ Y := by
    have := cylM_pos (r := r) (ε := ε) hr hσσ
    positivity
  have h1 : (ENNReal.ofReal W⁻¹ • ∫⁻ z in cylSet (d := d) r ε σ', ‖u.toFun z‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((W⁻¹ * Y) ^ (1 / p)) := by
    rw [smul_eq_mul, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hraw) (by positivity)
  refine h1.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the real inequality `(Y/W)^{1/p} ≤ A0^{1/p} δ⁻¹ (I/W)^{1/2}`
  have hM : cylM r ε σ' σ = mx * (r ^ 2) ⁻¹ * (δ ^ 2)⁻¹ := by
    rw [cylM, ← hmxdef, ← hδdef]; field_simp
  have key : W⁻¹ * Y ≤ (A0 ^ (1 / p) * δ ^ (-(1 : ℝ)) * (I / W) ^ (1 / 2 : ℝ)) ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hA0.le, ← Real.rpow_mul hδ.le,
      ← Real.rpow_mul (by positivity), show 1 / p * p = 1 by field_simp, Real.rpow_one,
      show (1 / 2 : ℝ) * p = P by rw [hPdef]; ring, show -(1 : ℝ) * p = -p by ring,
      Real.div_rpow hI0 hW.le]
    rw [hYdef, hM, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hr' := r_cancel (d := d) hd hr
    rw [← hpdef, ← hPdef] at hr'
    have hδp : (δ ^ 2)⁻¹ ^ P = δ ^ (-p) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le,
        ← Real.rpow_neg hδ.le]
      congr 1
      rw [hPdef]; push_cast; ring
    have hWP : W ^ P = W * (ω * ε) ^ (P - 1) * (r ^ (d + 2)) ^ (P - 1) := by
      rw [hWdef, Real.mul_rpow (by positivity) (by positivity)]
      have e1 : (ω * ε) ^ P = (ω * ε) * (ω * ε) ^ (P - 1) := by
        rw [← Real.rpow_one_add' (by positivity) (by linarith)]; ring_nf
      have e2 : (r ^ (d + 2)) ^ P = r ^ (d + 2) * (r ^ (d + 2)) ^ (P - 1) := by
        rw [← Real.rpow_one_add' (by positivity) (by linarith)]; ring_nf
      rw [e1, e2]; ring
    have hrinv : (r ^ 2)⁻¹ ^ P = (r ^ 2) ^ (-P) := by
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
    rw [hδp, hrinv, div_eq_mul_inv (I ^ P), ← Real.inv_rpow hW.le, Real.inv_rpow hW.le, hWP]
    have hWne : W ≠ 0 := hW.ne'
    have hq : 0 < (ω * ε) ^ (P - 1) * (r ^ (d + 2)) ^ (P - 1) := by positivity
    have hgoal : W⁻¹ * (C * r ^ sobPow d * (mx ^ P * (r ^ 2) ^ (-P) * δ ^ (-p)) * I ^ P) =
        (C * mx ^ P * (ω * ε) ^ (P - 1)) * δ ^ (-p) * (I ^ P *
          (W * (ω * ε) ^ (P - 1) * (r ^ (d + 2)) ^ (P - 1))⁻¹) := by
      have hab : r ^ sobPow d * (r ^ 2) ^ (-P) = ((r ^ (d + 2)) ^ (P - 1))⁻¹ :=
        eq_inv_of_mul_eq_one_left hr'
      have hc : (r ^ (d + 2)) ^ (P - 1) ≠ 0 := by positivity
      have hoe : (ω * ε) ^ (P - 1) ≠ 0 := by positivity
      calc W⁻¹ * (C * r ^ sobPow d * (mx ^ P * (r ^ 2) ^ (-P) * δ ^ (-p)) * I ^ P) =
          W⁻¹ * (C * (r ^ sobPow d * (r ^ 2) ^ (-P)) * mx ^ P * δ ^ (-p) * I ^ P) := by ring
        _ = _ := by
          rw [hab]
          field_simp
          try ring
    rw [hgoal]
    have hIP : 0 ≤ I ^ P * (W * (ω * ε) ^ (P - 1) * (r ^ (d + 2)) ^ (P - 1))⁻¹ := by positivity
    have hδ0 : 0 ≤ δ ^ (-p) := by positivity
    have : C * mx ^ P * (ω * ε) ^ (P - 1) ≤ A0 := by rw [hA0def]; linarith
    calc _ ≤ A0 * δ ^ (-p) * (I ^ P * (W * (ω * ε) ^ (P - 1) * (r ^ (d + 2)) ^ (P - 1))⁻¹) := by
          gcongr
      _ = _ := by ring
  calc (W⁻¹ * Y) ^ (1 / p)
      ≤ ((A0 ^ (1 / p) * δ ^ (-(1 : ℝ)) * (I / W) ^ (1 / 2 : ℝ)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) key (by positivity)
    _ = A0 ^ (1 / p) * δ ^ (-(1 : ℝ)) * (I / W) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), show p * (1 / p) = 1 by field_simp, Real.rpow_one]

/-! ### (E.15) from the `L²` bound on `(19/30)V`, by Lemma E.4 (cf. (E.17)) -/

private theorem cylM_E15 {r ε : ℝ} (hr : 0 < r) :
    cylM r ε (3 / 5) (19 / 30) = 900 * max 1 (1 / ε) / r ^ 2 := by
  unfold cylM; field_simp; ring

private theorem euclideanClosedBall_subset {r : ℝ} (hr : 0 < r) :
    PDE.euclideanClosedBall (0 : Vec d) (r / 2) ⊆ ball (0 : Vec d) (3 / 5 * r) := by
  intro x hx
  have hx' : euclideanSq x ≤ (r / 2) ^ 2 := by
    have h := hx
    simp only [PDE.euclideanClosedBall, PDE.euclideanSqDist, sub_zero, Set.mem_ofPred_eq] at h
    exact h
  refine (EnergyE4.mem_ball_zero_iff_sq (by positivity)).2 ?_
  nlinarith

private theorem ball_half_subset_euclideanClosedBall {r : ℝ} (hr : 0 < r) :
    ball (0 : Vec d) (r / 2) ⊆ PDE.euclideanClosedBall (0 : Vec d) (r / 2) := by
  intro x hx
  have h := (EnergyE4.mem_ball_zero_iff_sq (by positivity)).1 hx
  show PDE.vecNormSq (x - 0) ≤ (r / 2) ^ 2
  rw [sub_zero]
  exact h.le

/-- The step `(E.17) ⟹ (E.15)`: `‖u(0, ·)‖_{L̲²(B_{r/2})} ≤ C ‖u‖_{L²((19/30)V; μ)}`, by the energy
estimate of Lemma E.4 between `-ε(3/5)r²`-late times and `t → 0` (weak continuity of `u`). -/
theorem E15_of_L2 (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ Cf : ℝ, 0 ≤ Cf ∧
    ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0),
      IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0) →
      normalizedLqNorm (ball (0 : Vec d) (r / 2)) 2 (fun x => ENNReal.ofReal |u.toFun (x, 0)|) ≤
        ENNReal.ofReal Cf *
          eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε (19 / 30))) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_deriv_smoothTransition_le
  set K0 := 4 / 3 * |Λ| * 1024 + 2 * B with hK0def
  set mx := max 1 (1 / ε) with hmxdef
  have hmx : 0 < mx := lt_max_of_lt_left one_pos
  set Cf2 := 1800 * K0 * mx * 2 ^ d * ε with hCf2def
  refine ⟨Cf2 ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro a r hr u hu
  have hσ' : (0 : ℝ) < 3 / 5 := by norm_num
  have hσσ : (3 / 5 : ℝ) < 19 / 30 := by norm_num
  have hσ1 : (19 / 30 : ℝ) ≤ 1 := by norm_num
  obtain ⟨T, hTJ, hTnull, hTA, -⟩ := energy_E17 hr hε hσ' hσσ hσ1 a hB0 hB u hu
  set I := ∫ z in cylSet (d := d) r ε (19 / 30), u.toFun z ^ 2 with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  set Kc := 2 * ((4 / 3 * |Λ| * 1024 + 2 * B) * cylM r ε (3 / 5) (19 / 30)) * I with hKcdef
  have hUm : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball_zero r
  set Kb := PDE.euclideanClosedBall (0 : Vec d) (r / 2) with hKbdef
  have hKc : IsCompact Kb := PDE.isCompact_euclideanClosedBall 0 (by positivity)
  have hKm : MeasurableSet Kb := hKc.isClosed.measurableSet
  have hK35 : Kb ⊆ ball (0 : Vec d) (3 / 5 * r) := euclideanClosedBall_subset hr
  have hKU : Kb ⊆ (ball (0 : Vec d) r) := hK35.trans (ball_zero_subset_ball_zero' (by nlinarith))
  have h0I : (0 : ℝ) ∈ Ioc (-(ε * r ^ 2)) 0 := ⟨by have := mul_pos hε (pow_pos hr 2); linarith,
    le_rfl⟩
  have hu0 : MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict Kb) :=
    u.sliceL2loc 0 h0I Kb hKc hKU
  set Y := ∫ x in Kb, u.toFun (x, 0) ^ 2 with hYdef
  -- slices in `L²(B_r)` for a.e. `t`
  have hsl := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
    (ae_slice_memLp_restrict hUm u.memL2)
  have hTae : ∀ᵐ t ∂(volume.restrict (Ioo (-(ε * r ^ 2)) 0)), t ∈ T := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine (ae_iff).2 (measure_mono_null (fun t ht => ?_) hTnull)
    exact ⟨(not_imp.1 ht).1, (not_imp.1 ht).2⟩
  have hgood := hTae.and hsl
  rw [ae_restrict_iff' measurableSet_Ioo] at hgood
  -- for good `t ≥ -ε(3/5)r²`: `∫_K u(t)² ≤ Kc`
  have hbound : ∀ t, t ∈ T →
      MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) r)) →
      -(ε * (3 / 5) * r ^ 2) ≤ t → ∫ x in Kb, u.toFun (x, t) ^ 2 ≤ Kc := by
    intro t htT hmt ht
    have hA := hTA t htT
    have heq : ∫ x in Kb, u.toFun (x, t) ^ 2 =
        ∫ x in Kb, (u.toFun (x, t) * cylEta r ε (3 / 5) (19 / 30) (x, t)) ^ 2 :=
      setIntegral_congr_fun hKm fun x hx => by
        rw [cylEta_eq_one hr hε hσ' hσσ (hK35 hx) ht, mul_one]
    rw [heq]
    refine le_trans ?_ hA
    have hηs := cylEta_contDiff (d := d) (ε := ε) hr hσ' hσσ
    have hint : Integrable (fun x => (u.toFun (x, t) * cylEta r ε (3 / 5) (19 / 30) (x, t)) ^ 2)
        (volume.restrict (ball (0 : Vec d) r)) := by
      refine hmt.integrable_sq.mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact ((hmt.aestronglyMeasurable.mul ((hηs.continuous.comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable)).pow 2)
      · obtain ⟨e0, e1⟩ := cylEta_mem_Icc (d := d) (r := r) (ε := ε) hσ' hσσ hσ1 (x, t)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have h0 := sq_nonneg (u.toFun (x, t))
        have h1 : cylEta (d := d) r ε (3 / 5) (19 / 30) (x, t) ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    exact setIntegral_mono_set hint (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hKU)
  -- a sequence of good times tending to `0`
  have hex : ∀ n : ℕ, ∃ t,
      (t ∈ T ∧ MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) r))) ∧
      max (-(ε * (3 / 5) * r ^ 2)) (-(1 / ((n : ℝ) + 1))) < t ∧ t < 0 := by
    intro n
    by_contra h
    push Not at h
    have hm : max (-(ε * (3 / 5) * r ^ 2)) (-(1 / ((n : ℝ) + 1))) < 0 :=
      max_lt (by have := mul_pos hε (pow_pos hr 2); nlinarith)
        (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)
    have hlow : -(ε * r ^ 2) ≤ max (-(ε * (3 / 5) * r ^ 2)) (-(1 / ((n : ℝ) + 1))) :=
      (by have := mul_pos hε (pow_pos hr 2); nlinarith :
        -(ε * r ^ 2) ≤ -(ε * (3 / 5) * r ^ 2)).trans
        (le_max_left _ _)
    have hsub : Ioo (max (-(ε * (3 / 5) * r ^ 2)) (-(1 / ((n : ℝ) + 1)))) 0 ⊆
        {t | ¬(t ∈ Ioo (-(ε * r ^ 2)) 0 → t ∈ T ∧
          MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) r)))} :=
      fun t ht hgt => (not_le.2 ht.2) (h t (hgt ⟨hlow.trans_lt ht.1, ht.2⟩) ht.1)
    have h0 := measure_mono_null hsub ((ae_iff).1 hgood)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  choose t ht using hex
  have htlim : Tendsto t atTop (𝓝[Ioc (-(ε * r ^ 2)) 0] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨?_, (ht n).2.2.le⟩⟩
    · have hn : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
        rwa [neg_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn tendsto_const_nhds
        (fun n => ((le_max_right _ _).trans_lt (ht n).2.1).le) (fun n => (ht n).2.2.le)
    · have := mul_pos hε (pow_pos hr 2)
      have h1 := (le_max_left _ _).trans_lt (ht n).2.1
      nlinarith
  -- the test function `ψ = 1_K u(0)`
  set ψ := Kb.indicator (fun x => u.toFun (x, 0)) with hψdef
  have hψ : PDE.IsL2c (ball (0 : Vec d) r) ψ := by
    refine ⟨?_, Kb, hKc, hKU, fun x hx => indicator_of_notMem hx _⟩
    show MemLp ψ 2 (volume.restrict (ball (0 : Vec d) r))
    rw [hψdef, memLp_indicator_iff_restrict hKm, Measure.restrict_restrict hKm,
      inter_eq_left.2 hKU]
    exact hu0
  have hcont := u.weakCont ψ hψ
  have hlim := ((hcont 0 h0I).tendsto).comp htlim
  have hpair : ∀ s : ℝ, ∫ x in (ball (0 : Vec d) r), u.toFun (x, s) * ψ x =
      ∫ x in Kb, u.toFun (x, s) * u.toFun (x, 0) :=
    fun s => by
      rw [show (fun x => u.toFun (x, s) * ψ x) =
          Kb.indicator (fun x => u.toFun (x, s) * u.toFun (x, 0)) from
          funext fun x => (indicator_mul_right Kb (fun x => u.toFun (x, s)) _).symm,
        setIntegral_indicator hKm, inter_eq_right.2 hKU]
  have hY : Y ≤ Kc := by
    have hle : ∀ n, ∫ x in Kb, u.toFun (x, t n) * u.toFun (x, 0) ≤ Kc / 2 + Y / 2 := by
      intro n
      have hmt : MemLp (fun x => u.toFun (x, t n)) 2 (volume.restrict Kb) :=
        (ht n).1.2.mono_measure (Measure.restrict_mono hKU le_rfl)
      have h1 := hbound (t n) (ht n).1.1 (ht n).1.2 ((le_max_left _ _).trans_lt (ht n).2.1).le
      calc ∫ x in Kb, u.toFun (x, t n) * u.toFun (x, 0)
          ≤ ∫ x in Kb, (u.toFun (x, t n) ^ 2 / 2 + u.toFun (x, 0) ^ 2 / 2) :=
            integral_mono (hmt.integrable_mul hu0)
              ((hmt.integrable_sq.div_const 2).add (hu0.integrable_sq.div_const 2))
              fun x => by nlinarith [sq_nonneg (u.toFun (x, t n) - u.toFun (x, 0))]
        _ = (∫ x in Kb, u.toFun (x, t n) ^ 2) / 2 + Y / 2 := by
            rw [integral_add (hmt.integrable_sq.div_const 2) (hu0.integrable_sq.div_const 2),
              integral_div, integral_div]
        _ ≤ Kc / 2 + Y / 2 := by linarith
    have hlim' : Tendsto (fun n => ∫ x in Kb, u.toFun (x, t n) * u.toFun (x, 0)) atTop (𝓝 Y) := by
      have e : ∫ x in (ball (0 : Vec d) r), u.toFun (x, 0) * ψ x = Y := by
        rw [hpair]; exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq])
      rw [← e]
      simpa only [Function.comp_def, hpair] using hlim
    have := le_of_tendsto' hlim' hle
    linarith
  -- normalization
  have hball : ball (0 : Vec d) (r / 2) ⊆ Kb := ball_half_subset_euclideanClosedBall hr
  have hu0b : MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) (r / 2))) :=
    hu0.mono_measure (Measure.restrict_mono hball le_rfl)
  set Y' := ∫ x in ball (0 : Vec d) (r / 2), u.toFun (x, 0) ^ 2 with hY'def
  have hY'Y : Y' ≤ Y := setIntegral_mono_set hu0.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hball)
  have hY'0 : 0 ≤ Y' := integral_nonneg fun x => sq_nonneg _
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := volume_ball_one_pos
  have hsubV : cylSet (d := d) r ε (19 / 30) ⊆ ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 :=
    cylSet_subset_V hr hε hσ1
  have hmem : MemLp u.toFun 2 (volume.restrict (cylSet (d := d) r ε (19 / 30))) :=
    u.memL2.mono_measure (Measure.restrict_mono (hsubV.trans
      (prod_mono subset_rfl Ioo_subset_Ioc_self)) le_rfl)
  rw [eLpNorm_two_muV hr hε (measurableSet_cylSet r ε _) hsubV hmem]
  have hL : normalizedLqNorm (ball (0 : Vec d) (r / 2)) 2
      (fun x => ENNReal.ofReal |u.toFun (x, 0)|) =
      ENNReal.ofReal ((Y' / ((r / 2) ^ d * ω)) ^ (1 / 2 : ℝ)) := by
    unfold normalizedLqNorm
    rw [volume_ball_zero_eq (r / 2) (by positivity), ← hωdef,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    have e : ∀ x, ENNReal.ofReal |u.toFun (x, 0)| ^ (2 : ℝ) = ENNReal.ofReal (u.toFun (x, 0) ^ 2) :=
      fun x => by
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hu0b.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 2
    exact (div_eq_inv_mul _ _).symm
  rw [hL, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  have hKc' : Kc = 2 * K0 * (900 * mx / r ^ 2) * I := by
    rw [hKcdef, cylM_E15 hr, hK0def, hmxdef]; ring
  have h2 : Y' ≤ 2 * K0 * (900 * mx / r ^ 2) * I := hY'Y.trans (hY.trans hKc'.le)
  have hden : 0 < (r / 2) ^ d * ω := by positivity
  rw [div_le_iff₀ hden]
  have hr0 : r ≠ 0 := hr.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  have e : 2 * K0 * (900 * mx / r ^ 2) * I =
      Cf2 * (I / (ω * ε * r ^ (d + 2))) * ((r / 2) ^ d * ω) := by
    rw [hCf2def, div_pow]
    field_simp
    try ring
  exact h2.trans (le_of_eq e)

/-! ### Lemma E.6 on `(ball (0 : Vec d) r) = (9/10)V` (erratum E5-1) -/

theorem volume_cyl_ne_zero {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) ≠ 0 := by
  rw [volume_cyl_eq hr, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have := volume_ball_one_pos (d := d)
  positivity

theorem volume_cyl_ne_top {r ε : ℝ} (hr : 0 < r) :
    volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) ≠ ⊤ := by
  rw [volume_cyl_eq hr]; exact ENNReal.ofReal_ne_top

private theorem muV_restrict_univ_le_one {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (S : Set (Vec d × ℝ)) :
    (muV r ε).restrict S univ ≤ 1 := by
  rw [Measure.restrict_apply_univ, muV, Measure.smul_apply, smul_eq_mul]
  calc (volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0))⁻¹ *
        volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) S
      ≤ (volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0))⁻¹ *
          volume (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) := by
        refine mul_le_mul' le_rfl ?_
        rw [Measure.restrict_apply' ((measurableSet_ball_zero r).prod measurableSet_Ioo)]
        exact measure_mono inter_subset_right
    _ = 1 := ENNReal.inv_mul_cancel (volume_cyl_ne_zero hr hε) (volume_cyl_ne_top hr)

/-- `‖f‖_{L^s(S; μ)} ≤ ‖f‖_{L^t(S; μ)}` for `s ≤ t`, since `μ(S) ≤ 1`. -/
private theorem eLpNorm_muV_mono_exponent {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (S : Set (Vec d × ℝ))
    {s t : ℝ≥0∞} (hs : 0 < s) (hst : s ≤ t) (f : Vec d × ℝ → ℝ) :
    eLpNorm f s ((muV r ε).restrict S) ≤ eLpNorm f t ((muV r ε).restrict S) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hst hs).trans ?_
  rcases eq_or_ne t ⊤ with rfl | ht
  · calc _ ≤ eLpNorm f ⊤ ((muV r ε).restrict S) * 1 := by
          gcongr
          exact ENNReal.rpow_le_one (muV_restrict_univ_le_one hr hε S) (by simp)
      _ = _ := mul_one _
  · have he : 0 ≤ 1 / s.toReal - 1 / t.toReal := by
      have hs' : 0 < s.toReal := ENNReal.toReal_pos hs.ne' (ne_top_of_le_ne_top ht hst)
      have := ENNReal.toReal_mono ht hst
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hs' this
    calc _ ≤ eLpNorm f t ((muV r ε).restrict S) * 1 := by
          gcongr
          exact ENNReal.rpow_le_one (muV_restrict_univ_le_one hr hε S) he
      _ = _ := mul_one _

/-- **Lemma E.6 applied to `u`** (departure from the printed proof, erratum E5-1): on `U = (9/10)V`
with the family `S'(σ) = φ(σ)V`, `φ(σ) = 1/2 + (σ - 1/2)(4/5)`, so that `u ∈ L^{p(d)}(U)` by
(E.16); the conclusion is on `φ(2/3)V = (19/30)V`. For `q = 2` the bound is immediate.
Filled gap: Lemma E.6 bounds `‖u‖_{L^{p(d)}((19/30)V; μ)}`; the printed `L²` norm follows from
`‖·‖_{L²(μ)} ≤ ‖·‖_{L^{p(d)}(μ)}`, since `μ = |V|⁻¹dxdt` has mass `≤ 1` (`eLpNorm_muV_mono_exponent`). -/
theorem E6_step (hd : 0 < d) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∃ C6 : ℝ≥0, ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0),
      IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0) →
      eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε (19 / 30))) ≤
        C6 * eLpNorm u.toFun (ENNReal.ofReal q) (muV r ε) := by
  obtain ⟨A, hA, hE16⟩ := E16 hd Λ hε
  set p := pE d with hpdef
  have hp2 : 2 < p := two_lt_pE d
  rcases eq_or_lt_of_le hq2 with rfl | hq2'
  · refine ⟨1, fun a r hr u hu => ?_⟩
    rw [ENNReal.coe_one, one_mul, show ENNReal.ofReal 2 = 2 by simp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hq2E : ENNReal.ofReal q < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hq2'
  have hp2E : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp2
  obtain ⟨C6, hC6⟩ := reverseHolder_improvement (ENNReal.ofReal_pos.2 hq0) hq2E hp2E
    (A := 5 / 4 * A) (a := 1) (by positivity) one_pos
  refine ⟨C6, fun a r hr u hu => ?_⟩
  set φ : ℝ → ℝ := fun σ => 1 / 2 + (σ - 1 / 2) * (4 / 5) with hφdef
  have hfin2 : ∀ σ, 0 < σ → σ ≤ 1 →
      eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε σ)) < ⊤ := by
    intro σ hσ0 hσ1
    have hsubV := cylSet_subset_V (d := d) hr hε hσ1
    rw [eLpNorm_two_muV hr hε (measurableSet_cylSet r ε σ) hsubV
      (u.memL2.mono_measure (Measure.restrict_mono (hsubV.trans
        (prod_mono subset_rfl Ioo_subset_Ioc_self)) le_rfl))]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hSU : ∀ σ ∈ Ioc (0 : ℝ) 1, cylSet (d := d) r ε (φ σ) ⊆ cylSet (d := d) r ε (9 / 10) :=
    fun σ hσ => cylSet_mono hr hε (by simp only [hφdef]; nlinarith [hσ.2])
  have hMp : MemLp u.toFun (ENNReal.ofReal p) ((muV r ε).restrict (cylSet (d := d) r ε (9 / 10))) :=
    lt_of_le_of_lt (hE16 a (σ' := 9 / 10) (σ := 1) hr (by norm_num) (by norm_num) le_rfl u hu)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin2 1 one_pos le_rfl))
  have hMq : MemLp u.toFun (ENNReal.ofReal q)
      ((muV r ε).restrict (cylSet (d := d) r ε (9 / 10))) :=
    lt_of_le_of_lt (eLpNorm_muV_mono_exponent hr hε _ (ENNReal.ofReal_pos.2 hq0) hq2E.le _)
      (hfin2 (9 / 10) (by norm_num) (by norm_num))
  have hE18 : ∀ σ' σ : ℝ, 1 / 2 ≤ σ' → σ' < σ → σ ≤ 1 →
      eLpNorm u.toFun (ENNReal.ofReal p) ((muV r ε).restrict (cylSet (d := d) r ε (φ σ'))) ≤
        ENNReal.ofReal (5 / 4 * A * (σ - σ') ^ (-(1 : ℝ))) *
          eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε (φ σ))) := by
    intro σ' σ h1 h2 h3
    have h := hE16 a hr (σ' := φ σ') (σ := φ σ) (by simp only [hφdef]; nlinarith)
      (by simp only [hφdef]; nlinarith) (by simp only [hφdef]; nlinarith) u hu
    have e : A * (φ σ - φ σ') ^ (-(1 : ℝ)) = 5 / 4 * A * (σ - σ') ^ (-(1 : ℝ)) := by
      rw [show φ σ - φ σ' = 4 / 5 * (σ - σ') by simp only [hφdef]; ring,
        Real.mul_rpow (by norm_num) (by linarith), Real.rpow_neg_one]
      norm_num
      ring
    rwa [e] at h
  have h := hC6 (muV r ε) (cylSet (d := d) r ε (9 / 10)) (fun σ => cylSet (d := d) r ε (φ σ))
    u.toFun hSU hMq hMp hE18
  have e23 : φ (2 / 3) = 19 / 30 := by simp only [hφdef]; norm_num
  simp only [e23] at h
  calc eLpNorm u.toFun 2 ((muV r ε).restrict (cylSet (d := d) r ε (19 / 30)))
      ≤ eLpNorm u.toFun (ENNReal.ofReal p) ((muV r ε).restrict (cylSet (d := d) r ε (19 / 30))) :=
        eLpNorm_muV_mono_exponent hr hε _ two_pos hp2E.le _
    _ ≤ C6 * eLpNorm u.toFun (ENNReal.ofReal q)
          ((muV r ε).restrict (cylSet (d := d) r ε (9 / 10))) := h
    _ ≤ C6 * eLpNorm u.toFun (ENNReal.ofReal q) (muV r ε) :=
        mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-! ### The case `d = 0` (difference of form) -/

theorem eq_zero_vec0 (x : Vec 0) : x = 0 := Subsingleton.elim x 0

theorem volume_univ_vec0 : volume (univ : Set (Vec 0)) = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

instance isFiniteMeasure_vec0 : IsFiniteMeasure (volume : Measure (Vec 0)) :=
  ⟨by rw [volume_univ_vec0]; exact ENNReal.one_lt_top⟩

theorem ball_vec0 {ρ : ℝ} (hρ : 0 < ρ) : ball (0 : Vec 0) ρ = univ :=
  eq_univ_of_forall fun x => by simp [ball, euclideanNorm, euclideanSq, dot, hρ]

theorem integral_vec0 (f : Vec 0 → ℝ) : ∫ x, f x = f 0 := by
  rw [show f = fun _ => f 0 from funext fun x => by rw [eq_zero_vec0 x], integral_const]
  simp [Measure.real, volume_univ_vec0]

theorem H01_vec0 (f : Vec 0 → ℝ) (g : Vec 0 → Vec 0) : H01 (univ : Set (Vec 0)) f g := by
  have hf : f = fun _ => f 0 := funext fun x => by rw [eq_zero_vec0 x]
  have hg : g = fun _ => g 0 := funext fun x => by rw [eq_zero_vec0 x]
  refine ⟨?_, ?_, fun i => i.elim0, fun _ => fun _ => f 0,
    fun n => ⟨contDiff_const, (Set.subsingleton_of_subsingleton).isCompact, subset_univ _⟩, ?_, ?_⟩
  · rw [hf]; exact memLp_const _
  · rw [hg]; exact memLp_const _
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have h : ∀ x, ((fun _ : Vec 0 => f 0) x - f x) ^ 2 = 0 := fun x => by
      rw [eq_zero_vec0 x]; ring
    simp only [h, integral_zero]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp [euclideanSq, dot]


end E5
end QSH
