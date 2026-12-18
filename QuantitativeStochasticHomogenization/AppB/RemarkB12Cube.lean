import QuantitativeStochasticHomogenization.AppB.FracSobolevUniform
import QuantitativeStochasticHomogenization.AppB.FracPoincareUniform
import QuantitativeStochasticHomogenization.AppB.CubeFoldExtension
import QuantitativeStochasticHomogenization.AppB.RemarkB12One
import QuantitativeStochasticHomogenization.AppB.PropositionB11Statement

/-!
# Remark B.12 on cubes for `α ∈ (0, 1)`, and Remark B.12

No printed proof: p. 469 cites [96, Sect. 10.2.3]. Standard argument (reconstructed, not
compared with [96]), Lemma 9 and Theorem 10; `J_U = gagliardoIntegral α p U`,
`[u]^p = (1 − α) J_U(u)`.
* Lemma 9: the cutoff `η = min(1, (2 − 2‖x‖_∞/s)^+)` (`1` on `Q = cube 0 s`, `0` off `cube 0 (2s)`;
  the proofs use only `η ≠ 0 → x ∈ cube 0 (3s)`) and
  `∫ min(1, 2|h|/s)^p |h|^{−d−αp} ≤ C_η s^{−αp}/(α(1 − α))` by polar coordinates in both parts:
  the inner part `|h| < s/2` by the exact polar identity
  `lintegral_ball_rpow_mul_incrementKernel_eq` (not dyadic shells), the tail likewise.
* Theorem 10: `w = η · (g ∘ R)`, `g = u − (u)_Q`: `J(w) ≤ K_E α^{−1} J_Q(u)` (Lemmas 7, 8, 9), then
  Theorem 6 on `w`; a general cube is translated to centre `0` after taking a measurable
  representative on the cube (`gagliardoIntegral_congr_ae_restrict`).
Reading choices: named constants. The mixed parts `Q₃ × Q₃ᶜ` use the full bound of Lemma 9
(one pointwise inequality), not only its tail; same order `1/(α(1 − α))`. The hypothesis
`[u]_{W^{α,p}(Q)} < ∞` of the statement is not used.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {s : ℝ}

/-- `R x = x` on `Q` (the fold piece `σ = 0`). -/
theorem foldPoint_eq_self_of_mem_cube {x : Vec d} (hx : x ∈ cube 0 s) : foldPoint s x = x := by
  have he : foldPieceEquiv s (0 : Fin d → Fin 3) x = x :=
    funext fun i => by simp [foldPieceEquiv_apply, foldMap]
  exact (foldPoint_eq_foldPieceEquiv (σ := 0) (by rw [mem_preimage, he]; exact hx)).trans he

private theorem euclideanNorm_sub_comm_rbc (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := PDE.vecEuclideanNorm_sub_comm x y

/-- `ofReal(|c|^p / |v|^{d+σ}) = |c|^p |v|^{−d−σ}`. -/
private theorem ofReal_div_eq_rbc {p : ℝ} (hp : 0 ≤ p) (σ c : ℝ) (v : Vec d) :
    ENNReal.ofReal (|c| ^ p / euclideanNorm v ^ ((d : ℝ) + σ)) =
      ‖c‖ₑ ^ p * incrementKernel d σ v := by
  rw [incrementKernel, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp,
    Real.norm_eq_abs, div_eq_mul_inv, ← Real.rpow_neg (zero_le_euclideanNorm v),
    ENNReal.ofReal_mul (by positivity)]

/-! ## Translation and representatives -/

theorem preimage_add_cube (z : Vec d) (s : ℝ) : (fun x => x + z) ⁻¹' cube z s = cube 0 s := by
  ext x
  simp only [mem_preimage, cube, mem_ofPred_eq, Pi.add_apply, Pi.zero_apply,
    add_sub_cancel_right, sub_zero]

theorem setLIntegral_cube_eq_add (z : Vec d) (s : ℝ) (F : Vec d → ℝ≥0∞) :
    ∫⁻ x in cube z s, F x = ∫⁻ x in cube 0 s, F (x + z) := by
  rw [← preimage_add_cube z s]
  exact ((measurePreserving_add_right volume z).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight z) F _).symm

theorem gagliardoIntegral_cube_eq_add (α p : ℝ) (z : Vec d) (s : ℝ) (u : Vec d → ℝ) :
    gagliardoIntegral α p (cube z s) u = gagliardoIntegral α p (cube 0 s) (fun x => u (x + z)) := by
  unfold gagliardoIntegral
  rw [setLIntegral_cube_eq_add z s]
  refine lintegral_congr fun x => ?_
  rw [setLIntegral_cube_eq_add z s]
  simp only [add_sub_add_right_eq_sub]

theorem setAverage_cube_eq_add (z : Vec d) (hs : 0 < s) (u : Vec d → ℝ) :
    ⨍ y in cube z s, u y = ⨍ y in cube 0 s, u (y + z) := by
  rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, toReal_volume_cube z hs.le,
    toReal_volume_cube 0 hs.le]
  congr 1
  rw [← preimage_add_cube z s]
  exact ((measurePreserving_add_right volume z).setIntegral_preimage_emb
    (measurableEmbedding_addRight z) u _).symm

theorem eLpNorm_cube_eq_add (z : Vec d) (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    {f : Vec d → ℝ} (hf : Measurable f) :
    eLpNorm f q (volume.restrict (cube z s)) =
      eLpNorm (fun x => f (x + z)) q (volume.restrict (cube 0 s)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => f (x + z)) hq0 hqt
      (hf.comp (measurable_add_const z)).aestronglyMeasurable, setLIntegral_cube_eq_add z s]

/-- `J_U` only sees `u` a.e. on `U`. -/
theorem gagliardoIntegral_congr_ae_restrict {α p : ℝ} {U : Set (Vec d)} {u v : Vec d → ℝ}
    (h : u =ᵐ[volume.restrict U] v) : gagliardoIntegral α p U u = gagliardoIntegral α p U v := by
  unfold gagliardoIntegral
  refine lintegral_congr_ae (h.mono fun x hx => ?_)
  exact lintegral_congr_ae (h.mono fun y hy => by simp only [hx, hy])

/-! ## Lemma 9 (cutoff) -/

/-- The cutoff `η(x) = min(1, (2 − 2‖x‖_∞/s)^+)`. -/
def foldCutoff (s : ℝ) (x : Vec d) : ℝ := min 1 (max (2 - 2 * ‖x‖ / s) 0)

theorem continuous_foldCutoff (s : ℝ) : Continuous (foldCutoff (d := d) s) :=
  continuous_const.min ((continuous_const.sub ((continuous_const.mul continuous_norm).div_const
    s)).max continuous_const)

theorem foldCutoff_nonneg (s : ℝ) (x : Vec d) : 0 ≤ foldCutoff s x :=
  le_min zero_le_one (le_max_right _ _)

theorem foldCutoff_le_one (s : ℝ) (x : Vec d) : foldCutoff s x ≤ 1 := min_le_left _ _

theorem foldCutoff_eq_one (hs : 0 < s) {x : Vec d} (hx : x ∈ cube 0 s) : foldCutoff s x = 1 := by
  have hn : ‖x‖ < s / 2 := (pi_norm_lt_iff (by positivity)).2 fun i => by
    simpa [Real.norm_eq_abs] using hx i
  have h1 : 1 ≤ 2 - 2 * ‖x‖ / s := by
    have := (div_lt_one hs).2 (by linarith : 2 * ‖x‖ < s)
    linarith
  rw [foldCutoff, max_eq_left (by linarith), min_eq_left h1]

theorem mem_cube_of_foldCutoff_ne_zero (hs : 0 < s) {x : Vec d} (h : foldCutoff s x ≠ 0) :
    x ∈ cube 0 (3 * s) := by
  have hn : ‖x‖ < s := by
    by_contra hn
    refine h ?_
    rw [foldCutoff, max_eq_right, min_eq_right zero_le_one]
    rw [sub_nonpos, le_div_iff₀ hs]
    linarith [not_lt.1 hn]
  intro i
  have := (norm_le_pi_norm x i).trans_lt hn
  rw [Real.norm_eq_abs] at this
  simp only [Pi.zero_apply, sub_zero]
  linarith

theorem abs_foldCutoff_sub_le (hs : 0 < s) (x y : Vec d) :
    |foldCutoff s x - foldCutoff s y| ≤ min 1 (2 / s * euclideanNorm (x - y)) := by
  refine le_min ?_ ?_
  · rw [abs_sub_le_iff]
    constructor <;> linarith [foldCutoff_nonneg s x, foldCutoff_nonneg s y,
      foldCutoff_le_one s x, foldCutoff_le_one s y]
  calc |foldCutoff s x - foldCutoff s y|
      ≤ |max (2 - 2 * ‖x‖ / s) 0 - max (2 - 2 * ‖y‖ / s) 0| :=
        (abs_min_sub_min_le_max _ _ _ _).trans (by rw [sub_self, abs_zero,
          max_eq_right (abs_nonneg _)])
    _ ≤ |(2 - 2 * ‖x‖ / s) - (2 - 2 * ‖y‖ / s)| := abs_max_sub_max_le_abs _ _ _
    _ = 2 / s * |‖y‖ - ‖x‖| := by
        rw [show (2 - 2 * ‖x‖ / s) - (2 - 2 * ‖y‖ / s) = 2 / s * (‖y‖ - ‖x‖) by ring, abs_mul,
          abs_of_pos (by positivity)]
    _ ≤ 2 / s * euclideanNorm (x - y) := by
        gcongr
        rw [abs_sub_comm]
        exact (abs_norm_sub_norm_le x y).trans (mollifier_norm_le_euclideanNorm _)

/-- Polar coordinates near `0`: `∫_{|h| < ρ} |h|^p |h|^{−d−σ} = d ω_d ρ^{p−σ}/(p − σ)`. -/
theorem lintegral_ball_rpow_mul_incrementKernel_eq (hd : 1 ≤ d) {ρ σ p : ℝ} (hρ : 0 < ρ)
    (hσp : σ < p) (hp : 0 < p) :
    ∫⁻ h in {h : Vec d | euclideanNorm h < ρ},
        ENNReal.ofReal (euclideanNorm h ^ p) * incrementKernel d σ h =
      ENNReal.ofReal (d * unitBallVolume d * ρ ^ (p - σ) / (p - σ)) := by
  set f : ℝ → ℝ := (Ioo 0 ρ).indicator (fun y => y ^ p * y ^ (-((d : ℝ) + σ))) with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => indicator_nonneg (fun y h =>
    mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.1.le _)) y
  have hfy : ∀ y ∈ Ioi (0 : ℝ),
      y ^ (d - 1) * f y = (Ioo 0 ρ).indicator (fun y => y ^ (p - σ - 1)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [hf, indicator_apply, indicator_apply]
    split_ifs
    · rw [← Real.rpow_natCast, Nat.cast_pred hd, ← Real.rpow_add hy0, ← Real.rpow_add hy0]
      congr 1
      ring
    · simp
  have hr : -1 < p - σ - 1 := by linarith
  have hI : IntegrableOn (fun y : ℝ => y ^ (p - σ - 1)) (Ioo 0 ρ) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ) hr).1.mono_set
      Ioo_subset_Ioc_self
  have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (hfy y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ioo).2 hI).integrableOn
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y = ρ ^ (p - σ) / (p - σ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfy, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hρ.le, integral_rpow (Or.inl hr),
      show p - σ - 1 + 1 = p - σ by ring, Real.zero_rpow (by linarith : (0 : ℝ) < p - σ).ne',
      sub_zero]
  have hmeas : MeasurableSet {h : Vec d | euclideanNorm h < ρ} :=
    measurableSet_lt euclideanNorm_continuous.measurable measurable_const
  have heq : ∫⁻ h in {h : Vec d | euclideanNorm h < ρ},
      ENNReal.ofReal (euclideanNorm h ^ p) * incrementKernel d σ h =
      ∫⁻ h : Vec d, ENNReal.ofReal (f (euclideanNorm h)) := by
    rw [← lintegral_indicator hmeas]
    refine lintegral_congr fun h => ?_
    have hn := zero_le_euclideanNorm h
    by_cases hh : h ∈ {h : Vec d | euclideanNorm h < ρ}
    · rw [indicator_of_mem hh, incrementKernel, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn _), hf]
      rcases hn.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hp.ne', zero_mul,
          indicator_of_notMem (fun hm : (0 : ℝ) ∈ Ioo 0 ρ => lt_irrefl _ hm.1)]
      · rw [indicator_of_mem (show euclideanNorm h ∈ Ioo 0 ρ from ⟨h0, hh⟩)]
    · rw [indicator_of_notMem hh, hf, indicator_of_notMem (fun hm => hh hm.2),
        ENNReal.ofReal_zero]
  rw [heq, lintegral_ofReal_comp_euclideanNorm hd hf0 hint, hval, unitBallVolume]
  congr 1
  ring

/-- **Lemma 9** without `αp ≤ d`:
`∫ min(1, 2|h|/s)^p |h|^{−d−αp} dh ≤ d ω_d (s/2)^{−αp}/(p α(1 − α))`. -/
theorem lintegral_min_rpow_mul_incrementKernel_le_half_rpow (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 0 < p) (hs : 0 < s) :
    ∫⁻ h, ENNReal.ofReal (min 1 (2 / s * euclideanNorm h) ^ p) * incrementKernel d (α * p) h ≤
      ENNReal.ofReal (d * unitBallVolume d * (s / 2) ^ (-(α * p)) / (p * (α * (1 - α)))) := by
  set A := {h : Vec d | s / 2 ≤ euclideanNorm h}
  have hA : MeasurableSet A := measurableSet_le measurable_const euclideanNorm_continuous.measurable
  have hAc : Aᶜ = {h : Vec d | euclideanNorm h < s / 2} := by ext; simp [A]
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  have hαp0 : 0 < α * p := mul_pos hα hp
  have hpα : α * p < p := by nlinarith
  have hmin : ∀ h : Vec d, 0 ≤ min 1 (2 / s * euclideanNorm h) := fun h =>
    le_min zero_le_one (mul_nonneg (by positivity) (zero_le_euclideanNorm h))
  rw [← lintegral_add_compl _ hA, hAc]
  have h1 : ∫⁻ h in A, ENNReal.ofReal (min 1 (2 / s * euclideanNorm h) ^ p) *
      incrementKernel d (α * p) h ≤
        ENNReal.ofReal (d * unitBallVolume d * (s / 2) ^ (-(α * p)) / (α * p)) := by
    rw [← lintegral_tail_euclideanNorm_rpow_eq hd (s / 2) (α * p) (by positivity) hαp0]
    refine lintegral_mono fun h => ?_
    calc _ ≤ 1 * incrementKernel d (α * p) h := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one (hmin h) (min_le_left _ _) hp.le)
      _ = _ := one_mul _
  have h2 : ∫⁻ h in {h : Vec d | euclideanNorm h < s / 2},
      ENNReal.ofReal (min 1 (2 / s * euclideanNorm h) ^ p) * incrementKernel d (α * p) h ≤
        ENNReal.ofReal ((2 / s) ^ p) * ENNReal.ofReal (d * unitBallVolume d *
          (s / 2) ^ (p - α * p) / (p - α * p)) := by
    rw [← lintegral_ball_rpow_mul_incrementKernel_eq hd (by positivity) hpα hp,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun h => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) (zero_le_euclideanNorm h)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hmin h)
      (min_le_right _ _) hp.le)) _
  have hX : (2 / s) ^ p * (s / 2) ^ (p - α * p) = (s / 2) ^ (-(α * p)) := by
    rw [show 2 / s = (s / 2)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
    ring_nf
  have hα0 : α ≠ 0 := hα.ne'
  have hα1' : 1 - α ≠ 0 := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  calc _ ≤ ENNReal.ofReal (d * unitBallVolume d * (s / 2) ^ (-(α * p)) / (α * p)) +
        ENNReal.ofReal ((2 / s) ^ p) * ENNReal.ofReal (d * unitBallVolume d *
          (s / 2) ^ (p - α * p) / (p - α * p)) := add_le_add h1 h2
    _ = ENNReal.ofReal (d * unitBallVolume d * (s / 2) ^ (-(α * p)) / (p * (α * (1 - α)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by have : 0 < p - α * p := by linarith
              positivity)]
        congr 1
        rw [show (2 / s) ^ p * (d * unitBallVolume d * (s / 2) ^ (p - α * p) / (p - α * p)) =
          d * unitBallVolume d * ((2 / s) ^ p * (s / 2) ^ (p - α * p)) / (p * (1 - α)) by
            rw [show p - α * p = p * (1 - α) by ring]; ring, hX]
        field_simp
        ring

/-- `C_η = d ω_d 2^d / p` (Lemma 9). -/
def cutoffKernelConst (d : ℕ) (p : ℝ) : ℝ := d * unitBallVolume d * 2 ^ d / p

/-- **Lemma 9**: `∫ min(1, 2|h|/s)^p |h|^{−d−αp} dh ≤ C_η s^{−αp}/(α(1 − α))`. -/
theorem lintegral_min_rpow_mul_incrementKernel_le (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 0 < p) (hαp : α * p ≤ d) (hs : 0 < s) :
    ∫⁻ h, ENNReal.ofReal (min 1 (2 / s * euclideanNorm h) ^ p) * incrementKernel d (α * p) h ≤
      ENNReal.ofReal (cutoffKernelConst d p * s ^ (-(α * p)) / (α * (1 - α))) := by
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  refine (lintegral_min_rpow_mul_incrementKernel_le_half_rpow hd hα hα1 hp hs).trans ?_
  have hX2 : (s / 2) ^ (-(α * p)) ≤ 2 ^ d * s ^ (-(α * p)) := by
    rw [Real.div_rpow hs.le (by norm_num), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num), neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hαp
  refine ENNReal.ofReal_le_ofReal ?_
  rw [cutoffKernelConst, show d * unitBallVolume d * 2 ^ d / p * s ^ (-(α * p)) /
    (α * (1 - α)) = d * unitBallVolume d * (2 ^ d * s ^ (-(α * p))) / (p * (α * (1 - α)))
      by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX2 (by positivity))
    (by have : 0 < 1 - α := by linarith
        positivity)

/-! ## Theorem 10 -/

/-- The cutoff term `1_V(x) |E(x)|^p min(1, M|x − y|)^p |x − y|^{−d−αp}`. -/
private def cutoffIncrementTerm (V : Set (Vec d)) (M p α : ℝ) (E : Vec d → ℝ) (x y : Vec d) :
    ℝ≥0∞ :=
  V.indicator (fun x => ‖E x‖ₑ ^ p) x *
    (ENNReal.ofReal (min 1 (M * euclideanNorm (x - y)) ^ p) * incrementKernel d (α * p) (x - y))

/-- The pointwise inequality of Theorem 10, step 3, for a cutoff `η` vanishing off `V`. -/
private theorem pointwise_rbc {V : Set (Vec d)} {M α p : ℝ} (hp : 1 ≤ p) {η E : Vec d → ℝ}
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηL : ∀ x y, |η x - η y| ≤ min 1 (M * euclideanNorm (x - y))) (x y : Vec d)
    (hηx : x ∉ V → η x = 0) (hηy : y ∉ V → η y = 0) :
    ENNReal.ofReal (|η x * E x - η y * E y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p)) ≤
      2 ^ (p - 1) * (V.indicator (fun x => V.indicator (fun y =>
          ENNReal.ofReal (|E x - E y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p))) y) x +
        (cutoffIncrementTerm V M p α E x y + cutoffIncrementTerm V M p α E y x)) := by
  have hp0 : 0 ≤ p := by linarith
  have hn := euclideanNorm_sub_comm_rbc y x
  set K := incrementKernel d (α * p) (x - y)
  set Φ := ENNReal.ofReal (min 1 (M * euclideanNorm (x - y)) ^ p)
  have hη : ‖η x - η y‖ₑ ^ p ≤ Φ := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hηL x y) hp0)
  have h1 : (1 : ℝ≥0∞) ≤ 2 ^ (p - 1) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (by linarith : (0 : ℝ) ≤ p - 1)
  have hη1 : ∀ z, ‖η z‖ₑ ≤ 1 := fun z => by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hη0 z)]
    exact ENNReal.ofReal_le_one.2 (hη1 z)
  rw [ofReal_div_eq_rbc hp0]
  unfold cutoffIncrementTerm
  rw [show incrementKernel d (α * p) (y - x) = K by simp only [K, incrementKernel, hn], hn]
  by_cases hx : x ∈ V <;> by_cases hy : y ∈ V
  · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem hy,
      ofReal_div_eq_rbc hp0]
    have : ‖η x * E x - η y * E y‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖E x - E y‖ₑ ^ p + ‖E x‖ₑ ^ p * Φ) := by
      calc _ ≤ (‖E x - E y‖ₑ + ‖E x‖ₑ * ‖η x - η y‖ₑ) ^ p := by
            refine ENNReal.rpow_le_rpow ?_ hp0
            rw [show η x * E x - η y * E y = η y * (E x - E y) + E x * (η x - η y) by ring]
            refine (enorm_add_le _ _).trans (add_le_add ?_ (le_of_eq (enorm_mul _ _)))
            rw [enorm_mul]
            exact mul_le_of_le_one_left' (hη1 y)
        _ ≤ 2 ^ (p - 1) * (‖E x - E y‖ₑ ^ p + (‖E x‖ₑ * ‖η x - η y‖ₑ) ^ p) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
        _ ≤ _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]; gcongr
    calc _ ≤ 2 ^ (p - 1) * (‖E x - E y‖ₑ ^ p + ‖E x‖ₑ ^ p * Φ) * K := mul_le_mul_left this K
      _ ≤ _ := by
        rw [mul_assoc, add_mul, mul_assoc (‖E x‖ₑ ^ p)]
        gcongr
        exact le_self_add
  · rw [indicator_of_mem hx, indicator_of_notMem hy, indicator_of_mem hx, indicator_of_notMem hy,
      zero_mul, add_zero, zero_add]
    have hy0 := hηy hy
    rw [hy0, sub_zero] at hη
    calc ‖η x * E x - η y * E y‖ₑ ^ p * K = ‖E x‖ₑ ^ p * ‖η x - 0‖ₑ ^ p * K := by
          rw [hy0, zero_mul, sub_zero, sub_zero, mul_comm (η x), enorm_mul,
            ENNReal.mul_rpow_of_nonneg _ _ hp0]
      _ ≤ 1 * (‖E x‖ₑ ^ p * (Φ * K)) := by rw [one_mul, mul_assoc]; gcongr; rwa [sub_zero]
      _ ≤ _ := by gcongr
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_mem hy, zero_mul, zero_add,
      zero_add]
    have hx0 := hηx hx
    rw [hx0, zero_sub, enorm_neg] at hη
    calc ‖η x * E x - η y * E y‖ₑ ^ p * K = ‖E y‖ₑ ^ p * ‖η y‖ₑ ^ p * K := by
          rw [hx0, zero_mul, zero_sub, enorm_neg, mul_comm (η y), enorm_mul,
            ENNReal.mul_rpow_of_nonneg _ _ hp0]
      _ ≤ 1 * (‖E y‖ₑ ^ p * (Φ * K)) := by rw [one_mul, mul_assoc]; gcongr
      _ ≤ _ := by gcongr
  · rw [hηx hx, hηy hy]
    simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p)]

/-- **Cutoff** (Theorem 10, step 3, generic): for `0 ≤ η ≤ 1` vanishing on `W \ V` with
`|η x − η y| ≤ min(1, M|x − y|)`, `J_W(η E) ≤ 2^{p−1}(J_{V ∩ W}(E) + 2 Ψ_M ∫_{V ∩ W} |E|^p)`,
where `Ψ_M = ∫ min(1, M|h|)^p |h|^{−d−αp} dh` (Lemma 9). -/
theorem gagliardoIntegral_mul_cutoff_le {V W : Set (Vec d)} (hV' : MeasurableSet V)
    (hW : MeasurableSet W) {M α p : ℝ} (hp : 1 ≤ p) {η E : Vec d → ℝ} (hE : Measurable E)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηL : ∀ x y, |η x - η y| ≤ min 1 (M * euclideanNorm (x - y)))
    (hηV : ∀ x ∈ W, x ∉ V → η x = 0) :
    gagliardoIntegral α p W (fun x => η x * E x) ≤
      2 ^ (p - 1) * (gagliardoIntegral α p (V ∩ W) E + 2 * (∫⁻ h, ENNReal.ofReal
        (min 1 (M * euclideanNorm h) ^ p) * incrementKernel d (α * p) h) *
          ∫⁻ x in V ∩ W, ‖E x‖ₑ ^ p) := by
  have hV : MeasurableSet (V ∩ W) := hV'.inter hW
  have hηV' : ∀ x ∈ W, x ∉ V ∩ W → η x = 0 := fun x hx h => hηV x hx fun h' => h ⟨h', hx⟩
  generalize V ∩ W = V at hV hηV' ⊢
  have hn : Measurable (euclideanNorm : Vec d → ℝ) := euclideanNorm_continuous.measurable
  set ψ : Vec d → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (min 1 (M * euclideanNorm v) ^ p) * incrementKernel d (α * p) v
  have hψ : Measurable ψ :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.min (measurable_const.mul hn)).pow_const
      p)).mul (ENNReal.measurable_ofReal.comp (hn.pow_const _))
  have hψs : ∀ x y, ψ (x - y) = ψ (y - x) := fun x y => by
    simp only [ψ, incrementKernel, euclideanNorm_sub_comm_rbc x y]
  set B := cutoffIncrementTerm (d := d) V M p α E
  have hB : Measurable (Function.uncurry B) :=
    (((hE.enorm.pow_const p).indicator hV).comp measurable_fst).mul
      (hψ.comp (measurable_fst.sub measurable_snd))
  have hBB : Measurable (Function.uncurry fun x y => B x y + B y x) :=
    hB.add (hB.comp measurable_swap)
  have hBint : ∀ x, ∫⁻ y, B x y = V.indicator (fun x => ‖E x‖ₑ ^ p) x * ∫⁻ h, ψ h := fun x => by
    rw [← lintegral_sub_right_eq_self ψ x]
    simp_rw [← hψs]
    exact lintegral_const_mul _ (hψ.comp (measurable_const.sub measurable_id))
  have hT : ∫⁻ x, ∫⁻ y, V.indicator (fun x => V.indicator (fun y =>
      ENNReal.ofReal (|E x - E y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p))) y) x =
      gagliardoIntegral α p V E := by
    rw [gagliardoIntegral, ← lintegral_indicator hV]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx, lintegral_indicator hV]
    · simp [indicator_of_notMem hx]
  have hBsum : ∫⁻ x, ∫⁻ y, (B x y + B y x) = 2 * (∫⁻ h, ψ h) * ∫⁻ x in V, ‖E x‖ₑ ^ p := by
    have hswap : ∫⁻ x, ∫⁻ y, B y x = ∫⁻ x, ∫⁻ y, B x y :=
      lintegral_lintegral_swap (hB.comp measurable_swap).aemeasurable
    rw [lintegral_congr fun x => lintegral_add_left (hB.of_uncurry_left) _,
      lintegral_add_left hB.lintegral_prod_right, hswap, ← two_mul]
    simp_rw [hBint]
    rw [lintegral_mul_const _ ((hE.enorm.pow_const p).indicator hV), lintegral_indicator hV]
    ring
  set F := fun x y => 2 ^ (p - 1) * (V.indicator (fun x => V.indicator (fun y =>
    ENNReal.ofReal (|E x - E y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p))) y) x +
    (B x y + B y x))
  calc gagliardoIntegral α p W (fun x => η x * E x)
      ≤ ∫⁻ x in W, ∫⁻ y in W, F x y :=
        setLIntegral_mono' hW fun x hx => setLIntegral_mono' hW fun y hy =>
          pointwise_rbc hp hη0 hη1 hηL x y (hηV' x hx) (hηV' y hy)
    _ ≤ ∫⁻ x, ∫⁻ y, F x y := (setLIntegral_le_lintegral _ _).trans
        (lintegral_mono fun x => setLIntegral_le_lintegral _ _)
    _ = _ := by
        rw [← hT, ← hBsum, ← lintegral_add_right _ hBB.lintegral_prod_right,
          ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            ENNReal.ofNat_ne_top)]
        refine lintegral_congr fun x => ?_
        rw [← lintegral_add_right _ hBB.of_uncurry_left,
          ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            ENNReal.ofNat_ne_top)]

/-- **Theorem 10, step 3**: for `w = η · (g ∘ R)`,
`J(w) ≤ 2^{p−1}(9^d J_Q(g) + 2 M · 3^d ∫_Q |g|^p)`, `M` the integral of Lemma 9. -/
theorem gagliardoIntegral_cutoff_fold_le (hs : 0 < s) {α p : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    {g : Vec d → ℝ} (hg : Measurable g) :
    gagliardoIntegral α p univ (fun x => foldCutoff s x * g (foldPoint s x)) ≤
      2 ^ (p - 1) * (9 ^ d * gagliardoIntegral α p (cube 0 s) g +
        2 * (∫⁻ h, ENNReal.ofReal (min 1 (2 / s * euclideanNorm h) ^ p) *
          incrementKernel d (α * p) h) * (3 ^ d * ∫⁻ x in cube 0 s, ‖g x‖ₑ ^ p)) := by
  refine (gagliardoIntegral_mul_cutoff_le (measurableSet_cube_eq 0 (3 * s)) MeasurableSet.univ hp
    (hg.comp (continuous_foldPoint hs).measurable) (foldCutoff_nonneg s) (foldCutoff_le_one s)
    (abs_foldCutoff_sub_le hs) fun x _ hx => ?_).trans ?_
  · by_contra h; exact hx (mem_cube_of_foldCutoff_ne_zero hs h)
  rw [inter_univ]
  have hI3 : ∫⁻ x in cube 0 (3 * s), ‖(g ∘ foldPoint s) x‖ₑ ^ p =
      3 ^ d * ∫⁻ x in cube 0 s, ‖g x‖ₑ ^ p := lintegral_comp_foldPoint s fun y => ‖g y‖ₑ ^ p
  rw [hI3]
  gcongr
  exact lintegral_gagliardo_comp_foldPoint_le hs hα (by linarith) g

/-- `K_E = 2^{p−1}(9^d + 2 · 3^d C_η C_P)` (Theorem 10, step 3). -/
def extensionConst (d : ℕ) (p : ℝ) : ℝ :=
  2 ^ (p - 1) * (9 ^ d + 2 * 3 ^ d * cutoffKernelConst d p * poincareUniformConst d p)

/-- `C_S K_E` (Theorem 10, step 4). -/
def remarkB12Const (d : ℕ) (p : ℝ) : ℝ := sobolevUniformConst d p * extensionConst d p

/-- **Theorem 10 at centre `0`, `p`-th power**: for measurable `u ∈ L^p(Q)`, `Q = cube 0 s`,
`‖u − (u)_Q‖^p_{L^{p*}(Q)} ≤ C_S K_E (1 − α)(d − αp)^{−(p−1)} J_Q(u)`. -/
theorem eLpNorm_sub_setAverage_cube_zero_rpow_le (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 1 ≤ p) (hαp : α * p < d) (hs : 0 < s) {u : Vec d → ℝ}
    (hu : Measurable u) (hup : MemLp u (ENNReal.ofReal p) (volume.restrict (cube 0 s))) :
    eLpNorm (fun x => u x - ⨍ y in cube 0 s, u y) (ENNReal.ofReal (d * p / (d - α * p)))
        (volume.restrict (cube 0 s)) ^ p ≤
      ENNReal.ofReal (remarkB12Const d p * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1))) *
        gagliardoIntegral α p (cube 0 s) u := by
  set Q := cube (0 : Vec d) s with hQ
  have hQm : MeasurableSet Q := measurableSet_cube_eq 0 s
  set c := ⨍ y in Q, u y
  set g : Vec d → ℝ := fun x => u x - c with hg
  have hgm : Measurable g := hu.sub_const c
  have hp0 : 0 < p := by linarith
  have hα1' : 0 < 1 - α := by linarith
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  set w : Vec d → ℝ := fun x => foldCutoff s x * g (foldPoint s x) with hw
  have hwm : Measurable w :=
    (continuous_foldCutoff s).measurable.mul (hgm.comp (continuous_foldPoint hs).measurable)
  have hw0 : volume {x | w x ≠ 0} ≠ ⊤ := ne_top_of_le_ne_top (volume_cube_lt_top 0 (3 * s)).ne
    (measure_mono fun x hx => mem_cube_of_foldCutoff_ne_zero hs (left_ne_zero_of_mul hx))
  have hJg : gagliardoIntegral α p Q g = gagliardoIntegral α p Q u := by
    simp only [gagliardoIntegral, hg, sub_sub_sub_cancel_right]
  have hL7 : ∫⁻ x in Q, ‖g x‖ₑ ^ p ≤ ENNReal.ofReal (poincareUniformConst d p * s ^ (α * p) *
      (1 - α)) * gagliardoIntegral α p Q u := by
    have h := eLpNorm_sub_setAverage_cube_rpow_le_uniform hd hα hα1 hp hαp.le 0 hs hu hup
    have he := eLpNorm_toReal_rpow_eq_lintegral (p := ENNReal.ofReal p) (μ := volume.restrict Q)
      (f := g) (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0) hgm.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at he
    rw [← he]; exact h
  have hM := lintegral_min_rpow_mul_incrementKernel_le hd hα hα1 hp0 hαp.le hs
  obtain ⟨a, ha⟩ : ∃ a, a = cutoffKernelConst d p * s ^ (-(α * p)) / (α * (1 - α)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = poincareUniformConst d p * s ^ (α * p) * (1 - α) := ⟨_, rfl⟩
  rw [← ha] at hM
  rw [← hb] at hL7
  have hCη : 0 ≤ cutoffKernelConst d p := by unfold cutoffKernelConst; positivity
  have hCP : 0 ≤ poincareUniformConst d p := by unfold poincareUniformConst; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hKE : 0 ≤ extensionConst d p / α := by unfold extensionConst; positivity
  have hJw : gagliardoIntegral α p univ w ≤
      ENNReal.ofReal (extensionConst d p / α) * gagliardoIntegral α p Q u := by
    refine (gagliardoIntegral_cutoff_fold_le hs hα.le hp hgm).trans ?_
    rw [hJg]
    set J := gagliardoIntegral α p Q u
    calc _ ≤ 2 ^ (p - 1) * (9 ^ d * J + 2 * ENNReal.ofReal a * (3 ^ d * (ENNReal.ofReal b * J))) :=
          by gcongr
      _ = ENNReal.ofReal (2 ^ (p - 1) * (9 ^ d + 2 * a * (3 ^ d * b))) * J := by
          rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ (p - 1)) (by positivity),
            ENNReal.ofReal_add (p := (9 : ℝ) ^ d) (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2 * a) (by positivity), ENNReal.ofReal_mul (p := (2 : ℝ))
            (by norm_num), ENNReal.ofReal_mul (p := (3 : ℝ) ^ d) (by positivity),
            ← ENNReal.ofReal_rpow_of_pos two_pos,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
          simp only [ENNReal.ofReal_ofNat]
          ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h2 : 2 * a * (3 ^ d * b) =
              2 * 3 ^ d * cutoffKernelConst d p * poincareUniformConst d p / α := by
            rw [ha, hb, Real.rpow_neg hs.le]
            have : s ^ (α * p) ≠ 0 := by positivity
            field_simp
          rw [h2, extensionConst, mul_div_assoc (2 ^ (p - 1) : ℝ), add_div]
          gcongr
          exact le_div_self (by positivity) hα hα1.le
  have hS := fractionalSobolev_uniform hd hα hα1 hp hαp w hwm hw0
  have hgw : eLpNorm g (ENNReal.ofReal (d * p / (d - α * p))) (volume.restrict Q) ≤
      eLpNorm w (ENNReal.ofReal (d * p / (d - α * p))) volume := by
    calc _ = eLpNorm w (ENNReal.ofReal (d * p / (d - α * p))) (volume.restrict Q) :=
          eLpNorm_congr_ae ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun x hx => by
            simp only [hw, foldCutoff_eq_one hs hx, foldPoint_eq_self_of_mem_cube hx, one_mul]))
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  calc _ ≤ eLpNorm w (ENNReal.ofReal (d * p / (d - α * p))) volume ^ p :=
        ENNReal.rpow_le_rpow hgw hp0.le
    _ ≤ _ := hS
    _ ≤ ENNReal.ofReal (sobolevUniformConst d p * α * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1))) *
          (ENNReal.ofReal (extensionConst d p / α) * gagliardoIntegral α p Q u) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul' hKE, remarkB12Const]
        congr 2
        field_simp

/-- **Remark B.12 on cubes, `α ∈ (0, 1)`** (the second conjunct of `remark_B_12_statement`):
`C₀ = max(1, C_S K_E)^{1/p}`. -/
theorem remark_B_12_cube {p : ℝ} (hp : 1 ≤ p) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (z : Vec d) (s : ℝ), 0 < s → ∀ α : ℝ, 0 < α → α < 1 → p < d / α →
      ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict (cube z s)) →
      fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u < ⊤ →
      eLpNorm (fun x => u x - ⨍ y in cube z s, u y) (ENNReal.ofReal (d * p / (d - α * p)))
          (volume.restrict (cube z s)) ≤
        ENNReal.ofReal (C₀ / (d - α * p) ^ (1 - 1 / p)) *
          fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u := by
  have hp0 : 0 < p := by linarith
  set K := max 1 (remarkB12Const d p)
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨K ^ (1 / p), Real.rpow_pos_of_pos hK _, fun z s hs α hα hα1 hpd u hup _ => ?_⟩
  have hαp : α * p < d := by rw [mul_comm]; exact (lt_div_iff₀ hα).1 hpd
  have hd : 0 < d := by have := mul_pos hα hp0; exact_mod_cast (by linarith : (0 : ℝ) < d)
  have hD : 0 < (d : ℝ) - α * p := by linarith
  set v := hup.aestronglyMeasurable.mk u
  have hv : Measurable v := hup.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volume.restrict (cube z s)] v := hup.aestronglyMeasurable.ae_eq_mk
  set v' : Vec d → ℝ := fun x => v (x + z) with hv'def
  have hv' : Measurable v' := hv.comp (measurable_add_const z)
  have hq0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hvp : MemLp v' (ENNReal.ofReal p) (volume.restrict (cube 0 s)) :=
    memLp_iff.2 (by rw [← eLpNorm_cube_eq_add z s hq0 ENNReal.ofReal_ne_top hv]
                    exact (hup.ae_eq hae).eLpNorm_lt_top)
  have hq0' : ENNReal.ofReal (d * p / (d - α * p)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hX : eLpNorm (fun x => u x - ⨍ y in cube z s, u y) (ENNReal.ofReal (d * p / (d - α * p)))
      (volume.restrict (cube z s)) = eLpNorm (fun x => v' x - ⨍ y in cube 0 s, v' y)
        (ENNReal.ofReal (d * p / (d - α * p))) (volume.restrict (cube 0 s)) := by
    rw [average_congr hae, eLpNorm_congr_ae (g := fun x => v x - ⨍ y in cube z s, v y)
        (hae.mono fun x hx => by simp only [hx]), eLpNorm_cube_eq_add z s hq0'
        ENNReal.ofReal_ne_top (hv.sub_const (⨍ y in cube z s, v y)),
      setAverage_cube_eq_add z hs v]
  have hS : fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u ^ p =
      ENNReal.ofReal (1 - α) * gagliardoIntegral α p (cube 0 s) v' := by
    rw [fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp0,
      gagliardoIntegral_congr_ae_restrict hae, gagliardoIntegral_cube_eq_add]
  set Dp := ((d : ℝ) - α * p) ^ (-(p - 1))
  have hDp : 0 ≤ Dp := Real.rpow_nonneg hD.le _
  have h1 : eLpNorm (fun x => v' x - ⨍ y in cube 0 s, v' y) (ENNReal.ofReal (d * p / (d - α * p)))
      (volume.restrict (cube 0 s)) ^ p ≤
        ENNReal.ofReal (K * Dp) * fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u ^ p := by
    rw [hS]
    calc _ ≤ _ := eLpNorm_sub_setAverage_cube_zero_rpow_le hd hα hα1 hp hαp hs hv' hvp
      _ = ENNReal.ofReal (remarkB12Const d p * Dp) *
            (ENNReal.ofReal (1 - α) * gagliardoIntegral α p (cube 0 s) v') := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul' (by linarith : (0 : ℝ) ≤ 1 - α)]
          congr 2
          ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hDp)) _
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le hDp) (by positivity)] at h2
  rw [hX]
  refine h2.trans (le_of_eq ?_)
  congr 2
  have hp0' := hp0.ne'
  rw [Real.mul_rpow hK.le hDp, ← Real.rpow_mul hD.le,
    show -(p - 1) * (1 / p) = -(1 - 1 / p) by field_simp, Real.rpow_neg hD.le]
  exact (div_eq_mul_inv _ _).symm

/-- **Remark B.12** (`remark_B_12_statement`): one constant `C₀ = C(d, p)` for balls and cubes
with `α = 1` (`remark_B_12_one`) and for cubes with `α ∈ (0, 1)` (`remark_B_12_cube`). -/
theorem remark_B_12 : remark_B_12_statement := by
  intro d p hp
  obtain ⟨C₂, hC₂, h₂⟩ := remark_B_12_cube (d := d) hp
  by_cases hpd : p < d
  · obtain ⟨C₁, hC₁, h₁⟩ := remark_B_12_one (d := d) hp hpd
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun U hU _ u Du hu => (h₁ U hU u Du hu).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))) _), fun z s hs α hα hα1 hpα u hup hfin =>
      (h₂ z s hs α hα hα1 hpα u hup hfin).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by
          have := (lt_div_iff₀ hα).1 hpα; linarith) _))) _)⟩
  · exact ⟨C₂, hC₂, fun _ _ h => absurd h hpd, h₂⟩

end QSH
