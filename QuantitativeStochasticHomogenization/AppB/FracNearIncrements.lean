import QuantitativeStochasticHomogenization.Front.BallBasics
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import PDEFoundation.Measure.BallVolume

/-!
# Remark B.12, α-uniform `L^{p*}` part: near increments and far increments

No printed proof: p. 469 (Remark B.12) cites [96, Sect. 10.2.3]. The route is
reconstructed, not compared with [96], with Lemmas 1 and 2.
Notation of the route: `J(w) = ∫∫ |w(x) − w(y)|^p |x − y|^{−d−αp}`,
`Φ_w(h) = ∫ |w(x + h) − w(x)|^p dx`, `A(r) = {r/2 ≤ |h| < r}`, `ω_d = |B_1|`.

* Lemma 1 (near increments, the factor `1 − α`): dyadic annuli and the scaling `h ↦ 2^j h`.
* Lemma 2 (far increments), by polar coordinates (`lintegral_ofReal_comp_euclideanNorm`): the
  identity `∫_{|h| ≥ ρ} |h|^{−d−σ} = d ω_d ρ^{−σ}/σ`. The factor `α` of the route arises at its
  use, from `1/σ` with `σ = αp`.

Reading choices:
* `J_U(w)` is `gagliardoIntegral α p U w` (the double integral inside
  `fractionalSeminormOn`), so that `[w]^p = (1 − α) J_U(w)` is one lemma.
* The kernel `|h|^{−d−s}` is `incrementKernel d s h = ofReal (|h| ^ (−(d + s)))`; at `h = 0`
  it is `0` (Mathlib's `0 ^ x = 0`, `x ≠ 0`), as the real division of (B.2) on the diagonal.
* Ranges as in the route: `1 ≤ d`, `0 < α < 1`, `1 ≤ p`; Lemma 2 needs only `0 < σ`.
* Constants are named functions of `(d, p)` only: `nearIncrementConst p = 2 ln 2 · p`,
  `unitBallVolume d = ω_d`; the factors `(1 − α)` and `α` stay outside.
* Lemma 1 keeps the hypothesis `Φ` measurable.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Definitions -/

/-- **The double integral of (B.2)**, `J_U(w) = ∫_U ∫_U |w(x) − w(y)|^p / |x − y|^{d+αp}`. -/
def gagliardoIntegral (α p : ℝ) (U : Set (Vec d)) (w : Vec d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ∫⁻ y in U,
    ENNReal.ofReal (|w x - w y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p))

/-- The kernel `|h|^{−d−s}` (`0` at `h = 0` when `d + s ≠ 0`). -/
def incrementKernel (d : ℕ) (s : ℝ) (h : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (euclideanNorm h ^ (-((d : ℝ) + s)))

/-- `Φ_w(h) = ∫ |w(x + h) − w(x)|^p dx`. -/
def incrementEnergy (p : ℝ) (w : Vec d → ℝ) (h : Vec d) : ℝ≥0∞ :=
  ∫⁻ x, ‖w (x + h) - w x‖ₑ ^ p

/-- The dyadic annulus `A(r) = {r/2 ≤ |h| < r}`. -/
def dyadicAnnulus (d : ℕ) (r : ℝ) : Set (Vec d) :=
  {h | r / 2 ≤ euclideanNorm h ∧ euclideanNorm h < r}

/-- The constant of Lemma 1, `2 ln 2 · p`. -/
def nearIncrementConst (p : ℝ) : ℝ := 2 * Real.log 2 * p

/-- `ω_d`, the volume of the unit ball of `EuclideanSpace ℝ (Fin d)` (the constant of the polar
formula `lintegral_ofReal_comp_euclideanNorm`); equal to `|ball 0 1|` on `Vec d`. -/
def unitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-! ## Helpers -/

private theorem measurable_euclideanNorm_fni : Measurable (euclideanNorm : Vec d → ℝ) :=
  euclideanNorm_continuous.measurable

private theorem euclideanNorm_zero_fni : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem euclideanNorm_pos_fni {h : Vec d} (hh : h ≠ 0) : 0 < euclideanNorm h := by
  rw [euclideanNorm_eq_norm_toLp, norm_pos_iff]
  exact fun h0 => hh ((WithLp.toLp_eq_zero 2).1 h0)

private theorem euclideanNorm_neg_fni (h : Vec d) : euclideanNorm (-h) = euclideanNorm h := by
  have := euclideanNorm_smul_abs (-1 : ℝ) h
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

private theorem measurableSet_dyadicAnnulus (r : ℝ) : MeasurableSet (dyadicAnnulus d r) :=
  (measurableSet_le measurable_const measurable_euclideanNorm_fni).inter
    (measurableSet_lt measurable_euclideanNorm_fni measurable_const)

/-! ## Conversions (one lemma each) -/

/-- `[w]^p_{W^{α,p}(U)} = (1 − α) J_U(w)`. -/
theorem fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral :
    ∀ (α p : ℝ), 0 < p → ∀ (U : Set (Vec d)) (w : Vec d → ℝ),
      fractionalSeminormOn α (ENNReal.ofReal p) U w ^ p =
        ENNReal.ofReal (1 - α) * gagliardoIntegral α p U w := by
  intro α p hp U w
  have h := fractionalSeminormOn_rpow_eq (α := α) (p := ENNReal.ofReal p)
    (by rwa [ENNReal.toReal_ofReal hp.le]) U w
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h

/-- `Φ_w` is measurable. -/
theorem measurable_incrementEnergy :
    ∀ (p : ℝ) (w : Vec d → ℝ), Measurable w → Measurable (incrementEnergy p w) := by
  intro p w hw
  have hf : Measurable fun z : Vec d × Vec d => ‖w (z.1 + z.2) - w z.1‖ₑ ^ p :=
    ((hw.comp (measurable_fst.add measurable_snd)).sub (hw.comp measurable_fst)).enorm.pow_const p
  exact hf.lintegral_prod_left'

/-- `J(w) = ∫ Φ_w(h) |h|^{−d−αp} dh` (substitution `y = x + h`, Tonelli). -/
theorem gagliardoIntegral_univ_eq :
    ∀ (α p : ℝ), 0 ≤ p → ∀ w : Vec d → ℝ, Measurable w →
      gagliardoIntegral α p univ w =
        ∫⁻ h, incrementEnergy p w h * incrementKernel d (α * p) h := by
  intro α p hp w hw
  set F : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|w x - w y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p)) with hF
  have hFm : Measurable (Function.uncurry fun x h : Vec d => F x (x + h)) := by
    have hn : Measurable fun z : Vec d × Vec d => euclideanNorm (z.1 - (z.1 + z.2)) :=
      measurable_euclideanNorm_fni.comp (measurable_fst.sub (measurable_fst.add measurable_snd))
    have hd' : Measurable fun z : Vec d × Vec d => |w z.1 - w (z.1 + z.2)| :=
      ((hw.comp measurable_fst).sub (hw.comp (measurable_fst.add measurable_snd))).abs
    exact ENNReal.measurable_ofReal.comp ((hd'.pow_const p).div (hn.pow_const _))
  have hpt : ∀ h x, F x (x + h) = ‖w (x + h) - w x‖ₑ ^ p * incrementKernel d (α * p) h := by
    intro h x
    simp only [hF, incrementKernel]
    rw [sub_add_cancel_left, euclideanNorm_neg_fni, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, Real.norm_eq_abs, abs_sub_comm,
      div_eq_mul_inv, ← Real.rpow_neg (zero_le_euclideanNorm h),
      ENNReal.ofReal_mul (by positivity)]
  have hU : gagliardoIntegral α p univ w = ∫⁻ x, ∫⁻ y, F x y := by
    simp only [gagliardoIntegral, Measure.restrict_univ, hF]
  rw [hU]
  calc ∫⁻ x, ∫⁻ y, F x y = ∫⁻ x, ∫⁻ h, F x (x + h) :=
        lintegral_congr fun x => (lintegral_add_left_eq_self (fun y => F x y) x).symm
    _ = ∫⁻ h, ∫⁻ x, F x (x + h) := lintegral_lintegral_swap hFm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun h => ?_
        simp_rw [hpt h]
        exact lintegral_mul_const _
          (((hw.comp (measurable_id.add_const h)).sub hw).enorm.pow_const p)

/-- `|ball 0 1| = ω_d` on `Vec d` (the bridge between the two unit balls). -/
theorem volume_ball_zero_one_eq_unitBallVolume (d : ℕ) :
    volume (ball (0 : Vec d) 1) = ENNReal.ofReal (unitBallVolume d) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hpre : ball (0 : Vec d) 1 =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    simp [ball, euclideanNorm_eq_norm_toLp]
  rw [unitBallVolume, ENNReal.ofReal_toReal measure_ball_lt_top.ne, hpre]
  exact hmp.measure_preimage _root_.measurableSet_ball.nullMeasurableSet

/-! ## Lemma 1 and its steps -/

/-- Step 1: `Φ(2^j h) ≤ 2^{jp} Φ(h)`. -/
theorem doubling_iterate :
    ∀ (p : ℝ) (Φ : Vec d → ℝ≥0∞), (∀ h, Φ ((2 : ℝ) • h) ≤ (2 : ℝ≥0∞) ^ p * Φ h) →
      ∀ (j : ℕ) (h : Vec d), Φ ((2 : ℝ) ^ j • h) ≤ ((2 : ℝ≥0∞) ^ p) ^ j * Φ h := by
  intro p Φ hΦ j
  induction j with
  | zero => intro h; simp
  | succ j ih =>
    intro h
    calc Φ ((2 : ℝ) ^ (j + 1) • h) = Φ ((2 : ℝ) • ((2 : ℝ) ^ j • h)) := by
          rw [pow_succ', mul_smul]
      _ ≤ (2 : ℝ≥0∞) ^ p * Φ ((2 : ℝ) ^ j • h) := hΦ _
      _ ≤ (2 : ℝ≥0∞) ^ p * (((2 : ℝ≥0∞) ^ p) ^ j * Φ h) := mul_le_mul' le_rfl (ih h)
      _ = ((2 : ℝ≥0∞) ^ p) ^ (j + 1) * Φ h := by rw [pow_succ', mul_assoc]

/-- Step 2 (scaling): `∫_{A(r)} Φ = 2^{jd} ∫_{A(r 2^{−j})} Φ(2^j h') dh'`. -/
theorem lintegral_dyadicAnnulus_eq :
    ∀ (Φ : Vec d → ℝ≥0∞) (r : ℝ), 0 < r → ∀ j : ℕ,
      ∫⁻ h in dyadicAnnulus d r, Φ h =
        (2 : ℝ≥0∞) ^ (j * d) * ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), Φ ((2 : ℝ) ^ j • h) := by
  intro Φ r _ j
  set c : ℝ := (2 : ℝ) ^ j with hc
  have hc0 : 0 < c := by positivity
  have hmem : ∀ h : Vec d, h ∈ dyadicAnnulus d (r / c) ↔ c • h ∈ dyadicAnnulus d r := by
    intro h
    simp only [dyadicAnnulus, mem_ofPred_eq, euclideanNorm_smul_abs, abs_of_pos hc0]
    rw [div_div, div_le_iff₀ (by positivity), lt_div_iff₀ hc0, div_le_iff₀ two_pos]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let T : Vec d ≃ᵐ Vec d := MeasurableEquiv.smul₀ c hc0.ne'
  have hT : Measure.map T volume = ENNReal.ofReal |(c ^ d)⁻¹| • (volume : Measure (Vec d)) := by
    have := Measure.map_addHaar_smul (volume : Measure (Vec d)) hc0.ne'
    rwa [Module.finrank_fin_fun] at this
  have key : ∫⁻ h in dyadicAnnulus d (r / c), Φ (c • h) =
      ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ h in dyadicAnnulus d r, Φ h := by
    rw [← lintegral_indicator (measurableSet_dyadicAnnulus _),
      ← lintegral_indicator (measurableSet_dyadicAnnulus _)]
    calc ∫⁻ h, (dyadicAnnulus d (r / c)).indicator (fun h => Φ (c • h)) h
        = ∫⁻ h, (dyadicAnnulus d r).indicator Φ (T h) := by
          refine lintegral_congr fun h => ?_
          change _ = (dyadicAnnulus d r).indicator Φ (c • h)
          by_cases hh : h ∈ dyadicAnnulus d (r / c)
          · rw [indicator_of_mem hh, indicator_of_mem ((hmem h).1 hh)]
          · rw [indicator_of_notMem hh, indicator_of_notMem (fun h' => hh ((hmem h).2 h'))]
      _ = ∫⁻ h, (dyadicAnnulus d r).indicator Φ h ∂(Measure.map T volume) :=
          (lintegral_map_equiv _ T).symm
      _ = _ := by rw [hT, lintegral_smul_measure, smul_eq_mul]
  rw [key, ← mul_assoc, show (2 : ℝ≥0∞) ^ (j * d) = ENNReal.ofReal (c ^ d) by
      rw [hc, ← pow_mul, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- Steps 2-3: `∫_{A(r)} Φ ≤ 2^{j(1−α)p} r^{d+αp} ∫_{A(r2^{−j})} Φ |h|^{−d−αp}`. -/
theorem lintegral_dyadicAnnulus_le :
    ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → ∀ Φ : Vec d → ℝ≥0∞,
      (∀ h, Φ ((2 : ℝ) • h) ≤ (2 : ℝ≥0∞) ^ p * Φ h) → ∀ (r : ℝ), 0 < r → ∀ j : ℕ,
        ∫⁻ h in dyadicAnnulus d r, Φ h ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * p)) * r ^ ((d : ℝ) + α * p)) *
            ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), Φ h * incrementKernel d (α * p) h := by
  intro α p hα _ hp Φ hΦ r hr j
  have he0 : 0 ≤ (d : ℝ) + α * p := by positivity
  have h2 : (2 : ℝ≥0∞) ^ (j * d) * ((2 : ℝ≥0∞) ^ p) ^ j =
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((d : ℝ) + p))) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_rpow_of_pos two_pos,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ p),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add two_pos]
    congr 2
    push_cast
    ring
  have hpt : ∀ h ∈ dyadicAnnulus d (r / 2 ^ j),
      (2 : ℝ≥0∞) ^ (j * d) * ((2 : ℝ≥0∞) ^ p) ^ j ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * p)) * r ^ ((d : ℝ) + α * p)) *
          incrementKernel d (α * p) h := by
    rintro h ⟨h1, h2'⟩
    have hpos : 0 < euclideanNorm h := lt_of_lt_of_le (by positivity) h1
    rw [h2, incrementKernel, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : (2 : ℝ) ^ ((j : ℝ) * ((d : ℝ) + α * p)) ≤
        r ^ ((d : ℝ) + α * p) * euclideanNorm h ^ (-((d : ℝ) + α * p)) := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, ← Real.div_rpow hr.le hpos.le,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      refine Real.rpow_le_rpow (by positivity) ?_ he0
      rw [le_div_iff₀ hpos]
      rw [lt_div_iff₀ (by positivity)] at h2'
      linarith
    calc (2 : ℝ) ^ ((j : ℝ) * ((d : ℝ) + p))
        = 2 ^ ((j : ℝ) * ((1 - α) * p)) * 2 ^ ((j : ℝ) * ((d : ℝ) + α * p)) := by
          rw [← Real.rpow_add two_pos]
          congr 1
          ring
      _ ≤ 2 ^ ((j : ℝ) * ((1 - α) * p)) *
            (r ^ ((d : ℝ) + α * p) * euclideanNorm h ^ (-((d : ℝ) + α * p))) := by gcongr
      _ = _ := by ring
  calc ∫⁻ h in dyadicAnnulus d r, Φ h
      = (2 : ℝ≥0∞) ^ (j * d) * ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), Φ ((2 : ℝ) ^ j • h) :=
        lintegral_dyadicAnnulus_eq Φ r hr j
    _ ≤ (2 : ℝ≥0∞) ^ (j * d) *
          ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), ((2 : ℝ≥0∞) ^ p) ^ j * Φ h :=
        mul_le_mul' le_rfl (lintegral_mono fun h => doubling_iterate p Φ hΦ j h)
    _ = ∫⁻ h in dyadicAnnulus d (r / 2 ^ j),
          (2 : ℝ≥0∞) ^ (j * d) * ((2 : ℝ≥0∞) ^ p) ^ j * Φ h := by
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))]
        simp_rw [mul_assoc]
    _ ≤ ∫⁻ h in dyadicAnnulus d (r / 2 ^ j),
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * p)) * r ^ ((d : ℝ) + α * p)) *
            (Φ h * incrementKernel d (α * p) h) := by
        refine setLIntegral_mono' (measurableSet_dyadicAnnulus _) fun h hh => ?_
        calc (2 : ℝ≥0∞) ^ (j * d) * ((2 : ℝ≥0∞) ^ p) ^ j * Φ h
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * p)) * r ^ ((d : ℝ) + α * p)) *
                incrementKernel d (α * p) h * Φ h := mul_le_mul' (hpt h hh) le_rfl
          _ = _ := by ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Step 4 (partition): `B_r \ {0}` is the disjoint union of `A(r 2^{−j})`, `j ≥ 0`. -/
theorem ball_sdiff_zero_eq_iUnion_dyadicAnnulus (d : ℕ) :
    ∀ r : ℝ, 0 < r →
      ball (0 : Vec d) r \ {0} = ⋃ j : ℕ, dyadicAnnulus d (r / 2 ^ j) ∧
        Pairwise (Function.onFun Disjoint fun j : ℕ => dyadicAnnulus d (r / 2 ^ j)) ∧
        ∀ j : ℕ, MeasurableSet (dyadicAnnulus d (r / 2 ^ j)) := by
  intro r hr
  have hA : ∀ (j : ℕ) (h : Vec d), h ∈ dyadicAnnulus d (r / 2 ^ j) ↔
      r / 2 ^ (j + 1) ≤ euclideanNorm h ∧ euclideanNorm h < r / 2 ^ j := by
    intro j h
    simp only [dyadicAnnulus, mem_ofPred_eq, pow_succ, div_div]
  refine ⟨?_, ?_, fun j => measurableSet_dyadicAnnulus _⟩
  · ext h
    simp only [mem_sdiff, mem_singleton_iff, mem_iUnion, hA]
    constructor
    · rintro ⟨hb, h0⟩
      have hb' : euclideanNorm h < r := by simpa [ball] using hb
      have hpos := euclideanNorm_pos_fni h0
      have hex : ∃ n : ℕ, r / 2 ^ (n + 1) ≤ euclideanNorm h := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / euclideanNorm h) one_lt_two
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ hpos] at hn
        rw [div_le_iff₀ (by positivity), pow_succ]
        nlinarith
      classical
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      rcases hk : Nat.find hex with _ | m
      · simpa using hb'
      · exact not_le.1 (Nat.find_min hex (show m < Nat.find hex by omega))
    · rintro ⟨j, h1, h2⟩
      refine ⟨?_, ?_⟩
      · show euclideanNorm (h - 0) < r
        rw [sub_zero]
        exact h2.trans_le (div_le_self hr.le (one_le_pow₀ one_le_two))
      · rintro rfl
        rw [euclideanNorm_zero_fni] at h1
        exact absurd h1 (not_le.2 (by positivity))
  · have key : ∀ i j : ℕ, i < j →
        Disjoint (dyadicAnnulus d (r / 2 ^ i)) (dyadicAnnulus d (r / 2 ^ j)) := by
      intro i j hij
      refine Set.disjoint_left.2 fun h hi hj => ?_
      rw [hA] at hi hj
      have : r / 2 ^ j ≤ r / 2 ^ (i + 1) :=
        div_le_div_of_nonneg_left hr.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hij))
      linarith [hi.1, hj.2]
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact key i j hlt
    · exact (key j i hlt).symm

/-- Step 5 (geometric sum): `1 − 2^{−x} ≤ x ln 2`. -/
theorem one_sub_two_rpow_neg_le : ∀ x : ℝ, 1 - (2 : ℝ) ^ (-x) ≤ x * Real.log 2 := by
  intro x
  have h := Real.add_one_le_exp (-(x * Real.log 2))
  rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * -x = -(x * Real.log 2) by ring]
  linarith

/-- Step 5: `∫_{A(r)} Φ ≤ ln 2 (1−α) p r^{d+αp} ∫_{B_r} Φ |h|^{−d−αp}`. -/
theorem lintegral_dyadicAnnulus_le_ball :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → ∀ Φ : Vec d → ℝ≥0∞,
      (∀ h, Φ ((2 : ℝ) • h) ≤ (2 : ℝ≥0∞) ^ p * Φ h) → ∀ (r : ℝ), 0 < r →
        ∫⁻ h in dyadicAnnulus d r, Φ h ≤
          ENNReal.ofReal (Real.log 2 * ((1 - α) * p) * r ^ ((d : ℝ) + α * p)) *
            ∫⁻ h in ball (0 : Vec d) r, Φ h * incrementKernel d (α * p) h := by
  intro _ α p hα hα1 hp Φ hΦ r hr
  have hx0 : 0 < (1 - α) * p := mul_pos (by linarith) (by linarith)
  set q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-((1 - α) * p))) with hq
  have hq1 : q < 1 :=
    ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set I := ∫⁻ h in dyadicAnnulus d r, Φ h with hI
  set J := ∫⁻ h in ball (0 : Vec d) r, Φ h * incrementKernel d (α * p) h with hJ
  set R : ℝ≥0∞ := ENNReal.ofReal (r ^ ((d : ℝ) + α * p)) with hR
  obtain ⟨hU, hD, hM⟩ := ball_sdiff_zero_eq_iUnion_dyadicAnnulus d r hr
  have hj : ∀ j : ℕ, q ^ j * I ≤
      R * ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), Φ h * incrementKernel d (α * p) h := by
    intro j
    have hid : ((2 : ℝ) ^ (-((1 - α) * p))) ^ j *
        ((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * p)) * r ^ ((d : ℝ) + α * p)) =
          r ^ ((d : ℝ) + α * p) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add two_pos, show -((1 - α) * p) * (j : ℝ) + j * ((1 - α) * p) = 0 by ring,
        Real.rpow_zero, one_mul]
    calc q ^ j * I ≤ q ^ j *
          (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * p)) * r ^ ((d : ℝ) + α * p)) *
            ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), Φ h * incrementKernel d (α * p) h) :=
          mul_le_mul' le_rfl (lintegral_dyadicAnnulus_le α p hα hα1 hp Φ hΦ r hr j)
      _ = _ := by
          rw [← mul_assoc, hq, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), hid]
  have hsum : (1 - q)⁻¹ * I ≤ R * J := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
    calc ∑' j : ℕ, q ^ j * I
        ≤ ∑' j : ℕ, R * ∫⁻ h in dyadicAnnulus d (r / 2 ^ j), Φ h * incrementKernel d (α * p) h :=
          ENNReal.tsum_le_tsum hj
      _ = R * ∫⁻ h in ⋃ j : ℕ, dyadicAnnulus d (r / 2 ^ j),
            Φ h * incrementKernel d (α * p) h := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion hM hD]
      _ ≤ R * J := mul_le_mul' le_rfl (lintegral_mono_set (hU ▸ sdiff_subset))
  have hne0 : 1 - q ≠ 0 := (tsub_pos_of_lt hq1).ne'
  have hnetop : 1 - q ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have h1q : 1 - q ≤ ENNReal.ofReal (Real.log 2 * ((1 - α) * p)) := by
    rw [hq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [one_sub_two_rpow_neg_le ((1 - α) * p)])
  calc I = (1 - q) * ((1 - q)⁻¹ * I) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
    _ ≤ (1 - q) * (R * J) := mul_le_mul' le_rfl hsum
    _ ≤ ENNReal.ofReal (Real.log 2 * ((1 - α) * p)) * (R * J) := mul_le_mul' h1q le_rfl
    _ = _ := by
        rw [← mul_assoc, hR, ← ENNReal.ofReal_mul (by positivity)]

/-- **Lemma 1** (near increments; the factor `1 − α`). -/
theorem lintegral_ball_le_of_doubling :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → ∀ Φ : Vec d → ℝ≥0∞, Measurable Φ →
      (∀ h, Φ ((2 : ℝ) • h) ≤ (2 : ℝ≥0∞) ^ p * Φ h) → ∀ ρ : ℝ, 0 < ρ →
        ∫⁻ h in ball (0 : Vec d) ρ, Φ h ≤
          ENNReal.ofReal (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p)) *
            ∫⁻ h in ball (0 : Vec d) ρ, Φ h * incrementKernel d (α * p) h := by
  intro hd α p hα hα1 hp Φ _ hΦ ρ hρ
  set L : ℝ := Real.log 2 * ((1 - α) * p) with hL
  have hL0 : 0 ≤ L := mul_nonneg (Real.log_pos one_lt_two).le
    (mul_nonneg (by linarith) (by linarith))
  set e : ℝ := (d : ℝ) + α * p with he
  have he1 : 1 ≤ e := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ α * p := by positivity
    linarith
  set J := ∫⁻ h in ball (0 : Vec d) ρ, Φ h * incrementKernel d (α * p) h with hJ
  obtain ⟨hU, hD, hM⟩ := ball_sdiff_zero_eq_iUnion_dyadicAnnulus d ρ hρ
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : volume ({0} : Set (Vec d)) = 0 := measure_singleton 0
  have hi : ∀ i : ℕ, ∫⁻ h in dyadicAnnulus d (ρ / 2 ^ i), Φ h ≤
      ENNReal.ofReal (L * ρ ^ e) * 2⁻¹ ^ i * J := by
    intro i
    have hri : 0 < ρ / 2 ^ i := by positivity
    have hc : ENNReal.ofReal (L * ρ ^ e) * 2⁻¹ ^ i = ENNReal.ofReal (L * ρ ^ e * 2⁻¹ ^ i) := by
      rw [ENNReal.ofReal_mul (p := L * ρ ^ e) (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have hpow : (ρ / 2 ^ i) ^ e ≤ ρ ^ e * 2⁻¹ ^ i := by
      rw [Real.div_rpow hρ.le (by positivity), inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (2 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((2 : ℝ) ^ i) ^ e := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) he1
    calc ∫⁻ h in dyadicAnnulus d (ρ / 2 ^ i), Φ h
        ≤ ENNReal.ofReal (L * (ρ / 2 ^ i) ^ e) *
            ∫⁻ h in ball (0 : Vec d) (ρ / 2 ^ i), Φ h * incrementKernel d (α * p) h :=
          lintegral_dyadicAnnulus_le_ball hd α p hα hα1 hp Φ hΦ _ hri
      _ ≤ ENNReal.ofReal (L * ρ ^ e) * 2⁻¹ ^ i * J := by
          rw [hc]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono_set ?_)
          · calc _ = L * (ρ / 2 ^ i) ^ e := by rw [hL]
              _ ≤ L * (ρ ^ e * 2⁻¹ ^ i) := mul_le_mul_of_nonneg_left hpow hL0
              _ = _ := by ring
          · intro h hh
            have : euclideanNorm (h - 0) < ρ / 2 ^ i := hh
            show euclideanNorm (h - 0) < ρ
            exact this.trans_le (div_le_self hρ.le (one_le_pow₀ one_le_two))
  calc ∫⁻ h in ball (0 : Vec d) ρ, Φ h = ∫⁻ h in ball (0 : Vec d) ρ \ {0}, Φ h :=
        (setLIntegral_congr (sdiff_null_ae_eq_self h0)).symm
    _ = ∑' i : ℕ, ∫⁻ h in dyadicAnnulus d (ρ / 2 ^ i), Φ h := by
        rw [hU, lintegral_iUnion hM hD]
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (L * ρ ^ e) * 2⁻¹ ^ i * J := ENNReal.tsum_le_tsum hi
    _ = ENNReal.ofReal (L * ρ ^ e) * 2 * J := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), nearIncrementConst,
          hL]
        congr 2
        ring

/-- **(1a)** `Φ_w(2h) ≤ 2^p Φ_w(h)` on `ℝ^d`. -/
theorem incrementEnergy_two_smul_le :
    ∀ p : ℝ, 1 ≤ p → ∀ w : Vec d → ℝ, Measurable w → ∀ h : Vec d,
      incrementEnergy p w ((2 : ℝ) • h) ≤ (2 : ℝ≥0∞) ^ p * incrementEnergy p w h := by
  intro p hp w hw h
  set g : Vec d → ℝ≥0∞ := fun x => ‖w (x + h) - w x‖ₑ ^ p with hg
  have hgm : Measurable g := ((hw.comp (measurable_id.add_const h)).sub hw).enorm.pow_const p
  have hpt : ∀ x, ‖w (x + (2 : ℝ) • h) - w x‖ₑ ^ p ≤ 2 ^ (p - 1) * (g (x + h) + g x) := by
    intro x
    have hsplit : w (x + (2 : ℝ) • h) - w x =
        (w (x + h + h) - w (x + h)) + (w (x + h) - w x) := by
      rw [two_smul, ← add_assoc]
      ring
    calc ‖w (x + (2 : ℝ) • h) - w x‖ₑ ^ p
        ≤ (‖w (x + h + h) - w (x + h)‖ₑ + ‖w (x + h) - w x‖ₑ) ^ p := by
          rw [hsplit]
          exact ENNReal.rpow_le_rpow (enorm_add_le _ _) (by linarith)
      _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
  calc incrementEnergy p w ((2 : ℝ) • h) ≤ ∫⁻ x, 2 ^ (p - 1) * (g (x + h) + g x) :=
        lintegral_mono hpt
    _ = 2 ^ (p - 1) * ((∫⁻ x, g (x + h)) + ∫⁻ x, g x) := by
        rw [lintegral_const_mul (2 ^ (p - 1)) (f := fun x => g (x + h) + g x)
            ((hgm.comp (measurable_add_const h)).add hgm),
          lintegral_add_left (f := fun x => g (x + h)) (hgm.comp (measurable_add_const h))]
    _ = 2 ^ (p - 1) * (incrementEnergy p w h + incrementEnergy p w h) := by
        rw [lintegral_add_right_eq_self g h]
        rfl
    _ = 2 ^ p * incrementEnergy p w h := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one 2]
        rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]

/-- Lemma 1 with (1a): `∫_{B_ρ} Φ_w ≤ 2 ln 2 (1−α) p ρ^{d+αp} ∫_{B_ρ} Φ_w |h|^{−d−αp}`. -/
theorem lintegral_ball_incrementEnergy_le :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → ∀ w : Vec d → ℝ, Measurable w →
      ∀ ρ : ℝ, 0 < ρ →
        ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergy p w h ≤
          ENNReal.ofReal (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p)) *
            ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergy p w h * incrementKernel d (α * p) h :=
  fun hd α p hα hα1 hp w hw ρ hρ =>
    lintegral_ball_le_of_doubling hd α p hα hα1 hp _ (measurable_incrementEnergy p w hw)
      (incrementEnergy_two_smul_le p hp w hw) ρ hρ

/-! ## Lemma 2 (far increments), by polar coordinates -/

/-- **Lemma 2 of the route, in exact form** (polar coordinates):
`∫_{|h| ≥ ρ} |h|^{−d−σ} = d ω_d ρ^{−σ}/σ` for `ρ, σ > 0`. The route's lower bound
`c(d) ρ^{−σ}/σ` (route §2), here with `c(d) = d ω_d`, and the tail bound of the route's Lemma 9,
are both this identity: its uses are `.ge` in Lemma 3 (b) (at `σ = αp`, where `1/σ` gives the
factor `α`) and `.le` in Lemma 9. -/
theorem lintegral_tail_euclideanNorm_rpow_eq :
    1 ≤ d → ∀ ρ σ : ℝ, 0 < ρ → 0 < σ →
      ∫⁻ z in {z : Vec d | ρ ≤ euclideanNorm z}, incrementKernel d σ z =
        ENNReal.ofReal (d * unitBallVolume d * ρ ^ (-σ) / σ) := by
  intro hd ρ σ hρ hσ
  set f : ℝ → ℝ := (Ici ρ).indicator (fun y => y ^ (-((d : ℝ) + σ))) with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf, indicator_apply]
    split_ifs with h
    · exact Real.rpow_nonneg (hρ.le.trans h) _
    · exact le_rfl
  have hfy : ∀ y ∈ Ioi (0 : ℝ),
      y ^ (d - 1) * f y = (Ici ρ).indicator (fun y => y ^ (-1 - σ)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [hf, indicator_apply, indicator_apply]
    split_ifs
    · rw [← Real.rpow_natCast, Nat.cast_pred hd, ← Real.rpow_add hy0]
      congr 1
      ring
    · simp
  have hmeas : MeasurableSet {z : Vec d | ρ ≤ euclideanNorm z} :=
    measurableSet_le measurable_const measurable_euclideanNorm_fni
  have hI : IntegrableOn (fun y : ℝ => y ^ (-1 - σ)) (Ici ρ) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by linarith) hρ)
  have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (hfy y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ici).2 hI).integrableOn
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y = ρ ^ (-σ) / σ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfy, setIntegral_indicator measurableSet_Ici,
      show Ioi (0 : ℝ) ∩ Ici ρ = Ici ρ from
        inter_eq_right.2 (fun y hy => lt_of_lt_of_le hρ hy),
      integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith) hρ,
      show -1 - σ + 1 = -σ by ring]
    have hs' : -σ ≠ 0 := by linarith
    field_simp
  have heq : ∫⁻ z in {z : Vec d | ρ ≤ euclideanNorm z}, incrementKernel d σ z =
      ∫⁻ z : Vec d, ENNReal.ofReal (f (euclideanNorm z)) := by
    rw [← lintegral_indicator hmeas]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ {z : Vec d | ρ ≤ euclideanNorm z}
    · rw [indicator_of_mem hz, hf, indicator_of_mem (show euclideanNorm z ∈ Ici ρ from hz)]
      rfl
    · rw [indicator_of_notMem hz, hf,
        indicator_of_notMem (show euclideanNorm z ∉ Ici ρ from hz), ENNReal.ofReal_zero]
  rw [heq, lintegral_ofReal_comp_euclideanNorm hd hf0 hint, hval, unitBallVolume]
  congr 1
  ring

end QSH
