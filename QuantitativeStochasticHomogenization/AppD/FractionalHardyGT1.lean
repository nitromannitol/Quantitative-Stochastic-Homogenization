import QuantitativeStochasticHomogenization.AppD.FractionalHardyOuter

/-!
# The fractional Hardy inequality on `B₁` for `βq > 1`, part 3: the sum over the chain

FILL (library, D6-frac repair (ii), card c52ii); see AppD/FractionalHardyChain.lean and
AppD/FractionalHardyOuter.lean. The near-boundary bound (`ofReal_rpow_mul_le_outer_sum`) and the
Tonelli bound per step are summed with the geometric weights `σ^k 2^{-ks} 2^k = σ (σ 2^{1-s})^k`,
`σ = 2^{(s-1)/2}`, so `σ 2^{1-s} = 2^{(1-s)/2} < 1` because `s = βq > 1`. Results:
`lintegral_hardy_weight_le_of_one_lt`, `fractionalSeminorm_rpow_le_of_test_of_one_lt`,
`zeroExtensionBoundGT1 : ZeroExtensionBoundGT1 d`, and `remarkD6_D27` ((D.27) of Remark D.6,
AKM.txt 30083-30087, without the zero extension hypothesis).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem measurable_euclideanNorm_fhg1 : Measurable (euclideanNorm : Vec d → ℝ) := by
  have : Continuous (euclideanNorm : Vec d → ℝ) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact this.measurable

private theorem volume_ball_ne_top_fhg1 : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem volume_ball_ne_zero_fhg1 : volume (ball (0 : Vec d) 1) ≠ 0 := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact (PDE.volume_euclideanBall_pos 0 one_pos).ne'

/-- **The bound near `∂B₁`**: for a test `h` and `x` with `1 - |x| ≤ 1/4`, the chain, Hölder with
the weights `σ^k` and the bounds of the first term and of the steps give
`|h(x)|^q δ^{-s} ≤ C_σ (|B₁|^{-1} ∫_{B₁} K(x, ·) + ∑_k σ^{k+1} c (2^{-s})^k |B₁|^{-2} Ψ_k(x))`,
`Ψ_k(x) = ∫_{Q_k(x)} (1 - |y|)^{-d} ∫_{B₁} K(y, ·)`. -/
theorem ofReal_rpow_mul_le_outer_sum {q s σ : ℝ} (hq : 1 < q) (hs : 0 ≤ s) {Cσ : ℝ≥0∞}
    (hHol : ∀ (t : ℕ → ℝ≥0∞) (n : ℕ), (∑ k ∈ Finset.range n, t k) ^ q ≤
      Cσ * ∑ k ∈ Finset.range n, ENNReal.ofReal (σ ^ k) * t k ^ q)
    {h : Vec d → ℝ} (hh : IsSpatialTest (originBall d 1) h) {x : Vec d} (hx : x ∈ outerNear) :
    ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) ≤
      Cσ * ((volume (ball (0 : Vec d) 1))⁻¹ *
          (∫⁻ y in originBall d 1, gagliardoKernel h q s x y) +
        ∑' k : ℕ, ENNReal.ofReal (σ ^ (k + 1)) *
          (ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) *
            ((volume (ball (0 : Vec d) 1))⁻¹ * (volume (ball (0 : Vec d) 1))⁻¹) *
            ∫⁻ y in outerBall k x, ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) *
              ∫⁻ z in originBall d 1, gagliardoKernel h q s y z)) := by
  have hq0 : 0 < q := by linarith
  have hhm : Measurable h := hh.1.continuous.measurable
  obtain ⟨N, hN⟩ := enorm_le_outerChain hh hx.1 hx.2
  have h1 := hHol (outerTerm h x) (N + 1)
  simp only [Finset.sum_range_succ', outerTerm, pow_zero, ENNReal.ofReal_one, one_mul] at h1
  have hE : ENNReal.ofReal (|h x| ^ q) = ‖h x‖ₑ ^ q := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  have hA : ‖h x‖ₑ ^ q ≤ Cσ * (∑ k ∈ Finset.range N, ENNReal.ofReal (σ ^ (k + 1)) *
      outerStep h k x ^ q + outerFirst h x ^ q) :=
    le_trans (ENNReal.rpow_le_rpow (hN.trans_eq (add_comm _ _)) hq0.le) h1
  have hsum : ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal (σ ^ (k + 1)) * outerStep h k x ^ q =
      ∑ k ∈ Finset.range N, ENNReal.ofReal (σ ^ (k + 1)) *
        (ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * outerStep h k x ^ q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s))
      = ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * ‖h x‖ₑ ^ q := by rw [hE, mul_comm]
    _ ≤ ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) *
          (Cσ * (∑ k ∈ Finset.range N, ENNReal.ofReal (σ ^ (k + 1)) *
            outerStep h k x ^ q + outerFirst h x ^ q)) := mul_le_mul' le_rfl hA
    _ = Cσ * (ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * outerFirst h x ^ q +
          ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) *
            ∑ k ∈ Finset.range N, ENNReal.ofReal (σ ^ (k + 1)) * outerStep h k x ^ q) := by ring
    _ = Cσ * (ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * outerFirst h x ^ q +
          ∑ k ∈ Finset.range N, ENNReal.ofReal (σ ^ (k + 1)) *
            (ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * outerStep h k x ^ q)) := by
        rw [hsum]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (add_le_add (ofReal_mul_outerFirst_rpow_le hq hs hhm hx)
          ((Finset.sum_le_sum fun k _ =>
            mul_le_mul' le_rfl (ofReal_mul_outerStep_rpow_le hq hs hhm hx k)).trans
            (ENNReal.sum_le_tsum _)))

/-- **The fractional Hardy inequality on `B₁` for `βq > 1`** (card c52ii, library FILL for
Remark D.6, D6-frac repair (ii)): there is `C(d, β, q) < ∞` such that for every test
`h ∈ C_c^∞(B₁)`, `∫_{B₁} |h|^q (1 - |x|)^{-βq} ≤
C (∫_{B₁} |h|^q + ∫_{B₁} ∫_{B₁} |h(x) - h(y)|^q / |x - y|^{d+βq})`. -/
theorem lintegral_hardy_weight_le_of_one_lt (hd : 1 ≤ d) {β q : ℝ} (_hβ : 0 < β) (hq : 1 < q)
    (hβq : 1 < β * q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, IsSpatialTest (originBall d 1) h →
      ∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q) *
          ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q)) +
          ∫⁻ x in originBall d 1, ∫⁻ y in originBall d 1,
            ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))) := by
  set s := β * q with hsdef
  have hs1 : 1 < s := hβq
  have hs0 : 0 ≤ s := by linarith
  have hq0 : 0 < q := by linarith
  set σ : ℝ := (2 : ℝ) ^ ((s - 1) / 2) with hσdef
  have hσ : 1 < σ := Real.one_lt_rpow one_lt_two (by linarith)
  have hσ0 : 0 ≤ σ := by linarith
  obtain ⟨Cσ, hCσ, hHol⟩ := rpow_sum_le_geometric hq hσ
  set ρ : ℝ := σ * (2 : ℝ) ^ (-s) * 2 with hρdef
  have hρeq : ρ = (2 : ℝ) ^ ((1 - s) / 2) := by
    rw [hρdef, hσdef, show (2 : ℝ) ^ ((s - 1) / 2) * 2 ^ (-s) * 2 =
      2 ^ ((s - 1) / 2) * 2 ^ (-s) * 2 ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hρ1 : ρ < 1 := by
    rw [hρeq]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hρ0 : 0 ≤ ρ := by rw [hρeq]; positivity
  have hρ1' : (1 - ENNReal.ofReal ρ) ≠ 0 :=
    (tsub_pos_iff_lt.2 (ENNReal.ofReal_lt_one.2 hρ1)).ne'
  set ω := volume (ball (0 : Vec d) 1) with hω
  have hωi : ω⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 volume_ball_ne_zero_fhg1
  refine ⟨Cσ * (ω⁻¹ + ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d *
      (d * 2 ^ d * 2 ^ (d - 1)) * σ) * ω⁻¹ * (1 - ENNReal.ofReal ρ)⁻¹) +
      ENNReal.ofReal (4 ^ s), ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCσ
      (ENNReal.add_ne_top.2 ⟨hωi, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωi)
        (ENNReal.inv_ne_top.2 hρ1')⟩), ENNReal.ofReal_ne_top⟩, fun h hh => ?_⟩
  have hhm : Measurable h := hh.1.continuous.measurable
  set B := originBall d 1 with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_euclideanNorm_fhg1 measurable_const
  set N := outerNear (d := d) with hN
  have hNm : MeasurableSet N := measurableSet_outerNear
  have hNB : N ⊆ B := fun x hx => hx.1
  set Φ : Vec d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) with hΦ
  set H := ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) with hH
  set G1 : Vec d → ℝ≥0∞ := fun y => ∫⁻ z in B, gagliardoKernel h q s y z with hG1
  set Gd := ∫⁻ x in B, G1 x with hGd
  have hG1m : Measurable G1 :=
    (measurable_gagliardoKernel hhm q s).lintegral_prod_right' (ν := volume.restrict B)
  have hgm : Measurable fun y : Vec d =>
      ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) * G1 y :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub measurable_euclideanNorm_fhg1).pow_const _)).mul hG1m
  -- split `B = N ∪ (B \ N)`
  have hsplit : ∫⁻ x in B, Φ x = (∫⁻ x in N, Φ x) + ∫⁻ x in B \ N, Φ x := by
    rw [← lintegral_inter_add_sdiff _ B hNm, inter_eq_right.2 hNB]
  -- far from the boundary
  have hfar : ∫⁻ x in B \ N, Φ x ≤ ENNReal.ofReal (4 ^ s) * H := by
    calc ∫⁻ x in B \ N, Φ x
        ≤ ∫⁻ x in B \ N, ENNReal.ofReal (4 ^ s) * ENNReal.ofReal (|h x| ^ q) := by
          refine setLIntegral_mono' (hBm.diff hNm) fun x hx => ?_
          have hx1 : euclideanNorm x < 1 := hx.1
          have hx2 : 1 / 4 < 1 - euclideanNorm x := by
            by_contra hc
            exact hx.2 ⟨hx1, not_lt.1 hc⟩
          have hδ0 : 0 < 1 - euclideanNorm x := by linarith
          show ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) ≤ _
          rw [mul_comm (ENNReal.ofReal (4 ^ s))]
          refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
          refine Real.rpow_le_rpow (inv_pos.2 hδ0).le ?_ hs0
          rw [inv_le_iff_one_le_mul₀' hδ0]
          linarith
      _ ≤ ENNReal.ofReal (4 ^ s) * H := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (lintegral_mono_set sdiff_subset)
  -- near the boundary
  set f : ℕ → Vec d → ℝ≥0∞ := fun k x => ENNReal.ofReal (σ ^ (k + 1)) *
    (ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) * (ω⁻¹ * ω⁻¹) *
      ∫⁻ y in outerBall k x, ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) * G1 y) with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    measurable_const.mul (measurable_const.mul (measurable_lintegral_outerBall k hgm))
  have hnear_pt : ∀ x ∈ N, Φ x ≤ Cσ * (ω⁻¹ * G1 x + ∑' k, f k x) := fun x hx =>
    ofReal_rpow_mul_le_outer_sum hq hs0 hHol hh hx
  have hterm : ∀ k, ∫⁻ x in N, f k x ≤ ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d *
      (d * 2 ^ d * 2 ^ (d - 1)) * σ) * ω⁻¹ * Gd * ENNReal.ofReal ρ ^ k := by
    intro k
    have hT := lintegral_outerNear_outerBall_le hd k hG1m
    have hc1 : (0 : ℝ) ≤ σ ^ (k + 1) * (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) :=
      mul_nonneg (pow_nonneg hσ0 _) (by positivity)
    have hc2 : (0 : ℝ) ≤ σ ^ (k + 1) := pow_nonneg hσ0 _
    have hc3 : (0 : ℝ) ≤ 4 ^ d * 8 ^ d * (5 / 4) ^ d * (d * 2 ^ d * 2 ^ (d - 1)) * σ :=
      mul_nonneg (by positivity) hσ0
    have hreal : σ ^ (k + 1) * (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) *
        (d * 2 ^ d * 2 ^ (d - 1) * 2 ^ k) =
        4 ^ d * 8 ^ d * (5 / 4) ^ d * (d * 2 ^ d * 2 ^ (d - 1)) * σ * ρ ^ k := by
      rw [hρdef]
      ring
    calc ∫⁻ x in N, f k x
        = ENNReal.ofReal (σ ^ (k + 1)) *
            (ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) * (ω⁻¹ * ω⁻¹) *
              ∫⁻ x in N, ∫⁻ y in outerBall k x,
                ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) * G1 y) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hωi hωi))]
      _ ≤ ENNReal.ofReal (σ ^ (k + 1)) *
            (ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) * (ω⁻¹ * ω⁻¹) *
              (ENNReal.ofReal (d * 2 ^ d * 2 ^ (d - 1) * 2 ^ k) * ω * Gd)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hT)
      _ = ENNReal.ofReal (σ ^ (k + 1) * (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) *
            (d * 2 ^ d * 2 ^ (d - 1) * 2 ^ k)) * (ω⁻¹ * (ω⁻¹ * ω)) * Gd := by
          rw [ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hc2]
          ring
      _ = _ := by
          rw [hreal, ENNReal.ofReal_mul hc3, ENNReal.ofReal_pow hρ0,
            ENNReal.inv_mul_cancel volume_ball_ne_zero_fhg1 volume_ball_ne_top_fhg1, mul_one]
          ring
  have hnear : ∫⁻ x in N, Φ x ≤ Cσ * (ω⁻¹ * Gd + ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d *
      (d * 2 ^ d * 2 ^ (d - 1)) * σ) * ω⁻¹ * Gd * (1 - ENNReal.ofReal ρ)⁻¹) := by
    calc ∫⁻ x in N, Φ x ≤ ∫⁻ x in N, Cσ * (ω⁻¹ * G1 x + ∑' k, f k x) :=
          setLIntegral_mono' hNm hnear_pt
      _ = Cσ * (ω⁻¹ * (∫⁻ x in N, G1 x) + ∑' k, ∫⁻ x in N, f k x) := by
          rw [lintegral_const_mul' _ _ hCσ, lintegral_add_left (hG1m.const_mul _),
            lintegral_const_mul' _ _ hωi, lintegral_tsum fun k => (hfm k).aemeasurable]
      _ ≤ Cσ * (ω⁻¹ * Gd + ∑' k : ℕ, ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d *
            (d * 2 ^ d * 2 ^ (d - 1)) * σ) * ω⁻¹ * Gd * ENNReal.ofReal ρ ^ k) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (lintegral_mono_set hNB))
            (ENNReal.tsum_le_tsum hterm))
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hG : Gd = ∫⁻ x in B, ∫⁻ y in B,
      ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + s)) := rfl
  rw [← hG]
  show ∫⁻ x in B, Φ x ≤ _
  set X := ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d * (d * 2 ^ d * 2 ^ (d - 1)) * σ) *
    ω⁻¹ * (1 - ENNReal.ofReal ρ)⁻¹ with hX
  have hnear' : ∫⁻ x in N, Φ x ≤ Cσ * (ω⁻¹ + X) * Gd := by
    refine hnear.trans (le_of_eq ?_)
    rw [hX]
    ring
  calc ∫⁻ x in B, Φ x = (∫⁻ x in N, Φ x) + ∫⁻ x in B \ N, Φ x := hsplit
    _ ≤ Cσ * (ω⁻¹ + X) * Gd + ENNReal.ofReal (4 ^ s) * H := add_le_add hnear' hfar
    _ ≤ (Cσ * (ω⁻¹ + X) + ENNReal.ofReal (4 ^ s)) * (H + Gd) := by
        have e : (Cσ * (ω⁻¹ + X) + ENNReal.ofReal (4 ^ s)) * (H + Gd) =
            (Cσ * (ω⁻¹ + X) * Gd + ENNReal.ofReal (4 ^ s) * H) +
              (Cσ * (ω⁻¹ + X) * H + ENNReal.ofReal (4 ^ s) * Gd) := by ring
        rw [e]
        exact le_self_add

/-- **The zero extension from `B₁` for `βq > 1`** (card c52ii; library FILL for Remark D.6,
D6-frac repair (ii)): for `β ∈ (0, 1)`, `q > 1`, `βq > 1` there is `C(d, β, q) < ∞` with
`[h]^q_{W^{β,q}(ℝ^d)} ≤ C (‖h‖^q_{L^q(B₁)} + [h]^q_{W^{β,q}(B₁)})` for every `h ∈ C_c^∞(B₁)`.
Proof: `fractionalSeminorm_rpow_le_of_support` (c52a) and `lintegral_hardy_weight_le_of_one_lt`,
as `fractionalSeminorm_rpow_le_of_test_of_lt_one` (AppD/FractionalHardy.lean). -/
theorem fractionalSeminorm_rpow_le_of_test_of_one_lt (hd : 1 ≤ d) {β q : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hq : 1 < q) (hβq : 1 < β * q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, IsSpatialTest (originBall d 1) h →
      fractionalSeminorm β q h ^ q ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q)) +
          fractionalSeminormOn β (ENNReal.ofReal q) (originBall d 1) h ^ q) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C0, hC0, hHardy⟩ := lintegral_hardy_weight_le_of_one_lt hd hβ0 hq hβq
  set c : ℝ≥0∞ := volume (ball (0 : Vec d) 1) *
    ENNReal.ofReal (2 * 2 ^ d / (1 - (2 : ℝ) ^ (-(β * q)))) with hc
  set e : ℝ≥0∞ := (ENNReal.ofReal (1 - β))⁻¹ with he
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top volume_ball_ne_top_fhg1 ENNReal.ofReal_ne_top
  have he0 : ENNReal.ofReal (1 - β) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  have het : e ≠ ⊤ := ENNReal.inv_ne_top.2 he0
  refine ⟨1 + c * C0 * (1 + e), ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hct hC0)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, het⟩)⟩, fun h hh => ?_⟩
  have hhm : Measurable h := hh.1.continuous.measurable
  have h0 : ∀ x ∉ originBall d 1, h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hh.2.2 hx')
  set B := originBall d 1 with hB
  set H := ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) with hH
  set S := fractionalSeminormOn β (ENNReal.ofReal q) B h ^ q with hS
  set G := ∫⁻ x in B, ∫⁻ y in B,
    ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) with hG
  have hSG : S = ENNReal.ofReal (1 - β) * G := by
    rw [hS, fractionalSeminormOn, ite_eq_right ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le, one_div, ENNReal.rpow_inv_rpow hq0.ne']
  have hGS : G = e * S := by
    rw [hSG, he, ← mul_assoc, ENNReal.inv_mul_cancel he0 ENNReal.ofReal_ne_top, one_mul]
  have hI := hHardy h hh
  calc fractionalSeminorm β q h ^ q
      ≤ S + c * ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) *
          ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) := by
        have := fractionalSeminorm_rpow_le_of_support hβ0 hq hhm h0
        rwa [← hc] at this
    _ ≤ S + c * (C0 * (H + G)) := by gcongr
    _ = S + c * C0 * (H + e * S) := by rw [hGS]; ring
    _ ≤ (1 + c * C0 * (1 + e)) * (H + S) := by
        have : (1 + c * C0 * (1 + e)) * (H + S) =
            (S + c * C0 * (H + e * S)) + (H + c * C0 * S + c * C0 * e * H) := by ring
        rw [this]
        exact le_self_add

/-- **The zero extension bound for `βq > 1`** (`ZeroExtensionBoundGT1`, AppD/RemarkD6Fractional.lean),
the input of "This allows us to localize in (D.22)" (AKM.txt 30096-30097) left open in c45r. -/
theorem zeroExtensionBoundGT1 (d : ℕ) : ZeroExtensionBoundGT1 d :=
  fun hd _ _ hβ0 hβ1 hq hβq => fractionalSeminorm_rpow_le_of_test_of_one_lt hd hβ0 hβ1 hq hβq

/-- **Remark D.6, (D.27)** (AKM.txt 30083-30087, proof 30096-30124): `remarkD6_D27_of_zeroExtension`
with the zero extension bound `zeroExtensionBoundGT1`. -/
theorem remarkD6_D27 : remarkD6_D27_statement d :=
  remarkD6_D27_of_zeroExtension (zeroExtensionBoundGT1 d)

end QSH
