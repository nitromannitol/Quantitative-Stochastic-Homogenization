import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional
import QuantitativeStochasticHomogenization.AppD.RemarkD6Statements
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity

/-!
# The extension by zero from `B₁` in `W^{β,q}`, step 0: the tail integral and the split

FILL (library, D6-frac repair (i), card c52a). The proof of Remark D.6 (AKM.txt 30094) uses, without
saying so, that a test `h ∈ C_c^∞(B₁)` has `[h]_{W^{β,q}(ℝ^d)} ≤ C ‖h‖_{W^{β,q}(B₁)}` for
`βq ≠ 1`. This file proves the first step of that bound, for every `h` vanishing outside `B₁`:

* `lintegral_tail_euclideanNorm_rpow_le`: `∫_{|z| ≥ ρ} |z|^{-d-s} dz ≤ |B₁| 2^d ρ^{-s} / (1 - 2^{-s})`
  (dyadic shells; `1/(1 - 2^{-s}) ≤ 1 + 2/s` is `one_div_one_sub_two_rpow_neg_le`);
* `lintegral_compl_originBall_rpow_le`: for `x ∈ B₁`,
  `∫_{ℝ^d \ B₁} |x - y|^{-d-s} dy ≤ |B₁| 2^d (1 - |x|)^{-s} / (1 - 2^{-s})`;
* `lintegral_gagliardo_eq_of_support`: the split
  `∫∫_{ℝ^d × ℝ^d} = ∫∫_{B₁ × B₁} + 2 ∫_{B₁} |h(x)|^q ∫_{ℝ^d \ B₁} |x - y|^{-d-βq} dy dx`;
* `fractionalSeminorm_rpow_le_of_support`: hence
  `[h]^q_{W^{β,q}(ℝ^d)} ≤ [h]^q_{W^{β,q}(B₁)} + C(d, βq) ∫_{B₁} |h|^q (1 - |x|)^{-βq}`.

The remaining step, `∫_{B₁} |h|^q (1 - |x|)^{-βq} ≤ C ‖h‖^q_{W^{β,q}(B₁)}` (the fractional Hardy
inequality, `βq ≠ 1`), is AppD/FractionalHardy.lean for `βq < 1` (`lintegral_hardy_weight_le`);
`βq > 1` is not done.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem continuous_euclideanNorm_fze : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem measurable_euclideanNorm_fze : Measurable (euclideanNorm : Vec d → ℝ) :=
  continuous_euclideanNorm_fze.measurable

private theorem euclideanNorm_nonneg_fze (x : Vec d) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

private theorem euclideanNorm_add_le_fze (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y :=
  PDE.vecEuclideanNorm_add_le x y

private theorem euclideanNorm_sub_comm_fze (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) :=
  PDE.vecEuclideanNorm_sub_comm x y

private theorem volume_ball_zero_eq_fze {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : Vec d) r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall 0 hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

private theorem volume_ball_zero_one_ne_top_fze : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

/-- The shell identity `(2^k ρ)^{-(d+s)} (2^{k+1} ρ)^d = 2^d ρ^{-s} (2^{-s})^k`. -/
private theorem shell_identity_fze {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) (k : ℕ) :
    (2 ^ k * ρ) ^ (-((d : ℝ) + s)) * (2 ^ (k + 1) * ρ) ^ d =
      2 ^ d * ρ ^ (-s) * ((2 : ℝ) ^ (-s)) ^ k := by
  have ha : 0 < (2 : ℝ) ^ k * ρ := by positivity
  have h2 : (2 : ℝ) ^ (k + 1) * ρ = 2 * (2 ^ k * ρ) := by rw [pow_succ]; ring
  rw [h2, mul_pow, ← Real.rpow_natCast (2 ^ k * ρ) d, mul_left_comm,
    ← Real.rpow_add ha, show -((d : ℝ) + s) + d = -s by ring, Real.mul_rpow (by positivity) hρ.le,
    ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (-s),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  ring

/-- **The tail integral** on `ℝ^d` with the Euclidean norm, by dyadic shells:
`∫_{|z| ≥ ρ} |z|^{-d-s} dz ≤ |B₁| 2^d ρ^{-s} / (1 - 2^{-s})` for `ρ, s > 0`. -/
theorem lintegral_tail_euclideanNorm_rpow_le {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    ∫⁻ z in {z : Vec d | ρ ≤ euclideanNorm z},
        ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s))) ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 ^ d * ρ ^ (-s) / (1 - (2 : ℝ) ^ (-s))) := by
  set A : ℕ → Set (Vec d) := fun k =>
    {z | 2 ^ k * ρ ≤ euclideanNorm z ∧ euclideanNorm z < 2 ^ (k + 1) * ρ} with hA
  set r : ℝ := (2 : ℝ) ^ (-s) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcover : {z : Vec d | ρ ≤ euclideanNorm z} ⊆ ⋃ k, A k := by
    intro z hz
    have hex : ∃ n : ℕ, euclideanNorm z < 2 ^ (n + 1) * ρ := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (euclideanNorm z / ρ) (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hρ] at hn
      calc euclideanNorm z < 2 ^ n * ρ := hn
        _ ≤ 2 ^ (n + 1) * ρ := by gcongr <;> norm_num
    classical
    refine mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases hk : Nat.find hex with _ | m
    · simpa using hz
    · have := Nat.find_min hex (show m < Nat.find hex by omega)
      exact not_lt.1 this
  have hshell : ∀ k, ∫⁻ z in A k, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s))) ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 ^ d * ρ ^ (-s) * r ^ k) := by
    intro k
    have hak : 0 < (2 : ℝ) ^ k * ρ := by positivity
    calc ∫⁻ z in A k, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s)))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((2 ^ k * ρ) ^ (-((d : ℝ) + s))) :=
          setLIntegral_mono measurable_const fun z hz =>
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hak hz.1 (by linarith))
      _ = ENNReal.ofReal ((2 ^ k * ρ) ^ (-((d : ℝ) + s))) * volume (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 ^ k * ρ) ^ (-((d : ℝ) + s))) *
            (ENNReal.ofReal ((2 ^ (k + 1) * ρ) ^ d) * volume (ball (0 : Vec d) 1)) := by
          rw [← volume_ball_zero_eq_fze (by positivity)]
          gcongr
          intro z hz
          simpa [ball] using hz.2
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 ^ d * ρ ^ (-s) * r ^ k) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), shell_identity_fze hρ, mul_comm]
  have hsum : Summable fun k : ℕ => 2 ^ d * ρ ^ (-s) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc ∫⁻ z in {z : Vec d | ρ ≤ euclideanNorm z},
        ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s)))
      ≤ ∫⁻ z in ⋃ k, A k, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s))) :=
        lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ z in A k, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s))) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k, volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 ^ d * ρ ^ (-s) * r ^ k) :=
        ENNReal.tsum_le_tsum hshell
    _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 ^ d * ρ ^ (-s) / (1 - r)) := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum,
          tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- `1 / (1 - 2^{-s}) ≤ 1 + 2/s` for `s > 0` (`1 + s log 2 ≤ 2^s` and `log 2 > 1/2`). -/
theorem one_div_one_sub_two_rpow_neg_le {s : ℝ} (hs : 0 < s) :
    1 / (1 - (2 : ℝ) ^ (-s)) ≤ 1 + 2 / s := by
  have hl : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h2s : 1 + s * Real.log 2 ≤ (2 : ℝ) ^ s := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact Real.add_one_le_exp _ |>.trans_eq' (by ring)
  have hpos : 0 < s * Real.log 2 := by positivity
  have h2pos : (0 : ℝ) < 2 ^ s := by positivity
  have hneg : (2 : ℝ) ^ (-s) = 1 / 2 ^ s := by rw [Real.rpow_neg (by norm_num), one_div]
  have hden : 0 < 1 - (2 : ℝ) ^ (-s) := by
    rw [hneg, sub_pos, div_lt_one h2pos]
    linarith
  rw [div_le_iff₀ hden, hneg]
  have key : (1 + 2 / s) * (1 - 1 / 2 ^ s) = 1 + (2 / s - (1 + 2 / s) / 2 ^ s) := by ring
  rw [key, le_add_iff_nonneg_right, sub_nonneg, div_le_iff₀ h2pos]
  calc 1 + 2 / s ≤ (2 / s) * (1 + s * Real.log 2) := by
        rw [mul_add, mul_one, div_mul_eq_mul_div, mul_div_assoc,
          mul_div_cancel_left₀ _ hs.ne']
        nlinarith
    _ ≤ 2 / s * 2 ^ s := by gcongr

/-- **The inner integral** for `x ∈ B₁`: `∫_{ℝ^d \ B₁} |x - y|^{-d-s} dy ≤
|B₁| 2^d (1 - |x|)^{-s} / (1 - 2^{-s})`, since `|y - x| ≥ 1 - |x|` there. -/
theorem lintegral_compl_originBall_rpow_le {x : Vec d} (hx : x ∈ originBall d 1) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ y in (originBall d 1)ᶜ, ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + s))) ≤
      volume (ball (0 : Vec d) 1) *
        ENNReal.ofReal (2 ^ d * (1 - euclideanNorm x) ^ (-s) / (1 - (2 : ℝ) ^ (-s))) := by
  have hx1 : euclideanNorm x < 1 := hx
  set δ := 1 - euclideanNorm x with hδ
  have hδ0 : 0 < δ := by linarith
  set S : Set (Vec d) := {z | δ ≤ euclideanNorm z} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_euclideanNorm_fze
  set g : Vec d → ℝ≥0∞ := S.indicator fun z => ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s)))
    with hg
  have hpt : ∀ y ∈ (originBall d 1)ᶜ,
      ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + s))) = g (y - x) := by
    intro y hy
    have hy1 : 1 ≤ euclideanNorm y := not_lt.1 hy
    have htri := euclideanNorm_add_le_fze (y - x) x
    rw [sub_add_cancel] at htri
    have hmem : y - x ∈ S := by
      show δ ≤ euclideanNorm (y - x)
      linarith
    rw [hg, indicator_of_mem hmem, euclideanNorm_sub_comm_fze]
  calc ∫⁻ y in (originBall d 1)ᶜ, ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + s)))
      = ∫⁻ y in (originBall d 1)ᶜ, g (y - x) :=
        setLIntegral_congr_fun
          (measurableSet_lt measurable_euclideanNorm_fze measurable_const).compl hpt
    _ ≤ ∫⁻ y, g (y - x) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, g z := lintegral_sub_right_eq_self g x
    _ = ∫⁻ z in S, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + s))) := lintegral_indicator hSm _
    _ ≤ _ := lintegral_tail_euclideanNorm_rpow_le hδ0 hs

/-- **The split of the Gagliardo integral** for `h` vanishing outside `B₁` (`q > 0`):
`∫∫_{ℝ^d × ℝ^d} |h(x) - h(y)|^q/|x - y|^{d+βq} = ∫∫_{B₁ × B₁} (same)
+ 2 ∫_{B₁} |h(x)|^q ∫_{ℝ^d \ B₁} |x - y|^{-d-βq} dy dx`. -/
theorem lintegral_gagliardo_eq_of_support {β q : ℝ} (hq : 0 < q) {h : Vec d → ℝ}
    (hh : Measurable h) (h0 : ∀ x ∉ originBall d 1, h x = 0) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) =
      (∫⁻ x in originBall d 1, ∫⁻ y in originBall d 1,
          ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))) +
        2 * ∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q) *
          ∫⁻ y in (originBall d 1)ᶜ,
            ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))) := by
  set B := originBall d 1 with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_euclideanNorm_fze measurable_const
  set F : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((hh.comp measurable_fst).sub (hh.comp measurable_snd)).abs.pow_const q).div
      ((measurable_euclideanNorm_fze.comp (measurable_fst.sub measurable_snd)).pow_const _)
  have hFx : ∀ (μ : Measure (Vec d)) [SFinite μ], Measurable fun x => ∫⁻ y, F x y ∂μ :=
    fun μ _ => hFm.lintegral_prod_right'
  -- `F` on `B × Bᶜ` and on `Bᶜ × B`
  have hcross : ∀ x y, y ∉ B → F x y =
      ENNReal.ofReal (|h x| ^ q) *
        ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))) := by
    intro x y hy
    simp only [hF]
    rw [h0 y hy, sub_zero, ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_neg (euclideanNorm_nonneg_fze _), div_eq_mul_inv]
  have hzero : ∀ x y, x ∉ B → y ∉ B → F x y = 0 := by
    intro x y hx hy
    simp only [hF]
    rw [h0 x hx, h0 y hy, sub_zero, abs_zero, Real.zero_rpow hq.ne', zero_div,
      ENNReal.ofReal_zero]
  set T : ℝ≥0∞ := ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) *
    ∫⁻ y in Bᶜ, ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))) with hT
  have h1 : ∫⁻ x in B, ∫⁻ y, F x y =
      (∫⁻ x in B, ∫⁻ y in B, F x y) + T := by
    rw [hT, ← lintegral_add_left (hFx _)]
    refine setLIntegral_congr_fun hBm fun x _ => ?_
    rw [← lintegral_add_compl _ hBm, setLIntegral_congr_fun hBm.compl fun y hy => hcross x y hy,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∫⁻ x in Bᶜ, ∫⁻ y, F x y = T := by
    have hin : ∀ x ∈ Bᶜ, ∫⁻ y, F x y = ∫⁻ y in B, F x y := by
      intro x hx
      rw [← lintegral_add_compl _ hBm,
        setLIntegral_congr_fun hBm.compl fun y hy => hzero x y hx hy, lintegral_zero, add_zero]
    rw [setLIntegral_congr_fun hBm.compl hin,
      lintegral_lintegral_swap (hFm.comp measurable_id).aemeasurable, hT]
    refine setLIntegral_congr_fun hBm fun y hy => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hBm.compl fun x hx => ?_
    show F x y = _
    have hyx : F x y = F y x := by
      simp only [hF]
      rw [abs_sub_comm, euclideanNorm_sub_comm_fze]
    rw [hyx, hcross y x hx]
  rw [← lintegral_add_compl _ hBm, h1, h2, add_assoc, two_mul]

/-- **Step 0 of the zero extension** (D6-frac repair (i), library FILL): for `β > 0`, `q > 1` and
`h` measurable and zero outside `B₁`,
`[h]^q_{W^{β,q}(ℝ^d)} ≤ [h]^q_{W^{β,q}(B₁)} + 2^{d+1} |B₁| (1 - 2^{-βq})^{-1}
∫_{B₁} |h(x)|^q (1 - |x|)^{-βq} dx` (seminorms of (B.2): `fractionalSeminorm`,
`fractionalSeminormOn`; the factor `1 - β ≤ 1` is dropped in the second term). -/
theorem fractionalSeminorm_rpow_le_of_support {β q : ℝ} (hβ : 0 < β) (hq : 1 < q)
    {h : Vec d → ℝ} (hh : Measurable h) (h0 : ∀ x ∉ originBall d 1, h x = 0) :
    fractionalSeminorm β q h ^ q ≤
      fractionalSeminormOn β (ENNReal.ofReal q) (originBall d 1) h ^ q +
        volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 * 2 ^ d / (1 - (2 : ℝ) ^ (-(β * q)))) *
          ∫⁻ x in originBall d 1,
            ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < β * q := by positivity
  set B := originBall d 1 with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_euclideanNorm_fze measurable_const
  set ω := volume (ball (0 : Vec d) 1) with hω
  set c : ℝ := 1 - (2 : ℝ) ^ (-(β * q)) with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold fractionalSeminorm fractionalSeminormOn
  rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le, one_div,
    ENNReal.rpow_inv_rpow hq0.ne', ENNReal.rpow_inv_rpow hq0.ne',
    lintegral_gagliardo_eq_of_support hq0 hh h0, mul_add]
  refine add_le_add le_rfl ?_
  calc ENNReal.ofReal (1 - β) * (2 * ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) *
          ∫⁻ y in Bᶜ, ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))))
      ≤ 1 * (2 * ∫⁻ x in B, ENNReal.ofReal (|h x| ^ q) *
          (ω * ENNReal.ofReal (2 ^ d * (1 - euclideanNorm x) ^ (-(β * q)) / c))) := by
        refine mul_le_mul' ?_ (mul_le_mul' le_rfl (setLIntegral_mono' hBm fun x hx =>
          mul_le_mul' le_rfl (lintegral_compl_originBall_rpow_le hx hs)))
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ω * ENNReal.ofReal (2 * 2 ^ d / c) * ∫⁻ x in B,
          ENNReal.ofReal (|h x| ^ q) * ENNReal.ofReal ((1 - euclideanNorm x) ^ (-(β * q))) := by
        have hωc : ω * ENNReal.ofReal (2 * 2 ^ d / c) ≠ ⊤ :=
          ENNReal.mul_ne_top volume_ball_zero_one_ne_top_fze ENNReal.ofReal_ne_top
        rw [one_mul, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          ← lintegral_const_mul' _ _ hωc]
        refine setLIntegral_congr_fun hBm fun x _ => ?_
        have h1 : 2 ^ d * (1 - euclideanNorm x) ^ (-(β * q)) / c =
            2 ^ d / c * (1 - euclideanNorm x) ^ (-(β * q)) := by ring
        have h2 : 2 * 2 ^ d / c = 2 * (2 ^ d / c) := by ring
        have hd0 : (0 : ℝ) ≤ 2 ^ d / c := by positivity
        rw [h1, h2, ENNReal.ofReal_mul hd0, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]
        ring

end QSH
