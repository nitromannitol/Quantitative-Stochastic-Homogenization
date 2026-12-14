import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseBallMajorants
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Majorant
import QuantitativeStochasticHomogenization.AppD.RemarkD6Fractional

/-!
# Proposition 5.14: white noise is in `W^{-α,∞}_loc(ℝ^d)` in the sense of (B.4)

AKM.txt 12714-12720, (B.4) at 28336, `W_loc` at 30054-30056. Step 2 bounds `W` on tests normed in
`W^{α,1}(ℝ^d)` (`whiteNoise_ballMajorants`); tests in `C_c^∞(B_r)` normed in `W^{α,1}(B_r)` are
extended by zero, not stated in the print (as Remark D.6, card c52): Hardy at `q = 1`, scaling
`x ↦ r x`, each `∂^β v` with `|β| = ⌊α⌋`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The norm (B.4) of `W^{-α,∞}(U)`** of a distribution (AKM.txt 28336): the supremum of the
pairing `W(v)` over `v ∈ C_c^∞(U)` with `‖v‖_{W^{α,1}(U)} ≤ 1`, the norm (B.3) on `U`
(`sobolevNormOn`). -/
def negSobolevInftyNormOn {d : ℕ} (α : ℝ) (U : Set (Vec d)) (W : NoiseSample d) : ℝ≥0∞ :=
  ⨆ v : {v : NoiseTest d // tsupport (v : Vec d → ℝ) ⊆ U ∧ sobolevNormOn α 1 U v ≤ 1},
    ENNReal.ofReal (W v.1)

/-- **`W ∈ W^{-α,∞}_loc(ℝ^d)`** (AKM.txt 30054-30056): `‖W‖_{W^{-α,∞}(B_r)} < ∞` for every
`r > 0`. -/
def IsLocNegSobolevInfty {d : ℕ} (α : ℝ) (W : NoiseSample d) : Prop :=
  ∀ r : ℝ, 0 < r → negSobolevInftyNormOn α (ball 0 r) W ≠ ⊤

/-- **Proposition 5.14, `W ∈ W^{-α,∞}_loc(ℝ^d)` with (5.20) on smooth tests** (AKM.txt
12714-12720): for `α > d/2` there are `C = C(d, α)` and a law `P` of `(W, M)` with `W` white
noise, `M 0 ≤ O₂(C)`, and almost surely: `|W(f)| ≤ M 0` for every smooth `f` supported in `B₁`
with `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1` ((5.20)), and `W ∈ W^{-α,∞}_loc(ℝ^d)` in the sense of (B.4). -/
def WhiteNoiseLocNegSobolev : Prop :=
  ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α),
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧
        ∀ᵐ w ∂P, (∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
            |w.1 f| ≤ w.2 0) ∧ IsLocNegSobolevInfty α w.1

/-! ## The extension by zero at `q = 1` -/

private theorem euclideanNorm_smul_wl (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclideanNorm]

/-- `|√a - √b|² ≤ |a - b|` for `a, b ≥ 0`. -/
private theorem sqrt_sub_sqrt_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ^ (2 : ℝ) ≤ |a - b| := by
  have h1 : |√a - √b| ≤ √a + √b := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (Real.sqrt_nonneg a), abs_of_nonneg (Real.sqrt_nonneg b)])
  have h2 : a - b = (√a - √b) * (√a + √b) := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [Real.rpow_two, sq, h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √b)]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- **The extension by zero from `B₁` at `q = 1`** (Filled gap, Proposition 5.14): for
`σ ∈ (0, 1)`, `h ∈ C_c^∞(B₁)`, `∫∫_{ℝ^d×ℝ^d} |h(x)-h(y)|/|x-y|^{d+σ} ≤ C (‖h‖_{L¹(B₁)} + same
on B₁×B₁)`. Hardy at `q = 1` is `lintegral_hardy_weight_le` at `q = 2`, `β = σ/2` for `√|h|`. -/
theorem lintegral_gagliardo_le_of_test_one (hd : 1 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, IsSpatialTest (originBall d 1) h →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|h x - h y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ)) ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal |h x|) +
          ∫⁻ x in originBall d 1, ∫⁻ y in originBall d 1,
            ENNReal.ofReal (|h x - h y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ))) := by
  obtain ⟨C0, hC0, hH⟩ := lintegral_hardy_weight_le hd (β := σ / 2) (q := 2) (by positivity)
    one_lt_two (by linarith)
  have e : σ / 2 * 2 = σ := by ring
  simp only [e] at hH
  set K : ℝ≥0∞ := volume (ball (0 : Vec d) 1) * ENNReal.ofReal (2 ^ d / (1 - (2 : ℝ) ^ (-σ)))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (volume_ball_ne_top' 0 1) ENNReal.ofReal_ne_top
  refine ⟨1 + 2 * K * C0, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK) hC0⟩, fun h hh => ?_⟩
  have hm : Measurable h := hh.1.continuous.measurable
  have h0 : ∀ x ∉ originBall d 1, h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hh.2.2 hx')
  set B := originBall d 1
  have hBm : MeasurableSet B :=
    measurableSet_lt euclideanNorm_continuous.measurable measurable_const
  set F : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|h x - h y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ)) with hF
  set G := ∫⁻ x in B, ∫⁻ y in B, F x y
  set H := ∫⁻ x in B, ENNReal.ofReal |h x|
  set I := ∫⁻ x in B, ENNReal.ofReal |h x| *
    ENNReal.ofReal ((1 - euclideanNorm x) ^ (-σ)) with hI
  have hsplit := lintegral_gagliardo_eq_of_support (β := σ) one_pos hm h0
  simp only [Real.rpow_one, mul_one] at hsplit
  have hT : ∫⁻ x in B, ENNReal.ofReal |h x| * ∫⁻ y in Bᶜ,
      ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + σ))) ≤ K * I := by
    calc _ ≤ ∫⁻ x in B, ENNReal.ofReal |h x| * (volume (ball (0 : Vec d) 1) *
          ENNReal.ofReal (2 ^ d * (1 - euclideanNorm x) ^ (-σ) / (1 - (2 : ℝ) ^ (-σ)))) :=
          setLIntegral_mono' hBm fun x hx =>
            mul_le_mul' le_rfl (lintegral_compl_originBall_rpow_le hx hσ0)
      _ = K * I := by
          rw [hI, ← lintegral_const_mul' _ _ hK]
          refine setLIntegral_congr_fun hBm fun x _ => ?_
          have hc : (0 : ℝ) ≤ 2 ^ d / (1 - (2 : ℝ) ^ (-σ)) := div_nonneg (by positivity)
            (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
          rw [show 2 ^ d * (1 - euclideanNorm x) ^ (-σ) / (1 - (2 : ℝ) ^ (-σ)) =
            2 ^ d / (1 - (2 : ℝ) ^ (-σ)) * (1 - euclideanNorm x) ^ (-σ) by ring,
            ENNReal.ofReal_mul hc]
          ring
  have hIH : I ≤ C0 * (H + G) := by
    have hsq : ∀ x, ENNReal.ofReal (|Real.sqrt (|h x|)| ^ (2 : ℝ)) = ENNReal.ofReal |h x| :=
      fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (abs_nonneg _)]
    have hfin := lintegral_hardy_weight_ne_top_of_test hh one_pos hσ0.le
    simp only [Real.rpow_one] at hfin
    have hb := hH (fun x => √|h x|) hm.abs.sqrt (by simpa only [hsq] using hfin)
    simp only [hsq] at hb
    refine hb.trans (mul_le_mul' le_rfl (add_le_add le_rfl ?_))
    refine setLIntegral_mono' hBm fun x _ => setLIntegral_mono' hBm fun y _ =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    exact (sqrt_sub_sqrt_sq_le (abs_nonneg _) (abs_nonneg _)).trans (abs_abs_sub_abs_le _ _)
  calc ∫⁻ x, ∫⁻ y, F x y = G + 2 * ∫⁻ x in B, ENNReal.ofReal |h x| * ∫⁻ y in Bᶜ,
        ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + σ))) := hsplit
    _ ≤ G + 2 * (K * (C0 * (H + G))) := by gcongr; exact hT.trans (mul_le_mul' le_rfl hIH)
    _ ≤ (1 + 2 * K * C0) * (H + G) := by
        rw [show (1 + 2 * K * C0) * (H + G) = G + 2 * (K * (C0 * (H + G))) + H by ring]
        exact le_self_add

/-! ## The scaling `x ↦ r x` -/

private theorem mem_originBall_iff_smul {r : ℝ} (hr : 0 < r) (x : Vec d) :
    x ∈ originBall d 1 ↔ r • x ∈ ball (0 : Vec d) r := by
  change euclideanNorm x < 1 ↔ euclideanNorm (r • x - 0) < r
  rw [sub_zero, euclideanNorm_smul_wl, abs_of_pos hr, mul_lt_iff_lt_one_right hr]

private theorem setLIntegral_comp_smul_wl (φ : Vec d → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    {S T : Set (Vec d)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ x, x ∈ S ↔ r • x ∈ T) :
    ∫⁻ x in S, φ (r • x) = ENNReal.ofReal (r⁻¹ ^ d) * ∫⁻ y in T, φ y := by
  have h := lintegral_comp_inv_smul (T.indicator φ) (inv_pos.2 hr)
  rw [inv_inv] at h
  rw [← lintegral_indicator hS, ← lintegral_indicator hT, ← h]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem ((hST x).1 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hST x).2 h))]

/-- **The extension by zero from `B_r` at `q = 1`** (Filled gap, Proposition 5.14): for
`σ ∈ (0, 1)`, `g ∈ C_c^∞(B_r)`:
`[g]_{W^{σ,1}(ℝ^d)} ≤ C(d, σ, r) (‖g‖_{L¹(B_r)} + [g]_{W^{σ,1}(B_r)})`, from `g(r ·)`. -/
theorem fractionalSeminorm_le_of_test_ball {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 < r) :
    ∃ Z : ℝ≥0∞, Z ≠ ⊤ ∧ ∀ g : Vec d → ℝ, IsSpatialTest (ball 0 r) g →
      fractionalSeminorm σ 1 g ≤ Z * (eLpNorm g 1 (volume.restrict (ball 0 r)) +
        fractionalSeminormOn σ (ENNReal.ofReal 1) (ball 0 r) g) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ENNReal.zero_ne_top, fun g _ => ?_⟩
    have h0 : ∀ x y : Vec 0, |g x - g y| ^ (1 : ℝ) = 0 := fun x y => by
      rw [Subsingleton.elim x y, sub_self, abs_zero, Real.zero_rpow one_ne_zero]
    simp [fractionalSeminorm, h0]
  obtain ⟨C, hC, hb⟩ := lintegral_gagliardo_le_of_test_one hd hσ0 hσ1
  set s := ENNReal.ofReal (r⁻¹ ^ d)
  set c := ENNReal.ofReal (r ^ ((d : ℝ) + σ))
  have hk : (c * s * s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  refine ⟨C * ((c * s * s)⁻¹ * s + 1), ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩), fun g hg => ?_⟩
  set F : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|g x - g y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ)) with hF
  set h : Vec d → ℝ := fun x => g (r • x) with hh
  have hht : IsSpatialTest (originBall d 1) h := by
    refine ⟨hg.1.comp (contDiff_const_smul r), hg.2.1.comp_smul hr.ne', fun x hx => ?_⟩
    have hsub : tsupport h ⊆ (fun x => r • x) ⁻¹' tsupport g :=
      closure_minimal (fun y hy => subset_tsupport g hy)
        (isClosed_tsupport g |>.preimage (continuous_const_smul r))
    exact (mem_originBall_iff_smul hr x).2 (hg.2.2 (hsub hx))
  have hFh : ∀ x y, ENNReal.ofReal (|h x - h y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ)) =
      c * F (r • x) (r • y) := fun x y => by
    show ENNReal.ofReal (|g (r • x) - g (r • y)| / euclideanNorm (x - y) ^ ((d : ℝ) + σ)) =
      c * ENNReal.ofReal (|g (r • x) - g (r • y)| / euclideanNorm (r • x - r • y) ^ ((d : ℝ) + σ))
    have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
    rw [← smul_sub, euclideanNorm_smul_wl, abs_of_pos hr, Real.mul_rpow hr.le hn,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_comm (r ^ _), ← div_div, div_right_comm, div_mul_cancel₀ _ (by positivity)]
  have hsc : ∀ S T : Set (Vec d), MeasurableSet S → MeasurableSet T →
      (∀ x, x ∈ S ↔ r • x ∈ T) → ∫⁻ x in S, ∫⁻ y in S,
        ENNReal.ofReal (|h x - h y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ)) =
      c * s * s * ∫⁻ x in T, ∫⁻ y in T, F x y := fun S T hS hT hST => by
    have hx : ∀ x, ∫⁻ y in S, ENNReal.ofReal (|h x - h y| / euclideanNorm (x - y) ^ ((d : ℝ) + σ))
        = c * (s * ∫⁻ y in T, F (r • x) y) := fun x => by
      simp_rw [hFh]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_comp_smul_wl (F (r • x)) hr hS hT hST]
    simp_rw [hx]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_comp_smul_wl (fun x => ∫⁻ y in T, F x y) hr hS hT hST]
    ring
  have hB1 : MeasurableSet (originBall d 1) :=
    measurableSet_lt euclideanNorm_continuous.measurable measurable_const
  have hBr : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball 0 r
  have hR := hsc univ univ MeasurableSet.univ MeasurableSet.univ fun _ => Iff.rfl
  simp only [Measure.restrict_univ] at hR
  have hB := hsc _ _ hB1 hBr (mem_originBall_iff_smul hr)
  have hL := setLIntegral_comp_smul_wl (fun x => ENNReal.ofReal |g x|) hr hB1 hBr
    (mem_originBall_iff_smul hr)
  have key := hb h hht
  rw [hR, hB, hL] at key
  set Gr := ∫⁻ x in ball 0 r, ∫⁻ y in ball 0 r, F x y
  set Hr := ∫⁻ x in ball 0 r, ENNReal.ofReal |g x|
  have hreal : ∫⁻ x, ∫⁻ y, F x y ≤ C * ((c * s * s)⁻¹ * s * Hr + Gr) := by
    have hcs : c * s * s ≠ 0 := by positivity
    calc ∫⁻ x, ∫⁻ y, F x y = (c * s * s)⁻¹ * (c * s * s * ∫⁻ x, ∫⁻ y, F x y) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcs (by finiteness), one_mul]
      _ ≤ (c * s * s)⁻¹ * (C * (s * Hr + c * s * s * Gr)) := mul_le_mul' le_rfl key
      _ = C * ((c * s * s)⁻¹ * s * Hr + ((c * s * s)⁻¹ * (c * s * s)) * Gr) := by ring
      _ = C * ((c * s * s)⁻¹ * s * Hr + Gr) := by
          rw [ENNReal.inv_mul_cancel hcs (by finiteness), one_mul]
  have hsn : fractionalSeminorm σ 1 g = ENNReal.ofReal (1 - σ) * ∫⁻ x, ∫⁻ y, F x y := by
    simp only [fractionalSeminorm, Real.rpow_one, mul_one, div_one, ENNReal.rpow_one, hF]
  have hsB : fractionalSeminormOn σ (ENNReal.ofReal 1) (ball 0 r) g =
      ENNReal.ofReal (1 - σ) * Gr := by
    simp only [fractionalSeminormOn, ENNReal.ofReal_one, ENNReal.one_ne_top, ite_false,
      ENNReal.toReal_one, Real.rpow_one, mul_one, div_one, ENNReal.rpow_one]
    rfl
  have hL1 : eLpNorm g 1 (volume.restrict (ball 0 r)) = Hr := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [Real.enorm_eq_ofReal_abs]
    rfl
    exact hg.1.continuous.aestronglyMeasurable
  have h1σ : ENNReal.ofReal (1 - σ) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  rw [hsn, hsB, hL1]
  set k := (c * s * s)⁻¹ * s
  set a := ENNReal.ofReal (1 - σ)
  calc a * ∫⁻ x, ∫⁻ y, F x y ≤ C * (a * (k * Hr) + a * Gr) :=
        (mul_le_mul' le_rfl hreal).trans_eq (by ring)
    _ ≤ C * (1 * (k * Hr) + a * Gr) := by gcongr
    _ ≤ C * (1 * (k * Hr) + a * Gr + (k * (a * Gr) + Hr)) := mul_le_mul' le_rfl le_self_add
    _ = C * (k + 1) * (Hr + a * Gr) := by ring

/-! ## The test norms on `B_r` and on `ℝ^d` -/

/-- A derivative of order `j ≤ ⌊α⌋` in (B.3): `‖∂_l g‖_{L^1(U)} ≤ ‖g‖_{W^{α,1}(U)}`. -/
private theorem eLpNorm_foldr_le_sobolevNormOn_wl (α : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ)
    (l : List (Fin d)) (hl : l.length ≤ ⌊α⌋₊) :
    eLpNorm (l.foldr coordinateDerivative g) 1 (volume.restrict U) ≤ sobolevNormOn α 1 U g := by
  obtain ⟨j, u, hj, rfl⟩ : ∃ j, ∃ u : Fin j → Fin d, j ≤ ⌊α⌋₊ ∧ List.ofFn u = l :=
    ⟨_, l.get, hl, List.ofFn_get l⟩
  unfold sobolevNormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal 1) (volume.restrict U))
    (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  rw [ENNReal.ofReal_one]
  exact Finset.single_le_sum (f := fun w : Fin _ → Fin d =>
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) 1 (volume.restrict U))
    (fun _ _ => bot_le) (Finset.mem_univ u)

/-- The seminorm term of (B.3) for a list `l` of length `⌊α⌋`, `α ∉ ℕ`. -/
private theorem fractionalSeminormOn_foldr_le_wl {α : ℝ} (hαn : α ≠ (⌊α⌋₊ : ℝ))
    (U : Set (Vec d)) (g : Vec d → ℝ) (l : List (Fin d)) (hl : l.length = ⌊α⌋₊) :
    fractionalSeminormOn (α - ⌊α⌋₊) (ENNReal.ofReal 1) U (l.foldr coordinateDerivative g) ≤
      sobolevNormOn α 1 U g := by
  obtain ⟨j, u, hj, rfl⟩ : ∃ j, ∃ u : Fin j → Fin d, j = ⌊α⌋₊ ∧ List.ofFn u = l :=
    ⟨_, l.get, hl, List.ofFn_get l⟩
  subst hj
  exact fractionalSeminormOn_le_sobolevNormOn hαn 1 U g u

/-- **`‖v‖_{W^{α,1}(ℝ^d)} ≤ C(d, α, r) ‖v‖_{W^{α,1}(B_r)}` for `v ∈ C_c^∞(B_r)`** (Filled gap,
Proposition 5.14): each `∂^β v`, `|β| = ⌊α⌋`, by `fractionalSeminorm_le_of_test_ball`. -/
theorem smoothSobolevOneNorm_le_sobolevNormOn (α : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : NoiseTest d, tsupport (v : Vec d → ℝ) ⊆ ball 0 r →
      smoothSobolevOneNorm α v ≤ C * sobolevNormOn α 1 (ball 0 r) v := by
  set m := ⌊(α : ℝ)⌋₊ with hm
  set σ := (α : ℝ) - m with hσ
  obtain ⟨Z, hZt, hZb⟩ : ∃ Z : ℝ≥0∞, Z ≠ ⊤ ∧ ∀ g : Vec d → ℝ, IsSpatialTest (ball 0 r) g →
      σ ≠ 0 → fractionalSeminorm σ 1 g ≤ Z * (eLpNorm g 1 (volume.restrict (ball 0 r)) +
        fractionalSeminormOn σ (ENNReal.ofReal 1) (ball 0 r) g) := by
    by_cases h0 : σ = 0
    · exact ⟨0, ENNReal.zero_ne_top, fun g _ h => absurd h0 h⟩
    have hσ0 : 0 < σ := lt_of_le_of_ne (sub_nonneg.2 (Nat.floor_le α.2)) (Ne.symm h0)
    have hσ1 : σ < 1 := by linarith [Nat.lt_floor_add_one (α : ℝ)]
    exact (fractionalSeminorm_le_of_test_ball hσ0 hσ1 hr).imp fun Z h =>
      ⟨h.1, fun g hg _ => h.2 g hg⟩
  set n : ℝ≥0∞ := (Fintype.card (Fin d → Fin (m + 1)) : ℝ≥0∞)
  refine ⟨n + n * (Z * 2), by finiteness, fun v hv => ?_⟩
  set N := sobolevNormOn α 1 (ball 0 r) v
  set l : (Fin d → Fin (m + 1)) → List (Fin d) := fun w =>
    (List.finRange d).flatMap fun j => List.replicate (w j).val j with hl
  have hlen : ∀ w, (l w).length = ∑ j, (w j).val := fun w => by
    rw [hl, List.length_flatMap, Fin.sum_univ_def]
    simp
  have hder : ∀ w, multiIndexDerivative w (v : Vec d → ℝ) =
      (l w).foldr coordinateDerivative (v : Vec d → ℝ) := fun w => rfl
  have htest : ∀ w, IsSpatialTest (ball 0 r) (multiIndexDerivative w (v : Vec d → ℝ)) :=
    fun w => ⟨foldr_coordinateDerivative_contDiff v.contDiff (l w),
      hasCompactSupport_foldr_coordinateDerivative v.hasCompactSupport (l w),
      (tsupport_foldr_coordinateDerivative_subset _ (l w)).trans hv⟩
  have hL : ∀ w, (∑ j, (w j).val) ≤ m →
      eLpNorm (multiIndexDerivative w (v : Vec d → ℝ)) 1 volume ≤ N := fun w hw => by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := ball 0 r)
      (htest w).1.continuous.aestronglyMeasurable (subset_tsupport _ |>.trans (htest w).2.2), hder]
    exact eLpNorm_foldr_le_sobolevNormOn_wl _ _ _ _ (by rw [hlen]; exact hw)
  have hS : ∀ w, (∑ j, (w j).val) = m → σ ≠ 0 →
      fractionalSeminorm σ 1 (multiIndexDerivative w (v : Vec d → ℝ)) ≤ Z * 2 * N :=
    fun w hw h0 => by
    have hαn : (α : ℝ) ≠ (m : ℝ) := fun h => h0 (by rw [hσ, h, sub_self])
    refine (hZb _ (htest w) h0).trans ?_
    rw [mul_assoc, two_mul]
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · rw [hder]
      exact eLpNorm_foldr_le_sobolevNormOn_wl _ _ _ _ (by rw [hlen, hw])
    · rw [hder]
      exact fractionalSeminormOn_foldr_le_wl hαn _ _ _ (by rw [hlen, hw])
  simp only [smoothSobolevOneNorm]
  rw [add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ _w : Fin d → Fin (m + 1), N :=
          Finset.sum_le_sum fun w _ => by split_ifs with h; exacts [hL w h, bot_le]
      _ = n * N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · split_ifs with h0
    · exact bot_le
    calc _ ≤ ∑ _w : Fin d → Fin (m + 1), Z * 2 * N :=
          Finset.sum_le_sum fun w _ => by split_ifs with h; exacts [hS w h h0, bot_le]
      _ = n * (Z * 2) * N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

/-! ## Proposition 5.14 -/

/-- **`W ∈ W^{-α,∞}_loc(ℝ^d)` from the ball majorants**: if `|W(f)| ≤ M_R` for every smooth `f`
supported in `B_{R+1}` with `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1`, then `‖W‖_{W^{-α,∞}(B_r)} ≤ C_r M_R < ∞`
for `r ≤ R`, by `smoothSobolevOneNorm_le_sobolevNormOn` and homogeneity. -/
theorem isLocNegSobolevInfty_of_ballBounds {α : ℝ≥0} {W : NoiseSample d} {M : ℕ → ℝ}
    (hM : ∀ (R : ℕ) (f : NoiseTest d), tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm α f ≤ 1 → |W f| ≤ M R) :
    IsLocNegSobolevInfty α W := by
  intro r hr
  obtain ⟨C, hC, hb⟩ := smoothSobolevOneNorm_le_sobolevNormOn (d := d) α hr
  obtain ⟨R, hR⟩ := exists_nat_ge r
  set c : ℝ := C.toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  have hCc : C ≤ ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal hC).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c * M R)) (iSup_le fun v => ?_)
  obtain ⟨v, hvs, hvn⟩ := v
  have hn : smoothSobolevOneNorm α (c⁻¹ • v) ≤ 1 := by
    rw [smoothSobolevOneNorm_smul, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hc0)]
    calc _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := mul_le_mul' le_rfl ((hb v hvs).trans
          (((mul_le_mul' le_rfl hvn).trans_eq (mul_one C)).trans hCc))
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one]
  have hsupp : tsupport ((c⁻¹ • v : NoiseTest d) : Vec d → ℝ) ⊆ ball 0 (R + 1) :=
    (tsupport_smul_subset_right (fun _ => c⁻¹) (v : Vec d → ℝ)).trans (hvs.trans fun x
      (hx : euclideanNorm (x - 0) < r) => show euclideanNorm (x - 0) < (R : ℝ) + 1 by linarith)
  have h1 := hM R _ hsupp hn
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc0)] at h1
  refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
  calc |W v| = c * (c⁻¹ * |W v|) := by field_simp
    _ ≤ c * M R := mul_le_mul_of_nonneg_left h1 hc0.le

/-- **Proposition 5.14: `W ∈ W^{-α,∞}_loc(ℝ^d)`, with (5.20)** (AKM.txt 12714-12720, (B.4) at
28336, `W_loc` at 30054-30056). Filled gap (Proposition 5.14, W^{-α,∞}_loc in the sense of (B.4):
the zero extension of tests from `B_r` (fractional Hardy inequality, σ < 1, q = 1), not stated in
the print; as Remark D.6, card c52). `d ≥ 1`: `whiteNoise_ballMajorants`; `d = 0`:
`smoothUnitBallSobolevMajorant_zero` (every test of `ℝ⁰` is supported in `B₁`). -/
theorem whiteNoiseLocNegSobolev : WhiteNoiseLocNegSobolev := by
  intro d α hα
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨C, hC, P, hlaw, hos, hae⟩ := smoothUnitBallSobolevMajorant_zero α hα
    set Φ : NoiseSample 0 × ℝ → NoiseSample 0 × (ℕ → ℝ) := fun w => (w.1, fun _ => w.2)
    have hΦm : Measurable Φ := measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
    have hrange : MeasurableSet (range Φ) := by
      have : range Φ = ⋂ n : ℕ, {w | w.2 n = w.2 0} := Set.ext fun w =>
        ⟨fun ⟨u, hu⟩ => hu ▸ mem_iInter.2 fun n => rfl, fun hw =>
          ⟨(w.1, w.2 0), Prod.ext rfl (funext fun n => (mem_iInter.1 hw n).symm)⟩⟩
      exact this ▸ MeasurableSet.iInter fun n => measurableSet_eq_fun
        ((measurable_pi_apply n).comp measurable_snd) ((measurable_pi_apply 0).comp measurable_snd)
    have hΦ : MeasurableEmbedding Φ := MeasurableEmbedding.of_measurable_inverse hΦm hrange
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) fun w => rfl
    have hα0 : 0 ≤ α := (by positivity : 0 ≤ ((0 : ℕ) : ℝ) / 2).trans hα.le
    have hball : ∀ s : Set (Vec 0), s ⊆ ball 0 1 := fun s x _ => by
      simp [ball, euclideanNorm, euclideanSq, dot]
    refine ⟨C, hC, P.map Φ, by rw [Measure.map_map measurable_fst hΦm]; exact hlaw,
      OsBound.map_of_comp hΦm ((measurable_pi_apply 0).comp measurable_snd) hos, ?_⟩
    rw [hΦ.ae_map_iff]
    filter_upwards [hae] with w hw
    exact ⟨hw, isLocNegSobolevInfty_of_ballBounds (α := ⟨α, hα0⟩) (M := fun _ => w.2)
      fun R f _ hfn => hw f (hball _) hfn⟩
  · obtain ⟨C, hC, P, hlaw, hos, hae⟩ := whiteNoise_ballMajorants hd α hα
    refine ⟨C, hC, P, hlaw, hos, ?_⟩
    filter_upwards [hae] with w hw
    exact ⟨fun f hf hfn => hw 0 f (by simpa using hf) hfn,
      isLocNegSobolevInfty_of_ballBounds (α := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩)
        (M := w.2) hw⟩

end QSH.WhiteNoise
