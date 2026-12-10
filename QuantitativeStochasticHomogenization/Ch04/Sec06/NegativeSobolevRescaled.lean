import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorAt
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# (4.149): the rescaled form of (4.126) used in Proposition 4.27

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, (4.149) (AKM 11699-11706): "We will use the following rescaled version
of (4.126): for every `L ⩾ 1` and `f ∈ H²₀(B_L)`, `|∫ f ∇φ_e| ⩽ O_s(C L³) ‖f‖_{H²(B_L)}`."

The rescaling (`negativeSobolevCorrectorRescaled_holds`), from (4.126) in the form
`negativeSobolevCorrectorAt_holds` at `ε = 1/(3L)`:

* change of variables `x = ε⁻¹ y`: `∫ f ∂_j φ_e = ε^{-d} |B₁| ⨍_{B₁} g (∂_j φ_e)(ε⁻¹ ·)` with
  `g = f(ε⁻¹ ·)`, supported in `B_{1/3}` (`abs_integral_le_rescaled`);
* duality: `|⨍_{B₁} g F| ≤ ‖F‖_{H^{-m}(B₁)} ‖g‖_{H^m(B₁)}` (the definition (0.29) tested with
  `g / τ`, `τ > ‖g‖`);
* scaling of the normalized norm (0.26): `‖g‖_{H^m(B₁)} ≤ 3^m L^m ‖f‖_{H^m(B_L)}`
  (`integerSobolevTestNorm_rescale_le`);
* `|e| ≤ 1` from `|e/2| < 1`: the data whose corrector in the direction `e` is twice the
  corrector in the direction `e/2` (`HomogenizationData.doubleHalf`), with the same homogenized
  matrix.

The fills are marked in the docstrings.
-/

open MeasureTheory Filter Set
open scoped Topology Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Derivatives of `y ↦ k f(c y)` -/

theorem contDiff_coordinateDerivative_of_top {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem contDiff_foldr_coordinateDerivative (l : List (Fin d)) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (l.foldr coordinateDerivative f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact contDiff_coordinateDerivative_of_top ih i

theorem coordinateDerivative_const_mul_comp_smul {F : Vec d → ℝ} (hF : Differentiable ℝ F)
    (k c : ℝ) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (fun y => k * F (c • y)) y =
      k * c * coordinateDerivative i F (c • y) := by
  have h1 : HasFDerivAt (fun y : Vec d => c • y) (c • ContinuousLinearMap.id ℝ (Vec d)) y :=
    (hasFDerivAt_id y).const_smul c
  have h2 : HasFDerivAt (fun y => k * F (c • y))
      (k • (fderiv ℝ F (c • y)).comp (c • ContinuousLinearMap.id ℝ (Vec d))) y :=
    ((hF (c • y)).hasFDerivAt.comp y h1).const_mul k
  unfold coordinateDerivative
  rw [h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

theorem foldr_coordinateDerivative_const_mul_comp_smul (l : List (Fin d)) {h : Vec d → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (k c : ℝ) :
    l.foldr coordinateDerivative (fun y => k * h (c • y)) =
      fun y => k * c ^ l.length * l.foldr coordinateDerivative h (c • y) := by
  induction l with
  | nil =>
    funext y
    simp
  | cons i l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    funext y
    rw [coordinateDerivative_const_mul_comp_smul
      ((contDiff_foldr_coordinateDerivative l hh).differentiable (by simp)), pow_succ]
    ring

theorem length_multiIndexList {m : ℕ} (β : Fin d → Fin (m + 1)) :
    ((List.finRange d).flatMap fun j => List.replicate (β j).val j).length =
      ∑ j : Fin d, (β j).val := by
  rw [List.length_flatMap, Fin.sum_univ_def]
  simp

theorem multiIndexDerivative_const_mul_comp_smul {m : ℕ} (β : Fin d → Fin (m + 1))
    {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (k c : ℝ) :
    multiIndexDerivative β (fun y => k * h (c • y)) =
      fun y => k * c ^ (∑ j : Fin d, (β j).val) * multiIndexDerivative β h (c • y) := by
  unfold multiIndexDerivative
  rw [foldr_coordinateDerivative_const_mul_comp_smul _ hh, length_multiIndexList]

theorem tsupport_foldr_coordinateDerivative_subset_rescaled (l : List (Fin d)) (f : Vec d → ℝ) :
    tsupport (l.foldr coordinateDerivative f) ⊆ tsupport f := by
  induction l with
  | nil => exact subset_rfl
  | cons i l ih =>
    simp only [List.foldr_cons]
    exact (tsupport_fderiv_apply_subset ℝ (unitVector i)).trans ih

theorem multiIndexDerivative_eq_zero_of_notMem {m : ℕ} (β : Fin d → Fin (m + 1))
    {f : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport f) : multiIndexDerivative β f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h =>
    hx (tsupport_foldr_coordinateDerivative_subset_rescaled _ f h)

/-! ## Balls -/

theorem euclideanSq_smul_rescaled (c : ℝ) (x : Vec d) :
    euclideanSq (c • x) = c ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euclideanNorm_smul_rescaled (c : ℝ) (x : Vec d) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  unfold euclideanNorm
  rw [euclideanSq_smul_rescaled, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem originBall_eq_smul_rescaled {L : ℝ} (hL : 0 < L) :
    originBall d L = L • originBall d 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  simp only [originBall, Set.mem_ofPred_eq]
  rw [euclideanNorm_smul_rescaled, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL, mul_one]

theorem volumeReal_originBall_rescaled {L : ℝ} (hL : 0 < L) :
    volume.real (originBall d L) = L ^ d * volume.real (originBall d 1) := by
  have h := Measure.addHaar_smul (volume : Measure (Vec d)) L (originBall d 1)
  rw [← originBall_eq_smul_rescaled hL, Module.finrank_fin_fun ℝ, abs_of_pos (pow_pos hL d)] at h
  simp only [measureReal_def, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hL d).le]

theorem originBall_eq_ball_rescaled (R : ℝ) : originBall d R = ball (0 : Vec d) R := by
  ext x
  simp [originBall, ball]

theorem volumeReal_originBall_one_pos [NeZero d] : 0 < volume.real (originBall d 1) := by
  have hopen : IsOpen (originBall d 1) := by
    unfold originBall euclideanNorm euclideanSq dot
    exact isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : Vec d) ∈ originBall d 1 := by
    simp [originBall, euclideanNorm, euclideanSq, dot]
  have hpos := hopen.measure_pos volume ⟨0, h0⟩
  have hfin : volume (originBall d 1) < ⊤ := by
    rw [originBall_eq_ball_rescaled]
    exact measure_ball_zero_lt_top 1
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

/-! ## Scaling of the normalized `H^m` norm (0.26) -/

/-- The scaling of one term of (0.26), as an inequality between real numbers: with
`V₁ = |B₁|`, `|B_L| = L^d V₁`, `c = 3L`, `I = ∫ u²`, `b ≤ m`. -/
theorem rescale_term_le {V₁ L k I : ℝ} {b m : ℕ} (hd : 0 < d) (hV : 0 < V₁) (hL : 1 ≤ L)
    (hk : 0 ≤ k) (hI : 0 ≤ I) (hb : b ≤ m) :
    V₁ ^ (((b : ℝ) - m) / d) *
        Real.sqrt (V₁⁻¹ * ((k * (3 * L) ^ b) ^ 2 * (|(3 * L) ^ d|⁻¹ * I))) ≤
      k * 3 ^ m * L ^ m *
        ((L ^ d * V₁) ^ (((b : ℝ) - m) / d) * Real.sqrt ((L ^ d * V₁)⁻¹ * I)) := by
  have hL0 : 0 < L := by linarith
  have hc : 0 < 3 * L := by linarith
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hLb : L ^ b ≠ 0 := (pow_pos hL0 b).ne'
  have hLm : L ^ m ≠ 0 := (pow_pos hL0 m).ne'
  set e : ℝ := ((b : ℝ) - m) / d with he
  have hde : (d : ℝ) * e = (b : ℝ) - m := by
    rw [he]
    field_simp
  have hLe : (L ^ d * V₁) ^ e = L ^ b / L ^ m * V₁ ^ e := by
    rw [Real.mul_rpow (pow_pos hL0 d).le hV.le, ← Real.rpow_natCast L d,
      ← Real.rpow_mul hL0.le, hde, Real.rpow_sub hL0, Real.rpow_natCast, Real.rpow_natCast]
  have hV1 : V₁ ^ e = (L ^ d * V₁) ^ e * (L ^ m / L ^ b) := by
    rw [hLe]
    field_simp
  have hsq : Real.sqrt (V₁⁻¹ * ((k * (3 * L) ^ b) ^ 2 * (|(3 * L) ^ d|⁻¹ * I))) =
      k * (3 * L) ^ b * Real.sqrt (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I) := by
    rw [abs_of_pos (pow_pos hc d),
      show V₁⁻¹ * ((k * (3 * L) ^ b) ^ 2 * (((3 * L) ^ d)⁻¹ * I)) =
        (k * (3 * L) ^ b) ^ 2 * (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hk (pow_pos hc b).le)]
  have hmono : Real.sqrt (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I) ≤ Real.sqrt ((L ^ d * V₁)⁻¹ * I) := by
    apply Real.sqrt_le_sqrt
    have h1 : ((3 * L) ^ d)⁻¹ ≤ (L ^ d)⁻¹ :=
      inv_anti₀ (pow_pos hL0 d) (pow_le_pow_left₀ hL0.le (by linarith) d)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hV.le)) hI
    rw [mul_inv]
    linarith
  have hX : 0 ≤ (L ^ d * V₁) ^ e := Real.rpow_nonneg (mul_nonneg (pow_pos hL0 d).le hV.le) _
  have h3 : (3 : ℝ) ^ b ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hb
  have hdiv : L ^ m / L ^ b * L ^ b = L ^ m := div_mul_cancel₀ (L ^ m) hLb
  have h4 : (3 : ℝ) ^ b * Real.sqrt (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I) ≤
      3 ^ m * Real.sqrt ((L ^ d * V₁)⁻¹ * I) :=
    mul_le_mul h3 hmono (Real.sqrt_nonneg _) (by positivity)
  rw [hsq, hV1]
  calc (L ^ d * V₁) ^ e * (L ^ m / L ^ b) *
        (k * (3 * L) ^ b * Real.sqrt (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I))
      = k * (L ^ d * V₁) ^ e * ((3 : ℝ) ^ b * Real.sqrt (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I)) *
          (L ^ m / L ^ b * L ^ b) := by
        rw [mul_pow]
        ring
    _ = k * (L ^ d * V₁) ^ e * ((3 : ℝ) ^ b * Real.sqrt (V₁⁻¹ * ((3 * L) ^ d)⁻¹ * I)) *
          L ^ m := by rw [hdiv]
    _ ≤ k * (L ^ d * V₁) ^ e * (3 ^ m * Real.sqrt ((L ^ d * V₁)⁻¹ * I)) * L ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (mul_nonneg hk hX))
          (pow_pos hL0 m).le
    _ = _ := by ring

theorem scalarRms_comp_smul_eq {L K : ℝ} (hL : 1 ≤ L) {u f : Vec d → ℝ}
    (hf : tsupport f ⊆ originBall d L) (hu : ∀ x, x ∉ tsupport f → u x = 0) :
    scalarRms volume (originBall d 1) (fun y => K * u ((3 * L) • y)) =
      Real.sqrt ((volume.real (originBall d 1))⁻¹ *
        (K ^ 2 * (|(3 * L) ^ d|⁻¹ * ∫ x, u x ^ 2))) := by
  have hc : (0 : ℝ) < 3 * L := by linarith
  simp only [scalarRms]
  congr 1
  rw [setAverage_eq, smul_eq_mul]
  congr 1
  have hzero : ∀ y, y ∉ originBall d 1 → (K * u ((3 * L) • y)) ^ 2 = 0 := fun y hy => by
    have hy' : 1 ≤ euclideanNorm y := not_lt.mp hy
    have hnot : (3 * L) • y ∉ tsupport f := fun h => by
      have h1 : euclideanNorm ((3 * L) • y) < L := hf h
      rw [euclideanNorm_smul_rescaled, abs_of_pos hc] at h1
      nlinarith [mul_le_mul_of_nonneg_left hy' hc.le]
    rw [hu _ hnot]
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have e1 : (fun y => (K * u ((3 * L) • y)) ^ 2) = fun y => K ^ 2 * u ((3 * L) • y) ^ 2 := by
    funext y
    ring
  rw [e1, integral_const_mul]
  congr 1
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Vec d)))
    (fun x => u x ^ 2) (3 * L)
  rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at h
  rw [h]
  try rw [abs_inv]

theorem scalarRms_originBall_eq {L : ℝ} {u f : Vec d → ℝ} (hf : tsupport f ⊆ originBall d L)
    (hu : ∀ x, x ∉ tsupport f → u x = 0) :
    scalarRms volume (originBall d L) u =
      Real.sqrt ((volume.real (originBall d L))⁻¹ * ∫ x, u x ^ 2) := by
  simp only [scalarRms]
  rw [setAverage_eq, smul_eq_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hu x fun h => hx (hf h)]
    ring]

/-- **Scaling of the normalized norm (0.26)** (fill): for `f` supported in `B_L`, `L ≥ 1` and
`k ≥ 0`, `‖k f(3L ·)‖_{H^m(B₁)} ≤ k 3^m L^m ‖f‖_{H^m(B_L)}`. -/
theorem integerSobolevTestNorm_rescale_le [NeZero d] {m : ℕ} {L k : ℝ} (hL : 1 ≤ L)
    (hk : 0 ≤ k) {f : Vec d → ℝ} (hf : IsSpatialTest (originBall d L) f) :
    integerSobolevTestNorm m (originBall d 1) (fun y => k * f ((3 * L) • y)) ≤
      k * 3 ^ m * L ^ m * integerSobolevTestNorm m (originBall d L) f := by
  have hL0 : 0 < L := by linarith
  have hd : 0 < d := Nat.pos_of_neZero d
  have hV := volumeReal_originBall_one_pos (d := d)
  unfold integerSobolevTestNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  split_ifs with hβ
  · rw [multiIndexDerivative_const_mul_comp_smul β hf.1 k (3 * L)]
    have hu : ∀ x, x ∉ tsupport f → multiIndexDerivative β f x = 0 := fun x hx =>
      multiIndexDerivative_eq_zero_of_notMem β hx
    rw [scalarRms_comp_smul_eq hL hf.2.2 hu, scalarRms_originBall_eq hf.2.2 hu]
    simp only [← measureReal_def]
    rw [volumeReal_originBall_rescaled hL0]
    exact rescale_term_le hd hV hL hk (integral_nonneg fun x => sq_nonneg _) hβ
  · rw [mul_zero]

theorem integerSobolevTestNorm_nonneg' {m : ℕ} (U : Set (Vec d)) (ψ : Vec d → ℝ) :
    0 ≤ integerSobolevTestNorm m U ψ := by
  unfold integerSobolevTestNorm
  refine Finset.sum_nonneg fun β _ => ?_
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.sqrt_nonneg _)
  · exact le_rfl

/-! ## Change of variables and duality -/

theorem isSpatialTest_rescale {L : ℝ} (hL : 1 ≤ L) (k : ℝ) {f : Vec d → ℝ}
    (hf : IsSpatialTest (originBall d L) f) :
    IsSpatialTest (originBall d 1) (fun y => k * f ((3 * L) • y)) := by
  have hc : (0 : ℝ) < 3 * L := by linarith
  refine ⟨contDiff_const.mul (hf.1.comp (contDiff_id.const_smul (3 * L))),
    (hf.2.1.comp_smul hc.ne').mul_left, fun y hy => ?_⟩
  have h1 : y ∈ (fun y : Vec d => (3 * L) • y) ⁻¹' tsupport f :=
    tsupport_comp_subset_preimage f (continuous_const_smul (3 * L))
      (tsupport_mul_subset_right (f := fun _ : Vec d => k) (g := fun y => f ((3 * L) • y)) hy)
  have h2 : euclideanNorm ((3 * L) • y) < L := hf.2.2 h1
  rw [euclideanNorm_smul_rescaled, abs_of_pos hc] at h2
  show euclideanNorm y < 1
  by_contra hy1
  have hy1' : 1 ≤ euclideanNorm y := not_lt.mp hy1
  nlinarith [mul_le_mul_of_nonneg_left hy1' hc.le]

/-- **The rescaled duality** (fills: change of variables `x = 3L y` and the duality (0.29) tested
with `f(3L ·)/τ`, `τ > 3^m L^m ‖f‖_{H^m(B_L)}`): if `‖G(3L ·)‖_{H^{-m}(B₁)} ≤ Z`, then
`|∫ f G| ≤ (3L)^d |B₁| 3^m L^m Z ‖f‖_{H^m(B_L)}` for every `f` supported in `B_L`. -/
theorem abs_integral_le_rescaled [NeZero d] {m : ℕ} {L : ℝ} (hL : 1 ≤ L) {G f : Vec d → ℝ}
    {Zp : ℝ} (hZp : 0 ≤ Zp)
    (hN : negativeIntegerSobolevNorm m (originBall d 1) (fun y => G ((3 * L) • y)) ≤
      ENNReal.ofReal Zp)
    (hf : IsSpatialTest (originBall d L) f) :
    |∫ x, f x * G x| ≤ (3 * L) ^ d * volume.real (originBall d 1) * 3 ^ m * L ^ m * Zp *
      integerSobolevTestNorm m (originBall d L) f := by
  have hL0 : 0 < L := by linarith
  have hc : (0 : ℝ) < 3 * L := by linarith
  have hV₁ := volumeReal_originBall_one_pos (d := d)
  have hT0 := integerSobolevTestNorm_nonneg' (m := m) (originBall d L) f
  have hcv : ∫ x, f x * G x = (3 * L) ^ d * ∫ y, f ((3 * L) • y) * G ((3 * L) • y) := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure (Vec d)))
      (fun x => f x * G x) (3 * L)
    rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at h
    rw [h]
    try rw [abs_inv]
    rw [abs_of_pos (pow_pos hc d), ← mul_assoc, mul_inv_cancel₀ (pow_pos hc d).ne', one_mul]
  have hsupp : ∀ y, y ∉ originBall d 1 → f ((3 * L) • y) * G ((3 * L) • y) = 0 := fun y hy => by
    have hy' : 1 ≤ euclideanNorm y := not_lt.mp hy
    have hnot : (3 * L) • y ∉ tsupport f := fun h => by
      have h1 : euclideanNorm ((3 * L) • y) < L := hf.2.2 h
      rw [euclideanNorm_smul_rescaled, abs_of_pos hc] at h1
      nlinarith [mul_le_mul_of_nonneg_left hy' hc.le]
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hint : ∫ y, f ((3 * L) • y) * G ((3 * L) • y) = volume.real (originBall d 1) *
      ⨍ y in originBall d 1, G ((3 * L) • y) * f ((3 * L) • y) ∂volume := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV₁.ne', one_mul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    congr 1
    funext y
    ring
  set T := integerSobolevTestNorm m (originBall d L) f with hTdef
  set A := ⨍ y in originBall d 1, G ((3 * L) • y) * f ((3 * L) • y) ∂volume with hAdef
  have hdual : ∀ δ : ℝ, 0 < δ → |A| ≤ (3 ^ m * L ^ m * T + δ) * Zp := fun δ hδ => by
    set τ := 3 ^ m * L ^ m * T + δ with hτdef
    have h3m : (0 : ℝ) ≤ 3 ^ m * L ^ m :=
      mul_nonneg (pow_pos (by norm_num) m).le (pow_pos hL0 m).le
    have hτ : 0 < τ := add_pos_of_nonneg_of_pos (mul_nonneg h3m hT0) hδ
    have hψ := isSpatialTest_rescale hL τ⁻¹ hf
    have hTψ :
        integerSobolevTestNorm m (originBall d 1) (fun y => τ⁻¹ * f ((3 * L) • y)) ≤ 1 := by
      have h1 := integerSobolevTestNorm_rescale_le (m := m) hL (inv_nonneg.mpr hτ.le) hf
      have e : τ⁻¹ * 3 ^ m * L ^ m * T = τ⁻¹ * (3 ^ m * L ^ m * T) := by ring
      rw [← hTdef, e] at h1
      have h2 : τ⁻¹ * (3 ^ m * L ^ m * T) ≤ 1 := by
        rw [inv_mul_le_iff₀ hτ, mul_one]
        linarith
      linarith
    have hle := le_iSup (fun ψ : {ψ : Vec d → ℝ // IsSpatialTest (originBall d 1) ψ ∧
        integerSobolevTestNorm m (originBall d 1) ψ ≤ 1} =>
      ENNReal.ofReal |⨍ x in originBall d 1, G ((3 * L) • x) * ψ.1 x ∂volume|) ⟨_, hψ, hTψ⟩
    have h3 : ENNReal.ofReal |⨍ x in originBall d 1,
        G ((3 * L) • x) * (τ⁻¹ * f ((3 * L) • x)) ∂volume| ≤ ENNReal.ofReal Zp :=
      hle.trans hN
    rw [ENNReal.ofReal_le_ofReal_iff hZp] at h3
    have e4 : (fun x => G ((3 * L) • x) * (τ⁻¹ * f ((3 * L) • x))) =
        fun x => τ⁻¹ * (G ((3 * L) • x) * f ((3 * L) • x)) := by
      funext x
      ring
    have h4 : ⨍ x in originBall d 1, G ((3 * L) • x) * (τ⁻¹ * f ((3 * L) • x)) ∂volume =
        τ⁻¹ * A := by
      rw [e4, setAverage_eq, smul_eq_mul, integral_const_mul, hAdef, setAverage_eq, smul_eq_mul]
      ring
    rw [h4, abs_mul, abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ] at h3
    exact h3
  have hA : |A| ≤ 3 ^ m * L ^ m * T * Zp := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hdual (ε / (Zp + 1)) (div_pos hε (by linarith))
    have h5 : ε / (Zp + 1) * Zp ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  rw [hcv, hint, abs_mul, abs_mul, abs_of_pos (pow_pos hc d), abs_of_pos hV₁]
  calc (3 * L) ^ d * (volume.real (originBall d 1) * |A|)
      ≤ (3 * L) ^ d * (volume.real (originBall d 1) * (3 ^ m * L ^ m * T * Zp)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hV₁.le) (pow_pos hc d).le
    _ = _ := by ring

/-! ## `|e| ≤ 1` from `|e/2| < 1` -/

/-- The data whose corrector in the direction `e` is twice the corrector of `S` in the direction
`e/2` (`Corrector.linearCombination` over one index, `Corrector.ofEq`), with the homogenized
matrix of `S` (fill: the library form of (4.126) is for `|e| < 1`). -/
def HomogenizationData.doubleHalf {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) : HomogenizationData P where
  corrector e := (Corrector.linearCombination (fun _ : Fin 1 => S.corrector ((1 / 2 : ℝ) • e))
    (fun _ => (2 : ℝ))).ofEq (by norm_num [Fin.sum_univ_one, smul_smul])
  homogenized := S.homogenized
  symmetric := S.symmetric
  variational_limit := S.variational_limit

theorem HomogenizationData.doubleHalf_grad {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (a : CoefficientField d Λ) (x : Vec d) (j : Fin d) :
    (S.doubleHalf.corrector e).grad a x j = 2 * (S.corrector ((1 / 2 : ℝ) • e)).grad a x j := by
  show (∑ _i : Fin 1, (2 : ℝ) • (S.corrector ((1 / 2 : ℝ) • e)).grad a x) j = _
  rw [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]

private theorem osBound_max_zero_rescaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun ω => max (X ω) 0) s θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  have e : ∀ ω, max (max (X ω) 0) 0 = max (X ω) 0 := fun ω => max_eq_left (le_max_right _ _)
  exact ⟨hm.max measurable_const, hs, hθ, by simpa only [e] using hint⟩

/-! ## The scale `C L^{d/2 + m}` -/

theorem rescaled_scale_eq {L V C : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    2 * (3 * L) ^ d * V * 3 ^ m * L ^ m * (C * ((3 * L)⁻¹) ^ ((d : ℝ) / 2)) =
      2 * 3 ^ ((d : ℝ) / 2 + m) * V * C * L ^ ((d : ℝ) / 2 + m) := by
  have hL0 : 0 < L := by linarith
  have hc : (0 : ℝ) < 3 * L := by linarith
  have hu : 0 < (3 * L) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hc _
  have h1 : (3 * L) ^ d = (3 * L) ^ ((d : ℝ) / 2) * (3 * L) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hc, add_halves, Real.rpow_natCast]
  have h2 : ((3 * L)⁻¹) ^ ((d : ℝ) / 2) = ((3 * L) ^ ((d : ℝ) / 2))⁻¹ :=
    Real.inv_rpow hc.le _
  have h3 : (3 * L) ^ ((d : ℝ) / 2) = 3 ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) hL0.le
  have h4 : (3 : ℝ) ^ ((d : ℝ) / 2 + m) = 3 ^ ((d : ℝ) / 2) * 3 ^ m := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
  have h5 : L ^ ((d : ℝ) / 2 + m) = L ^ ((d : ℝ) / 2) * L ^ m := by
    rw [Real.rpow_add hL0, Real.rpow_natCast]
  calc 2 * (3 * L) ^ d * V * 3 ^ m * L ^ m * (C * ((3 * L)⁻¹) ^ ((d : ℝ) / 2))
      = 2 * (3 * L) ^ ((d : ℝ) / 2) * V * 3 ^ m * L ^ m * C *
          ((3 * L) ^ ((d : ℝ) / 2) * ((3 * L) ^ ((d : ℝ) / 2))⁻¹) := by
        rw [h1, h2]
        ring
    _ = 2 * 3 ^ ((d : ℝ) / 2 + m) * V * C * L ^ ((d : ℝ) / 2 + m) := by
        rw [mul_inv_cancel₀ hu.ne', h3, h4, h5]
        ring

/-! ## (4.149) -/

/-- **(4.149)**, the rescaled form used in Proposition 4.27 (`d = 2`, `m = 2`): for smooth `f`
supported in `B_L` (the book's `f ∈ H²_0(B_L)`), `L ≥ 1`, `|e| ≤ 1`:
`|∫ f ∂_j φ_e| ≤ O_s(C L^{d/2 + m}) ‖f‖_{H^m(B_L)}` with the normalized `H^m(B_L)` norm
`integerSobolevTestNorm` (for `d = 2`, `m = 2` the power is `L³`). One random factor serves
every `f`. (Revised after review qa-049 — range `L ≥ 1` and `|e| ≤ 1` as used in
Proposition 4.27 — and by the director: the first draft put `‖f‖` inside the `O_s` scale, which
is `0` for `f = 0` and made the statement fail, since `O_s` requires a positive scale.) HELD:
needed only by Proposition 4.27, whose status is under a ruling.

NOTE (scaling): from (4.126) at α = m > d/2 with g = f(L·) and ε = 1/L one gets
O_s(C L^{d/2+m}) times the NORMALIZED H^m(B_L) norm `integerSobolevTestNorm` ((0.26)); for
d = m = 2 this is O_s(C L³), which is how the book uses it (AKM 11860-11866:
‖η_k∇H‖_{H²} ≤ C r^{-3} gives C 2^{3k}). One random factor Z serves every f: this is the
dual-norm form that (4.126) gives. -/
def NegativeSobolevCorrectorRescaled : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e ≤ 1 →
      ∀ L : ℝ, 1 ≤ L → ∀ j : Fin d,
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * L ^ ((d : ℝ) / 2 + m)) ∧
          ∀ᵐ a ∂P, ∀ f : Vec d → ℝ, IsSpatialTest (originBall d L) f →
            |∫ x, f x * (S.corrector e).grad a x j| ≤
              Z a * integerSobolevTestNorm m (originBall d L) f

/-- **(4.149) holds**: (4.126) (`negativeSobolevCorrectorAt_holds`) at `ε = 1/(3L)` and in the
direction `e/2`, for the data `S.doubleHalf`, with `Z' = 2 (3L)^d |B₁| 3^m L^m max(Z, 0)`; the
constant is `2 · 3^{d/2+m} |B₁| C`. -/
theorem negativeSobolevCorrectorRescaled_holds : NegativeSobolevCorrectorRescaled := by
  intro d hd Λ s hΛ hs0 hs2 m hm
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hP⟩ := negativeSobolevCorrectorAt_holds d hd Λ s hΛ hs0 hs2 m hm
  have hV₁ := volumeReal_originBall_one_pos (d := d)
  refine ⟨2 * 3 ^ ((d : ℝ) / 2 + m) * volume.real (originBall d 1) * C,
    mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by norm_num) _)) hV₁) hC,
    fun P hPl => ?_⟩
  obtain ⟨S, hS⟩ := hP P hPl
  refine ⟨S.doubleHalf, fun e he L hL j => ?_⟩
  have hL0 : 0 < L := by linarith
  have hc : (0 : ℝ) < 3 * L := by linarith
  have hε : 0 < (3 * L)⁻¹ := inv_pos.mpr hc
  have hε2 : (3 * L)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hc two_pos]
    linarith
  have he2 : euclideanNorm ((1 / 2 : ℝ) • e) < 1 := by
    rw [euclideanNorm_smul_rescaled, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨Z, hZm, hZ, hae⟩ := hS _ he2 _ hε hε2
  have hK : 0 < 2 * (3 * L) ^ d * volume.real (originBall d 1) * 3 ^ m * L ^ m :=
    mul_pos (mul_pos (mul_pos (mul_pos two_pos (pow_pos hc d)) hV₁) (pow_pos (by norm_num) m))
      (pow_pos hL0 m)
  refine ⟨fun a => 2 * (3 * L) ^ d * volume.real (originBall d 1) * 3 ^ m * L ^ m *
      max (Z a) 0, measurable_const.mul (hZm.max measurable_const), ?_, ?_⟩
  · exact ((osBound_max_zero_rescaled hZ).const_mul hK).mono_scale
      (rescaled_scale_eq hL m).le
  · filter_upwards [hae] with a ha f hf
    show |∫ x, f x * (S.doubleHalf.corrector e).grad a x j| ≤
      2 * (3 * L) ^ d * volume.real (originBall d 1) * 3 ^ m * L ^ m * max (Z a) 0 *
        integerSobolevTestNorm m (originBall d L) f
    have hj : negativeIntegerSobolevNorm m (originBall d 1)
        (fun x => (S.corrector ((1 / 2 : ℝ) • e)).grad a ((3 * L) • x) j) ≤
        ENNReal.ofReal (max (Z a) 0) := by
      have h1 : negativeIntegerSobolevNorm m (originBall d 1)
          (fun x => (S.corrector ((1 / 2 : ℝ) • e)).grad a ((3 * L) • x) j) ≤
          vectorNegativeIntegerSobolevNorm m (originBall d 1)
            (fun x => (S.corrector ((1 / 2 : ℝ) • e)).grad a ((3 * L)⁻¹⁻¹ • x)) := by
        rw [inv_inv]
        exact Finset.single_le_sum (f := fun i => negativeIntegerSobolevNorm m (originBall d 1)
          (fun x => (S.corrector ((1 / 2 : ℝ) • e)).grad a ((3 * L) • x) i))
          (fun _ _ => zero_le) (Finset.mem_univ j)
      exact h1.trans (le_self_add.trans
        (ha.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    have hmain := abs_integral_le_rescaled
      (G := fun x => (S.corrector ((1 / 2 : ℝ) • e)).grad a x j) hL (le_max_right _ _) hj hf
    have hfun : (fun x => f x * (S.doubleHalf.corrector e).grad a x j) =
        fun x => 2 * (f x * (S.corrector ((1 / 2 : ℝ) • e)).grad a x j) := by
      funext x
      rw [HomogenizationData.doubleHalf_grad]
      ring
    rw [hfun, integral_const_mul, abs_mul, abs_two]
    calc 2 * |∫ x, f x * (S.corrector ((1 / 2 : ℝ) • e)).grad a x j|
        ≤ 2 * ((3 * L) ^ d * volume.real (originBall d 1) * 3 ^ m * L ^ m * max (Z a) 0 *
          integerSobolevTestNorm m (originBall d L) f) :=
          mul_le_mul_of_nonneg_left hmain two_pos.le
      _ = _ := by ring

end QSH
