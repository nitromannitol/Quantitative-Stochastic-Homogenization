import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.QuenchedGreenGradient

/-!
# Lemma 9.10, Step 2: the mean term of the centring

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22760-22800.

Filled gap (L910 S2d) (check coord-check-L910-S2d, approved lc-coord2 10 Dec 11:22Z): the print
centres `f`, `f(r)` per point (AKM 22713-22716) and drops the mean `∫E[f(t, y)]·∇P̄(s, x − y) dy`,
which is not 0: under `ℤ^d`-stationarity the mean
`m(y) = E[(ā − a(y))∇u(t, y)]` is only `ℤ^d`-periodic, so the total of the means
`E ∫ h = ∫ m(y)·∇P̄(s, x − y) dy` is in general not zero; it is bounded here by periodization.

* `setLIntegral_latticeCell_sub_of_periodic`, `setIntegral_latticeCell_sub_of_periodic`: the cell
  integral of a periodic function is invariant under translation;
* `coordinateDerivative_homogenizedHeatKernel_two_mul`: `∂_iP̄(2τ) = P̄(τ) ∗ ∂_iP̄(τ)`, from the
  semigroup property of `P̄` and the formula `∂_iP̄(τ, w) = −P̄(τ, w)(A⁻¹w)_i/(2τ)`;
* `lintegral_enorm_mul_le_of_periodic`: `∫ |F(y)| g(w − y) dy ⩽ ‖F‖_{L¹(□)} sup_w Σ_n g(w + n)`
  for periodic `F` (unfolding over the lattice cells);
* `abs_integral_mul_coordinateDerivative_of_periodic_le`: for periodic `F ∈ L¹(□)`, the function
  `H = F ∗ ∂_iP̄(τ)` is bounded, periodic and has cell mean zero, and
  `∫ F(y) ∂_iP̄(2τ, x − y) dy = ∫ H(y) P̄(τ, x − y) dy`, which the bound (3.109) for `P̄`
  (`abs_integral_mul_homogenizedHeatKernel_of_periodic_le`, Lemma 9.7) makes exponentially small;
* `exists_abs_integral_dot_gradient_homogenizedHeatKernel_of_periodic_le`: the vector form for
  `s ⩾ 1`, `|∫ F(y)·∇P̄(s, x − y) dy| ⩽ C ‖F‖_{L¹(□)} ((1 + θ(s/4))^d − 1)`, `C = C(d, Λ)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Translation invariance of cell integrals of periodic functions -/

theorem cellIndex_add_latticeShift_one (z : Vec d) (n : LatticeIndex d) :
    cellIndex 1 (z + latticeShift n) = cellIndex 1 z + n := by
  funext i
  simp only [cellIndex, Pi.add_apply, latticeShift, div_one]
  rw [show z i + (n i : ℝ) + 1 / 2 = (z i + 1 / 2) + (n i : ℝ) by ring, Int.floor_add_intCast]

theorem tsum_indicator_latticeCell_add_latticeShift (z : Vec d) :
    ∑' n : LatticeIndex d, (latticeCell 1 (0 : LatticeIndex d)).indicator
      (fun _ => (1 : ℝ≥0∞)) (z + latticeShift n) = 1 := by
  rw [tsum_eq_single (-cellIndex 1 z)]
  · rw [indicator_of_mem]
    rw [mem_latticeCell_iff one_pos, cellIndex_add_latticeShift_one]
    simp
  · intro n hn
    rw [indicator_of_notMem]
    rw [mem_latticeCell_iff one_pos, cellIndex_add_latticeShift_one]
    intro h
    apply hn
    calc n = (cellIndex 1 z + n) - cellIndex 1 z := by abel
      _ = -cellIndex 1 z := by rw [h]; abel

/-- **The cell integral of a periodic function is invariant under translation.** -/
theorem setLIntegral_latticeCell_sub_of_periodic {f : Vec d → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), f (y + latticeShift n) = f y) (a : Vec d) :
    ∫⁻ y in latticeCell 1 (0 : LatticeIndex d), f (y - a) =
      ∫⁻ y in latticeCell 1 (0 : LatticeIndex d), f y := by
  set C := latticeCell 1 (0 : LatticeIndex d) with hCdef
  have hC : MeasurableSet C := measurableSet_latticeCell 1 (0 : LatticeIndex d)
  set I : Vec d → ℝ≥0∞ := C.indicator (fun _ => 1) with hIdef
  have hI : Measurable I := measurable_const.indicator hC
  calc ∫⁻ y in C, f (y - a) = ∫⁻ y, I y * f (y - a) := by
        rw [← lintegral_indicator hC]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ C <;> simp [I, hy]
    _ = ∫⁻ y, I (y + a) * f y :=
        (lintegral_add_right_eq_self (μ := volume) (fun y => I y * f (y - a)) a).symm.trans
          (by simp only [add_sub_cancel_right])
    _ = ∑' n : LatticeIndex d, ∫⁻ y in C, I (y + latticeShift n + a) * f y := by
        rw [lintegral_eq_tsum_latticeCell]
        refine tsum_congr fun n => lintegral_congr fun y => ?_
        simp only [hper]
    _ = ∫⁻ y in C, ∑' n : LatticeIndex d, I (y + a + latticeShift n) * f y := by
        rw [lintegral_tsum]
        · exact tsum_congr fun n => lintegral_congr fun y => by rw [add_right_comm]
        · intro n
          exact ((hI.comp ((measurable_id.add_const _).add_const _)).mul hf).aemeasurable
    _ = ∫⁻ y in C, f y := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.tsum_mul_right, tsum_indicator_latticeCell_add_latticeShift, one_mul]

/-- **The cell integral of a periodic function is invariant under translation** (real form). -/
theorem setIntegral_latticeCell_sub_of_periodic {F : Vec d → ℝ} (hF : Measurable F)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y)
    (hcell : IntegrableOn F (latticeCell 1 (0 : LatticeIndex d))) (a : Vec d) :
    IntegrableOn (fun y => F (y - a)) (latticeCell 1 (0 : LatticeIndex d)) ∧
    ∫ y in latticeCell 1 (0 : LatticeIndex d), F (y - a) =
      ∫ y in latticeCell 1 (0 : LatticeIndex d), F y := by
  have hm : Measurable fun y => F (y - a) := hF.comp (measurable_id.sub_const a)
  have hshift : IntegrableOn (fun y => F (y - a)) (latticeCell 1 (0 : LatticeIndex d)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have h := setLIntegral_latticeCell_sub_of_periodic (f := fun y => ‖F y‖ₑ) hF.enorm
      (fun n y => by simp only [hper]) a
    exact h.trans_lt hcell.2
  refine ⟨hshift, ?_⟩
  have h1 := setLIntegral_latticeCell_sub_of_periodic (f := fun y => ENNReal.ofReal (F y))
    hF.ennreal_ofReal (fun n y => by simp only [hper]) a
  have h2 := setLIntegral_latticeCell_sub_of_periodic (f := fun y => ENNReal.ofReal (-F y))
    hF.neg.ennreal_ofReal (fun n y => by simp only [hper]) a
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hshift,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hcell, h1, h2]

/-! ## The gradient of `P̄` as a convolution -/

section Kernel

variable {A : Mat d} {Λ : ℝ}

theorem homogenizedHeatKernel_neg_l910 (s : ℝ) (v : Vec d) :
    homogenizedHeatKernel A s (-v) = homogenizedHeatKernel A s v := by
  unfold homogenizedHeatKernel
  rw [Matrix.mulVec_neg]
  congr 3
  unfold dot
  simp

theorem continuous_coordinateDerivative_homogenizedHeatKernel (hsymm : A.transpose = A)
    (τ : ℝ) (i : Fin d) :
    Continuous (coordinateDerivative i (homogenizedHeatKernel A τ)) := by
  rw [show coordinateDerivative i (homogenizedHeatKernel A τ) = fun w =>
      homogenizedHeatKernel A τ w * (-((A⁻¹ *ᵥ w) i) / (2 * τ)) from
    funext fun w => coordinateDerivative_homogenizedHeatKernel hsymm τ w i]
  refine (contDiff_homogenizedHeatKernel A τ).continuous.mul ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- `∂_iP̄(τ, −w) = −∂_iP̄(τ, w)`. -/
theorem coordinateDerivative_homogenizedHeatKernel_neg (hsymm : A.transpose = A) (τ : ℝ)
    (i : Fin d) (w : Vec d) :
    coordinateDerivative i (homogenizedHeatKernel A τ) (-w) =
      -coordinateDerivative i (homogenizedHeatKernel A τ) w := by
  rw [coordinateDerivative_homogenizedHeatKernel hsymm,
    coordinateDerivative_homogenizedHeatKernel hsymm, homogenizedHeatKernel_neg_l910,
    Matrix.mulVec_neg]
  simp only [Pi.neg_apply]
  ring

/-- **`∂_iP̄(2τ, v) = ∫ P̄(τ, u) ∂_iP̄(τ, v − u) du`**: by the substitution `u ↦ v − u` the integral
is half of `∫ P̄(τ, u) P̄(τ, v − u)(−(A⁻¹v)_i/(2τ)) du`, and the semigroup property of `P̄`. -/
theorem coordinateDerivative_homogenizedHeatKernel_two_mul (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) {τ : ℝ} (hτ : 0 < τ) (i : Fin d)
    {B : ℝ} (hB : ∀ w, |coordinateDerivative i (homogenizedHeatKernel A τ) w| ≤ B) (v : Vec d) :
    coordinateDerivative i (homogenizedHeatKernel A (2 * τ)) v =
      ∫ u, homogenizedHeatKernel A τ u *
        coordinateDerivative i (homogenizedHeatKernel A τ) (v - u) := by
  set p := homogenizedHeatKernel A τ with hp
  set G := coordinateDerivative i (homogenizedHeatKernel A τ) with hGdef
  have hG : ∀ w, G w = p w * (-((A⁻¹ *ᵥ w) i) / (2 * τ)) := fun w =>
    coordinateDerivative_homogenizedHeatKernel hsymm τ w i
  have hGc : Continuous G := continuous_coordinateDerivative_homogenizedHeatKernel hsymm τ i
  have hpi : Integrable p := integrable_homogenizedHeatKernel hsymm hA hτ
  have hint1 : Integrable fun u => p u * G (v - u) := by
    refine (hpi.mul_const B).mono'
      ((contDiff_homogenizedHeatKernel A τ).continuous.mul
        (hGc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hdet : 0 ≤ A.det := by
      obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
      linarith [one_le_det_of_frame hlam hdet]
    have hp0 : 0 ≤ p u := homogenizedHeatKernel_nonneg hdet hτ u
    rw [abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left (hB _) hp0
  have hint2 : Integrable fun u => p (v - u) * G u := by
    refine (hint1.comp_sub_left v).congr (Eventually.of_forall fun u => ?_)
    simp only [sub_sub_cancel]
  have hswap : ∫ u, p u * G (v - u) = ∫ u, p (v - u) * G u :=
    (integral_sub_left_eq_self (fun u => p u * G (v - u)) volume v).symm.trans
      (integral_congr_ae (Eventually.of_forall fun u => by simp only [sub_sub_cancel]))
  have hsum : ∀ u, p u * G (v - u) + p (v - u) * G u =
      (-((A⁻¹ *ᵥ v) i) / (2 * τ)) * (p (v - u) * p u) := by
    intro u
    rw [hG, hG, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  have hsemi : ∫ u, p (v - u) * p u = homogenizedHeatKernel A (2 * τ) v := by
    have h := integral_homogenizedHeatKernel_mul hsymm hA hτ hτ v 0
    simp only [sub_zero] at h
    rw [h, two_mul]
  have h2 : 2 * ∫ u, p u * G (v - u) =
      (-((A⁻¹ *ᵥ v) i) / (2 * τ)) * homogenizedHeatKernel A (2 * τ) v := by
    rw [two_mul]
    nth_rewrite 2 [hswap]
    rw [← integral_add hint1 hint2]
    simp_rw [hsum]
    rw [integral_const_mul, hsemi]
  rw [coordinateDerivative_homogenizedHeatKernel hsymm]
  have hτ' : (2 * τ) ≠ 0 := by positivity
  rw [show ∫ u, p u * G (v - u) =
      (-((A⁻¹ *ᵥ v) i) / (2 * τ)) * homogenizedHeatKernel A (2 * τ) v / 2 by linarith]
  field_simp

end Kernel

/-! ## Periodic functions against kernels with bounded lattice sums -/

theorem latticeShift_neg (n : LatticeIndex d) : latticeShift (-n) = -latticeShift n := by
  funext i
  simp [latticeShift]

/-- **`∫ |F(y)| g(w − y) dy ⩽ ‖F‖_{L¹(□)} S`** for periodic `F` when `Σ_n g(z + n) ⩽ S` for
every `z`. -/
theorem lintegral_enorm_mul_le_of_periodic {F : Vec d → ℝ} (hF : Measurable F)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y)
    {g : Vec d → ℝ≥0∞} (hg : Measurable g) {S : ℝ≥0∞}
    (hS : ∀ z, ∑' n : LatticeIndex d, g (z + latticeShift n) ≤ S) (w : Vec d) :
    ∫⁻ y, ‖F y‖ₑ * g (w - y) ≤
      (∫⁻ y in latticeCell 1 (0 : LatticeIndex d), ‖F y‖ₑ) * S := by
  set C := latticeCell 1 (0 : LatticeIndex d)
  calc ∫⁻ y, ‖F y‖ₑ * g (w - y)
      = ∑' n : LatticeIndex d, ∫⁻ y in C, ‖F y‖ₑ * g (w - y - latticeShift n) := by
        rw [lintegral_eq_tsum_latticeCell]
        refine tsum_congr fun n => lintegral_congr fun y => ?_
        simp only [hper, sub_add_eq_sub_sub]
    _ = ∫⁻ y in C, ‖F y‖ₑ * ∑' n : LatticeIndex d, g (w - y - latticeShift n) := by
        rw [← lintegral_tsum]
        · refine lintegral_congr fun y => ?_
          rw [ENNReal.tsum_mul_left]
        · intro n
          exact (hF.enorm.mul
            (hg.comp ((measurable_const.sub measurable_id).sub_const _))).aemeasurable
    _ ≤ ∫⁻ y in C, ‖F y‖ₑ * S := by
        refine lintegral_mono fun y => ?_
        gcongr
        have h := (Equiv.neg (LatticeIndex d)).tsum_eq (fun n => g (w - y + latticeShift n))
        calc ∑' n : LatticeIndex d, g (w - y - latticeShift n)
            = ∑' n : LatticeIndex d, g (w - y + latticeShift (-n)) :=
              tsum_congr fun n => by rw [latticeShift_neg, sub_eq_add_neg]
          _ = ∑' n : LatticeIndex d, g (w - y + latticeShift n) := h
          _ ≤ S := hS _
    _ = (∫⁻ y in C, ‖F y‖ₑ) * S := lintegral_mul_const _ hF.enorm

/-- The kernel is integrable when its lattice sums are bounded. -/
theorem lintegral_enorm_le_of_tsum_le {G : Vec d → ℝ} (hG : Measurable G) {S : ℝ≥0∞}
    (hS : ∀ z, ∑' n : LatticeIndex d, ‖G (z + latticeShift n)‖ₑ ≤ S) :
    ∫⁻ y, ‖G y‖ₑ ≤ S := by
  rw [lintegral_eq_tsum_latticeCell, ← lintegral_tsum]
  swap
  · intro n
    exact (hG.comp (measurable_id.add_const _)).enorm.aemeasurable
  calc ∫⁻ y in latticeCell 1 (0 : LatticeIndex d), ∑' n : LatticeIndex d, ‖G (y + latticeShift n)‖ₑ
      ≤ ∫⁻ _y in latticeCell 1 (0 : LatticeIndex d), S := lintegral_mono fun y => hS y
    _ = S := by rw [setLIntegral_const, volume_latticeCell_one, mul_one]

theorem integrable_mul_sub_of_periodic {F : Vec d → ℝ} (hF : Measurable F)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y)
    (hcell : IntegrableOn F (latticeCell 1 (0 : LatticeIndex d)))
    {G : Vec d → ℝ} (hG : Measurable G) {S : ℝ}
    (hS : ∀ z, ∑' n : LatticeIndex d, ‖G (z + latticeShift n)‖ₑ ≤ ENNReal.ofReal S)
    (w : Vec d) :
    Integrable (fun y => F y * G (w - y)) ∧
      ∫⁻ y, ‖F y * G (w - y)‖ₑ ≤
        ENNReal.ofReal (∫ y in latticeCell 1 (0 : LatticeIndex d), |F y|) * ENNReal.ofReal S := by
  have hM : ∫⁻ y in latticeCell 1 (0 : LatticeIndex d), ‖F y‖ₑ =
      ENNReal.ofReal (∫ y in latticeCell 1 (0 : LatticeIndex d), |F y|) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hcell]
    simp only [Real.norm_eq_abs]
  have hb : ∫⁻ y, ‖F y * G (w - y)‖ₑ ≤
      ENNReal.ofReal (∫ y in latticeCell 1 (0 : LatticeIndex d), |F y|) * ENNReal.ofReal S := by
    simp_rw [enorm_mul]
    rw [← hM]
    exact lintegral_enorm_mul_le_of_periodic hF hper hG.enorm hS w
  refine ⟨⟨(hF.mul (hG.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩, hb⟩
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-! ## The mean term -/

section Mean

variable {A : Mat d} {Λ : ℝ}

/-- Filled gap (L910 S2d): the print centres `f`, `f(r)` per point (AKM 22713-22716) and drops the mean
`∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under `ℤ^d`-stationarity; this bounds the mean.

**The periodic mean against `∂_iP̄(2τ)`**: for a measurable, `ℤ^d`-periodic `F ∈ L¹(□)` and
`S` bounding the lattice sums of `|∂_iP̄(τ)|`,
`|∫ F(y) ∂_iP̄(2τ, x − y) dy| ⩽ ((1 + θ(τ/2))^d − 1) ‖F‖_{L¹(□)} S`.

`H = F ∗ ∂_iP̄(τ)` is bounded by `‖F‖_{L¹(□)} S`, periodic, and has cell mean
`(∫_□ F)(∫ ∂_iP̄(τ)) = 0`; by `∂_iP̄(2τ) = P̄(τ) ∗ ∂_iP̄(τ)` and Fubini the integral is
`∫ H(y) P̄(τ, x − y) dy`, and (3.109) for `P̄` applies. -/
theorem abs_integral_mul_coordinateDerivative_of_periodic_le (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) {F : Vec d → ℝ} (hFm : Measurable F)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y)
    (hcell : IntegrableOn F (latticeCell 1 (0 : LatticeIndex d)))
    {τ : ℝ} (hτ : 0 < τ) (i : Fin d) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ z, ∑' n : LatticeIndex d,
      ‖coordinateDerivative i (homogenizedHeatKernel A τ) (z + latticeShift n)‖ₑ ≤
        ENNReal.ofReal S)
    (x : Vec d) :
    |∫ y, F y * coordinateDerivative i (homogenizedHeatKernel A (2 * τ)) (x - y)| ≤
      ((1 + thetaError (Real.sqrt (τ / 2) ^ 2)) ^ d - 1) *
        ((∫ y in latticeCell 1 (0 : LatticeIndex d), |F y|) * S) := by
  set C := latticeCell 1 (0 : LatticeIndex d) with hCdef
  set p := homogenizedHeatKernel A τ with hp
  set G := coordinateDerivative i (homogenizedHeatKernel A τ) with hGdef
  set M := ∫ y in C, |F y| with hMdef
  have hM0 : 0 ≤ M := setIntegral_nonneg (measurableSet_latticeCell 1 0) fun y _ => abs_nonneg _
  have hGc : Continuous G := continuous_coordinateDerivative_homogenizedHeatKernel hsymm τ i
  have hpc : Continuous p := (contDiff_homogenizedHeatKernel A τ).continuous
  have hdet : 0 ≤ A.det := by
    obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
    linarith [one_le_det_of_frame hlam hdet]
  have hp0 : ∀ u, 0 ≤ p u := homogenizedHeatKernel_nonneg hdet hτ
  have hpi : Integrable p := integrable_homogenizedHeatKernel hsymm hA hτ
  -- the bound of `G` and its integral
  have hGB : ∀ w, |G w| ≤ S := by
    intro w
    have h : ‖G (w + latticeShift (0 : LatticeIndex d))‖ₑ ≤ ENNReal.ofReal S :=
      (ENNReal.le_tsum (f := fun n : LatticeIndex d => ‖G (w + latticeShift n)‖ₑ) 0).trans (hS w)
    have h0 : w + latticeShift (0 : LatticeIndex d) = w := by funext j; simp [latticeShift]
    rw [h0, Real.enorm_eq_ofReal_abs] at h
    exact (ENNReal.ofReal_le_ofReal_iff hS0).1 h
  have hGi : Integrable G :=
    ⟨hGc.aestronglyMeasurable, (lintegral_enorm_le_of_tsum_le hGc.measurable hS).trans_lt
      ENNReal.ofReal_lt_top⟩
  have hGint : ∫ w, G w = 0 := by
    have h := integral_neg_eq_self G volume
    simp_rw [hGdef, coordinateDerivative_homogenizedHeatKernel_neg hsymm, integral_neg] at h
    linarith
  -- `F(w − ·) G` and `F G(w − ·)`
  have hFG := fun w => integrable_mul_sub_of_periodic hFm hper hcell hGc.measurable hS w
  -- the function `H = F ∗ G`
  set H : Vec d → ℝ := fun y' => ∫ y, F y * G (y' - y) with hHdef
  have hfm : Measurable fun q : Vec d × Vec d => F q.2 * G (q.1 - q.2) :=
    (hFm.comp measurable_snd).mul (hGc.measurable.comp (measurable_fst.sub measurable_snd))
  have hHm : Measurable H := hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hHB : ∀ y', |H y'| ≤ M * S := by
    intro y'
    have h1 := norm_integral_le_lintegral_norm (μ := volume) (fun y => F y * G (y' - y))
    have h2 : ∫⁻ y, ENNReal.ofReal ‖F y * G (y' - y)‖ ≤ ENNReal.ofReal (M * S) := by
      simp_rw [ofReal_norm]
      rw [ENNReal.ofReal_mul hM0]
      exact (hFG y').2
    rw [← Real.norm_eq_abs]
    exact h1.trans (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 hS0) h2)
  have hHper : ∀ (n : LatticeIndex d) (y' : Vec d), H (y' + latticeShift n) = H y' := by
    intro n y'
    simp only [hHdef]
    rw [← integral_add_right_eq_self (fun y => F y * G (y' + latticeShift n - y)) (latticeShift n)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hper, add_sub_add_right_eq_sub]
  have hHmean : ∫ y' in C, H y' = 0 := by
    have hin : ∀ y', H y' = ∫ v, F (y' - v) * G v := fun y' =>
      (integral_sub_left_eq_self (fun y => F y * G (y' - y)) volume y').symm.trans
        (integral_congr_ae (Eventually.of_forall fun v => by simp only [sub_sub_cancel]))
    have hshift := fun v => setIntegral_latticeCell_sub_of_periodic hFm hper hcell v
    have habs := fun v => setIntegral_latticeCell_sub_of_periodic (F := fun y => |F y|)
      hFm.abs (fun n y => by simp only [hper]) hcell.abs v
    have hjm : Measurable fun q : Vec d × Vec d => F (q.1 - q.2) * G q.2 :=
      (hFm.comp (measurable_fst.sub measurable_snd)).mul (hGc.measurable.comp measurable_snd)
    have hjoint : Integrable (fun q : Vec d × Vec d => F (q.1 - q.2) * G q.2)
        ((volume.restrict C).prod volume) := by
      rw [integrable_prod_iff' hjm.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun v => (hshift v).1.mul_const (G v), ?_⟩
      refine (hGi.abs.mul_const M).congr (Eventually.of_forall fun v => ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      rw [integral_mul_const, (habs v).2]
      ring
    calc ∫ y' in C, H y' = ∫ y' in C, ∫ v, F (y' - v) * G v :=
          setIntegral_congr_fun (measurableSet_latticeCell 1 0) fun y' _ => hin y'
      _ = ∫ v, ∫ y' in C, F (y' - v) * G v := integral_integral_swap hjoint
      _ = ∫ v, (∫ y' in C, F y') * G v := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          simp only
          rw [integral_mul_const, (hshift v).2]
      _ = 0 := by rw [integral_const_mul, hGint, mul_zero]
  -- the convolution identity and Fubini
  have hconv : ∀ y, coordinateDerivative i (homogenizedHeatKernel A (2 * τ)) (x - y) =
      ∫ u, p u * G (x - y - u) := fun y =>
    coordinateDerivative_homogenizedHeatKernel_two_mul hsymm hA hτ i hGB (x - y)
  have hkm : Measurable fun q : Vec d × Vec d => F q.1 * (p q.2 * G (x - q.1 - q.2)) :=
    (hFm.comp measurable_fst).mul ((hpc.measurable.comp measurable_snd).mul
      (hGc.measurable.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))
  have hkint : Integrable (fun q : Vec d × Vec d => F q.1 * (p q.2 * G (x - q.1 - q.2)))
      (volume.prod volume) := by
    rw [integrable_prod_iff' hkm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u => ?_, ?_⟩
    · refine ((hFG (x - u)).1.const_mul (p u)).congr (Eventually.of_forall fun y => ?_)
      simp only [sub_right_comm x u y]
      ring
    · refine (hpi.mul_const (M * S)).mono'
        (hkm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      have hrw : ∀ y, ‖F y * (p u * G (x - y - u))‖ = p u * ‖F y * G (x - u - y)‖ := fun y => by
        rw [sub_right_comm x y u, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hp0 u)]
        ring
      simp_rw [hrw]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 u)
      have h := (hFG (x - u)).2
      rw [← ENNReal.ofReal_mul hM0] at h
      rw [integral_norm_eq_lintegral_enorm (hFG (x - u)).1.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 hS0) h
  have hrep : ∫ y, F y * coordinateDerivative i (homogenizedHeatKernel A (2 * τ)) (x - y) =
      ∫ y', H y' * homogenizedHeatKernel A τ (x - y') := by
    calc ∫ y, F y * coordinateDerivative i (homogenizedHeatKernel A (2 * τ)) (x - y)
        = ∫ y, ∫ u, F y * (p u * G (x - y - u)) := integral_congr_ae
          (Eventually.of_forall fun y => by
            simp only
            rw [hconv, integral_const_mul])
      _ = ∫ u, ∫ y, F y * (p u * G (x - y - u)) := integral_integral_swap hkint
      _ = ∫ u, p u * H (x - u) := integral_congr_ae (Eventually.of_forall fun u => by
            simp only [hHdef]
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp only [sub_right_comm x y u]
            ring)
      _ = ∫ y', H y' * homogenizedHeatKernel A τ (x - y') :=
          (integral_sub_left_eq_self (fun u => p u * H (x - u)) volume x).symm.trans
            (integral_congr_ae (Eventually.of_forall fun y' => by
              simp only [sub_sub_cancel, hp]
              ring))
  rw [hrep]
  exact abs_integral_mul_homogenizedHeatKernel_of_periodic_le hsymm hA hHm hHB hHper hHmean hτ x

end Mean

/-! ## Constants for `s ⩾ 1` -/

theorem abs_apply_le_euclideanNorm_l910 (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

/-- **Lattice sums of `|∂_iP̄(τ)|`**: for `1 ⩽ Λ` there is `κ = κ(d, Λ)` with
`Σ_n |∂_iP̄(τ, z + n)| ⩽ κ τ^{-1/2} (1 + θ(2Λτ))^d`, from the Gaussian bound of `∇P̄` with
exponent `(2Λ)⁻¹` and the periodized heat kernel. -/
theorem exists_tsum_coordinateDerivative_homogenizedHeatKernel_le {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ τ : ℝ, 0 < τ → ∀ (i : Fin d) (z : Vec d),
        ∑' n : LatticeIndex d,
            ‖coordinateDerivative i (homogenizedHeatKernel A τ) (z + latticeShift n)‖ₑ ≤
          ENNReal.ofReal (κ * τ ^ (-(1 / 2 : ℝ)) * (1 + thetaError (2 * Λ * τ)) ^ d) := by
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by
    rw [inv_lt_inv₀ (by positivity) hΛ0]; linarith⟩
  obtain ⟨Cg, hCg, hg⟩ := exists_gradient_homogenizedHeatKernel_le_uniform (d := d) hα
  refine ⟨Cg * (8 * Real.pi * Λ) ^ ((d : ℝ) / 2), by positivity, fun A hsymm hA τ hτ i z => ?_⟩
  set r := Real.sqrt (2 * Λ * τ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * Λ * τ := Real.sq_sqrt (by positivity)
  set κ' := Cg * (8 * Real.pi * Λ) ^ ((d : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  have hpt : ∀ w, |coordinateDerivative i (homogenizedHeatKernel A τ) w| ≤
      κ' * heatKernel 0 r w := by
    intro w
    have h := hg A hsymm hA τ hτ w
    have hc : |coordinateDerivative i (homogenizedHeatKernel A τ) w| ≤
        euclideanNorm (gradient (homogenizedHeatKernel A τ) w) :=
      abs_apply_le_euclideanNorm_l910 (gradient (homogenizedHeatKernel A τ) w) i
    refine hc.trans (h.trans (le_of_eq ?_))
    unfold heatKernel euclideanHeatKernel
    rw [hr2, sub_zero]
    have hτ0 := hτ.ne'
    have hΛ0' := hΛ0.ne'
    have e1 : (4 * Real.pi * (2 * Λ * τ)) ^ (-(d : ℝ) / 2) =
        (8 * Real.pi * Λ) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) := by
      rw [show 4 * Real.pi * (2 * Λ * τ) = (8 * Real.pi * Λ) * τ by ring,
        Real.mul_rpow (by positivity) hτ.le]
    have e2 : (8 * Real.pi * Λ) ^ ((d : ℝ) / 2) * (8 * Real.pi * Λ) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have e3 : -(2 * Λ)⁻¹ * euclideanSq w / (4 * τ) = -euclideanSq w / (4 * (2 * Λ * τ)) := by
      field_simp
    rw [e1, e3, hκ']
    calc Cg * τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(d : ℝ) / 2) *
          Real.exp (-euclideanSq w / (4 * (2 * Λ * τ)))
        = Cg * ((8 * Real.pi * Λ) ^ ((d : ℝ) / 2) * (8 * Real.pi * Λ) ^ (-(d : ℝ) / 2)) *
            τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(d : ℝ) / 2) *
            Real.exp (-euclideanSq w / (4 * (2 * Λ * τ))) := by rw [e2]; ring
      _ = _ := by ring
  calc ∑' n : LatticeIndex d,
        ‖coordinateDerivative i (homogenizedHeatKernel A τ) (z + latticeShift n)‖ₑ
      ≤ ∑' n : LatticeIndex d, ENNReal.ofReal (κ' * heatKernel 0 r (z + latticeShift n)) :=
        ENNReal.tsum_le_tsum fun n => by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hpt _)
    _ = ENNReal.ofReal κ' *
          ∑' n : LatticeIndex d, ENNReal.ofReal (heatKernel 0 r (z + latticeShift n)) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun n => ENNReal.ofReal_mul hκ'0
    _ = ENNReal.ofReal κ' * ENNReal.ofReal (periodizedHeatKernel 0 r z) := by
        rw [ofReal_periodizedHeatKernel 0 hr0 z]
    _ ≤ ENNReal.ofReal κ' * ENNReal.ofReal ((1 + thetaError (r ^ 2)) ^ d) := by
        gcongr
        exact periodizedHeatKernel_le 0 hr0 z
    _ = _ := by rw [← ENNReal.ofReal_mul hκ'0, hr2]

/-- Filled gap (L910 S2d): the print centres `f`, `f(r)` per point (AKM 22713-22716) and drops the mean
`∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under `ℤ^d`-stationarity; this bounds the total of
the means `E∫h = ∫ m(y)·∇P̄(s, x − y) dy`, `m` periodic.

**The mean term, vector form, for `s ⩾ 1`**: for `1 ⩽ Λ` there is `C = C(d, Λ)` such that for
every symmetric `A` with the bounds `HomogenizedMatrixBounds A Λ` and every measurable,
`ℤ^d`-periodic `F` integrable on the unit cell,
`|∫ F(y)·∇P̄(s, x − y) dy| ⩽ C ‖F‖_{L¹(□)} ((1 + θ(s/4))^d − 1)`; the last factor decays like
`exp(−π²s)` (`periodizationError_le`). -/
theorem exists_abs_integral_dot_gradient_homogenizedHeatKernel_of_periodic_le {Λ : ℝ}
    (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ F : Vec d → Vec d, Measurable F →
      (∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y) →
      IntegrableOn F (latticeCell 1 (0 : LatticeIndex d)) → ∀ s : ℝ, 1 ≤ s → ∀ x : Vec d,
      |∫ y, dot (F y) (gradient (homogenizedHeatKernel A s) (x - y))| ≤
        C * (∫ y in latticeCell 1 (0 : LatticeIndex d), ‖F y‖) *
          ((1 + thetaError (s / 4)) ^ d - 1) := by
  obtain ⟨κ, hκ, hsum⟩ := exists_tsum_coordinateDerivative_homogenizedHeatKernel_le (d := d) hΛ
  have hθ1 : 0 ≤ thetaError 1 := thetaError_nonneg one_pos
  set S₀ := κ * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + thetaError 1) ^ d with hS₀
  have hS₀0 : 0 ≤ S₀ := by positivity
  refine ⟨d * S₀ + 1, by positivity, fun A hsymm hA F hFm hper hcell s hs x => ?_⟩
  set τ := s / 2 with hτdef
  have hτ : 0 < τ := by positivity
  have hs' : 2 * τ = s := by rw [hτdef]; ring
  have hsq : Real.sqrt (τ / 2) ^ 2 = s / 4 := by
    rw [Real.sq_sqrt (by positivity), hτdef]; ring
  set E := (1 + thetaError (s / 4)) ^ d - 1 with hE
  have hE0 : 0 ≤ E := by
    have h := periodizationError_nonneg (d := d) (Real.sqrt_pos.2 (show 0 < τ / 2 by positivity))
    rwa [hsq] at h
  set M := ∫ y in latticeCell 1 (0 : LatticeIndex d), ‖F y‖ with hM
  have hM0 : 0 ≤ M :=
    setIntegral_nonneg (measurableSet_latticeCell 1 0) fun y _ => norm_nonneg _
  -- the bound of the lattice sums at `τ`
  set S := κ * τ ^ (-(1 / 2 : ℝ)) * (1 + thetaError (2 * Λ * τ)) ^ d with hS
  have hS0 : 0 ≤ S := by
    have := thetaError_nonneg (show 0 < 2 * Λ * τ by positivity)
    positivity
  have hSle : S ≤ S₀ := by
    have h1 : 1 ≤ 2 * Λ * τ := by rw [hτdef]; nlinarith
    have hθ : thetaError (2 * Λ * τ) ≤ thetaError 1 := by
      refine (thetaError_le_mul_exp h1).trans (mul_le_of_le_one_right hθ1 ?_)
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (by positivity) (by linarith)
    have hθ0 := thetaError_nonneg (show 0 < 2 * Λ * τ by positivity)
    have hτp : τ ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by rw [hτdef]; linarith) (by norm_num)
    rw [hS, hS₀]
    gcongr
  -- the components
  have hcomp : ∀ i : Fin d,
      Integrable (fun y => F y i * coordinateDerivative i (homogenizedHeatKernel A s) (x - y)) ∧
      |∫ y, F y i * coordinateDerivative i (homogenizedHeatKernel A s) (x - y)| ≤ E * (M * S₀) := by
    intro i
    have hFim : Measurable fun y => F y i := (measurable_pi_apply i).comp hFm
    have hFiper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) i = F y i :=
      fun n y => by rw [hper]
    have hFicell : IntegrableOn (fun y => F y i) (latticeCell 1 (0 : LatticeIndex d)) :=
      hcell.norm.mono' hFim.aestronglyMeasurable
        (Eventually.of_forall fun y => norm_le_pi_norm (F y) i)
    have hMi : ∫ y in latticeCell 1 (0 : LatticeIndex d), |F y i| ≤ M :=
      setIntegral_mono_on hFicell.abs hcell.norm (measurableSet_latticeCell 1 0)
        fun y _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (F y) i
    have hMi0 : 0 ≤ ∫ y in latticeCell 1 (0 : LatticeIndex d), |F y i| :=
      setIntegral_nonneg (measurableSet_latticeCell 1 0) fun y _ => abs_nonneg _
    have hsS := fun z => hsum A hsymm hA τ hτ i z
    have hsS' := fun z => hsum A hsymm hA s (by linarith) i z
    refine ⟨(integrable_mul_sub_of_periodic hFim hFiper hFicell
      (continuous_coordinateDerivative_homogenizedHeatKernel hsymm s i).measurable hsS' x).1, ?_⟩
    have h := abs_integral_mul_coordinateDerivative_of_periodic_le hsymm hA hFim hFiper hFicell
      hτ i hS0 hsS x
    rw [hs', hsq] at h
    refine h.trans ?_
    gcongr
  have hdot : ∀ y, dot (F y) (gradient (homogenizedHeatKernel A s) (x - y)) =
      ∑ i, F y i * coordinateDerivative i (homogenizedHeatKernel A s) (x - y) := fun y => rfl
  simp_rw [hdot]
  rw [integral_finsetSum _ fun i _ => (hcomp i).1]
  calc |∑ i, ∫ y, F y i * coordinateDerivative i (homogenizedHeatKernel A s) (x - y)|
      ≤ ∑ i, |∫ y, F y i * coordinateDerivative i (homogenizedHeatKernel A s) (x - y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, E * (M * S₀) := Finset.sum_le_sum fun i _ => (hcomp i).2
    _ = d * S₀ * M * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (d * S₀ + 1) * M * E := by gcongr; linarith

end QSH
