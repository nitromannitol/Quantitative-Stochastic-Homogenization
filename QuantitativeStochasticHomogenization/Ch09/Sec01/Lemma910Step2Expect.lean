import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Mean
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedDensities
import QuantitativeStochasticHomogenization.Ch03.Sec03.LatticeRound
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse

/-!
# Lemma 9.10, Step 2: the expectation of the flux pairing

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22760-22800.

Filled gap (L910 S2d) (check coord-check-L910-S2d, approved lc-coord2 10 Dec 11:22Z): the print
centres `f`, `f(r)` per point (AKM 22713-22716) and drops the mean
`∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under `ℤ^d`-stationarity. The total of the means is
`E ∫ (ā − a(y))∇u(t, y)·∇P̄(s, x − y) dy = ∫ m(y)·∇P̄(s, x − y) dy`,
`m(y) = E[(ā − a(y))∇u(t, y)]`, and `m` is only `ℤ^d`-periodic. This file proves:

* `ae_solutionGradient_translate`: `∇u(T_n a, t, ·) = ∇u(a, t, · + n)` almost everywhere, for
  `P`-almost every `a` (stationarity of `u`, `semigroupSolution_translate`, and the uniqueness of
  weak gradients);
* `exists_integral_solutionGradient_mul_gauss_le`: `∫ |∇u(t, y)| e^{−|x−y|²/(4T)} dy ⩽ K t^{d/4} T^{d/2}`
  for `t, T ⩾ 1`, from the local `L²` bound of Lemma 9.2 (`exists_lintegral_ball_solutionGradient_le`);
* `exists_abs_integral_expectation_flux_le`: the flux pairing is integrable in `a` and
  `|E ∫ (ā − a(y))∇u(t, y)·∇P̄(s, x − y) dy| ⩽ C t^{d/4} ((1 + θ(s/4))^d − 1)` for `t, s ⩾ 1`: Fubini,
  the periodic version of `m` (`latticeRound`), `‖m‖_{L¹(□)} ⩽ C t^{d/4}`
  (`integrableOn_expectation_cell`) and the periodization bound
  `exists_abs_integral_dot_gradient_homogenizedHeatKernel_of_periodic_le`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Helpers -/

theorem euclideanSq_nonneg_exp (w : Vec d) : 0 ≤ euclideanSq w := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem norm_le_euclideanNorm_l910 (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm_l910 v i

theorem euclideanSq_smul_l910 (c : ℝ) (v : Vec d) : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euclideanNorm_smul_l910 (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  rw [euclideanNorm, euclideanSq_smul_l910, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

/-- `|(A − B)v| ⩽ 2Λ|v|` for symmetric `A, B` with `0 ⩽ ξ·Aξ, ξ·Bξ ⩽ Λ|ξ|²`. -/
theorem euclideanNorm_sub_mulVec_le_l910 {A B : Mat d} (hA : A.transpose = A)
    (hB : B.transpose = B) (hΛ : 0 ≤ Λ)
    (hAb : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (hBb : ∀ ξ : Vec d, 0 ≤ dot ξ (B.mulVec ξ) ∧ dot ξ (B.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (v : Vec d) : euclideanNorm ((A - B).mulVec v) ≤ 2 * Λ * euclideanNorm v := by
  set w := (A - B).mulVec v with hw
  have h := abs_dot_sub_mulVec_le hA hB hΛ hAb hBb v w
  have hww : dot w w = euclideanNorm w ^ 2 := by
    rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg_exp w)]
    rfl
  have hn : 0 ≤ euclideanNorm w := Real.sqrt_nonneg _
  have hv : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have h2 : euclideanNorm w ^ 2 ≤ 2 * Λ * euclideanNorm v * euclideanNorm w := by
    rw [← hww]
    exact (le_abs_self _).trans h
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    rw [sq] at h2
    linarith

/-- The Euclidean ball lies in the cube of twice its radius. -/
theorem volume_real_ball_le_l910 {r : ℝ} (hr : 0 ≤ r) (z : Vec d) :
    volume.real (ball z r) ≤ (2 * r) ^ d := by
  have hsub : ball z r ⊆ cube z (2 * r) := fun y hy i => by
    have h1 := (abs_apply_le_euclideanNorm_l910 (y - z) i).trans_lt hy
    simp only [Pi.sub_apply] at h1
    linarith
  have hfin : volume (cube z (2 * r)) ≠ ⊤ := by
    rw [volume_cube_eq_ofReal_pow]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  rw [measureReal_def, volume_cube_eq_ofReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]

theorem latticeShift_add_l910 (m n : LatticeIndex d) :
    latticeShift (m + n) = latticeShift m + latticeShift n := by
  funext i
  simp [latticeShift]

theorem latticeRound_add_latticeShift_l910 (y : Vec d) (n : LatticeIndex d) :
    latticeRound (y + latticeShift n) = latticeRound y + n := by
  funext i
  simp only [latticeRound, Pi.add_apply, latticeShift]
  rw [show y i + (n i : ℝ) + 1 / 2 = (y i + 1 / 2) + (n i : ℝ) by ring, Int.floor_add_intCast]

/-- **The periodic version of an almost everywhere periodic function**:
`F̄(y) = F(y − ⌊y⌉)` is measurable, `ℤ^d`-periodic and equal to `F` almost everywhere. -/
theorem exists_periodic_ae_eq_l910 {E : Type*} [MeasurableSpace E] {F : Vec d → E}
    (hF : Measurable F)
    (hper : ∀ n : LatticeIndex d, ∀ᵐ y ∂(volume : Measure (Vec d)), F (y + latticeShift n) = F y) :
    ∃ F' : Vec d → E, Measurable F' ∧
      (∀ (n : LatticeIndex d) (y : Vec d), F' (y + latticeShift n) = F' y) ∧ F' =ᵐ[volume] F := by
  refine ⟨fun y => F (y - latticeShift (latticeRound y)), ?_, fun n y => ?_, ?_⟩
  · exact hF.comp (measurable_id.sub ((measurable_of_countable (latticeShift (d := d))).comp measurable_latticeRound))
  · simp only []
    rw [latticeRound_add_latticeShift_l910, latticeShift_add_l910]
    congr 1
    abel
  · have h1 : ∀ n : LatticeIndex d, ∀ᵐ y ∂(volume : Measure (Vec d)),
        F (y - latticeShift n) = F y := fun n => by
      have h := (measurePreserving_sub_right (volume : Measure (Vec d))
        (latticeShift n)).quasiMeasurePreserving.ae (hper n)
      filter_upwards [h] with y hy
      simpa only [sub_add_cancel] using hy.symm
    filter_upwards [ae_all_iff.2 h1] with y hy
    exact hy _

/-! ## Stationarity of the gradient -/

section Stationarity

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
  {Du : CoefficientField d Λ → ℝ → Vec d → Vec d}

/-- **`∇u` is `ℤ^d`-stationary**: for `n ∈ ℤ^d`, `t > 0` and `P`-almost every `a`,
`∇u(a, t, y + n) = ∇u(T_n a, t, y)` for almost every `y`. From `semigroupSolution_translate` and
the uniqueness of weak gradients. -/
theorem ae_solutionGradient_translate (hD : IsSemigroupDecayData P g G DxG DyG)
    (hDu : IsSolutionGradient (semigroupSolution g DyG) Du) (n : LatticeIndex d) {t : ℝ}
    (ht : 0 < t) :
    ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      Du a t (y + latticeShift n) = Du (translate (latticeShift n) a) t y := by
  filter_upwards [semigroupSolution_translate hD n] with a ha
  have h1 := (hDu.1 (translate (latticeShift n) a)).2 t ht
  have e : semigroupSolution g DyG (translate (latticeShift n) a) t =
      fun y => semigroupSolution g DyG a t (y + latticeShift n) := funext fun y => ha t ht y
  rw [e] at h1
  have h2 := hasWeakGradient_comp_add ((hDu.1 a).2 t ht) (latticeShift n)
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ h2 h1] with y hy
  exact hy (mem_univ y)

end Stationarity

/-! ## The Gaussian-weighted `L¹` bound of `∇u` -/

/-- **`∫ |∇u(t, y)| e^{−|x−y|²/(4T)} dy ⩽ K t^{d/4} T^{d/2}`** for `t, T ⩾ 1`: the local `L²`
bound of Lemma 9.2 on the balls `B_{√t/6}` (`exists_lintegral_ball_solutionGradient_le`, for the
gradient of the regularity statement, which agrees with `Du` almost everywhere), restricted to the
balls `B_{1/6}`, and `exists_integral_norm_mul_gaussian_le_rpow` after scaling. -/
theorem exists_integral_solutionGradient_mul_gauss_le
    (hreg : semigroupSolution_regular_statement d Λ) (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      ∀ (a : CoefficientField d Λ) (t : ℝ), 1 ≤ t → ∀ (x : Vec d) (T : ℝ), 1 ≤ T →
        Integrable (fun y => euclideanNorm (Du a t y) *
            Real.exp (-1 * euclideanSq (x - y) / (4 * T))) ∧
          ∫ y, euclideanNorm (Du a t y) * Real.exp (-1 * euclideanSq (x - y) / (4 * T)) ≤
            K * t ^ ((d : ℝ) / 4) * T ^ ((d : ℝ) / 2) := by
  obtain ⟨Kg, hKg, hloc⟩ := exists_lintegral_ball_solutionGradient_le hE1 hΛ hd
  obtain ⟨K₁, hK₁, hgauss⟩ := exists_integral_norm_mul_gaussian_le_rpow (d := d)
    (ρ := 1 / 6) (Mb := 1) (β := 1) (by norm_num) one_pos
  refine ⟨K₁ * Kg + 1, by positivity, ?_⟩
  intro P g G DxG DyG Du hD hDu a t ht x T hT
  have ht0 : 0 < t := by linarith
  obtain ⟨Du₀, hDu₀, hhalf, -⟩ := hreg P g G DxG DyG hD
  set lam : ℝ := Kg * t ^ ((d : ℝ) / 4) with hlam
  have hlam0 : 0 < lam := by positivity
  -- the local `L²` bound on the balls of radius `1/6`
  have hDm : Measurable fun y => Du a t y :=
    hDu.2.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hae : ∀ᵐ y ∂(volume : Measure (Vec d)), Du a t y = Du₀ a t y := by
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ ((hDu.1 a).2 t ht0)
      ((hDu₀.1 a).2 t ht0)] with y hy
    exact hy (mem_univ y)
  have hball : ∀ y : Vec d, ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (Du a t y')) ≤
      ENNReal.ofReal (lam ^ 2) := by
    intro y
    have hsub : ball y (1 / 6) ⊆ ball y (Real.sqrt t / 6) := fun z hz => by
      have h1 : euclideanNorm (z - y) < 1 / 6 := hz
      have h2 : 1 ≤ Real.sqrt t := by rw [Real.one_le_sqrt]; exact ht
      show euclideanNorm (z - y) < Real.sqrt t / 6
      linarith
    have hvol := volume_real_ball_le_l910 (d := d) (r := Real.sqrt t / 6) (by positivity) 0
    have hv0 : 0 ≤ volume.real (ball (0 : Vec d) (Real.sqrt t / 6)) := measureReal_nonneg
    have hnum : volume.real (ball (0 : Vec d) (Real.sqrt t / 6)) * (Kg / t) ^ 2 ≤ lam ^ 2 := by
      have h1 : (2 * (Real.sqrt t / 6)) ^ d ≤ t ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast, show (d : ℝ) / 2 = (1 / 2) * d by ring, Real.rpow_mul ht0.le,
          ← Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (by positivity) (by linarith [Real.sqrt_nonneg t])
          (Nat.cast_nonneg d)
      have h2 : (Kg / t) ^ 2 ≤ Kg ^ 2 := by
        rw [div_pow]
        exact div_le_self (sq_nonneg _) (one_le_pow₀ ht)
      have h3 : lam ^ 2 = Kg ^ 2 * t ^ ((d : ℝ) / 2) := by
        have e : (t ^ ((d : ℝ) / 4)) ^ 2 = t ^ ((d : ℝ) / 2) := by
          rw [sq, ← Real.rpow_add ht0]
          ring_nf
        rw [hlam, mul_pow, e]
      rw [h3]
      calc volume.real (ball (0 : Vec d) (Real.sqrt t / 6)) * (Kg / t) ^ 2
          ≤ t ^ ((d : ℝ) / 2) * Kg ^ 2 :=
            mul_le_mul (hvol.trans h1) h2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    calc ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (Du a t y'))
        ≤ ∫⁻ y' in ball y (Real.sqrt t / 6), ENNReal.ofReal (euclideanSq (Du a t y')) :=
          lintegral_mono_set hsub
      _ = ∫⁻ y' in ball y (Real.sqrt t / 6), ENNReal.ofReal (euclideanSq (Du₀ a t y')) :=
          lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun z hz => by simp only [hz]))
      _ ≤ _ := hloc P g G DxG DyG Du₀ hD hDu₀ hhalf a t ht0 y
      _ ≤ _ := ENNReal.ofReal_le_ofReal hnum
  -- scaling
  set D : Vec d → Vec d := fun y => lam⁻¹ • Du a t y with hDdef
  have hDDm : Measurable D := (continuous_const_smul lam⁻¹).measurable.comp hDm
  have hDb : ∀ y : Vec d, ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (D y')) ≤
      ENNReal.ofReal 1 := by
    intro y
    have e : ∀ y', ENNReal.ofReal (euclideanSq (D y')) =
        ENNReal.ofReal (lam⁻¹ ^ 2) * ENNReal.ofReal (euclideanSq (Du a t y')) := fun y' => by
      rw [hDdef, euclideanSq_smul_l910, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (lam⁻¹ ^ 2) * ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (Du a t y'))
        ≤ ENNReal.ofReal (lam⁻¹ ^ 2) * ENNReal.ofReal (lam ^ 2) := mul_le_mul' le_rfl (hball y)
      _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, inv_mul_cancel₀ hlam0.ne', one_pow]
  obtain ⟨hint, hle⟩ := hgauss D hDDm hDb x T hT
  have e : (fun y => euclideanNorm (Du a t y) * Real.exp (-1 * euclideanSq (x - y) / (4 * T))) =
      fun y => lam * (euclideanNorm (D y) * Real.exp (-1 * euclideanSq (x - y) / (4 * T))) := by
    funext y
    rw [hDdef, euclideanNorm_smul_l910, abs_inv, abs_of_pos hlam0, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hlam0.ne', one_mul]
  rw [e]
  refine ⟨hint.const_mul lam, ?_⟩
  rw [integral_const_mul]
  have hT0 : 0 ≤ T ^ ((d : ℝ) / 2) := by positivity
  calc lam * ∫ y, euclideanNorm (D y) * Real.exp (-1 * euclideanSq (x - y) / (4 * T))
      ≤ lam * (K₁ * T ^ ((d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hle hlam0.le
    _ = K₁ * Kg * t ^ ((d : ℝ) / 4) * T ^ ((d : ℝ) / 2) := by rw [hlam]; ring
    _ ≤ (K₁ * Kg + 1) * t ^ ((d : ℝ) / 4) * T ^ ((d : ℝ) / 2) := by
        gcongr
        linarith

/-! ## The expectation of the flux pairing -/

theorem heatKernel_zero_one_l910 (y : Vec d) :
    heatKernel 0 1 y = (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 * euclideanSq (0 - y) / (4 * 1)) := by
  have e : euclideanSq (0 - y) = euclideanSq (y - 0) := by
    simp only [euclideanSq, dot, zero_sub, sub_zero, Pi.neg_apply, neg_mul_neg]
  rw [e]
  unfold heatKernel euclideanHeatKernel
  norm_num

theorem measurable_dot_exp {α : Type*} [MeasurableSpace α] {f h : α → Vec d}
    (hf : Measurable f) (hh : Measurable h) : Measurable fun p => dot (f p) (h p) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hh)

set_option maxHeartbeats 1000000 in
/-- Filled gap (L910 S2d): the print centres `f`, `f(r)` per point (AKM 22713-22716) and drops the
mean `∫E[f(t, y)]·∇P̄(s, x − y) dy`, which is not 0 under `ℤ^d`-stationarity; this bounds the total
of the means.

**The expectation of the flux pairing**: for `t, s ⩾ 1`, the pairing
`I(a) = ∫ (ā − a(y))∇u(t, y)·∇P̄(s, x − y) dy` is integrable in `a` and
`|E I| ⩽ C t^{d/4} ((1 + θ(s/4))^d − 1)`, `C = C(d, Λ)`. By Fubini `E I = ∫ m(y)·∇P̄(s, x − y) dy`
with `m(y) = E[(ā − a(y))∇u(t, y)]` (written with the measurable version of the coefficient field),
`m` is `ℤ^d`-periodic almost everywhere (`ae_solutionGradient_translate`, `ae_coefficientVersion_add`,
`ae_expectation_add_latticeShift`) and is replaced by its periodic version; then
`‖m‖_{L¹(□)} ⩽ C t^{d/4}` (`integrableOn_expectation_cell` and
`exists_integral_solutionGradient_mul_gauss_le`) and
`exists_abs_integral_dot_gradient_homogenizedHeatKernel_of_periodic_le`. -/
theorem exists_abs_integral_expectation_flux_le
    (hreg : semigroupSolution_regular_statement d Λ) (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      ∀ t s : ℝ, 1 ≤ t → 1 ≤ s → ∀ x : Vec d,
        Integrable (fun a => ∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
            (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))) P ∧
        |∫ a, (∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
            (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))) ∂P| ≤
          C * t ^ ((d : ℝ) / 4) * ((1 + thetaError (s / 4)) ^ d - 1) := by
  obtain ⟨K, hK, hgauss⟩ := exists_integral_solutionGradient_mul_gauss_le hreg hE1 hΛ hd
  obtain ⟨Cm, hCm, hmean⟩ :=
    exists_abs_integral_dot_gradient_homogenizedHeatKernel_of_periodic_le (d := d) hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨Cg, hCg, hgb⟩ := exists_gradient_homogenizedHeatKernel_le_uniform (d := d) hα
  have hcl := cellHeatLower_pos d
  set c₁ : ℝ := (cellHeatLower d)⁻¹ * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Λ * K)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨Cm * c₁ + 1, by positivity, ?_⟩
  intro P g G DxG DyG Du hD hDu t s ht hs x
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  set Ab := homogenizedMatrix P with hAbdef
  have hsymm : Ab.transpose = Ab := homogenizedMatrix_transpose hD.law hΛ0.le
  have hAbB : HomogenizedMatrixBounds Ab Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0.le ξ).2⟩
  have hAb0 : ∀ ξ : Vec d, 0 ≤ dot ξ (Ab.mulVec ξ) ∧ dot ξ (Ab.mulVec ξ) ≤ Λ * euclideanSq ξ :=
    fun ξ => ⟨(euclideanSq_nonneg_exp ξ).trans (hAbB ξ).1, (hAbB ξ).2⟩
  set N : Vec d → Vec d := gradient (homogenizedHeatKernel Ab s) with hNdef
  have hNc : Continuous N :=
    continuous_pi fun i => continuous_coordinateDerivative_homogenizedHeatKernel hsymm s i
  -- the measurable version of the flux
  set V : CoefficientField d Λ → Vec d → Vec d := fun a y =>
    Ab.mulVec (Du a t y) - (coefficientVersion a y).mulVec (Du a t y) with hVdef
  have hDum : Measurable fun p : CoefficientField d Λ × Vec d => Du p.1 t p.2 :=
    hDu.2.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hVm : Measurable fun p : CoefficientField d Λ × Vec d => V p.1 p.2 :=
    ((continuous_const.matrix_mulVec continuous_id).measurable.comp hDum).sub
      (measurable_mulVec_coefficientVersion hDum)
  have hVeq : ∀ a, ∀ᵐ y ∂(volume : Measure (Vec d)), V a y = (Ab - a y).mulVec (Du a t y) :=
    fun a => by
      filter_upwards [ae_coefficientVersion_eq a] with y hy
      simp only [hVdef]
      rw [hy, Matrix.sub_mulVec]
  have hVb : ∀ a, ∀ᵐ y ∂(volume : Measure (Vec d)),
      euclideanNorm (V a y) ≤ 2 * Λ * euclideanNorm (Du a t y) := fun a => by
    filter_upwards [hVeq a] with y hy
    rw [hy]
    exact euclideanNorm_sub_mulVec_le_l910 hsymm (a.symmetric y) hΛ0.le hAb0
      (fun ξ => ⟨(euclideanSq_nonneg_exp ξ).trans (a.elliptic y ξ).1, (a.elliptic y ξ).2⟩) _
  -- the pairing with the measurable version
  set F : CoefficientField d Λ → Vec d → ℝ := fun a y => dot (V a y) (N (x - y)) with hFdef
  have hFm : Measurable fun p : CoefficientField d Λ × Vec d => F p.1 p.2 :=
    measurable_dot_exp hVm (hNc.measurable.comp (measurable_const.sub measurable_snd))
  have hFeq : ∀ a, (∫ y, dot ((Ab - a y).mulVec (Du a t y)) (N (x - y))) = ∫ y, F a y :=
    fun a => integral_congr_ae ((hVeq a).mono fun y hy => by simp only [hFdef, hy])
  set T : ℝ := 2 * Λ * s with hTdef
  have hT : 1 ≤ T := by rw [hTdef]; nlinarith
  set cN : ℝ := Cg * s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) with hcN
  have hcN0 : 0 ≤ cN := by positivity
  have hNb : ∀ y, euclideanNorm (N (x - y)) ≤
      cN * Real.exp (-1 * euclideanSq (x - y) / (4 * T)) := fun y => by
    have h := hgb Ab hsymm hAbB s hs0 (x - y)
    have e : -(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * s) = -1 * euclideanSq (x - y) / (4 * T) := by
      rw [hTdef]
      field_simp
    rw [e] at h
    exact h
  have hFb : ∀ a, ∀ᵐ y ∂(volume : Measure (Vec d)), ‖F a y‖ ≤
      2 * Λ * cN * (euclideanNorm (Du a t y) * Real.exp (-1 * euclideanSq (x - y) / (4 * T))) :=
    fun a => by
      filter_upwards [hVb a] with y hy
      rw [Real.norm_eq_abs]
      refine (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans ?_
      calc euclideanNorm (V a y) * euclideanNorm (N (x - y))
          ≤ (2 * Λ * euclideanNorm (Du a t y)) *
              (cN * Real.exp (-1 * euclideanSq (x - y) / (4 * T))) :=
            mul_le_mul hy (hNb y) (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        _ = _ := by ring
  set B : ℝ := 2 * Λ * cN * (K * t ^ ((d : ℝ) / 4) * T ^ ((d : ℝ) / 2)) with hBdef
  have hFa : ∀ a, Integrable (F a) ∧ ∫ y, ‖F a y‖ ≤ B := fun a => by
    obtain ⟨hi, hle⟩ := hgauss P g G DxG DyG Du hD hDu a t ht x T hT
    have hFam : Measurable (F a) := hFm.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (F a) := (hi.const_mul (2 * Λ * cN)).mono' hFam.aestronglyMeasurable (hFb a)
    refine ⟨hint, ?_⟩
    calc ∫ y, ‖F a y‖ ≤ ∫ y, 2 * Λ * cN *
          (euclideanNorm (Du a t y) * Real.exp (-1 * euclideanSq (x - y) / (4 * T))) :=
          integral_mono_ae hint.norm (hi.const_mul _) (hFb a)
      _ = 2 * Λ * cN * ∫ y, euclideanNorm (Du a t y) *
          Real.exp (-1 * euclideanSq (x - y) / (4 * T)) := integral_const_mul _ _
      _ ≤ B := by rw [hBdef]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hFint : Integrable (fun p : CoefficientField d Λ × Vec d => F p.1 p.2) (P.prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun a => (hFa a).1, ?_⟩
    refine (integrable_const B).mono' hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact (hFa a).2
  have hIint : Integrable (fun a => ∫ y, F a y) P := hFint.integral_prod_left
  refine ⟨hIint.congr (Eventually.of_forall fun a => (hFeq a).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall fun a => hFeq a)]
  -- the envelope of `V` on the unit scale
  set B₁ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Λ * (K * t ^ ((d : ℝ) / 4))) with hB₁def
  have henv : ∀ᵐ a ∂P, Integrable (fun y => heatKernel 0 1 y * ‖V a y‖) ∧
      ∫ y, heatKernel 0 1 y * ‖V a y‖ ≤ B₁ := Eventually.of_forall fun a => by
    obtain ⟨hi, hle⟩ := hgauss P g G DxG DyG Du hD hDu a t ht 0 1 le_rfl
    have hm : Measurable fun y => heatKernel 0 1 y * ‖V a y‖ :=
      (measurable_heatKernel_fixed 0 1).mul (hVm.comp (measurable_const.prodMk measurable_id)).norm
    have hpt : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖heatKernel 0 1 y * ‖V a y‖‖ ≤
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Λ *
          (euclideanNorm (Du a t y) * Real.exp (-1 * euclideanSq (0 - y) / (4 * 1)))) := by
      filter_upwards [hVb a] with y hy
      have h0 : 0 ≤ heatKernel 0 1 y := (heatKernel_pos 0 one_pos y).le
      rw [Real.norm_of_nonneg (mul_nonneg h0 (norm_nonneg _)), heatKernel_zero_one_l910]
      have h1 := (norm_le_euclideanNorm_l910 (V a y)).trans hy
      have h2 : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
      have h3 := Real.exp_pos (-1 * euclideanSq (0 - y) / (4 * 1))
      calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 * euclideanSq (0 - y) / (4 * 1)) * ‖V a y‖
          ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 * euclideanSq (0 - y) / (4 * 1)) *
              (2 * Λ * euclideanNorm (Du a t y)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hbi := (hi.const_mul (2 * Λ)).const_mul ((4 * Real.pi) ^ (-(d : ℝ) / 2))
    refine ⟨hbi.mono' hm.aestronglyMeasurable hpt, ?_⟩
    calc ∫ y, heatKernel 0 1 y * ‖V a y‖
        ≤ ∫ y, (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Λ *
          (euclideanNorm (Du a t y) * Real.exp (-1 * euclideanSq (0 - y) / (4 * 1)))) :=
          integral_mono_ae (hbi.mono' hm.aestronglyMeasurable hpt) hbi
            (hpt.mono fun y hy => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hy))
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Λ * ∫ y, euclideanNorm (Du a t y) *
          Real.exp (-1 * euclideanSq (0 - y) / (4 * 1))) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ B₁ := by
          rw [hB₁def]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          simpa only [Real.one_rpow, mul_one] using hle
  -- `V(·, y)` is integrable for almost every `y`
  have hprod := integrable_prod_heatKernel_smul (z := 0) (r := 1) hVm.stronglyMeasurable
    (integrable_const B₁) henv
  have hVy : ∀ᵐ y ∂(volume : Measure (Vec d)), Integrable (fun a => V a y) P := by
    filter_upwards [hprod.prod_left_ae] with y hy
    have hpos := heatKernel_pos 0 one_pos y
    have h := hy.smul (heatKernel 0 1 y)⁻¹
    refine h.congr (Eventually.of_forall fun a => ?_)
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  -- the mean `m`
  set m : Vec d → Vec d := fun y => ∫ a, V a y ∂P with hmdef
  have hmm : Measurable m := hVm.stronglyMeasurable.integral_prod_left'.measurable
  have hswap : ∀ᵐ y ∂(volume : Measure (Vec d)), ∫ a, F a y ∂P = dot (m y) (N (x - y)) := by
    filter_upwards [hVy] with y hy
    have hcomp : ∀ i, ∫ a, V a y i ∂P = m y i := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hy
    have hint : ∀ i, Integrable (fun a => V a y i * N (x - y) i) P := fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integrable_comp hy).mul_const _
    simp only [hFdef, dot]
    rw [integral_finsetSum _ fun i _ => hint i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, hcomp i]
  rw [integral_integral_swap hFint, integral_congr_ae hswap]
  -- periodicity of `m`
  have hper : ∀ n : LatticeIndex d, ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      V a (y + latticeShift n) = V (translate (latticeShift n) a) y := fun n => by
    filter_upwards [ae_solutionGradient_translate hD hDu n ht0] with a ha
    filter_upwards [ha, ae_coefficientVersion_add a (latticeShift n)] with y h1 h2
    simp only [hVdef, h1, h2]
  have hmper : ∀ n : LatticeIndex d, ∀ᵐ y ∂(volume : Measure (Vec d)),
      m (y + latticeShift n) = m y := fun n =>
    ae_expectation_add_latticeShift hD.law.2.1 hVm.stronglyMeasurable hper n
  obtain ⟨m', hm'm, hm'per, hm'eq⟩ := exists_periodic_ae_eq_l910 hmm hmper
  have hcell := integrableOn_expectation_cell hVm.stronglyMeasurable (integrable_const B₁) henv
  have hcellm : MeasurableSet (latticeCell 1 (0 : LatticeIndex d)) := measurableSet_latticeCell 1 0
  have hm'cell : IntegrableOn m' (latticeCell 1 (0 : LatticeIndex d)) :=
    hcell.1.congr (ae_restrict_of_ae (hm'eq.mono fun y hy => hy.symm))
  have hnorm : ∫ y in latticeCell 1 (0 : LatticeIndex d), ‖m' y‖ ≤ (cellHeatLower d)⁻¹ * B₁ := by
    have e : ∫ y in latticeCell 1 (0 : LatticeIndex d), ‖m' y‖ =
        ∫ y in latticeCell 1 (0 : LatticeIndex d), ‖m y‖ :=
      integral_congr_ae (ae_restrict_of_ae (hm'eq.mono fun y hy => by simp only [hy]))
    rw [e]
    have h := hcell.2
    rwa [integral_const, probReal_univ, one_smul] at h
  have e2 : ∫ y, dot (m y) (N (x - y)) = ∫ y, dot (m' y) (N (x - y)) :=
    integral_congr_ae (hm'eq.mono fun y hy => by simp only [hy])
  rw [e2]
  have hE0 : 0 ≤ (1 + thetaError (s / 4)) ^ d - 1 := by
    have h := periodizationError_nonneg (d := d) (r := Real.sqrt s / 2) (by positivity)
    rwa [div_pow, Real.sq_sqrt hs0.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  refine (hmean Ab hsymm hAbB m' hm'm hm'per hm'cell s hs x).trans ?_
  calc Cm * (∫ y in latticeCell 1 (0 : LatticeIndex d), ‖m' y‖) * ((1 + thetaError (s / 4)) ^ d - 1)
      ≤ Cm * ((cellHeatLower d)⁻¹ * B₁) * ((1 + thetaError (s / 4)) ^ d - 1) := by
        gcongr
    _ = Cm * c₁ * t ^ ((d : ℝ) / 4) * ((1 + thetaError (s / 4)) ^ d - 1) := by
        rw [hB₁def, hc₁]; ring
    _ ≤ (Cm * c₁ + 1) * t ^ ((d : ℝ) / 4) * ((1 + thetaError (s / 4)) ^ d - 1) := by
        gcongr
        linarith

end QSH
