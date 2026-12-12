import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Family
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Expect
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Locality
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityOf
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Kernels

/-!
# Lemma 9.10, Step 2: the densities `h`, `h_r` and their sizes

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2 (AKM.txt 22704-22800), on the `z`-side
(erratum L910-S2): `h(z) = u(t/2, z)W(z)`, `h_r(z) = u′(r, t/2, z)W_r(z)`.

* `exists_abs_fluxDensity_le`, `measurable_fluxDensity_l910`: `|h(z)| ⩽ M t^{−1}s^{−1/2}(t/2 + s)^{−d/2}
  e^{−α|z−x|²/(4(t/2+s))}` (`|u(t/2)| ⩽ C t^{−1/2}` and the quenched bound), `h` measurable in `z`.
* `measurable_localizedDensity_l910`: `h_r` measurable in `z`.
* `integral_sq_errorGauss_le`, `integral_sq_heatKernel_le`: the `L²` norms of the Gaussians of
  Lemma 9.4 and of `Φ(2Λ(t+s), · − x)`, `⩽ C s^{−d/2}`.
* `thetaError_le_mul_exp_quarter`, `one_add_pow_sub_one_le_l910`: the mean term `(1 + θ(s/4))^d − 1`
  is exponentially small in `s`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `(T^{−d/2})² T^{d/2} = T^{−d/2}`. -/
theorem rpow_sq_mul_rpow_l910 {T : ℝ} (hT : 0 < T) :
    (T ^ (-(d : ℝ) / 2)) ^ 2 * T ^ ((d : ℝ) / 2) = T ^ (-(d : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
  congr 1
  push_cast
  ring

/-! ## The mean term -/

/-- For `u ⩾ 1/4`, `θ(u) ⩽ θ(1/4) exp(−4π²(u − 1/4))`. -/
theorem thetaError_le_mul_exp_quarter {u : ℝ} (hu : 1 / 4 ≤ u) :
    thetaError u ≤ thetaError (1 / 4) * Real.exp (-(4 * Real.pi ^ 2 * (u - 1 / 4))) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  rw [thetaError_eq_tsum_ite hu0, thetaError_eq_tsum_ite hq, ← tsum_mul_right]
  have hs1 : Summable fun k : ℤ => (if k = 0 then 0 else
      Real.exp (-(4 * Real.pi ^ 2 * (1 / 4) * (k : ℝ) ^ 2))) *
        Real.exp (-(4 * Real.pi ^ 2 * (u - 1 / 4))) := by
    refine Summable.mul_right _ ?_
    refine (summable_thetaTerm hq).of_nonneg_of_le
      (fun k => by split_ifs; exacts [le_rfl, (Real.exp_pos _).le]) fun k => ?_
    split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine Summable.tsum_le_tsum (fun k => ?_) ?_ hs1
  · split_ifs with hk
    · simp
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ k ^ 2 := by
          rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        exact_mod_cast this
      have hπ : 0 ≤ 4 * Real.pi ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hk1 (mul_nonneg hπ (sub_nonneg.mpr hu))]
  · refine (summable_thetaTerm hu0).of_nonneg_of_le
      (fun k => by split_ifs; exacts [le_rfl, (Real.exp_pos _).le]) fun k => ?_
    split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- `(1 + θ)^d − 1 ⩽ dθ e^{dθ}` for `θ ⩾ 0`. -/
theorem one_add_pow_sub_one_le_l910 {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 + θ) ^ d - 1 ≤ d * θ * Real.exp (d * θ) := by
  have h1 : (1 + θ) ^ d ≤ Real.exp (d * θ) := by
    calc (1 + θ) ^ d ≤ Real.exp θ ^ d := by
          gcongr
          linarith [Real.add_one_le_exp θ]
      _ = Real.exp (d * θ) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp (d * θ) - 1 ≤ d * θ * Real.exp (d * θ) := by
    have h := Real.add_one_le_exp (-(d * θ))
    have he : Real.exp (-(d * θ)) * Real.exp (d * θ) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos (d * θ)
    nlinarith
  linarith

/-! ## The density `h` -/

/-- `h(a, ·) = u(t/2, ·)W(a, ·)` is measurable. -/
theorem measurable_fluxDensity_l910 {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (A : Mat d) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    (x : Vec d) (a : CoefficientField d Λ) :
    Measurable fun z => semigroupSolution g DyG a τ z *
      ∫ y, dot ((A - a y).mulVec (DxG a τ y z)) (gradient (homogenizedHeatKernel A s) (x - y)) := by
  have hUm := (measurable_semigroupSolution_uncurry hD τ).comp
    (measurable_id.prodMk measurable_const : Measurable fun z : Vec d => (z, a))
  have hWm := (measurable_lemma910Inner hD A τ s hs x).comp
    (measurable_id.prodMk measurable_const : Measurable fun z : Vec d => (z, a))
  have he : (fun z => ∫ y, dot ((A - a y).mulVec (DxG a τ y z))
      (gradient (homogenizedHeatKernel A s) (x - y))) = fun z =>
      ∫ y, dot ((A - coefficientVersion a y).mulVec (DyG a τ z y))
        (gradient (homogenizedHeatKernel A s) (x - y)) := by
    funext z
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq a, ae_gradX_eq_gradY hD a hτ z] with y h1 h2
    simp only [h2, h1]
  have hW' : Measurable fun z => ∫ y, dot ((A - a y).mulVec (DxG a τ y z))
      (gradient (homogenizedHeatKernel A s) (x - y)) := by
    rw [he]; exact hWm
  exact hUm.mul hW'

/-- `h_r(a, ·) = u′(r, τ, ·)W_r(a, ·)` is measurable. -/
theorem measurable_localizedDensity_l910 {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) {C₀ r : ℝ}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C₀ r G DyG Pr DPr) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (r ^ 2))
    (A : Mat d) {s : ℝ} (hs : 0 < s) (x : Vec d) (a : CoefficientField d Λ) :
    Measurable fun z => semigroupSolution g DPr a τ z *
      ∫ y, dot ((A - a y).mulVec (DPr a τ z y)) (gradient (homogenizedHeatKernel A s) (x - y)) := by
  have hK := hL.measurable_gradient hτ
  have hUm := (measurable_semigroupSolution_of_kernel hD hK).comp
    (measurable_id.prodMk measurable_const : Measurable fun z : Vec d => (z, a))
  have hWm := (measurable_localizedInner_l910 (D := fun a z y => DPr a τ z y) hK A hs x).comp
    (measurable_id.prodMk measurable_const : Measurable fun z : Vec d => (z, a))
  have he : (fun z => ∫ y, dot ((A - a y).mulVec (DPr a τ z y))
      (gradient (homogenizedHeatKernel A s) (x - y))) = fun z =>
      ∫ y, dot ((A - coefficientVersion a y).mulVec (DPr a τ z y))
        (gradient (homogenizedHeatKernel A s) (x - y)) := by
    funext z
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq a] with y h1
    simp only [h1]
  have hW' : Measurable fun z => ∫ y, dot ((A - a y).mulVec (DPr a τ z y))
      (gradient (homogenizedHeatKernel A s) (x - y)) := by
    rw [he]; exact hWm
  exact hUm.mul hW'

/-- **The size of `h`**: `|u(t/2, z)W(z)| ⩽ M t^{−1}s^{−1/2}(t/2 + s)^{−d/2}e^{−α|z−x|²/(4(t/2+s))}`,
`α = (2Λ)⁻¹`, from `|u(t/2)| ⩽ C(t/2)^{−1/2}` and the quenched bound. -/
theorem exists_abs_fluxDensity_le (hE1 : propositionE1_statement d Λ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hq : quenchedGreenGradient_9_10_statement) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ t s : ℝ, 0 < t → t / 2 ≤ s → ∀ (x : Vec d) (a : CoefficientField d Λ) (z : Vec d),
        |semigroupSolution g DyG a (t / 2) z *
            ∫ y, dot ((homogenizedMatrix P - a y).mulVec (DxG a (t / 2) y z))
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))| ≤
          M * t⁻¹ * s ^ (-(1 / 2 : ℝ)) * (t / 2 + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (t / 2 + s))) := by
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨Cq, hCq0, hCq⟩ := hq d hd Λ hΛ _ hα
  obtain ⟨Mu, hMu0, hMu⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  refine ⟨2 * Mu * Cq, by positivity, ?_⟩
  intro P g G DxG DyG hD t s ht hts x a z
  set Ab := homogenizedMatrix P with hAb
  have hsymm : Ab.transpose = Ab := homogenizedMatrix_transpose hD.law hΛ0.le
  have hAbd : ∀ ξ, euclideanSq ξ ≤ dot ξ (Ab.mulVec ξ) ∧ dot ξ (Ab.mulVec ξ) ≤ Λ * euclideanSq ξ :=
    fun ξ => ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0.le ξ).2⟩
  have hτ : 0 < t / 2 := by positivity
  set B : ℝ := Cq * (t / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) *
    (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (t / 2 + s)))
    with hBdef
  have hB0 : 0 ≤ B := by
    have : 0 < s := lt_of_lt_of_le hτ hts
    positivity
  have hWB : |∫ y, dot ((Ab - a y).mulVec (DxG a (t / 2) y z))
      (gradient (homogenizedHeatKernel Ab s) (x - y))| ≤ B := by
    have hb := hCq a Ab hsymm hAbd (G a) (DxG a) (DyG a) (hD.green a) (hD.sliceGradX a) (t / 2) s
      hτ hts x z
    have h1 := norm_integral_le_lintegral_norm (μ := volume) (fun y =>
      dot ((Ab - a y).mulVec (DxG a (t / 2) y z)) (gradient (homogenizedHeatKernel Ab s) (x - y)))
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (ENNReal.toReal_le_of_le_ofReal hB0 hb)
  have hU := hMu P g G DxG DyG hD a (t / 2) hτ z
  rw [abs_mul]
  calc |semigroupSolution g DyG a (t / 2) z| * |∫ y, dot ((Ab - a y).mulVec (DxG a (t / 2) y z))
        (gradient (homogenizedHeatKernel Ab s) (x - y))|
      ≤ Mu / Real.sqrt (t / 2) * B := mul_le_mul hU hWB (abs_nonneg _) (by positivity)
    _ = 2 * Mu * Cq * t⁻¹ * s ^ (-(1 / 2 : ℝ)) * (t / 2 + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (t / 2 + s))) := by
        have hτr : (t / 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t / 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ.le]
        have hsq : (Real.sqrt (t / 2))⁻¹ * (Real.sqrt (t / 2))⁻¹ = 2 * t⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hτ.le]
          field_simp
        rw [hBdef, hτr, div_eq_mul_inv]
        calc Mu * (Real.sqrt (t / 2))⁻¹ * (Cq * (Real.sqrt (t / 2))⁻¹ * s ^ (-(1 / 2 : ℝ)) *
              (t / 2 + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (t / 2 + s))))
            = Mu * Cq * ((Real.sqrt (t / 2))⁻¹ * (Real.sqrt (t / 2))⁻¹) * s ^ (-(1 / 2 : ℝ)) *
              (t / 2 + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (t / 2 + s))) := by ring
          _ = _ := by rw [hsq]; ring

/-! ## `L²` norms of the Gaussians -/

/-- The Gaussian `L²` bound for the error of Lemma 9.4:
`∫ (T^{−d/2}e^{−α|z−x|²/(4T)} + s^{−d/2}e^{−β|x−z|²/(8s)})² ⩽ C s^{−d/2}` for `s ⩽ T`, and the
integrability of the sum and its square. -/
theorem integral_sq_errorGauss_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {T s : ℝ} (hs : 0 < s)
    (hsT : s ≤ T) (x : Vec d) :
    Integrable (fun z : Vec d => T ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (z - x)) / (4 * T)) +
      s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s))) ∧
    Integrable (fun z : Vec d => (T ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (z - x)) / (4 * T)) +
      s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s))) ^ 2) ∧
    ∫ z : Vec d, (T ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - x)) / (4 * T)) +
      s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s))) ^ 2 ≤
      (2 * (4 * Real.pi * (1 / (2 * α))) ^ ((d : ℝ) / 2) +
        2 * (4 * Real.pi * (2 / (2 * β))) ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ) / 2) := by
  have hT : 0 < T := lt_of_lt_of_le hs hsT
  set G1 : Vec d → ℝ := fun z => Real.exp (-α * euclideanSq (z - x) / (4 * T)) with hG1
  set G2 : Vec d → ℝ := fun z => Real.exp (-β * euclideanSq (z - x) / (4 * (2 * s))) with hG2
  have e1 : ∀ z, Real.exp (-(α * euclideanSq (z - x)) / (4 * T)) = G1 z := fun z => by
    simp only [hG1, neg_mul]
  have e2 : ∀ z, Real.exp (-β * euclideanSq (x - z) / (8 * s)) = G2 z := fun z => by
    simp only [hG2, euclideanSq_sub_comm_l910 x z]
    congr 2; ring
  simp only [e1, e2]
  obtain ⟨hi1, -⟩ := integral_exp_neg_euclideanSq_sub_l910 (d := d) hα hT x
  obtain ⟨hi2, -⟩ := integral_exp_neg_euclideanSq_sub_l910 (d := d) hβ (by positivity : 0 < 2 * s) x
  obtain ⟨hq1, hv1⟩ := integral_sq_exp_neg_euclideanSq_sub (d := d) hα hT x
  obtain ⟨hq2, hv2⟩ := integral_sq_exp_neg_euclideanSq_sub (d := d) hβ (by positivity : 0 < 2 * s) x
  set a1 : ℝ := T ^ (-(d : ℝ) / 2)
  set a2 : ℝ := s ^ (-(d : ℝ) / 2)
  have hsum : Integrable fun z => a1 * G1 z + a2 * G2 z := (hi1.const_mul a1).add (hi2.const_mul a2)
  have hsq : Integrable fun z => 2 * a1 ^ 2 * G1 z ^ 2 + 2 * a2 ^ 2 * G2 z ^ 2 :=
    (hq1.const_mul _).add (hq2.const_mul _)
  have hle : ∀ z, (a1 * G1 z + a2 * G2 z) ^ 2 ≤ 2 * a1 ^ 2 * G1 z ^ 2 + 2 * a2 ^ 2 * G2 z ^ 2 :=
    fun z => by nlinarith [sq_nonneg (a1 * G1 z - a2 * G2 z)]
  have hm : Measurable fun z => (a1 * G1 z + a2 * G2 z) ^ 2 := by
    have h1 : Measurable G1 := Real.measurable_exp.comp
      ((measurable_const.mul (measurable_euclideanSq_sub_l910 x)).div_const _)
    have h2 : Measurable G2 := Real.measurable_exp.comp
      ((measurable_const.mul (measurable_euclideanSq_sub_l910 x)).div_const _)
    exact ((measurable_const.mul h1).add (measurable_const.mul h2)).pow_const 2
  have hsq' : Integrable fun z => (a1 * G1 z + a2 * G2 z) ^ 2 :=
    hsq.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨hsum, hsq', ?_⟩
  have hT2 : a1 ^ 2 * (4 * Real.pi * (T / (2 * α))) ^ ((d : ℝ) / 2) ≤
      (4 * Real.pi * (1 / (2 * α))) ^ ((d : ℝ) / 2) * a2 := by
    have : a1 ^ 2 * (4 * Real.pi * (T / (2 * α))) ^ ((d : ℝ) / 2) =
        (4 * Real.pi * (1 / (2 * α))) ^ ((d : ℝ) / 2) * T ^ (-(d : ℝ) / 2) := by
      have e : 4 * Real.pi * (T / (2 * α)) = (4 * Real.pi * (1 / (2 * α))) * T := by ring
      rw [e, Real.mul_rpow (by positivity) hT.le, ← rpow_sq_mul_rpow_l910 (d := d) hT]
      ring
    rw [this]
    gcongr
    exact Real.rpow_le_rpow_of_nonpos hs hsT (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hS2 : a2 ^ 2 * (4 * Real.pi * (2 * s / (2 * β))) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * (2 / (2 * β))) ^ ((d : ℝ) / 2) * a2 := by
    have e : 4 * Real.pi * (2 * s / (2 * β)) = (4 * Real.pi * (2 / (2 * β))) * s := by ring
    have h := rpow_sq_mul_rpow_l910 (d := d) hs
    rw [e, Real.mul_rpow (by positivity) hs.le]
    calc a2 ^ 2 * ((4 * Real.pi * (2 / (2 * β))) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2))
        = (4 * Real.pi * (2 / (2 * β))) ^ ((d : ℝ) / 2) *
            ((s ^ (-(d : ℝ) / 2)) ^ 2 * s ^ ((d : ℝ) / 2)) := by ring
      _ = _ := by rw [h]
  calc ∫ z, (a1 * G1 z + a2 * G2 z) ^ 2 ≤ ∫ z, (2 * a1 ^ 2 * G1 z ^ 2 + 2 * a2 ^ 2 * G2 z ^ 2) :=
        integral_mono hsq' hsq hle
    _ = 2 * (a1 ^ 2 * (4 * Real.pi * (T / (2 * α))) ^ ((d : ℝ) / 2)) +
          2 * (a2 ^ 2 * (4 * Real.pi * (2 * s / (2 * β))) ^ ((d : ℝ) / 2)) := by
        rw [integral_add (hq1.const_mul _) (hq2.const_mul _), integral_const_mul,
          integral_const_mul, hv1, hv2]
        ring
    _ ≤ _ := by rw [hS2]; nlinarith

/-- `∫ Φ(2Λ(t+s), z − x)² dz ⩽ s^{−d/2}` (`Λ ⩾ 1`, `t ⩾ 0`), and `Φ(·)²` is integrable. -/
theorem integral_sq_heatKernel_le (hΛ : 1 ≤ Λ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (x : Vec d) :
    Integrable (fun z : Vec d => euclideanHeatKernel (2 * Λ * (t + s)) (z - x)) ∧
    Integrable (fun z : Vec d => euclideanHeatKernel (2 * Λ * (t + s)) (z - x) ^ 2) ∧
    ∫ z : Vec d, euclideanHeatKernel (2 * Λ * (t + s)) (z - x) ^ 2 ≤ s ^ (-(d : ℝ) / 2) := by
  set T : ℝ := 2 * Λ * (t + s) with hT
  have hT0 : 0 < T := by positivity
  have hsT : s ≤ T := by nlinarith
  have e : ∀ z : Vec d, euclideanHeatKernel T (z - x) =
      (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-1 * euclideanSq (z - x) / (4 * T)) := by
    intro z; unfold euclideanHeatKernel; congr 2; ring
  simp only [e]
  obtain ⟨hi, -⟩ := integral_exp_neg_euclideanSq_sub_l910 (d := d) one_pos hT0 x
  obtain ⟨hq, hv⟩ := integral_sq_exp_neg_euclideanSq_sub (d := d) one_pos hT0 x
  refine ⟨hi.const_mul _, ?_, ?_⟩
  · have := hq.const_mul (((4 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only; ring
  · have e2 : ∀ z : Vec d, ((4 * Real.pi * T) ^ (-(d : ℝ) / 2) *
        Real.exp (-1 * euclideanSq (z - x) / (4 * T))) ^ 2 =
        ((4 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2 *
          Real.exp (-1 * euclideanSq (z - x) / (4 * T)) ^ 2 := fun z => by ring
    simp only [e2]
    rw [integral_const_mul, hv]
    have hpos : 0 < 4 * Real.pi * T := by positivity
    have e3 : ((4 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2 * (4 * Real.pi * (T / (2 * 1))) ^ ((d : ℝ) / 2)
        = (2⁻¹ : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * T) ^ (-(d : ℝ) / 2) := by
      have e4 : 4 * Real.pi * (T / (2 * 1)) = 2⁻¹ * (4 * Real.pi * T) := by ring
      have h := rpow_sq_mul_rpow_l910 (d := d) hpos
      rw [e4, Real.mul_rpow (by norm_num) hpos.le]
      calc ((4 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2 * ((2⁻¹ : ℝ) ^ ((d : ℝ) / 2) *
            (4 * Real.pi * T) ^ ((d : ℝ) / 2))
          = (2⁻¹ : ℝ) ^ ((d : ℝ) / 2) * (((4 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2 *
            (4 * Real.pi * T) ^ ((d : ℝ) / 2)) := by ring
        _ = _ := by rw [h]
    rw [e3]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : (2⁻¹ : ℝ) ^ ((d : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have h2 : (4 * Real.pi * T) ^ (-(d : ℝ) / 2) ≤ s ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hs (by nlinarith [Real.pi_gt_three]) (by linarith)
    calc (2⁻¹ : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * T) ^ (-(d : ℝ) / 2)
        ≤ 1 * s ^ (-(d : ℝ) / 2) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = s ^ (-(d : ℝ) / 2) := one_mul _

end QSH
