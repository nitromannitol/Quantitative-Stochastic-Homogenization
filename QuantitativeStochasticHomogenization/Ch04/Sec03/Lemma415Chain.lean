import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Defect
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration

/-!
# Lemma 4.15, Steps 1–3 joined: the bound of `X` by the weighted averages, on `{Y(z) < T}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the proof of Lemma 4.15, Steps 1, 2 and 3 and the start of Step 5, at one coefficient
field. With `T = √(R² - r²)`, `θ` the constant of Step 2, `tₙ = θ^{-(n+1)} T` and
`wₙ = θ^{(n+1)/2}`, on the event `{Y(z) < T}` and the event of (4.27) at `(z, R)`:

  `X ≤ c ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (Y(x)/r)^d) H_r(x)² dx`,

with `X = smoothingDefect a z R r` and `c` depending only on `d`, `Λ` and the constants `C`, `δ`
of Theorem 3.8 `(i)₁`.

* `vectorRms_sq_le_integral_heatKernel`: on `B_t(z)` the mask `Φ_{z,t}` is at least `e^{-1/4}`
  times its peak, so `‖G‖²_{L̲²(B_t(z))} ≤ ((4π)^{-d/2}|B_1|)^{-1} e^{1/4} ∫ Φ_{z,t} |G|²`.
* `vectorRms_smoothed_grad_le`: the growth hypothesis of Step 2 for `G = ∇v ∗ Φ_r`: if
  `‖∇v‖_{L̲²(B_ρ(z))} ≤ K₀` for all `ρ ≥ R` (this is (4.55)), then `‖G‖_{L̲²(B_t(z))}` is bounded
  by a multiple of `K₀` for every `t` with `R² ≤ t² + r²` (Jensen's inequality over the semigroup,
  `Φ_{z,t} ∗ Φ_r = Φ_{z,√(t²+r²)}`, and the Gaussian bound (4.54) at the centre `z`).
* `sq_tsum_mul_sqrt_le`: the Cauchy–Schwarz inequality
  `(∑ₙ wₙ Eₙ^{1/2})² ≤ (∑ₙ wₙ) ∑ₙ wₙ Eₙ`.
* `sInf_smoothed_le_weightedAverage`: Steps 2 and 3 for one `v ∈ A₁` with
  `‖∇v‖²_{L²(Φ_{z,R})} ≤ 2`: `inf_ξ ‖∇v ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})}` is at most
  `c ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (Y(x)/r)^d) H_r(x)² dx` (`gaussian_oscillation_le` with the
  `ā`-harmonic approximations of (4.50) and `E(t) = ⨍_{B_t(z)} ‖∇v‖²_{L²(Φ_{x,r})} H_r(x)² dx`,
  then (4.54) at the base centre `z`).
* `smoothingDefect_le_weightedAverage`: Step 1, (4.48), with the maximizers `v(·, Φ_{z,R}, 0, eⱼ)`,
  whose energies are at most `2` by (4.27).
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

namespace Lemma415Chain

open Lemma415Energy Lemma415Iteration Lemma415Approx

/-! ## Normalized ball norms from Gaussian ones -/

/-- On `B_t(z)` the mask `Φ_{z,t}` is at least `e^{-1/4}` times its peak, so
`‖G‖²_{L̲²(B_t(z))} ≤ ((4π)^{-d/2}|B_1|)^{-1} e^{1/4} ∫ Φ_{z,t} |G|²`. -/
theorem vectorRms_sq_le_integral_heatKernel {G : Vec d → Vec d} (z : Vec d) {t : ℝ} (ht : 0 < t)
    (hE : Integrable (fun y => heatKernel z t y * euclideanSq (G y))) :
    vectorRms volume (ball z t) G ^ 2 ≤
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1))⁻¹ *
        Real.exp (1 / 4) * ∫ y, heatKernel z t y * euclideanSq (G y) := by
  set P := heatKernelPeak d t with hP
  have hP0 : 0 < P := heatKernelPeak_pos ht.ne'
  set m := P * Real.exp (-(1 / 4)) with hm
  have hm0 : 0 < m := mul_pos hP0 (Real.exp_pos _)
  have hlow : ∀ y ∈ ball z t, m ≤ heatKernel z t y := by
    intro y hy
    have hy' : euclideanNorm (y - z) < t := hy
    rw [heatKernel_eq, hm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP0.le
    have h1 : euclideanSq (y - z) ≤ t ^ 2 := by
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (zero_le_euclideanNorm _) hy'.le 2
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hEn : 0 ≤ᵐ[volume] fun y => heatKernel z t y * euclideanSq (G y) :=
    Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg z t y) (euclideanSq_nonneg _)
  have hI : ∫ y in ball z t, euclideanSq (G y) ≤
      m⁻¹ * ∫ y, heatKernel z t y * euclideanSq (G y) := by
    calc ∫ y in ball z t, euclideanSq (G y)
        ≤ ∫ y in ball z t, m⁻¹ * (heatKernel z t y * euclideanSq (G y)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => euclideanSq_nonneg _)
            (hE.integrableOn.const_mul m⁻¹) ?_
          filter_upwards [ae_restrict_mem (measurableSet_ball z t)] with y hy
          rw [le_inv_mul_iff₀ hm0]
          exact mul_le_mul_of_nonneg_right (hlow y hy) (euclideanSq_nonneg _)
      _ = m⁻¹ * ∫ y in ball z t, heatKernel z t y * euclideanSq (G y) :=
          integral_const_mul _ _
      _ ≤ m⁻¹ * ∫ y, heatKernel z t y * euclideanSq (G y) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hE hEn) (inv_nonneg.2 hm0.le)
  have hVt := volume_real_ball_pos' z ht
  have hPV := heatKernelPeak_mul_volume_real_ball z ht
  rw [vectorRms_sq_eq]
  calc (volume.real (ball z t))⁻¹ * ∫ y in ball z t, euclideanSq (G y)
      ≤ (volume.real (ball z t))⁻¹ * (m⁻¹ * ∫ y, heatKernel z t y * euclideanSq (G y)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hVt.le)
    _ = (P * volume.real (ball z t))⁻¹ * Real.exp (1 / 4) *
          ∫ y, heatKernel z t y * euclideanSq (G y) := by
        rw [hm, Real.exp_neg]
        field_simp
    _ = _ := by rw [hPV]

/-! ## The growth hypothesis of Step 2 -/

/-- The growth of `G = ∇v ∗ Φ_r` on the balls `B_t(z)`: if `‖∇v‖_{L̲²(B_ρ(z))} ≤ K₀` for every
`ρ ≥ R` (the bound (4.55)), then for every `t > 0` with `R² ≤ t² + r²`, with `ρ = √(t² + r²)`,
`‖G‖²_{L̲²(B_t(z))} ≤ C ∫ Φ_{z,t} |G|² ≤ C ∫ Φ_{z,ρ} |∇v|² ≤ 2 C S K₀²` (Jensen's inequality over
the semigroup and `gaussian_energy_le_of_gradient_bound` at the centre `z`). -/
theorem vectorRms_smoothed_grad_le (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ} (v : HarmonicA1 a)
    (z : Vec d) {r R K₀ : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hb : ∀ ρ : ℝ, R ≤ ρ → vectorRms volume (ball z ρ) v.grad ≤ K₀) {t : ℝ} (ht : 0 < t)
    (htR : R ^ 2 ≤ t ^ 2 + r ^ 2) :
    vectorRms volume (ball z t) (fun y => ∫ x, heatKernel y r x • v.grad x) ≤
      Real.sqrt (((4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1))⁻¹ *
        Real.exp (1 / 4) * (heatShellConstant d 0 * (2 * K₀ ^ 2))) := by
  set ρ := Real.sqrt (t ^ 2 + r ^ 2) with hρdef
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρsq : ρ ^ 2 = t ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hRρ : R ≤ ρ := by
    rw [hρdef]
    exact Real.le_sqrt_of_sq_le htR
  have hm : AEStronglyMeasurable v.grad volume := v.aemeasurable_grad.aestronglyMeasurable
  have hf := v.integrable_heatKernel_mul_euclideanSq_grad hΛ z hρ0
  -- Jensen's inequality over the semigroup, with `ξ = 0`
  have hJ := integral_heatKernel_mul_euclideanSq_smoothed_sub_le z hr ht hρ0 hρsq hm hf 0
  have hJi := integrable_heatKernel_mul_euclideanSq_smoothed_sub z hr ht hρ0 hρsq hm hf 0
  simp only [sub_zero] at hJ hJi
  -- the Gaussian energy at the centre `z` and the scale `ρ ≥ R`
  obtain ⟨-, hS⟩ := gaussian_energy_le_of_gradient_bound v hρ0 hR hb
  have hRρd : (R / ρ) ^ d ≤ 1 :=
    pow_le_one₀ (div_nonneg hR.le hρ0.le) ((div_le_one hρ0).2 hRρ)
  have hS0 := heatShellConstant_pos d 0
  have hS' : ∫ y, heatKernel z ρ y * euclideanSq (v.grad y) ≤
      heatShellConstant d 0 * (2 * K₀ ^ 2) := by
    refine hS.trans (mul_le_mul_of_nonneg_left ?_ hS0.le)
    nlinarith [sq_nonneg K₀]
  have hκ : 0 ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1))⁻¹ *
      Real.exp (1 / 4) :=
    mul_nonneg (inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      measureReal_nonneg)) (Real.exp_pos _).le
  have h1 := vectorRms_sq_le_integral_heatKernel z ht hJi
  refine Real.le_sqrt_of_sq_le (h1.trans ?_)
  exact mul_le_mul_of_nonneg_left (hJ.trans hS') hκ

/-! ## Cauchy–Schwarz on `ℕ` -/

/-- **Cauchy–Schwarz on `ℕ`**: for `wₙ, Eₙ ≥ 0` with `∑ wₙ` and `∑ wₙ Eₙ` finite,
`(∑ₙ wₙ Eₙ^{1/2})² ≤ (∑ₙ wₙ) ∑ₙ wₙ Eₙ`. -/
theorem sq_tsum_mul_sqrt_le {w E : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hE : ∀ n, 0 ≤ E n)
    (hws : Summable w) (hwE : Summable fun n => w n * E n) :
    (∑' n, w n * Real.sqrt (E n)) ^ 2 ≤ (∑' n, w n) * ∑' n, w n * E n := by
  have hf2 : ∀ n, Real.sqrt (w n) ^ (2 : ℝ) = w n := fun n => by
    rw [Real.rpow_two, Real.sq_sqrt (hw n)]
  have hg2 : ∀ n, Real.sqrt (w n * E n) ^ (2 : ℝ) = w n * E n := fun n => by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg (hw n) (hE n))]
  have hfg : ∀ n, Real.sqrt (w n) * Real.sqrt (w n * E n) = w n * Real.sqrt (E n) := fun n => by
    rw [← Real.sqrt_mul (hw n), ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (hw n)]
  have hH := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (f := fun n => Real.sqrt (w n)) (g := fun n => Real.sqrt (w n * E n))
    (fun n => Real.sqrt_nonneg _) (fun n => Real.sqrt_nonneg _)
    (by simpa only [hf2] using hws) (by simpa only [hg2] using hwE)
  simp only [hf2, hg2, hfg, ← Real.sqrt_eq_rpow] at hH
  have h0 : 0 ≤ ∑' n, w n * Real.sqrt (E n) :=
    tsum_nonneg fun n => mul_nonneg (hw n) (Real.sqrt_nonneg _)
  have hW : 0 ≤ ∑' n, w n := tsum_nonneg hw
  have hQ : 0 ≤ ∑' n, w n * E n := tsum_nonneg fun n => mul_nonneg (hw n) (hE n)
  calc (∑' n, w n * Real.sqrt (E n)) ^ 2
      ≤ (Real.sqrt (∑' n, w n) * Real.sqrt (∑' n, w n * E n)) ^ 2 :=
        pow_le_pow_left₀ h0 hH 2
    _ = (∑' n, w n) * ∑' n, w n * E n := by
        rw [mul_pow, Real.sq_sqrt hW, Real.sq_sqrt hQ]

/-! ## Steps 2 and 3 for one element of `A₁` -/

/-- **Lemma 4.15, Steps 2 and 3, for one `v ∈ A₁`.** Let `A` be symmetric with
`|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, let Theorem 3.8 `(i)₁` hold at every centre `x` above `Y(x) ≥ 1`, let
`0 < r < R`, `T = √(R² - r²)`, `Y(z) ≤ R`, `H(x) = H_r(x)` (`commutatorSup a A x r`), and let
`‖∇v‖²_{L²(Φ_{z,R})} ≤ 2`. With `θ` the constant of Step 2, `tₙ = θ^{-(n+1)} T`,
`wₙ = θ^{(n+1)/2}`, if the averages `⨍_{B_{tₙ}(z)} (1 + (Y/r)^d) H²` are finite and
`∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (Y/r)^d) H²` converges, then
`inf_ξ ‖∇v ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})} ≤ c ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (Y/r)^d) H²`, with `θ` and `c`
depending only on `d`, `Λ`, `C` and `δ`. -/
theorem sInf_smoothed_le_weightedAverage (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (A : Mat d) (a : CoefficientField d Λ) (Y H : Vec d → ℝ) (v : HarmonicA1 a) (z : Vec d)
        (R r : ℝ), A.transpose = A → HomogenizedMatrixBounds A Λ →
        (∀ x, ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ ρ : ℝ, Y x ≤ ρ →
          scalarRms volume (ball x ρ) (fun y => u y - p y) ≤
            C * ρ ^ (-δ) * scalarRms volume (ball x ρ) p) →
        (∀ x, 1 ≤ Y x) → 0 < r → r < R → Y z ≤ R →
        (∀ x, H x = commutatorSup a A x r) →
        ∫ y, heatKernel z R y * euclideanSq (v.grad y) ≤ 2 →
        (∀ n : ℕ, IntegrableOn (fun x => (1 + (Y x / r) ^ d) * H x ^ 2)
          (ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)))) →
        Summable (fun n : ℕ => Real.sqrt θ ^ (n + 1) *
          ⨍ x in ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)),
            (1 + (Y x / r) ^ d) * H x ^ 2) →
        sInf (Set.range fun ξ : Vec d =>
          ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
            euclideanNorm ((∫ x, heatKernel y r x • v.grad x) - ξ) ^ 2) ≤
          c * ∑' n : ℕ, Real.sqrt θ ^ (n + 1) *
            ⨍ x in ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)),
              (1 + (Y x / r) ^ d) * H x ^ 2 := by
  obtain ⟨θ, hθ0, hθ1, Cg, hCg, hosc⟩ := gaussian_oscillation_le hd hΛ
  obtain ⟨C₅, -, h455⟩ := energy_growth_at_centre hd hΛ hC hδ
  obtain ⟨C₆, hC₆, h454⟩ := gaussian_energy_at_base_centre hd hΛ hC hδ
  have hsθ0 : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ0
  have hsθ1 : Real.sqrt θ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hθ1
  have hws : Summable fun n : ℕ => Real.sqrt θ ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hsθ0.le hsθ1)
  have hW0 : 0 < ∑' n : ℕ, Real.sqrt θ ^ (n + 1) :=
    hws.tsum_pos (fun n => by positivity) 0 (by positivity)
  refine ⟨θ, hθ0, hθ1, Cg * (∑' n : ℕ, Real.sqrt θ ^ (n + 1)) * (2 * C₆), by positivity, ?_⟩
  intro A a Y H v z R r hsym hbd h38 hY1 hr0 hrR hYz hH hER hint hsum
  have hR0 : 0 < R := hr0.trans hrR
  set T := Real.sqrt (R ^ 2 - r ^ 2) with hTdef
  have hT0 : 0 < T := Real.sqrt_pos.2 (by nlinarith)
  have hTsq : T ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  -- the Gaussian energies of `v` and the smoothed gradient `G = ∇v ∗ Φ_r`
  have hE : ∀ (x : Vec d) (ρ : ℝ), 0 < ρ →
      Integrable (fun y => heatKernel x ρ y * euclideanSq (v.grad y)) := fun x ρ hρ =>
    v.integrable_heatKernel_mul_euclideanSq_grad hΛ x hρ
  obtain ⟨-, hgrad⟩ := v.gradient_heat_convolution hE hr0
  set G : Vec d → Vec d := fun y => ∫ x, heatKernel y r x • v.grad x with hGdef
  have hGc : Continuous G := by
    have hr' : 0 < Real.sqrt 2 * r := by positivity
    exact continuous_heatKernel_average v.aemeasurable_grad.aestronglyMeasurable hr0 fun p =>
      hE p _ hr'
  have hG2 : ∀ ρ : ℝ, MemLp G 2 (volume.restrict (ball z ρ)) := fun ρ =>
    memLp_restrict_ball_of_continuous hGc z ρ
  -- `E(t) = ⨍_{B_t(z)} ‖∇v‖²_{L²(Φ_{x,r})} H_r(x)² dx`
  set E : ℝ → ℝ := fun t => ⨍ x in ball z t,
    (∫ y, heatKernel x r y * euclideanSq (v.grad y)) * commutatorSup a A x r ^ 2 with hEdef
  have hE0 : ∀ t, 0 ≤ E t := fun t => by
    simp only [hEdef, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun x =>
      mul_nonneg (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y)
        (euclideanSq_nonneg _)) (sq_nonneg _))
  -- (4.50): the `ā`-harmonic approximations
  have hharm : ∀ t : ℝ, T ≤ t → ∃ (h : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball z t) h g ∧
      HasWeakDivergence (ball z t) (fun y => A.mulVec (g y)) (fun _ => 0) ∧
      vectorRms volume (ball z t) (fun y => G y - g y) ^ 2 ≤ 1 * E t := by
    intro t ht
    have ht0 : 0 < t := hT0.trans_le ht
    obtain ⟨h, g, hH1, hdiv, -, hI, -⟩ :=
      v.lemma_4_15_harmonicApproximation hΛ (by omega) hsym hbd hr0 z ht0
    refine ⟨h, g, hH1, hdiv, ?_⟩
    simp only [hgrad] at hI
    rw [vectorRms_sq_eq, one_mul, hEdef]
    simp only [setAverage_eq, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hI (inv_nonneg.2 measureReal_nonneg)
  -- the growth hypothesis, from (4.55) at `z`
  have hb := h455 A a z (Y z) (hY1 z) (h38 z) v R hYz (hE z R hR0)
  have hK : ∀ t : ℝ, T ≤ t → vectorRms volume (ball z t) G ≤
      Real.sqrt (((4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1))⁻¹ *
        Real.exp (1 / 4) * (heatShellConstant d 0 *
          (2 * (C₅ * Real.sqrt (∫ y, heatKernel z R y * euclideanSq (v.grad y))) ^ 2))) := by
    intro t ht
    have ht0 : 0 < t := hT0.trans_le ht
    exact vectorRms_smoothed_grad_le hΛ v z hr0 hR0 hb ht0 (by nlinarith)
  -- (4.54) at the base centre `z`, averaged over the balls `B_{tₙ}(z)`
  set t : ℕ → ℝ := fun n => θ⁻¹ ^ (n + 1) * T with htdef
  set w : ℕ → ℝ := fun n => Real.sqrt θ ^ (n + 1) with hwdef
  set M : ℕ → ℝ := fun n => ⨍ x in ball z (t n), (1 + (Y x / r) ^ d) * H x ^ 2 with hMdef
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hEM : ∀ n, E (t n) ≤ 2 * C₆ * M n := by
    intro n
    simp only [hEdef, hMdef, setAverage_eq, smul_eq_mul]
    suffices hI : ∫ x in ball z (t n),
        (∫ y, heatKernel x r y * euclideanSq (v.grad y)) * commutatorSup a A x r ^ 2 ≤
        ∫ x in ball z (t n), 2 * C₆ * ((1 + (Y x / r) ^ d) * H x ^ 2) by
      rw [integral_const_mul] at hI
      have h := mul_le_mul_of_nonneg_left hI
        (inv_nonneg.2 (measureReal_nonneg (μ := volume) (s := ball z (t n))))
      linarith
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y)
        (euclideanSq_nonneg _)) (sq_nonneg _)) ((hint n).const_mul (2 * C₆))
      (Eventually.of_forall fun x => ?_)
    obtain ⟨-, hx⟩ := h454 A a z x (Y z) (Y x) (hY1 z) (hY1 x) (h38 z) (h38 x) v R r hYz hr0
      (hE z R hR0)
    have hYx : 0 ≤ 1 + (Y x / r) ^ d := by
      have : 0 ≤ Y x := zero_le_one.trans (hY1 x)
      positivity
    have h1 : ∫ y, heatKernel x r y * euclideanSq (v.grad y) ≤ 2 * C₆ * (1 + (Y x / r) ^ d) := by
      refine hx.trans ?_
      have := mul_le_mul_of_nonneg_left hER (mul_nonneg hC₆.le hYx)
      linarith
    simp only [← hH x]
    calc (∫ y, heatKernel x r y * euclideanSq (v.grad y)) * H x ^ 2
        ≤ 2 * C₆ * (1 + (Y x / r) ^ d) * H x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * C₆ * ((1 + (Y x / r) ^ d) * H x ^ 2) := by ring
  have hwE : Summable fun n => w n * E (t n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n) (hE0 _))
      (fun n => by
        have := mul_le_mul_of_nonneg_left (hEM n) (hw0 n)
        calc w n * E (t n) ≤ w n * (2 * C₆ * M n) := this
          _ = 2 * C₆ * (w n * M n) := by ring)
      (hsum.mul_left (2 * C₆))
  have hwsE : Summable fun n => w n * Real.sqrt (E (t n)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n) (Real.sqrt_nonneg _))
      (fun n => by
        have hs := Real.sq_sqrt (hE0 (t n))
        have h := mul_le_mul_of_nonneg_left
          (show Real.sqrt (E (t n)) ≤ (1 + E (t n)) / 2 by
            nlinarith [sq_nonneg (Real.sqrt (E (t n)) - 1)]) (hw0 n)
        calc w n * Real.sqrt (E (t n)) ≤ w n * ((1 + E (t n)) / 2) := h
          _ = (w n + w n * E (t n)) / 2 := by ring)
      ((hws.add hwE).div_const 2)
  -- Step 2: the Gaussian oscillation bound
  obtain ⟨-, hG⟩ := hosc A hsym hbd G z T 1 _ E hT0 zero_le_one hG2 hK hharm hwsE
  -- the infimum over `ξ` is at most the value at the mean `(G)_{B_T(z)}`
  have hinf : sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z T y * euclideanNorm ((∫ x, heatKernel y r x • v.grad x) - ξ) ^ 2) ≤
      ∫ y, heatKernel z T y * euclideanSq (G y - vectorMean (ball z T) G) := by
    have hbdd : BddBelow (Set.range fun ξ : Vec d =>
        ∫ y, heatKernel z T y * euclideanNorm ((∫ x, heatKernel y r x • v.grad x) - ξ) ^ 2) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨ξ, rfl⟩
      exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg z T y) (sq_nonneg _)
    refine (csInf_le hbdd ⟨vectorMean (ball z T) G, rfl⟩).trans (le_of_eq ?_)
    simp only [euclideanNorm_sq, hGdef]
  -- Cauchy–Schwarz and the comparison `E(tₙ) ≤ 2 C₆ Mₙ`
  have hCS := sq_tsum_mul_sqrt_le hw0 (fun n => hE0 (t n)) hws hwE
  have hQ : ∑' n, w n * E (t n) ≤ 2 * C₆ * ∑' n, w n * M n := by
    rw [← tsum_mul_left]
    refine hwE.tsum_le_tsum (fun n => ?_) (hsum.mul_left (2 * C₆))
    have := mul_le_mul_of_nonneg_left (hEM n) (hw0 n)
    calc w n * E (t n) ≤ w n * (2 * C₆ * M n) := this
      _ = 2 * C₆ * (w n * M n) := by ring
  have hW : 0 ≤ ∑' n, w n := tsum_nonneg hw0
  calc _ ≤ ∫ y, heatKernel z T y * euclideanSq (G y - vectorMean (ball z T) G) := hinf
    _ ≤ Cg * 1 * (∑' n, w n * Real.sqrt (E (t n))) ^ 2 := hG
    _ ≤ Cg * 1 * ((∑' n, w n) * ∑' n, w n * E (t n)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ Cg * 1 * ((∑' n, w n) * (2 * C₆ * ∑' n, w n * M n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hW) (by positivity)
    _ = _ := by ring

end Lemma415Chain

open Lemma415Chain

/-! ## Steps 1–3 joined -/

/-- **Lemma 4.15, Steps 1–3 joined, at one coefficient field.** On the event of (4.27) at `(z, R)`
(the conclusion (4.10) of Proposition 4.3 at `Φ_{z,R}` with error `ε ≤ 1/(4Λ)`, and the description
of `A₁` and of the mask used by Lemma 4.4), where Theorem 3.8 `(i)₁` holds at every centre `x` above
`Y(x) ≥ 1` (the field `thm38_i` of `IsMinimalScale`, with `ā = S.homogenized`), for
`1 ≤ r ≤ R/√2`, `T = √(R² - r²)` and `Y(z) < T`, with `H(x) = H_r(x)`, `tₙ = θ^{-(n+1)} T` and
`wₙ = θ^{(n+1)/2}`:
`X ≤ c ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (Y(x)/r)^d) H_r(x)² dx`, whenever the averages are finite and the
series converges. The constants `θ ∈ (0, 1)` and `c > 0` depend only on `d`, `Λ`, `C` and `δ`. -/
theorem smoothingDefect_le_weightedAverage (hd : 2 ≤ d) (hΛ : 1 < Λ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P : Measure (CoefficientField d Λ)) (S : HomogenizationData P) (a : CoefficientField d Λ)
        (Y H : CoefficientField d Λ → Vec d → ℝ) (z : Vec d) (R r ε : ℝ),
        J1Structure S a → J1Mask S a (heatKernel z R) →
        HomogenizedMatrixBounds S.homogenized Λ → S.homogenized.transpose = S.homogenized →
        ε ≤ 1 / (4 * Λ) →
        (∀ p q : Vec d, |J1Heat a z R p q - homogenizedJ1 S.homogenized p q| ≤
          ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) →
        (∀ x, ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys S.homogenized 1,
          ∀ ρ : ℝ, Y a x ≤ ρ →
            scalarRms volume (ball x ρ) (fun y => u y - p y) ≤
              C * ρ ^ (-δ) * scalarRms volume (ball x ρ) p) →
        (∀ x, 1 ≤ Y a x) → 1 ≤ r → r ≤ R / Real.sqrt 2 → Y a z < Real.sqrt (R ^ 2 - r ^ 2) →
        (∀ x, H a x = commutatorSup a S.homogenized x r) →
        (∀ n : ℕ, IntegrableOn (fun x => (1 + (Y a x / r) ^ d) * H a x ^ 2)
          (ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)))) →
        Summable (fun n : ℕ => Real.sqrt θ ^ (n + 1) *
          ⨍ x in ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)),
            (1 + (Y a x / r) ^ d) * H a x ^ 2) →
        smoothingDefect a z R r ≤
          c * ∑' n : ℕ, Real.sqrt θ ^ (n + 1) *
            ⨍ x in ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)),
              (1 + (Y a x / r) ^ d) * H a x ^ 2 := by
  have hΛ1 : 1 ≤ Λ := hΛ.le
  obtain ⟨θ, hθ0, hθ1, c₁, hc₁, hone⟩ := sInf_smoothed_le_weightedAverage hd hΛ1 hC hδ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨θ, hθ0, hθ1, 2 * Λ ^ 2 * d * c₁, by positivity, ?_⟩
  intro P S a Y H z R r ε hS hΨ hA hsym hε hJ h38 hY1 hr1 hrR hYz hH hint hsum
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hRr : r < R := by
    have h := (le_div_iff₀ (zero_lt_one.trans hs2)).1 hrR
    nlinarith
  have hTR : Real.sqrt (R ^ 2 - r ^ 2) ≤ R := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hYzR : Y a z ≤ R := (hYz.trans_le hTR).le
  -- the maximizers `v(·, Φ_{z,R}, 0, eⱼ)`
  choose v hv using fun j : Fin d => hS.exists_isJ1Maximizer hΨ 0 (unitVector j)
  have hX := smoothingDefect_le_sum_maximizers hr0 hRr hS hΨ hA hΛ1 hε hJ fun j => (hv j).1
  -- (4.27): `‖∇vⱼ‖²_{L²(Φ_{z,R})} ≤ 2`
  have hER : ∀ j, ∫ y, heatKernel z R y * euclideanSq ((v j).grad y) ≤ 2 := by
    intro j
    obtain ⟨-, -, hup⟩ := IsJ1Maximizer.norm_bounds_heatKernel hS hΨ hA hΛ1 hε hJ (hv j).1
    rw [euclideanNorm_unitVector, mul_one, Real.sqrt_le_sqrt_iff zero_le_two] at hup
    simpa only [euclideanNorm_sq] using hup
  have hB : ∀ j, sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
        euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξ) ^ 2) ≤
      c₁ * ∑' n : ℕ, Real.sqrt θ ^ (n + 1) *
        ⨍ x in ball z (θ⁻¹ ^ (n + 1) * Real.sqrt (R ^ 2 - r ^ 2)),
          (1 + (Y a x / r) ^ d) * H a x ^ 2 := fun j =>
    hone S.homogenized a (Y a) (H a) (v j) z R r hsym hA h38 hY1 hr0 hRr hYzR hH (hER j) hint
      hsum
  refine hX.trans ?_
  have hsumB := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hB j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumB
  have hΛ2 : 0 ≤ 2 * Λ ^ 2 := by positivity
  calc 2 * Λ ^ 2 * _ ≤ 2 * Λ ^ 2 * (d * (c₁ * _)) := mul_le_mul_of_nonneg_left hsumB hΛ2
    _ = _ := by ring

end QSH

end
