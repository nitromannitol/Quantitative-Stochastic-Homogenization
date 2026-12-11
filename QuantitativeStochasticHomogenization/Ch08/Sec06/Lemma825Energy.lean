import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825
import QuantitativeStochasticHomogenization.AppE.GreenSemigroup

/-!
# Lemma 8.25, (8.86): the Duhamel functions `Q` and `v` as energy solutions

Armstrong–Kuusi–Mourrat, Section 8.6, (8.77), (8.80) and (8.86) (AKM.txt 20958–20971):
"by (8.77), (8.80) and Lemma 8.24, the function `(t, x) ↦ w(t, x, s, y)` satisfies the
initial-value problem (8.86)". The functions `Q` and `v` are given by Duhamel's formula
`∫ g(z) P(t - s, x, z) dz` with the data `g = P̄(s, · - y)` and `g = ∑_k φ̃_{e_k}∂_kP̄(s, · - y)`.

Filled gap: the print uses that these integrals solve the Cauchy problem with datum `g`. Here
this is `cauchySolution_ae_eq_green`: an energy solution `U` of the Cauchy problem on `[s, t]` with
datum `g ∈ L²` (Lions, `exists_cauchy_energy_solution`) satisfies
`U(t, x) = ∫ g(z) P(t - s, x, z) dz` for almost every `x`. The proof is the duality of Cauchy
solutions used for the semigroup property (AppE/GreenSemigroup.lean), now between `U` and the
Green column `P(· - s + ε, ·, x)`:
`∫ P(ε, z, x) U(t, z) dz = ∫ g(z) P(t - s + ε, z, x) dz`. Both sides are tested against a smooth
compactly supported `φ` and `ε ↓ 0`:
* on the left, the initial trace (E.2) with the Gaussian domination (8.47) of
  `∫ P(ε, z, x) φ(x) dx`;
* on the right, the continuity of `P` in time with the domination (8.47) and the mass (E.4).

This gives the gradient of `Q` and `v` (that of the energy solution) without any integrability
of `z ↦ ∇ₓP(τ, x, z)`, which `IsParabolicGreenFunction` does not provide.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Slices of energy solutions -/

/-- The slice at time `t` of a function of `H¹_par(ℝ^d × [s, T])` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_parH1_slice {s T : ℝ}
    (u : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)) {t : ℝ} (ht : t ∈ Icc s T) :
    AEStronglyMeasurable (fun x : Vec d => u.toFun (x, t)) volume := by
  have hloc : ∀ n : ℕ, AEStronglyMeasurable (fun x : Vec d => u.toFun (x, t))
      (volume.restrict (Metric.closedBall (0 : Vec d) n)) := fun n =>
    (u.sliceL2loc t ht _ (isCompact_closedBall 0 n) (subset_univ _)).aestronglyMeasurable
  have h := AEStronglyMeasurable.iUnion hloc
  rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h

/-- **The slices of an energy solution of the Cauchy problem are in `L²(ℝ^d)`** (the energy
identity of the elliptic regularity library, `cauchy_slice_square_integrable`). -/
theorem memLp_cauchySolution_slice {lam Lam s T : ℝ} {b : PDE.ParCoeffField d} (hsT : s < T)
    (hb : PDE.IsParabolicCoeff lam Lam b univ (Icc s T)) {f : Vec d → ℝ}
    (hf : MemLp f 2 volume) {u : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)}
    (hu : PDE.IsCauchySolution b s T f u) {t : ℝ} (ht : t ∈ Icc s T) :
    MemLp (fun x => u.toFun (x, t)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_parH1_slice u ht)]
  exact PDE.Parabolic.Cauchy.Energy.cauchy_slice_square_integrable hsT hb f hf u hu ht

/-! ## Gaussian facts -/

private theorem abs_mul_le_half_sq_add_sq_l825 (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- `exp(-α|w|²/(4T))` is integrable for `α, T > 0`. -/
theorem integrable_exp_neg_euclideanSq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Integrable (fun w : Vec d => Real.exp (-(α * euclideanSq w) / (4 * T))) := by
  refine ((integrable_gaussianDecay (d := d) hα hT).const_mul (T ^ ((d : ℝ) / 2))).congr
    (Eventually.of_forall fun w => ?_)
  simp only [gaussianDecay]
  rw [← mul_assoc, ← Real.rpow_add hT, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_mul]

/-- For `τ ≤ τ' ≤ τ + 1`: `τ'^{-d/2} exp(-α|w|²/(4τ')) ≤ τ^{-d/2} exp(-α|w|²/(4(τ + 1)))`. -/
theorem gaussianDecay_le_of_mem_Icc {α τ τ' : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) (h1 : τ ≤ τ')
    (h2 : τ' ≤ τ + 1) (w : Vec d) :
    gaussianDecay α τ' w ≤
      τ ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq w) / (4 * (τ + 1))) := by
  unfold gaussianDecay
  have hE : 0 ≤ α * euclideanSq w := mul_nonneg hα (EnergyE4.euclideanSq_nonneg' w)
  have hd : -(d : ℝ) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hτ h1 hd) ?_ (Real.exp_pos _).le
    (Real.rpow_nonneg hτ.le _)
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hE (by linarith) (by linarith)

/-! ## The Green function: the duality with a Cauchy solution -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- `0 ≤ CA(α)` for a Green function with the bound (8.47). -/
theorem nonneg_of_isNashAronsonBounded {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {α : ℝ} (hα : 0 < α) (hαΛ : α < Λ⁻¹) : 0 ≤ CA α := by
  have h := hNA α hα hαΛ 1 one_pos (0 : Vec d) 0
  have hg := gaussianDecay_pos (α := α) one_pos ((0 : Vec d) - 0)
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.1 hneg) hg
  linarith [abs_nonneg (P 1 (0 : Vec d) 0)]

/-- **The duality of a Cauchy solution with a Green column** (as in the proof of
`parabolicGreenFunction_semigroup`): for the energy solution `U` on `[s, t]` with datum `g` and
the column `P(· - s + ε, ·, x)` on `[s, t]` (datum `P(ε, ·, x)`),
`∫ P(ε, z, x) U(t, z) dz = ∫ g(z) P(t - s + ε, z, x) dz`. -/
theorem integral_green_mul_cauchySolution (hd : 0 < d) (hP : IsParabolicGreenFunction a P DxP DyP)
    {s t : ℝ} (hst : s < t) {g : Vec d → ℝ} (hg : MemLp g 2 volume)
    {U : PDE.ParH1Function (univ : Set (Vec d)) (Icc s t)}
    (hU : PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s t g U) {ε : ℝ} (hε : 0 < ε)
    (x : Vec d) :
    ∫ z, P ε z x * U.toFun (z, t) = ∫ z, g z * P (t - s + ε) z x := by
  have hadj : ∀ c, PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) c = fun z => a z.1 := by
    intro c
    funext z
    exact a.symmetric z.1
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ε - s := ⟨_, rfl⟩
  have e1 : s + h = ε := by rw [hh]; ring
  have e2 : t + h = t - s + ε := by rw [hh]; ring
  have h0 : 0 < s + h := by rw [e1]; exact hε
  have h1 : s + h < t + h := by linarith
  have ha := isParabolicCoeff_coefficientField a univ (Icc s t)
  have hw0 := isCauchySolution_greenColumn hd a hP h0 h1 x
  have hw : PDE.IsCauchySolution (PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) (s + t)) s t
      (fun z => P (s + h) z x) (parH1Shift h (greenColumnParH1 hd a hP h0 h1 x)) := by
    rw [hadj]
    exact isCauchySolution_parH1Shift (fun _ => rfl) hw0
  have key := (PDE.Ch5NashCauchyDualityProof.result d 1 (max Λ 1) _ s t hst ha g
    (fun z => P (s + h) z x) hg (memLp_green_slice hd hP h0 x) U hU _ hw).2.2
  calc ∫ z, P ε z x * U.toFun (z, t) = ∫ z, P (s + h) z x * U.toFun (z, t) := by rw [e1]
    _ = ∫ z, g z * (parH1Shift h (greenColumnParH1 hd a hP h0 h1 x)).toFun (z, t) := key
    _ = ∫ z, g z * P (t - s + ε) z x := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show g z * P (t + h) z x = _
        rw [e2]

/-- `(z, x) ↦ P(ε, z, x)` is continuous for `ε > 0`. -/
theorem continuous_green_joint (hP : IsParabolicGreenFunction a P DxP DyP) {ε : ℝ}
    (hε : 0 < ε) : Continuous (fun p : Vec d × Vec d => P ε p.1 p.2) :=
  hP.continuousOn.comp_continuous (f := fun p : Vec d × Vec d => (ε, p.1, p.2)) (by fun_prop)
    (fun _ => ⟨hε, mem_univ _⟩)

/-- **The Gaussian domination of `∫ P(ε, z, x) φ(x) dx`** ((8.47) and the Gaussian semigroup):
for `|φ| ≤ M_φ`, `φ = 0` off `{|x|² ≤ K}` and `0 < ε ≤ 1`,
`|∫ P(ε, z, x) φ(x) dx| ≤ CA(α) M_φ e^{αK/4} (4π/α)^{d/2} exp(-α|z|²/8)`. -/
theorem abs_integral_green_mul_le {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) {α : ℝ}
    (hα : 0 < α) (hαΛ : α < Λ⁻¹) {φ : Vec d → ℝ} {Mφ K : ℝ}
    (hφM : ∀ x, |φ x| ≤ Mφ) (hφK : ∀ x, φ x ≠ 0 → euclideanSq x ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (z : Vec d) :
    |∫ x, P ε z x * φ x| ≤ CA α * (Mφ * Real.exp (α * K / 4)) *
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.exp (-(α * euclideanSq z) / 8) := by
  have hCA := nonneg_of_isNashAronsonBounded hNA hα hαΛ
  have hM0 : 0 ≤ Mφ := (abs_nonneg _).trans (hφM 0)
  set c : ℝ := Mφ * Real.exp (α * K / 4) with hc
  have hc0 : 0 ≤ c := mul_nonneg hM0 (Real.exp_pos _).le
  -- `|φ| ≤ c G(1, ·)`
  have hb : ∀ x, |φ x| ≤ c * gaussianDecay α 1 (x - 0) := by
    intro x
    have hg0 : 0 ≤ gaussianDecay α 1 (x - 0) := (gaussianDecay_pos one_pos _).le
    by_cases hx : φ x = 0
    · rw [hx, abs_zero]
      exact mul_nonneg hc0 hg0
    · have hxK := hφK x hx
      have e : c * gaussianDecay α 1 (x - 0) =
          Mφ * Real.exp (α * K / 4 - α * euclideanSq x / 4) := by
        rw [hc, gaussianDecay, sub_zero, Real.one_rpow, one_mul, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [e]
      have h1 : 1 ≤ Real.exp (α * K / 4 - α * euclideanSq x / 4) := by
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left hxK hα.le
        linarith
      calc |φ x| ≤ Mφ := hφM x
        _ = Mφ * 1 := (mul_one _).symm
        _ ≤ Mφ * Real.exp (α * K / 4 - α * euclideanSq x / 4) :=
          mul_le_mul_of_nonneg_left h1 hM0
  -- the dominating integral
  have hGint : Integrable (fun x => CA α * gaussianDecay α ε (z - x) *
      (c * gaussianDecay α 1 (x - 0))) := by
    have h1 : Integrable (fun x : Vec d => gaussianDecay α 1 (x - 0)) := by
      simpa using integrable_gaussianDecay (d := d) hα one_pos
    refine (h1.const_mul c).bdd_mul (c := CA α * ε ^ (-(d : ℝ) / 2)) ?_
      (Eventually.of_forall fun x => ?_)
    · exact (continuous_const.mul ((by
        unfold gaussianDecay
        exact continuous_const.mul (Real.continuous_exp.comp
          ((EnergyE4.continuous_euclideanSq'.const_mul α).neg.div_const _)) :
        Continuous (gaussianDecay α ε : Vec d → ℝ)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCA (gaussianDecay_pos hε _).le)]
      refine mul_le_mul_of_nonneg_left ?_ hCA
      unfold gaussianDecay
      calc ε ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - x)) / (4 * ε))
          ≤ ε ^ (-(d : ℝ) / 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le _)
            rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
            exact div_nonneg (mul_nonneg hα.le (EnergyE4.euclideanSq_nonneg' _)) (by linarith)
        _ = ε ^ (-(d : ℝ) / 2) := mul_one _
  have hconv := integral_gaussianDecay_mul (d := d) hα hε one_pos z 0
  calc |∫ x, P ε z x * φ x| ≤ ∫ x, |P ε z x * φ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, CA α * gaussianDecay α ε (z - x) * (c * gaussianDecay α 1 (x - 0)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hGint
          (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [abs_mul]
        exact mul_le_mul (hNA α hα hαΛ ε hε z x) (hb x) (abs_nonneg _)
          (mul_nonneg hCA (gaussianDecay_pos hε _).le)
    _ = CA α * c * ∫ x, gaussianDecay α ε (z - x) * gaussianDecay α 1 (x - 0) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ = CA α * c * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * gaussianDecay α (ε + 1) (z - 0)) := by
        rw [hconv]
    _ ≤ CA α * c * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq z) / 8)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (mul_nonneg hCA hc0)
        rw [sub_zero]
        unfold gaussianDecay
        have hd : -(d : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith
        have hp : (ε + 1) ^ (-(d : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hd
        have he : Real.exp (-(α * euclideanSq z) / (4 * (ε + 1))) ≤
            Real.exp (-(α * euclideanSq z) / 8) := by
          rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (mul_nonneg hα.le (EnergyE4.euclideanSq_nonneg' _))
            (by linarith) (by linarith)
        calc (ε + 1) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq z) / (4 * (ε + 1)))
            ≤ 1 * Real.exp (-(α * euclideanSq z) / 8) :=
              mul_le_mul hp he (Real.exp_pos _).le zero_le_one
          _ = Real.exp (-(α * euclideanSq z) / 8) := one_mul _
    _ = CA α * c * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * Real.exp (-(α * euclideanSq z) / 8) := by
        ring

/-- **The initial trace (E.2) tested against an `L²` function**: for `U ∈ L²` and `φ` continuous
with compact support, `∫ U(z) ∫ P(ε, z, x) φ(x) dx dz → ∫ U φ` as `ε ↓ 0` (dominated convergence
with `abs_integral_green_mul_le`). -/
theorem tendsto_integral_mul_green_test (hΛ : 0 < Λ) (hP : IsParabolicGreenFunction a P DxP DyP)
    {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) {U : Vec d → ℝ} (hU : MemLp U 2 volume)
    {φ : Vec d → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ z, U z * ∫ x, P ε z x * φ x) (𝓝[>] 0) (𝓝 (∫ z, U z * φ z)) := by
  set α : ℝ := Λ⁻¹ / 2 with hαdef
  have hα : 0 < α := by rw [hαdef]; exact half_pos (inv_pos.2 hΛ)
  have hαΛ : α < Λ⁻¹ := by rw [hαdef]; exact half_lt_self (inv_pos.2 hΛ)
  obtain ⟨Mφ, hMφ⟩ := hφc.bounded_above_of_compact_support hφs
  obtain ⟨K, hK⟩ := hφs.isCompact.exists_bound_of_continuousOn
    (f := (euclideanSq : Vec d → ℝ)) EnergyE4.continuous_euclideanSq'.continuousOn
  have hφM : ∀ x, |φ x| ≤ Mφ := fun x => by rw [← Real.norm_eq_abs]; exact hMφ x
  have hφK : ∀ x, φ x ≠ 0 → euclideanSq x ≤ K := fun x hx =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hK x (subset_tsupport _ hx))
  set C₀ : ℝ := CA α * (Mφ * Real.exp (α * K / 4)) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    rw [hC₀]
    have hM0 : 0 ≤ Mφ := (abs_nonneg _).trans (hφM 0)
    have := nonneg_of_isNashAronsonBounded hNA hα hαΛ
    positivity
  have he2 : ∀ z : Vec d, Real.exp (-(α * euclideanSq z) / 8) ^ 2 =
      Real.exp (-(α * euclideanSq z) / (4 * 1)) := fun z => by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => C₀ * ((U z ^ 2 + Real.exp (-(α * euclideanSq z) / (4 * 1))) / 2)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine hU.aestronglyMeasurable.mul ?_
    exact (StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : Vec d × Vec d => P ε p.1 p.2 * φ p.2)
      ((continuous_green_joint hP hε).mul (hφc.comp continuous_snd)).stronglyMeasurable
      ).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    refine Eventually.of_forall fun z => ?_
    have h := abs_integral_green_mul_le hNA hα hαΛ hφM hφK hε.1 hε.2 z
    rw [Real.norm_eq_abs, abs_mul]
    calc |U z| * |∫ x, P ε z x * φ x| ≤ |U z| * (C₀ * Real.exp (-(α * euclideanSq z) / 8)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = C₀ * |U z * Real.exp (-(α * euclideanSq z) / 8)| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          ring
      _ ≤ C₀ * ((U z ^ 2 + Real.exp (-(α * euclideanSq z) / (4 * 1))) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀0
          rw [← he2]
          exact abs_mul_le_half_sq_add_sq_l825 _ _
  · exact ((hU.integrable_sq.add (integrable_exp_neg_euclideanSq hα one_pos)).div_const 2
      ).const_mul C₀
  · refine Eventually.of_forall fun z => ?_
    exact ((hP.initial_snd z) φ hφc hφs).const_mul (U z)

/-- **Continuity in time of Duhamel's integral**, tested against `φ`: for `g ∈ L²`, `τ > 0` and
`φ` continuous with compact support,
`∫ φ(x) ∫ g(z) P(τ + ε, z, x) dz dx → ∫ φ(x) ∫ g(z) P(τ, z, x) dz dx` as `ε ↓ 0`. -/
theorem tendsto_integral_test_mul_duhamel (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {g : Vec d → ℝ} (hg : MemLp g 2 volume) {τ : ℝ} (hτ : 0 < τ) {φ : Vec d → ℝ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x, φ x * ∫ z, g z * P (τ + ε) z x) (𝓝[>] 0)
      (𝓝 (∫ x, φ x * ∫ z, g z * P τ z x)) := by
  set α : ℝ := Λ⁻¹ / 2 with hαdef
  have hα : 0 < α := by rw [hαdef]; exact half_pos (inv_pos.2 hΛ)
  have hαΛ : α < Λ⁻¹ := by rw [hαdef]; exact half_lt_self (inv_pos.2 hΛ)
  have hCA := nonneg_of_isNashAronsonBounded hNA hα hαΛ
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hτ
  have hM0 : 0 ≤ M := (hP.nonneg τ hτ 0 0).trans (hM τ le_rfl 0 0)
  have hg2 := hg.integrable_sq
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  set Kg : ℝ := (M * (∫ z, g z ^ 2) + 1) / 2 with hKg
  -- the integrand at fixed `x` and `τ' ≥ τ`
  have hgP : ∀ τ', τ ≤ τ' → ∀ x, Integrable (fun z => g z * P τ' z x) ∧
      |∫ z, g z * P τ' z x| ≤ Kg := by
    intro τ' hτ' x
    have hτ'0 : 0 < τ' := lt_of_lt_of_le hτ hτ'
    have hPi := integrable_green_slice hP hτ'0 x
    have hb : ∀ z, |g z * P τ' z x| ≤ (M * g z ^ 2 + P τ' z x) / 2 := by
      intro z
      have hp0 := hP.nonneg τ' hτ'0 z x
      have hpM := hM τ' hτ' z x
      rw [abs_mul, abs_of_nonneg hp0]
      nlinarith [sq_nonneg (|g z| - 1), sq_abs (g z), abs_nonneg (g z),
        mul_le_mul_of_nonneg_right hpM (sq_nonneg (g z))]
    have hbi : Integrable (fun z => (M * g z ^ 2 + P τ' z x) / 2) :=
      ((hg2.const_mul M).add hPi).div_const 2
    have hmeas : AEStronglyMeasurable (fun z => g z * P τ' z x) volume :=
      hg.aestronglyMeasurable.mul (continuous_green_slice hP hτ'0 x).aestronglyMeasurable
    have hint : Integrable (fun z => g z * P τ' z x) :=
      hbi.mono' hmeas (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
    refine ⟨hint, ?_⟩
    calc |∫ z, g z * P τ' z x| ≤ ∫ z, |g z * P τ' z x| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (M * g z ^ 2 + P τ' z x) / 2 :=
          integral_mono hint.abs hbi fun z => hb z
      _ = Kg := by
          rw [integral_div, integral_add (hg2.const_mul M) hPi, integral_const_mul,
            integral_green_fst_eq_one hP hτ'0 x]
  have hmeasQ : ∀ τ', 0 < τ' → AEStronglyMeasurable (fun x => ∫ z, g z * P τ' z x) volume := by
    intro τ' hτ'
    have hj : AEStronglyMeasurable (fun p : Vec d × Vec d => g p.2 * P τ' p.2 p.1)
        (volume.prod volume) :=
      (hg.aestronglyMeasurable.comp_snd (μ := (volume : Measure (Vec d)))).mul
        ((continuous_green_joint hP hτ').comp
        continuous_swap).aestronglyMeasurable
    exact hj.integral_prod_right'
  refine tendsto_integral_filter_of_dominated_convergence (fun x => Kg * |φ x|) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hφc.aestronglyMeasurable.mul (hmeasQ _ (by linarith))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hgP (τ + ε) (by linarith) x).2) (abs_nonneg _)
  · exact hφi.abs.const_mul Kg
  · refine Eventually.of_forall fun x => ?_
    refine Tendsto.const_mul (φ x) ?_
    -- dominated convergence in `z` for `τ' ∈ (τ, τ + 1]`
    set c : ℝ := CA α * τ ^ (-(d : ℝ) / 2) with hc
    have hc0 : 0 ≤ c := mul_nonneg hCA (Real.rpow_nonneg hτ.le _)
    have he := (integrable_exp_neg_euclideanSq (d := d) hα
      (by linarith : 0 < τ + 1)).comp_sub_right x
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => c * ((g z ^ 2 + Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1)))) / 2))
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hgP (τ + ε) (by linarith) x).1.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      refine Eventually.of_forall fun z => ?_
      have hτε : 0 < τ + ε := by linarith [hε.1]
      have hNAz := hNA α hα hαΛ (τ + ε) hτε z x
      have hG := gaussianDecay_le_of_mem_Icc (d := d) (τ' := τ + ε) hα.le hτ (by linarith [hε.1])
        (by linarith [hε.2]) (z - x)
      have hp0 := hP.nonneg (τ + ε) hτε z x
      have he0 : 0 ≤ Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1))) :=
        (Real.exp_pos _).le
      have he1 : Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
        exact div_nonneg (mul_nonneg hα.le (EnergyE4.euclideanSq_nonneg' _)) (by linarith)
      have hPb : P (τ + ε) z x ≤ c * Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1))) := by
        calc P (τ + ε) z x ≤ |P (τ + ε) z x| := le_abs_self _
          _ ≤ CA α * gaussianDecay α (τ + ε) (z - x) := hNAz
          _ ≤ CA α * (τ ^ (-(d : ℝ) / 2) *
                Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1)))) :=
              mul_le_mul_of_nonneg_left hG hCA
          _ = c * Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1))) := by rw [hc]; ring
      set E := Real.exp (-(α * euclideanSq (z - x)) / (4 * (τ + 1)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
      calc |g z| * P (τ + ε) z x ≤ |g z| * (c * E) :=
            mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
        _ ≤ c * ((g z ^ 2 + E) / 2) := by
            have h1 : |g z| * E ≤ (g z ^ 2 + E) / 2 := by
              nlinarith [sq_nonneg (|g z| - 1), sq_abs (g z), abs_nonneg (g z)]
            nlinarith
    · exact ((hg2.add he).div_const 2).const_mul c
    · refine Eventually.of_forall fun z => ?_
      have hc' : ContinuousAt (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (τ, z, x) :=
        hP.continuousOn.continuousAt (prod_mem_nhds (Ioi_mem_nhds hτ) univ_mem)
      have hgo : Tendsto (fun ε : ℝ => (τ + ε, z, x)) (𝓝 0) (𝓝 (τ, z, x)) := by
        have hcont : Continuous (fun ε : ℝ => (τ + ε, z, x)) := by fun_prop
        simpa using hcont.tendsto (0 : ℝ)
      exact (tendsto_const_nhds.mul (hc'.tendsto.comp hgo)).mono_left nhdsWithin_le_nhds

/-- **Green representation of the energy solutions of the Cauchy problem** (filled gap for
(8.77), (8.80)): the energy solution `U` on `[s, t]` with datum `g ∈ L²` satisfies
`U(t, x) = ∫ g(z) P(t - s, x, z) dz` for almost every `x`. -/
theorem cauchySolution_ae_eq_green (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {s t : ℝ} (hst : s < t) {g : Vec d → ℝ} (hg : MemLp g 2 volume)
    {U : PDE.ParH1Function (univ : Set (Vec d)) (Icc s t)}
    (hU : PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s t g U) :
    (fun x => U.toFun (x, t)) =ᵐ[volume] fun x => ∫ z, g z * P (t - s) x z := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hUm : MemLp (fun z => U.toFun (z, t)) 2 volume :=
    memLp_cauchySolution_slice hst (isParabolicCoeff_coefficientField a univ (Icc s t)) hg hU
      ⟨hst.le, le_rfl⟩
  -- Duhamel's integral, with `P(τ, z, x)` (symmetry (E.3))
  set Q : Vec d → ℝ := fun x => ∫ z, g z * P (t - s) z x with hQ
  have hQ' : (fun x => ∫ z, g z * P (t - s) x z) = Q := by
    funext x
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [hP.symm (t - s) hts x z])
  rw [hQ']
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hts
  have hM0 : 0 ≤ M := (hP.nonneg _ hts 0 0).trans (hM _ le_rfl 0 0)
  have hg2 := hg.integrable_sq
  have hU2 := hUm.integrable_sq
  -- `Q` is bounded and measurable
  have hQb : ∀ x, |Q x| ≤ (M * (∫ z, g z ^ 2) + 1) / 2 := by
    intro x
    have hPi := integrable_green_slice hP hts x
    have hb : ∀ z, |g z * P (t - s) z x| ≤ (M * g z ^ 2 + P (t - s) z x) / 2 := by
      intro z
      have hp0 := hP.nonneg _ hts z x
      have hpM := hM _ le_rfl z x
      rw [abs_mul, abs_of_nonneg hp0]
      nlinarith [sq_nonneg (|g z| - 1), sq_abs (g z), abs_nonneg (g z),
        mul_le_mul_of_nonneg_right hpM (sq_nonneg (g z))]
    have hbi : Integrable (fun z => (M * g z ^ 2 + P (t - s) z x) / 2) :=
      ((hg2.const_mul M).add hPi).div_const 2
    calc |Q x| ≤ ∫ z, |g z * P (t - s) z x| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (M * g z ^ 2 + P (t - s) z x) / 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hbi
            (Eventually.of_forall hb)
      _ = (M * (∫ z, g z ^ 2) + 1) / 2 := by
          rw [integral_div, integral_add (hg2.const_mul M) hPi, integral_const_mul,
            integral_green_fst_eq_one hP hts x]
  have hQm : AEStronglyMeasurable Q volume := by
    have hj : AEStronglyMeasurable (fun p : Vec d × Vec d => g p.2 * P (t - s) p.2 p.1)
        (volume.prod volume) :=
      (hg.aestronglyMeasurable.comp_snd (μ := (volume : Measure (Vec d)))).mul
        ((continuous_green_joint hP hts).comp
        continuous_swap).aestronglyMeasurable
    exact hj.integral_prod_right'
  have hQinf : MemLp Q ⊤ volume :=
    memLp_top_of_bound hQm _ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hQb x)
  -- the test against `φ`
  have key : ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • (U.toFun (x, t) - Q x) = 0 := by
    intro φ hφ hφs
    have hφc : Continuous φ := hφ.continuous
    have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
    obtain ⟨Mφ, hMφ⟩ := hφc.bounded_above_of_compact_support hφs
    have hφ2 : Integrable (fun x => φ x ^ 2) :=
      (hφi.abs.const_mul Mφ).mono' (hφc.aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_self, abs_mul]
          exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact hMφ x)
            (abs_nonneg _))
    -- `φ U` and `φ Q` are integrable
    have hφU : Integrable (fun x => φ x * U.toFun (x, t)) :=
      ((hφ2.add hU2).div_const 2).mono' (hφc.aestronglyMeasurable.mul hUm.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_mul_le_half_sq_add_sq_l825 _ _)
    have hφQ : Integrable (fun x => φ x * Q x) :=
      hφi.mul_bdd (c := (M * (∫ z, g z ^ 2) + 1) / 2) hQm
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hQb x)
    -- the duality, tested against `φ`
    have hdual : ∀ ε, 0 < ε → ∫ x, φ x * ∫ z, P ε z x * U.toFun (z, t) =
        ∫ x, φ x * ∫ z, g z * P (t - s + ε) z x := fun ε hε =>
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only
        rw [integral_green_mul_cauchySolution hd hP hst hg hU hε x])
    -- Fubini
    have hfub : ∀ ε, 0 < ε → ∫ x, φ x * ∫ z, P ε z x * U.toFun (z, t) =
        ∫ z, U.toFun (z, t) * ∫ x, P ε z x * φ x := by
      intro ε hε
      obtain ⟨Mε, hMε⟩ := exists_green_le hd a hP hε
      have hMε0 : 0 ≤ Mε := (hP.nonneg _ hε 0 0).trans (hMε _ le_rfl 0 0)
      set F : Vec d → Vec d → ℝ := fun x z => φ x * (P ε z x * U.toFun (z, t)) with hF
      have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
        (hφc.comp continuous_fst).aestronglyMeasurable.mul
          (((continuous_green_joint hP hε).comp continuous_swap).aestronglyMeasurable.mul
            (hUm.aestronglyMeasurable.comp_snd (μ := (volume : Measure (Vec d)))))
      -- `∫ P(ε, z, x)² dz ≤ Mε`
      have hP2 : ∀ x, Integrable (fun z => P ε z x ^ 2) ∧ ∫ z, P ε z x ^ 2 ≤ Mε := by
        intro x
        have hPi := integrable_green_slice hP hε x
        have h2 := (memLp_green_slice hd hP hε x).integrable_sq
        refine ⟨h2, ?_⟩
        calc ∫ z, P ε z x ^ 2 ≤ ∫ z, Mε * P ε z x :=
              integral_mono h2 (hPi.const_mul Mε) fun z => by
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hMε ε le_rfl z x) (hP.nonneg ε hε z x)
          _ = Mε := by rw [integral_const_mul, integral_green_fst_eq_one hP hε x, mul_one]
      have hin : ∀ x, Integrable (fun z => P ε z x * U.toFun (z, t)) ∧
          ∫ z, |P ε z x * U.toFun (z, t)| ≤ (Mε + ∫ z, U.toFun (z, t) ^ 2) / 2 := by
        intro x
        have hbi : Integrable (fun z => (P ε z x ^ 2 + U.toFun (z, t) ^ 2) / 2) :=
          ((hP2 x).1.add hU2).div_const 2
        have hint : Integrable (fun z => P ε z x * U.toFun (z, t)) :=
          hbi.mono' ((continuous_green_slice hP hε x).aestronglyMeasurable.mul
            hUm.aestronglyMeasurable) (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs]; exact abs_mul_le_half_sq_add_sq_l825 _ _)
        refine ⟨hint, ?_⟩
        calc ∫ z, |P ε z x * U.toFun (z, t)| ≤ ∫ z, (P ε z x ^ 2 + U.toFun (z, t) ^ 2) / 2 :=
              integral_mono hint.abs hbi fun z => abs_mul_le_half_sq_add_sq_l825 _ _
          _ ≤ (Mε + ∫ z, U.toFun (z, t) ^ 2) / 2 := by
              rw [integral_div, integral_add (hP2 x).1 hU2]
              linarith [(hP2 x).2]
      have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
        refine (integrable_prod_iff hFm).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
        · exact ((hin x).1.const_mul (φ x))
        · refine (hφi.abs.mul_const ((Mε + ∫ z, U.toFun (z, t) ^ 2) / 2)).mono'
            hFm.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
          have e : ∫ z, ‖Function.uncurry F (x, z)‖ =
              |φ x| * ∫ z, |P ε z x * U.toFun (z, t)| := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun z => by
              simp only [hF, Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul])
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _), e]
          exact mul_le_mul_of_nonneg_left (hin x).2 (abs_nonneg _)
      have hswap := integral_integral_swap hFi
      calc ∫ x, φ x * ∫ z, P ε z x * U.toFun (z, t) = ∫ x, ∫ z, F x z := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only [hF]
            rw [integral_const_mul]
        _ = ∫ z, ∫ x, F x z := hswap
        _ = ∫ z, U.toFun (z, t) * ∫ x, P ε z x * φ x := by
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            simp only [hF]
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    -- the two limits
    have hL : Tendsto (fun ε => ∫ x, φ x * ∫ z, P ε z x * U.toFun (z, t)) (𝓝[>] 0)
        (𝓝 (∫ z, U.toFun (z, t) * φ z)) :=
      (tendsto_integral_mul_green_test hΛ hP hNA hUm hφc hφs).congr'
        (eventually_of_mem self_mem_nhdsWithin fun ε hε => (hfub ε hε).symm)
    have hR : Tendsto (fun ε => ∫ x, φ x * ∫ z, P ε z x * U.toFun (z, t)) (𝓝[>] 0)
        (𝓝 (∫ x, φ x * Q x)) := by
      have h := tendsto_integral_test_mul_duhamel hd hΛ hP hNA hg hts hφc hφs
      refine h.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε => ?_)
      exact (hdual ε hε).symm
    have heq := tendsto_nhds_unique hL hR
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hφU hφQ]
    have e : ∫ z, U.toFun (z, t) * φ z = ∫ x, φ x * U.toFun (x, t) :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [← e, heq, sub_self]
  have hloc : LocallyIntegrable (fun x => U.toFun (x, t) - Q x) volume :=
    (hUm.locallyIntegrable one_le_two).sub (hQinf.locallyIntegrable le_top)
  filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key] with x hx
  exact sub_eq_zero.1 hx

end Green

end QSH
