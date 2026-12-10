import QuantitativeStochasticHomogenization.AppE.LemmaE7Steps

/-!
# Tools for the assembly of Lemma E.7

Armstrong–Kuusi–Mourrat, Appendix E, proof of Lemma E.7 (AKM.txt 30482-30599): elementary facts
used in steps (E.22)-(E.24):

* lower bound `ψ² ≥ (t + δ²)^d` of the weight (E.21);
* the time integrals `∫₀ᵗ (τ + δ²)^{d/2-1} dτ ≤ (2/d)(t + δ²)^{d/2}` and
  `∫ₛᵗ e^{-κ(τ-s)} dτ ≤ κ⁻¹`;
* integrability on `B_R` from uniform bounds on the balls `B_r`, `r < R`, and the conversion of an
  `L²` bound into a bound of `eLpNorm`;
* Lemma E.5 (`q = 1`) on the cylinder `(τ - ε(2ρ)², τ] × B_{2ρ}` for a solution in
  `[0, ∞) × B_R`, with an `L¹` bound on the slices (the first display of the proof of (E.24),
  AKM.txt 30534-30540).
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E7

variable {d : ℕ} {Λ : ℝ}

/-! ### The weight -/

theorem psiW_ge {α δ : ℝ} (hα : 0 ≤ α) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) :
    (z.2 + δ ^ 2) ^ ((d : ℝ) / 2) ≤ psiW d α δ z := by
  have hs : 0 < z.2 + δ ^ 2 := hz
  have hq : 0 ≤ euclideanSq z.1 := by
    unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  unfold psiW greenWeight
  have he : 1 ≤ Real.exp (α * euclideanSq z.1 / (4 * (z.2 + δ ^ 2))) :=
    Real.one_le_exp (by positivity)
  have hp : 0 ≤ (z.2 + δ ^ 2) ^ ((d : ℝ) / 2) := Real.rpow_nonneg hs.le _
  nlinarith

theorem rpow_half_sq {s : ℝ} (hs : 0 ≤ s) : (s ^ ((d : ℝ) / 2)) ^ 2 = s ^ (d : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  congr 1
  push_cast
  ring

/-- `ψ(t, x)² ≥ (t + δ²)^d`. -/
theorem psiW_sq_ge {α δ : ℝ} (hα : 0 ≤ α) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) :
    (z.2 + δ ^ 2) ^ (d : ℝ) ≤ psiW d α δ z ^ 2 := by
  have hs : 0 < z.2 + δ ^ 2 := hz
  rw [← rpow_half_sq hs.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hs.le _) (psiW_ge hα hz) 2

theorem sq_rpow_half {δ : ℝ} (hδ : 0 ≤ δ) : (δ ^ 2) ^ ((d : ℝ) / 2) = δ ^ d := by
  rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ, ← Real.rpow_natCast δ d]
  congr 1
  push_cast
  ring

theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ d = x ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- `σ^{d-1} = σ^{d/2-1} σ^{d/2}`. -/
theorem rpow_sub_one_eq {σ : ℝ} (hσ : 0 < σ) :
    σ ^ ((d : ℝ) - 1) = σ ^ ((d : ℝ) / 2 - 1) * σ ^ ((d : ℝ) / 2) := by
  rw [← Real.rpow_add hσ]
  congr 1
  ring

/-! ### Time integrals -/

/-- `∫₀ᵗ (τ + δ²)^{d/2-1} dτ ≤ (2/d)(t + δ²)^{d/2}`. -/
theorem integral_rpow_le (hd : 0 < d) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    ∫ τ in Ioc 0 t, (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1) ≤ 2 / d * (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [← intervalIntegral.integral_of_le ht]
  have hpos : ∀ τ ∈ uIcc 0 t, 0 < τ + δ ^ 2 := fun τ hτ => by
    rw [uIcc_of_le ht] at hτ; nlinarith [hτ.1, pow_pos hδ 2]
  have hderiv : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ => 2 / d * (τ + δ ^ 2) ^ ((d : ℝ) / 2))
      ((τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1)) τ := by
    intro τ hτ
    have h1 := ((hasDerivAt_id' τ).add_const (δ ^ 2)).rpow_const (p := (d : ℝ) / 2)
      (Or.inl (hpos τ hτ).ne')
    have h2 := h1.const_mul (2 / (d : ℝ))
    convert h2 using 1
    rw [one_mul, ← mul_assoc, show 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 by field_simp, one_mul]
  have hcont : ContinuousOn (fun τ : ℝ => (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1)) (uIcc 0 t) :=
    (continuous_id.add continuous_const).continuousOn.rpow_const fun τ hτ =>
      Or.inl (hpos τ hτ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h0 : 0 ≤ 2 / (d : ℝ) * (0 + δ ^ 2) ^ ((d : ℝ) / 2) := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 0 + δ ^ 2) ((d : ℝ) / 2)
    positivity
  linarith

/-- `∫ₛᵗ e^{-κ(τ-s)} dτ ≤ κ⁻¹`. -/
theorem integral_exp_le {κ s t : ℝ} (hκ : 0 < κ) (hst : s ≤ t) :
    ∫ τ in Ioc s t, Real.exp (-(κ * (τ - s))) ≤ 1 / κ := by
  rw [← intervalIntegral.integral_of_le hst]
  have hderiv : ∀ τ ∈ uIcc s t, HasDerivAt (fun τ => -(Real.exp (-(κ * (τ - s))) / κ))
      (Real.exp (-(κ * (τ - s)))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun τ : ℝ => -(κ * (τ - s))) (-(κ * 1)) τ :=
      (((hasDerivAt_id' τ).sub_const s).const_mul κ).neg
    have h2 : HasDerivAt (fun τ => -(Real.exp (-(κ * (τ - s))) / κ))
        (-(Real.exp (-(κ * (τ - s))) * -(κ * 1) / κ)) τ := (h1.exp.div_const κ).neg
    convert h2 using 1
    rw [mul_one, mul_neg, neg_div, neg_neg, mul_div_assoc, div_self hκ.ne', mul_one]
  have hcont : Continuous (fun τ : ℝ => Real.exp (-(κ * (τ - s)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h0 : 0 ≤ Real.exp (-(κ * (t - s))) / κ := by positivity
  have h1 : Real.exp (-(κ * (s - s))) / κ = 1 / κ := by simp
  linarith

/-- `(1 + x)ⁿ ≤ (2d)ⁿ e^{x/2}` for `x ≥ 0`, `n ≤ d`. -/
theorem one_add_pow_le_exp (hd : 0 < d) {n : ℕ} (hn : n ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ n ≤ (2 * d) ^ n * Real.exp (x / 2) := by
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have h1 : 1 + x ≤ 2 * d * Real.exp (x / (2 * d)) := by
    have := Real.add_one_le_exp (x / (2 * d))
    have h2 : x = 2 * d * (x / (2 * d)) := by field_simp
    have hE := Real.exp_pos (x / (2 * d))
    nlinarith
  calc (1 + x) ^ n ≤ (2 * d * Real.exp (x / (2 * d))) ^ n :=
        pow_le_pow_left₀ (by linarith) h1 n
    _ = (2 * d) ^ n * Real.exp (n * (x / (2 * d))) := by rw [mul_pow, Real.exp_nat_mul]
    _ ≤ (2 * d) ^ n * Real.exp (x / 2) := by
        gcongr
        have hnR : (n : ℝ) ≤ d := Nat.cast_le.2 hn
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-! ### From the balls `B_r` to `B_R`, and `eLpNorm` -/

/-- A nonnegative function with `∫_{B_r} g ≤ A` for every `r < R` is integrable on `B_R`. -/
theorem integrableOn_ball_of_forall_lt {R A : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgm : AEStronglyMeasurable g (volume.restrict (ball (0 : Vec d) R)))
    (h : ∀ r, 0 < r → r < R → IntegrableOn g (ball (0 : Vec d) r) ∧
      ∫ x in ball (0 : Vec d) r, g x ≤ A) :
    IntegrableOn g (ball (0 : Vec d) R) := by
  refine ⟨hgm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
  set ν : Measure (Vec d) := volume.withDensity fun x => ENNReal.ofReal (g x) with hν
  have hU := iUnion_ball_sub (d := d) hR
  have hT := tendsto_measure_iUnion_atTop (μ := ν) (monotone_ball_sub (d := d) hR)
  rw [hU] at hT
  rw [← withDensity_apply _ (measurableSet_ball_zero R)]
  refine lt_of_le_of_lt (b := ENNReal.ofReal A) (le_of_tendsto' hT fun n => ?_)
    ENNReal.ofReal_lt_top
  have hn1 : R / ((n : ℝ) + 2) < R := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hn2 : 0 < R / ((n : ℝ) + 2) := by positivity
  obtain ⟨hi, hA⟩ := h (R - R / ((n : ℝ) + 2)) (by linarith) (by linarith)
  simp only [Function.comp_apply, hν]
  rw [withDensity_apply _ (measurableSet_ball_zero _),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => hg0 x)]
  exact ENNReal.ofReal_le_ofReal hA

/-- The same with the bound on `B_R`. -/
theorem setIntegral_ball_le_of_forall_lt' {R A : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgm : AEStronglyMeasurable g (volume.restrict (ball (0 : Vec d) R)))
    (h : ∀ r, 0 < r → r < R → IntegrableOn g (ball (0 : Vec d) r) ∧
      ∫ x in ball (0 : Vec d) r, g x ≤ A) :
    IntegrableOn g (ball (0 : Vec d) R) ∧ ∫ x in ball (0 : Vec d) R, g x ≤ A :=
  ⟨integrableOn_ball_of_forall_lt hR hg0 hgm h,
    setIntegral_ball_le_of_forall_lt hR (integrableOn_ball_of_forall_lt hR hg0 hgm h)
      fun r hr hrR => (h r hr hrR).2⟩

/-- An `L²` bound `∫ f² ≤ B²` as a bound of `eLpNorm f 2`. -/
theorem eLpNorm_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B) (h : ∫ x, f x ^ 2 ∂μ ≤ B ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal B := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  calc (∫ x, f x ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ ≤ (B ^ 2) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_le_rpow h0 h (by norm_num)
    _ = B := by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hB]

/-! ### Lemma E.5 on a cylinder of `[0, ∞) × B_R` (AKM.txt 30534-30540) -/

/-- **Lemma E.5 with `q = 1`** on `(τ - ε(2ρ)², τ] × B_{2ρ} ⊆ [0, ∞) × B_R`, with the slices
bounded in `L¹(B_{2ρ})` by `M`: `∫_{B_ρ} u(·, τ)² ≤ K M² ρ^{-d}` (the first display of the proof of
(E.24), `‖u‖_{L̲¹((τ-ε(2ρ)², τ) × B_{2ρ})} ≤ C ρ^{-d} M`), by the time translation `shiftParH1`. -/
theorem E5_cyl {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : CoefficientField d Λ) (R : ℝ)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ici 0)),
    IsParabolicSolution a (ball (0 : Vec d) R) (Ici 0) u (fun _ => 0) →
    ∀ ρ τ M : ℝ, 0 < ρ → 2 * ρ ≤ R → ε * (2 * ρ) ^ 2 ≤ τ → 0 ≤ M →
    (∀ s, 0 ≤ s → ∫ x in ball (0 : Vec d) (2 * ρ), |u.toFun (x, s)| ≤ M) →
    ∫ x in ball (0 : Vec d) ρ, u.toFun (x, τ) ^ 2 ≤ K * M ^ 2 / ρ ^ d := by
  obtain ⟨C, hC0, hC⟩ := E5_real (Λ := Λ) (d := d) hε
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := E5.volume_ball_one_pos
  refine ⟨C / (ω * 2 ^ d * 2 ^ d), by positivity, fun a R u hu ρ τ M hρ hρR hτ hM hL1 => ?_⟩
  set r : ℝ := 2 * ρ with hrdef
  have hr : 0 < r := by positivity
  have hr2 : r / 2 = ρ := by rw [hrdef]; ring
  have hεr : 0 < ε * r ^ 2 := by positivity
  have hVU : ball (0 : Vec d) r ⊆ ball (0 : Vec d) R := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hJ : Ioc (τ - ε * r ^ 2) τ ⊆ Ici (0 : ℝ) := fun s hs => by
    simp only [Set.mem_Ici]; linarith [hs.1]
  set u1 := PDE.Parabolic.NashLower.restrictParH1 hVU hJ u with hu1def
  have hu1 : IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (τ - ε * r ^ 2) τ) u1 (fun _ => 0) :=
    isParabolicSolution_restrict hVU hJ hu
  have hJ' : Ioc (-(ε * r ^ 2)) 0 ⊆ (fun s => s + τ) ⁻¹' Ioc (τ - ε * r ^ 2) τ :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set v := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJ' (shiftParH1 τ u1) with hvdef
  have hv : IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) v (fun _ => 0) :=
    isParabolicSolution_restrict subset_rfl hJ' (isParabolicSolution_shift a τ hu1)
  have h := hC a r hr v hv
  rw [hr2] at h
  have hL : ∫ x in ball (0 : Vec d) ρ, v.toFun (x, 0) ^ 2 =
      ∫ x in ball (0 : Vec d) ρ, u.toFun (x, τ) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show u.toFun (x, 0 + τ) ^ 2 = u.toFun (x, τ) ^ 2
    rw [zero_add]
  rw [hL] at h
  -- the space-time `L¹` norm
  set V := ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 with hV
  have hfin : volume V < ⊤ := by rw [hV, E5.volume_cyl_eq hr]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have huV : MemLp v.toFun 2 (volume.restrict V) :=
    v.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl Ioo_subset_Ioc_self) le_rfl)
  have hI1 : Integrable (fun z => |v.toFun z|) (volume.restrict V) :=
    (huV.integrable (by norm_num)).abs
  rw [hV, restrict_prod_eq] at hI1
  have hF : ∫ z in V, |v.toFun z| =
      ∫ s in Ioo (-(ε * r ^ 2)) 0, ∫ x in ball (0 : Vec d) r, |v.toFun (x, s)| := by
    rw [hV, restrict_prod_eq]; exact integral_prod_symm _ hI1
  have hB : ∫ s in Ioo (-(ε * r ^ 2)) 0, ∫ x in ball (0 : Vec d) r, |v.toFun (x, s)| ≤
      ∫ s in Ioo (-(ε * r ^ 2)) 0, M := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun s =>
      integral_nonneg fun x => abs_nonneg _) (integrableOn_const (by simp) (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hL1 (s + τ) (by linarith [hs.1])
  have hc : ∫ s in Ioo (-(ε * r ^ 2)) 0, M = ε * r ^ 2 * M := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hI0 : 0 ≤ ∫ z in V, |v.toFun z| := integral_nonneg fun z => abs_nonneg _
  have hIle : ∫ z in V, |v.toFun z| ≤ ε * r ^ 2 * M := by rw [hF]; linarith
  calc ∫ x in ball (0 : Vec d) ρ, u.toFun (x, τ) ^ 2
      ≤ C * (ρ ^ d * ω) * ((ω * ε * r ^ (d + 2))⁻¹ * (ε * r ^ 2 * M)) ^ 2 :=
        h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hI0)
          (mul_le_mul_of_nonneg_left hIle (by positivity)) 2) (by positivity))
    _ = C / (ω * 2 ^ d * 2 ^ d) * M ^ 2 / ρ ^ d := by
        rw [hrdef]
        field_simp
        ring

end E7
end QSH
