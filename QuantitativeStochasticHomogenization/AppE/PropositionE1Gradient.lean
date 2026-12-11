import QuantitativeStochasticHomogenization.AppE.PropositionE1Green
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Proposition E.1 from Lemma E.8: the gradient bound (E.8)

Fourth piece of the proof of Proposition E.1 from Lemma E.8: "(E.7), (E.8), (E.11) are all
consequences of Lemma E.8" (AKM.txt 30791). (E.8) is (E.31) integrated over the times of the
cylinder `Q_r(t, x) = (t - r², t) × B_r(x)`. Two adjustments, not printed:

* (E.31) bounds `∇u(τ, ·)` on balls of radius at most `√τ/2`, and `τ ∈ (t - r², t)` with
  `r ≤ √t/2` only gives `√τ/2 ≥ (√3/2) r`: the ball `B_r(x)` is covered by the balls `B_{r/2}(c)`,
  `c ∈ B_{3r/2}(x)`, by averaging over the centres (`lintegral_le_lintegral_balls`), with the
  factor `|B_{3r/2}| / |B_r| = (3/2)^d`;
* the Gaussian factors at the centres `c` are compared with the one at `x` by
  `α₀|x - y|² ≤ α|c - y|² + α α₀/(α - α₀) |c - x|²`, with (E.31) used at `α = (α₀ + Λ⁻¹)/2`.

Main results: `lintegral_gradY_ball_le` (the `L²` bound of `∇u(s, ·)` on `B_r(q)`, `r ≤ √s`) and
`gradY_cylinder_le` ((E.8) for one of the two gradients).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ}

/-! ## Tools -/

/-- `euclideanNorm` is continuous. -/
theorem continuous_euclideanNorm' : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)

/-- `|x - y| = |y - x|`. -/
theorem euclideanNorm_sub_comm_g (x y : Vec d) : euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- A ball of positive radius has positive volume. -/
theorem volume_ball_ne_zero_g (z : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball z r) ≠ 0 := by
  have ho : IsOpen (ball z r) := by
    show IsOpen {y : Vec d | euclideanNorm (y - z) < r}
    exact isOpen_lt (continuous_euclideanNorm'.comp (continuous_id.sub continuous_const))
      continuous_const
  exact ho.measure_ne_zero volume ⟨z, mem_ball_self' z hr⟩

/-- A ball has finite volume. -/
theorem volume_ball_ne_top_g (z : Vec d) (r : ℝ) : volume (ball z r) ≠ ⊤ :=
  ((measure_mono (ball_subset_metric_closedBall z r)).trans_lt measure_closedBall_lt_top).ne

/-- The weighted triangle inequality `|a + b|² ≤ (1 + η)|a|² + (1 + η⁻¹)|b|²`. -/
theorem euclideanSq_add_le_weighted {η : ℝ} (hη : 0 < η) (a b : Vec d) :
    euclideanSq (a + b) ≤ (1 + η) * euclideanSq a + (1 + η⁻¹) * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  have h : 0 ≤ (η * a i - b i) ^ 2 * η⁻¹ := by positivity
  have e : (η * a i - b i) ^ 2 * η⁻¹ = η * (a i * a i) - 2 * (a i * b i) + η⁻¹ * (b i * b i) := by
    field_simp
    ring
  nlinarith [h, e]

/-- The volume of a ball does not depend on its centre. -/
theorem volume_ball_eq (w : Vec d) (ρ : ℝ) : volume (ball w ρ) = volume (ball (0 : Vec d) ρ) := by
  have : ball w ρ = (fun x => x + -w) ⁻¹' ball (0 : Vec d) ρ := by
    ext x
    simp only [ball, mem_ofPred_eq, mem_preimage, sub_zero, ← sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

/-- `|B_{L R}| = L^d |B_R|`. -/
theorem volume_ball_zero_mul' {L : ℝ} (hL : 0 < L) (R : ℝ) :
    volume (ball (0 : Vec d) (L * R)) = ENNReal.ofReal (L ^ d) * volume (ball (0 : Vec d) R) := by
  have hs : ball (0 : Vec d) (L * R) = L • ball (0 : Vec d) R := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
    change euclideanNorm (x - 0) < L * R ↔ euclideanNorm (L⁻¹ • x - 0) < R
    rw [sub_zero, sub_zero, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hL.le),
      inv_mul_lt_iff₀ hL]
  rw [hs, MeasureTheory.Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hL d)]

/-- **Averaging over the centres**: if every ball `B_ρ(w)`, `w ∈ A`, lies in `A'`, then
`|B_ρ| ∫_A F ≤ ∫_{c ∈ A'} ∫_{B_ρ(c)} F`. -/
theorem lintegral_le_lintegral_balls {F : Vec d → ℝ≥0∞} (hF : Measurable F)
    {A A' : Set (Vec d)} (hA : MeasurableSet A) (hA' : MeasurableSet A') {ρ : ℝ}
    (hAA : ∀ w ∈ A, ∀ c : Vec d, euclideanNorm (c - w) < ρ → c ∈ A') :
    volume (ball (0 : Vec d) ρ) * ∫⁻ w in A, F w ≤ ∫⁻ c in A', ∫⁻ w in ball c ρ, F w := by
  set S : Set (Vec d × Vec d) := {p | euclideanNorm (p.2 - p.1) < ρ ∧ p.2 ∈ A} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt (continuous_euclideanNorm'.comp
      (continuous_snd.sub continuous_fst)).measurable measurable_const).inter (measurable_snd hA)
  set H : Vec d × Vec d → ℝ≥0∞ := S.indicator (fun p => F p.2) with hH
  have hHm : Measurable H := (hF.comp measurable_snd).indicator hSm
  have h1 : volume (ball (0 : Vec d) ρ) * ∫⁻ w in A, F w ≤ ∫⁻ w, ∫⁻ c, H (c, w) := by
    rw [← lintegral_indicator hA, ← lintegral_const_mul _ (hF.indicator hA)]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have hcw : ∀ c, H (c, w) = (ball w ρ).indicator (fun _ => F w) c := by
        intro c
        by_cases hc : euclideanNorm (c - w) < ρ
        · have h1 : (c, w) ∈ S := ⟨(euclideanNorm_sub_comm_g w c).trans_lt hc, hw⟩
          rw [hH, indicator_of_mem h1, indicator_of_mem (show c ∈ ball w ρ from hc)]
        · have h1 : (c, w) ∉ S := fun h => hc ((euclideanNorm_sub_comm_g c w).trans_lt h.1)
          rw [hH, indicator_of_notMem h1, indicator_of_notMem (show c ∉ ball w ρ from hc)]
      simp_rw [hcw]
      rw [lintegral_indicator_const (measurableSet_ball' w ρ), volume_ball_eq w ρ]
      exact le_of_eq (mul_comm _ _)
    · rw [indicator_of_notMem hw, mul_zero]
      exact zero_le
  have h2 : ∫⁻ w, ∫⁻ c, H (c, w) = ∫⁻ c, ∫⁻ w, H (c, w) :=
    lintegral_lintegral_swap (f := fun w c => H (c, w)) ((hHm.comp measurable_swap).aemeasurable)
  have h3 : ∫⁻ c, ∫⁻ w, H (c, w) ≤ ∫⁻ c in A', ∫⁻ w in ball c ρ, F w := by
    rw [← lintegral_indicator hA']
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ A'
    · rw [indicator_of_mem hc, ← lintegral_indicator (measurableSet_ball' c ρ)]
      refine lintegral_mono fun w => ?_
      by_cases hcw : (c, w) ∈ S
      · rw [hH, indicator_of_mem hcw, indicator_of_mem (show w ∈ ball c ρ from hcw.1)]
      · rw [hH, indicator_of_notMem hcw]
        exact zero_le
    · rw [indicator_of_notMem hc]
      have h0 : ∀ w, H (c, w) = 0 := fun w => by
        rw [hH, indicator_of_notMem]
        rintro ⟨h1, h2⟩
        exact hc (hAA w h2 c ((euclideanNorm_sub_comm_g c w).trans_lt h1))
      simp [h0]
  exact h1.trans (h2.le.trans h3)

/-! ## The slices of the gradient on balls -/

variable {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}

/-- The constant of (E.30) is nonnegative. -/
theorem E8Column.C_nonneg {y : Vec d} {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (h : E8Column β C a y u Du) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) : 0 ≤ C α := by
  have h1 := h.gauss one_pos hα y
  have hs : euclideanSq (y - y) = 0 := by simp [euclideanSq, dot]
  rw [hs, Real.one_rpow, mul_one, mul_zero, zero_div, Real.exp_zero, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- **(E.31) as an `L²` bound on a ball**: for `ρ ≤ √s/2`,
`∫_{B_ρ(c)} |∇u(s, ·)|² ≤ |B_ρ| (ρ⁻¹ C s^{-d/2} e^{-α|c - y|²/(4s)})²`. -/
theorem E8Column.lintegral_ball_le {y : Vec d} {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (h : E8Column β C a y u Du) {s : ℝ} (hs : 0 < s) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    (c : Vec d) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (Real.sqrt s / 2)) :
    ∫⁻ w in ball c ρ, ENNReal.ofReal (euclideanSq (Du (w, s))) ≤
      volume (ball (0 : Vec d) ρ) * ENNReal.ofReal ((ρ⁻¹ * (C α * s ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (c - y) / (4 * s)))) ^ 2) := by
  have hρ0 : 0 < ρ := hρ.1
  set X : ℝ := C α * s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (c - y) / (4 * s)) with hX
  have hX0 : 0 ≤ X := by
    have := h.C_nonneg hα
    positivity
  set B := ball c ρ with hBdef
  have hB0 : volume B ≠ 0 := by
    exact volume_ball_ne_zero_g _ (by positivity)
  have hBt : volume B ≠ ⊤ := by
    exact volume_ball_ne_top_g _ _
  set I := ∫⁻ w in B, ENNReal.ofReal (euclideanSq (Du (w, s))) with hI
  have hg := h.grad hs hα c hρ
  have hpow : ∀ w, ENNReal.ofReal (euclideanNorm (Du (w, s))) ^ (2 : ℝ) =
      ENNReal.ofReal (euclideanSq (Du (w, s))) := fun w => by
    have h0 : 0 ≤ euclideanSq (Du (w, s)) := by
      unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [show euclideanNorm (Du (w, s)) = Real.sqrt (euclideanSq (Du (w, s))) from rfl,
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt h0]
  simp only [normalizedLqNorm, hpow] at hg
  rw [← hBdef, ← hI] at hg
  have h1 : ((volume B)⁻¹ * I) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (ρ⁻¹ * X) := by
    rw [mul_comm ρ⁻¹, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hρ0,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hρ0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hg
  have h2 : (volume B)⁻¹ * I ≤ ENNReal.ofReal ((ρ⁻¹ * X) ^ 2) := by
    have h3 := pow_le_pow_left₀ zero_le h1 2
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h3
    norm_num at h3
    rw [ENNReal.ofReal_pow (by positivity)]
    exact h3
  calc I = volume B * ((volume B)⁻¹ * I) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 hBt, one_mul]
    _ ≤ volume B * ENNReal.ofReal ((ρ⁻¹ * X) ^ 2) := by gcongr
    _ = _ := by rw [hBdef, volume_ball_eq]

section Family

variable {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- `∫_{B_ρ(c)} |∇_yP(s, p, ·)|²` is the same integral for the column with pole `p`. -/
theorem lintegral_gradY_eq (hE : ∀ y, E8Column β C a y (u y) (Du y)) {s : ℝ} (hs : 0 < s)
    (p : Vec d) (A : Set (Vec d)) :
    ∫⁻ w in A, ENNReal.ofReal (euclideanSq (gradY u s p w)) =
      ∫⁻ w in A, ENNReal.ofReal (euclideanSq (Du p (w, s))) :=
  lintegral_congr_ae (ae_restrict_of_ae (by
    filter_upwards [gradY_ae_eq hE hs p] with w hw
    rw [hw]))

/-- `w ↦ |∇_yP(s, p, w)|²` is measurable. -/
theorem measurable_gradY_sq (hE : ∀ y, E8Column β C a y (u y) (Du y)) (s : ℝ) (p : Vec d) :
    Measurable (fun w => ENNReal.ofReal (euclideanSq (gradY u s p w))) := by
  have hm := measurable_gradY_comp hE (f := fun w : Vec d => (s, p, w)) (by fun_prop)
  have hc : Continuous (euclideanSq : Vec d → ℝ) := by unfold euclideanSq dot; fun_prop
  exact ENNReal.measurable_ofReal.comp (hc.measurable.comp hm)

/-- **The `L²` bound of `∇_yP(s, p, ·)` on a ball `B_r(q)`, `r ≤ √s`**: averaging (E.31) over the
balls `B_{r/2}(c)`, `c ∈ B_{3r/2}(q)`, and comparing the Gaussian factors
(`α₀ < α`, `κ = α α₀/(α - α₀)`). -/
theorem lintegral_gradY_ball_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {s : ℝ} (hs : 0 < s)
    {α₀ α : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ < α) (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (p q : Vec d) {r : ℝ}
    (hr : 0 < r) (hrs : r ≤ Real.sqrt s) :
    ∫⁻ w in ball q r, ENNReal.ofReal (euclideanSq (gradY u s p w)) ≤
      ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) *
        ENNReal.ofReal ((2 * r⁻¹ * (C α * s ^ (-(d : ℝ) / 2)) *
          Real.exp (9 * (α * α₀ / (α - α₀)) / 16) *
          Real.exp (-α₀ * euclideanSq (q - p) / (4 * s))) ^ 2) := by
  set κ : ℝ := α * α₀ / (α - α₀) with hκ
  have hκ0 : 0 < κ := div_pos (mul_pos hα.1 hα₀) (by linarith)
  have hC := (hE p).C_nonneg hα
  set W : ℝ := 2 * r⁻¹ * (C α * s ^ (-(d : ℝ) / 2)) * Real.exp (9 * κ / 16) *
    Real.exp (-α₀ * euclideanSq (q - p) / (4 * s)) with hW
  have hρ : r / 2 ∈ Ioc (0 : ℝ) (Real.sqrt s / 2) := ⟨by positivity, by linarith⟩
  have hBρ0 : volume (ball (0 : Vec d) (r / 2)) ≠ 0 := by
    exact volume_ball_ne_zero_g _ (by positivity)
  have hBρt : volume (ball (0 : Vec d) (r / 2)) ≠ ⊤ := by
    exact volume_ball_ne_top_g _ _
  -- the averaging
  have hAA : ∀ w ∈ ball q r, ∀ c : Vec d, euclideanNorm (c - w) < r / 2 → c ∈ ball q (3 / 2 * r) :=
    fun w hw c hc => by
      show euclideanNorm (c - q) < 3 / 2 * r
      have := euclideanNorm_add_le (c - w) (w - q)
      rw [show c - w + (w - q) = c - q by abel] at this
      have hw' : euclideanNorm (w - q) < r := hw
      linarith
  have hav := lintegral_le_lintegral_balls (measurable_gradY_sq hE s p)
    (measurableSet_ball' q r) (measurableSet_ball' q (3 / 2 * r)) hAA
  -- the bound at each centre
  have hcen : ∀ c ∈ ball q (3 / 2 * r),
      ∫⁻ w in ball c (r / 2), ENNReal.ofReal (euclideanSq (gradY u s p w)) ≤
        volume (ball (0 : Vec d) (r / 2)) * ENNReal.ofReal (W ^ 2) := by
    intro c hc
    rw [lintegral_gradY_eq hE hs p]
    refine ((hE p).lintegral_ball_le hs hα c hρ).trans ?_
    -- `(ρ⁻¹ X(c))² ≤ W²`
    have hX0 : 0 ≤ (r / 2)⁻¹ * (C α * s ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (c - p) / (4 * s))) := by positivity
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hX0 ?_ 2)) _
    have hcq : euclideanSq (q - c) ≤ 9 * s / 4 := by
      have h1 : euclideanNorm (c - q) < 3 / 2 * r := hc
      have h2 : euclideanSq (q - c) = euclideanNorm (c - q) ^ 2 := by
        have h0 : 0 ≤ euclideanSq (c - q) := by
          unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
        rw [show euclideanNorm (c - q) = Real.sqrt (euclideanSq (c - q)) from rfl,
          Real.sq_sqrt h0]
        unfold euclideanSq dot
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      have h3 : 0 ≤ euclideanNorm (c - q) := Real.sqrt_nonneg _
      have h4 : r ^ 2 ≤ s := by
        have := pow_le_pow_left₀ hr.le hrs 2
        rwa [Real.sq_sqrt hs.le] at this
      rw [h2]
      nlinarith
    have hη : 0 < (α - α₀) / α₀ := div_pos (by linarith) hα₀
    have htri := euclideanSq_add_le_weighted hη (c - p) (q - c)
    rw [show c - p + (q - c) = q - p by abel] at htri
    have e1 : 1 + (α - α₀) / α₀ = α / α₀ := by field_simp; ring
    have e2 : 1 + ((α - α₀) / α₀)⁻¹ = α / (α - α₀) := by
      have : α - α₀ ≠ 0 := by linarith
      field_simp
      ring
    rw [e1, e2] at htri
    have hkey : α₀ * euclideanSq (q - p) ≤ α * euclideanSq (c - p) + κ * euclideanSq (q - c) := by
      have := mul_le_mul_of_nonneg_left htri hα₀.le
      have e3 : α₀ * (α / α₀ * euclideanSq (c - p) + α / (α - α₀) * euclideanSq (q - c)) =
          α * euclideanSq (c - p) + κ * euclideanSq (q - c) := by
        rw [hκ]; field_simp
      linarith
    have hexp : Real.exp (-α * euclideanSq (c - p) / (4 * s)) ≤
        Real.exp (9 * κ / 16) * Real.exp (-α₀ * euclideanSq (q - p) / (4 * s)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h4s : 0 < 4 * s := by positivity
      have : -α * euclideanSq (c - p) / (4 * s) - (9 * κ / 16 + -α₀ * euclideanSq (q - p) /
          (4 * s)) = (α₀ * euclideanSq (q - p) - α * euclideanSq (c - p) - 9 * κ * s / 4) /
          (4 * s) := by
        field_simp
        ring
      have hnum : α₀ * euclideanSq (q - p) - α * euclideanSq (c - p) - 9 * κ * s / 4 ≤ 0 := by
        nlinarith
      have : (α₀ * euclideanSq (q - p) - α * euclideanSq (c - p) - 9 * κ * s / 4) / (4 * s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum h4s.le
      linarith
    calc (r / 2)⁻¹ * (C α * s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (c - p) / (4 * s)))
        = 2 * r⁻¹ * (C α * s ^ (-(d : ℝ) / 2)) *
            Real.exp (-α * euclideanSq (c - p) / (4 * s)) := by
          rw [inv_div]; field_simp
      _ ≤ 2 * r⁻¹ * (C α * s ^ (-(d : ℝ) / 2)) *
            (Real.exp (9 * κ / 16) * Real.exp (-α₀ * euclideanSq (q - p) / (4 * s))) := by
          gcongr
      _ = W := by rw [hW]; ring
  have hint : ∫⁻ c in ball q (3 / 2 * r), ∫⁻ w in ball c (r / 2),
      ENNReal.ofReal (euclideanSq (gradY u s p w)) ≤
        volume (ball q (3 / 2 * r)) *
          (volume (ball (0 : Vec d) (r / 2)) * ENNReal.ofReal (W ^ 2)) := by
    calc _ ≤ ∫⁻ c in ball q (3 / 2 * r),
          volume (ball (0 : Vec d) (r / 2)) * ENNReal.ofReal (W ^ 2) :=
          setLIntegral_mono' (measurableSet_ball' q _) hcen
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have hfin := hav.trans hint
  rw [show volume (ball q (3 / 2 * r)) * (volume (ball (0 : Vec d) (r / 2)) *
      ENNReal.ofReal (W ^ 2)) = volume (ball (0 : Vec d) (r / 2)) *
        (volume (ball q (3 / 2 * r)) * ENNReal.ofReal (W ^ 2)) by ring] at hfin
  have hcancel := (ENNReal.mul_le_mul_iff_right hBρ0 hBρt).1 hfin
  refine hcancel.trans (le_of_eq ?_)
  rw [volume_ball_eq, volume_ball_zero_mul' (by norm_num : (0 : ℝ) < 3 / 2)]

/-- **(E.8) for `∇_yP(·, p, ·)` on the cylinder `Q_r(t, q)`** (AKM.txt 30791: a consequence of
(E.31)): for `r ≤ √t/2` every time `τ ∈ (t - r², t)` has `τ > 3t/4`, so `r ≤ √τ` and
`lintegral_gradY_ball_le` applies at `s = τ`; integrate over `τ`. -/
theorem gradY_cylinder_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {α₀ α : ℝ} (hα₀ : 0 < α₀)
    (h01 : α₀ < α) (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t) (p q : Vec d) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    ENNReal.ofReal r * spaceTimeMeanLpNorm (backwardCylinder q t r) 2
        (fun z => euclideanNorm (gradY u z.2 p z.1)) ≤
      ENNReal.ofReal (2 * Real.sqrt ((3 / 2) ^ d) * (C α * (3 / 4) ^ (-(d : ℝ) / 2)) *
        Real.exp (9 * (α * α₀ / (α - α₀)) / 16) * t ^ (-(d : ℝ) / 2) *
        Real.exp (-α₀ * euclideanSq (q - p) / (4 * t))) := by
  have hr0 : 0 < r := hr.1
  have hr2 : r ^ 2 ≤ t / 4 := by
    have h := pow_le_pow_left₀ hr0.le hr.2 2
    rwa [div_pow, Real.sq_sqrt ht.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  set κ : ℝ := α * α₀ / (α - α₀) with hκ
  have hC := (hE p).C_nonneg hα
  set X : ℝ := euclideanSq (q - p) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]; unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set W : ℝ := 2 * r⁻¹ * (C α * (3 * t / 4) ^ (-(d : ℝ) / 2)) * Real.exp (9 * κ / 16) *
    Real.exp (-α₀ * X / (4 * t)) with hW
  have hW0 : 0 ≤ W := by positivity
  set G : Vec d × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanSq (gradY u z.2 p z.1)) with hG
  have hGm : Measurable G := by
    have hm := measurable_gradY_comp hE (f := fun z : Vec d × ℝ => (z.2, p, z.1)) (by fun_prop)
    have hc : Continuous (euclideanSq : Vec d → ℝ) := by unfold euclideanSq dot; fun_prop
    exact ENNReal.measurable_ofReal.comp (hc.measurable.comp hm)
  -- each slice
  have hslice : ∀ τ ∈ Ioo (t - r ^ 2) t, ∫⁻ w in ball q r, G (w, τ) ≤
      ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) * ENNReal.ofReal (W ^ 2) := by
    rintro τ ⟨hτ1, hτ2⟩
    have hτ34 : 3 * t / 4 < τ := by linarith
    have hτ : 0 < τ := by linarith
    have hrτ : r ≤ Real.sqrt τ := (Real.le_sqrt' hr0).2 (by linarith)
    refine (lintegral_gradY_ball_le hE hτ hα₀ h01 hα p q hr0 hrτ).trans ?_
    gcongr ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) * ENNReal.ofReal ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hpow : τ ^ (-(d : ℝ) / 2) ≤ (3 * t / 4) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hτ34.le
        (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
    have hexp : Real.exp (-α₀ * X / (4 * τ)) ≤ Real.exp (-α₀ * X / (4 * t)) := by
      apply Real.exp_le_exp.2
      rw [neg_mul, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [hW]
    gcongr
  -- the cylinder
  have hQ : ∫⁻ z in backwardCylinder q t r, G z ≤ ENNReal.ofReal (r ^ 2) *
      (ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) * ENNReal.ofReal (W ^ 2)) := by
    rw [backwardCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hGm.aemeasurable]
    calc _ ≤ ∫⁻ τ in Ioo (t - r ^ 2) t,
          ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) * ENNReal.ofReal (W ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo hslice
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioo, show t - (t - r ^ 2) = r ^ 2 by ring,
            mul_comm]
  have hB0 : volume (ball q r) ≠ 0 := by
    exact volume_ball_ne_zero_g _ (by positivity)
  have hBt : volume (ball q r) ≠ ⊤ := by
    exact volume_ball_ne_top_g _ _
  have hvolQ : volume (backwardCylinder q t r) = volume (ball q r) * ENNReal.ofReal (r ^ 2) := by
    rw [backwardCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show t - (t - r ^ 2) = r ^ 2 by ring]
  have hQ0 : volume (backwardCylinder q t r) ≠ 0 := by
    rw [hvolQ]; exact mul_ne_zero hB0 (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQt : volume (backwardCylinder q t r) ≠ ⊤ := by
    rw [hvolQ]; exact ENNReal.mul_ne_top hBt ENNReal.ofReal_ne_top
  set V : ℝ := Real.sqrt ((3 / 2) ^ d) * W with hV
  have hV0 : 0 ≤ V := by positivity
  -- the mean
  have hmean : (volume (backwardCylinder q t r))⁻¹ * ∫⁻ z in backwardCylinder q t r, G z ≤
      ENNReal.ofReal (V ^ 2) := by
    have e : ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((3 / 2) ^ d) *
        volume (ball (0 : Vec d) r) * ENNReal.ofReal (W ^ 2)) =
        volume (backwardCylinder q t r) * ENNReal.ofReal (V ^ 2) := by
      rw [hvolQ, volume_ball_eq q r, hV, show (Real.sqrt ((3 / 2) ^ d) * W) ^ 2 =
        (3 / 2) ^ d * W ^ 2 by rw [mul_pow, Real.sq_sqrt (by positivity)],
        ENNReal.ofReal_mul (by positivity)]
      ring
    calc _ ≤ (volume (backwardCylinder q t r))⁻¹ *
          (volume (backwardCylinder q t r) * ENNReal.ofReal (V ^ 2)) := by
          rw [← e]; gcongr
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hQ0 hQt, one_mul]
  have hnorm : spaceTimeMeanLpNorm (backwardCylinder q t r) 2
      (fun z => euclideanNorm (gradY u z.2 p z.1)) ≤ ENNReal.ofReal V := by
    have hmeas : Measurable (fun z : Vec d × ℝ => euclideanNorm (gradY u z.2 p z.1)) :=
      continuous_euclideanNorm'.measurable.comp
        (measurable_gradY_comp hE (f := fun z : Vec d × ℝ => (z.2, p, z.1)) (by fun_prop))
    rw [spaceTimeMeanLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hmeas.aestronglyMeasurable, lintegral_smul_measure]
    have hpw : ∀ z : Vec d × ℝ, ‖euclideanNorm (gradY u z.2 p z.1)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (euclideanSq (gradY u z.2 p z.1)) := fun z => by
      have h0 : 0 ≤ euclideanSq (gradY u z.2 p z.1) := by
        unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rw [show euclideanNorm (gradY u z.2 p z.1) =
          Real.sqrt (euclideanSq (gradY u z.2 p z.1)) from rfl,
        Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
        Real.sq_sqrt h0]
    simp only [smul_eq_mul, ENNReal.toReal_ofNat, hpw]
    calc ((volume (backwardCylinder q t r))⁻¹ * ∫⁻ z in backwardCylinder q t r,
          ENNReal.ofReal (euclideanSq (gradY u z.2 p z.1))) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (V ^ 2) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hmean (by norm_num)
      _ = ENNReal.ofReal V := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hV0]
  calc ENNReal.ofReal r * spaceTimeMeanLpNorm (backwardCylinder q t r) 2
        (fun z => euclideanNorm (gradY u z.2 p z.1)) ≤ ENNReal.ofReal r * ENNReal.ofReal V := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hr0.le]
        congr 1
        rw [hV, hW, show 3 * t / 4 = 3 / 4 * t by ring, Real.mul_rpow (by norm_num) ht.le]
        field_simp

end Family

end PropositionE1

end QSH
