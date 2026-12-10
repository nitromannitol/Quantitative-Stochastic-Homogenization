import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820FirstTerm

/-!
# Section 8.6, Theorem 8.20, Step 2: term 2 of the fill (c) of erratum 8.20-x

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 2 (AKM.txt 21228–21265).

ROUTE DEVIATION (erratum 8.20-x, gap; ruled fill (c), coord-check 8.20-s-x): see
`Theorem820FirstTerm.lean`. Term 2 of the fill is
`∫ (P(τ, x, z) − P̄(τ, x − z)) P̄(T, z − y) dz` with `τ ⩽ ρ₀ T`. Both kernels have mass `1`
((E.4) and `integral_homogenizedHeatKernel`), so the term is
`∫ (P(τ, x, z) − P̄(τ, x − z)) (g(z) − g(x)) dz`, `g = P̄(T, · − y)`. The mean value theorem and
`√T |∂_kP̄| ⩽ C gaussianDecay` bound `|g(z) − g(x)|` by `C T^{−1/2} |z − x|` times the envelope at
`x − y`, at the cost of a factor `exp(β|z − x|²/(4εT))` (the change of centre); the Gaussian
envelopes of the two kernels at the scale `√τ` absorb it and give the first moment `C √τ`. The
result is `C (τ/T)^{1/2} gaussianDecay α T (x − y)` (`theorem_8_20_second_term`).

The ruling's sketch uses the second-order Taylor expansion and the first moments; the first-order
expansion used here gives the same factor `(τ/T)^{1/2}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem euclideanSq_nonneg_t2 (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanSq_sub_comm_t2 (x z : Vec d) :
    euclideanSq (x - z) = euclideanSq (z - x) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem euclideanSq_smul_t2 (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  unfold euclideanSq dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The change of centre of the envelope**: for `ε > 0`,
`gaussianDecay β T (w − y) ⩽ gaussianDecay (β/(1 + ε)) T (x − y) exp(β|w − x|²/(4εT))`. -/
theorem gaussianDecay_shift_le {β ε T : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hT : 0 < T)
    (x w y : Vec d) :
    gaussianDecay β T (w - y) ≤ gaussianDecay (β / (1 + ε)) T (x - y) *
      Real.exp (β * euclideanSq (w - x) / (4 * ε * T)) := by
  have hvec := mul_div_add_euclideanSq_add_le (d := d) (p := 1 / ε) (q := 1) (by positivity)
    one_pos (x - w) (w - y)
  rw [show x - w + (w - y) = x - y by abel, euclideanSq_sub_comm_t2 x w] at hvec
  have hc : 1 / ε * 1 / (1 / ε + 1) = 1 / (1 + ε) := by
    field_simp
  rw [hc] at hvec
  have hS0 := euclideanSq_nonneg_t2 (x - y)
  have hexp : -(β * euclideanSq (w - y)) / (4 * T) ≤
      -(β / (1 + ε) * euclideanSq (x - y)) / (4 * T) + β * euclideanSq (w - x) / (4 * ε * T) := by
    have h1 : β * (1 / (1 + ε) * euclideanSq (x - y)) ≤
        β * (1 / ε * euclideanSq (w - x) + 1 * euclideanSq (w - y)) :=
      mul_le_mul_of_nonneg_left hvec hβ
    have e1 : -(β / (1 + ε) * euclideanSq (x - y)) / (4 * T) +
        β * euclideanSq (w - x) / (4 * ε * T) =
          (-(β * (1 / (1 + ε) * euclideanSq (x - y))) +
            β * (1 / ε * euclideanSq (w - x))) / (4 * T) := by
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  unfold gaussianDecay
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (Real.rpow_nonneg hT.le _)

/-! ## The mean value theorem for `P̄(T, · − y)` -/

/-- **The increment of `g = P̄(T, · − y)`**: if `√T |∂_kP̄(T, ·)| ⩽ C₁ gaussianDecay β T`, then
`|g(z) − g(x)| ⩽ d C₁ |z − x| / √T · gaussianDecay (β/(1 + ε)) T (x − y) exp(β|z − x|²/(4εT))`. -/
theorem abs_homogenizedHeatKernel_sub_le {A : Mat d} {β ε T C₁ : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (hT : 0 < T) (hC₁ : 0 ≤ C₁)
    (hD : ∀ (w : Vec d) (k : Fin d),
      Real.sqrt T * |coordinateDerivative k (homogenizedHeatKernel A T) w| ≤
        C₁ * gaussianDecay β T w)
    (x y z : Vec d) :
    |homogenizedHeatKernel A T (z - y) - homogenizedHeatKernel A T (x - y)| ≤
      (d : ℝ) * C₁ * euclideanNorm (z - x) / Real.sqrt T *
        (gaussianDecay (β / (1 + ε)) T (x - y) *
          Real.exp (β * euclideanSq (z - x) / (4 * ε * T))) := by
  set v := z - x with hv
  set f := homogenizedHeatKernel A T with hf
  have hdiff : Differentiable ℝ f :=
    (contDiff_homogenizedHeatKernel A T).differentiable (by simp)
  set φ : ℝ → ℝ := fun s => f (x + s • v - y) with hφ
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v - y) v s := fun s => by
    simpa using (((hasDerivAt_id s).smul_const v).const_add x).sub_const y
  have hderiv : ∀ s : ℝ, HasDerivAt φ (fderiv ℝ f (x + s • v - y) v) s := fun s => by
    have h := (hdiff (x + s • v - y)).hasFDerivAt.comp_hasDerivAt s (hline s)
    exact h
  have hcont : ContinuousOn φ (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun s => (hderiv s).continuousAt).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s => fderiv ℝ f (x + s • v - y) v) one_pos hcont (fun s _ => hderiv s)
  have hφ1 : φ 1 = f (z - y) := by simp [hφ, hv]
  have hφ0 : φ 0 = f (x - y) := by simp [hφ]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  rw [← hslope]
  set w := x + c • v with hw
  have hwy : x + c • v - y = w - y := rfl
  rw [hwy]
  -- the derivative along `v` as a sum of coordinate derivatives
  have hvsum : v = ∑ k : Fin d, v k • (unitVector k : Vec d) := by
    ext i
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  have hsum : fderiv ℝ f (w - y) v =
      ∑ k : Fin d, v k * coordinateDerivative k f (w - y) := by
    conv_lhs => rw [hvsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsum]
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hgw := gaussianDecay_nonneg (α := β) hT (w - y)
  have hk : ∀ k : Fin d, |v k * coordinateDerivative k f (w - y)| ≤
      euclideanNorm v * (C₁ * gaussianDecay β T (w - y) / Real.sqrt T) := by
    intro k
    rw [abs_mul]
    refine mul_le_mul (abs_apply_le_euclideanNorm v k) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [le_div_iff₀ hsT, mul_comm]
    exact hD (w - y) k
  have hsum_le : |∑ k : Fin d, v k * coordinateDerivative k f (w - y)| ≤
      (d : ℝ) * (euclideanNorm v * (C₁ * gaussianDecay β T (w - y) / Real.sqrt T)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine hsum_le.trans ?_
  -- the change of centre from `w` to `x`
  have hshift := gaussianDecay_shift_le (d := d) hβ hε hT x w y
  have hwx : euclideanSq (w - x) ≤ euclideanSq v := by
    rw [show w - x = c • v by rw [hw]; abel, euclideanSq_smul_t2]
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have := euclideanSq_nonneg_t2 v
    nlinarith
  have hexp : Real.exp (β * euclideanSq (w - x) / (4 * ε * T)) ≤
      Real.exp (β * euclideanSq v / (4 * ε * T)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left hwx hβ
  have hn : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have hg1 := gaussianDecay_nonneg (α := β / (1 + ε)) hT (x - y)
  calc (d : ℝ) * (euclideanNorm v * (C₁ * gaussianDecay β T (w - y) / Real.sqrt T))
      = (d : ℝ) * C₁ * euclideanNorm v / Real.sqrt T * gaussianDecay β T (w - y) := by ring
    _ ≤ (d : ℝ) * C₁ * euclideanNorm v / Real.sqrt T *
        (gaussianDecay (β / (1 + ε)) T (x - y) *
          Real.exp (β * euclideanSq (w - x) / (4 * ε * T))) := by gcongr
    _ ≤ _ := by gcongr

/-! ## Term 2, abstractly -/

/-- **The first moment at the scale `√τ` with the change-of-centre factor**: for `2βτ ⩽ aεT`,
`|v| exp(β|v|²/(4εT)) gaussianDecay a τ v ⩽ (1 + 4/a) √τ gaussianDecay (a/4) τ v`. -/
theorem norm_mul_exp_mul_gaussianDecay_le {a β ε τ T : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hτ : 0 < τ) (hT : 0 < T) (hτT : 2 * β * τ ≤ a * ε * T) (v : Vec d) :
    euclideanNorm v * Real.exp (β * euclideanSq v / (4 * ε * T)) * gaussianDecay a τ v ≤
      (1 + 4 / a) * Real.sqrt τ * gaussianDecay (a / 4) τ v := by
  have hS := euclideanSq_nonneg_t2 v
  have hst : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  -- the factor is absorbed by half of the exponent
  have h1 : Real.exp (β * euclideanSq v / (4 * ε * T)) * gaussianDecay a τ v ≤
      gaussianDecay (a / 2) τ v := by
    unfold gaussianDecay
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hτ.le _)
    have key : β * euclideanSq v / (4 * ε * T) ≤ a * euclideanSq v / (8 * τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hτT hS
      nlinarith
    have e1 : β * euclideanSq v / (4 * ε * T) + -(a * euclideanSq v) / (4 * τ) ≤
        a * euclideanSq v / (8 * τ) + -(a * euclideanSq v) / (4 * τ) := by linarith
    refine e1.trans (le_of_eq ?_)
    field_simp
    ring
  have h2 := one_add_mul_gaussianDecay_le (d := d) (β := a / 2) (ε := a / 16) (by positivity) hτ v
  rw [show a / 2 - 4 * (a / 16) = a / 4 by ring, show 1 + 1 / (4 * (a / 16)) = 1 + 4 / a by
    field_simp; ring] at h2
  have hn : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  have hnv : euclideanNorm v ≤ Real.sqrt τ * (1 + euclideanNorm v / Real.sqrt τ) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hst.ne']
    linarith [Real.sqrt_nonneg τ]
  have hg2 := gaussianDecay_nonneg (α := a / 2) hτ v
  calc euclideanNorm v * Real.exp (β * euclideanSq v / (4 * ε * T)) * gaussianDecay a τ v
      = euclideanNorm v * (Real.exp (β * euclideanSq v / (4 * ε * T)) * gaussianDecay a τ v) := by
        ring
    _ ≤ euclideanNorm v * gaussianDecay (a / 2) τ v := mul_le_mul_of_nonneg_left h1 hn
    _ ≤ Real.sqrt τ * (1 + euclideanNorm v / Real.sqrt τ) * gaussianDecay (a / 2) τ v :=
        mul_le_mul_of_nonneg_right hnv hg2
    _ = Real.sqrt τ * ((1 + euclideanNorm v / Real.sqrt τ) * gaussianDecay (a / 2) τ v) := by
        ring
    _ ≤ Real.sqrt τ * ((1 + 4 / a) * gaussianDecay (a / 4) τ v) :=
        mul_le_mul_of_nonneg_left h2 hst.le
    _ = _ := by ring

/-- **Term 2, abstractly**: if `D` is measurable with `∫ D = 0` and
`|D(z)| ⩽ Ck gaussianDecay a τ (z − x)`, `g = P̄(T, · − y)` with the derivative bound of
`abs_homogenizedHeatKernel_sub_le`, and `2βτ ⩽ aεT`, then
`|∫ D g| ⩽ Ck d C₁ (1 + 4/a) c(d, a) √τ/√T · gaussianDecay (β/(1 + ε)) T (x − y)`. -/
theorem abs_integral_mul_homogenizedHeatKernel_le {A : Mat d} {a β ε τ T C₁ Ck : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) (hε : 0 < ε) (hτ : 0 < τ) (hT : 0 < T) (hC₁ : 0 ≤ C₁)
    (hCk : 0 ≤ Ck) (hτT : 2 * β * τ ≤ a * ε * T)
    (hD : ∀ (w : Vec d) (k : Fin d),
      Real.sqrt T * |coordinateDerivative k (homogenizedHeatKernel A T) w| ≤
        C₁ * gaussianDecay β T w)
    (x y : Vec d) {D : Vec d → ℝ} (hDm : AEStronglyMeasurable D volume) (hD0 : ∫ z, D z = 0)
    (hDb : ∀ z, |D z| ≤ Ck * gaussianDecay a τ (z - x)) :
    |∫ z, D z * homogenizedHeatKernel A T (z - y)| ≤
      Ck * ((d : ℝ) * C₁ * (1 + 4 / a) * (4 * Real.pi / (a / 4)) ^ ((d : ℝ) / 2)) *
        (Real.sqrt τ / Real.sqrt T) * gaussianDecay (β / (1 + ε)) T (x - y) := by
  set g : Vec d → ℝ := fun z => homogenizedHeatKernel A T (z - y) with hg
  have hgc : Continuous g :=
    (continuous_homogenizedHeatKernel_g9 A T).comp (continuous_id.sub continuous_const)
  set M := (d : ℝ) * C₁ / Real.sqrt T * gaussianDecay (β / (1 + ε)) T (x - y) with hM
  have hM0 : 0 ≤ M := by
    have := gaussianDecay_nonneg (α := β / (1 + ε)) hT (x - y)
    positivity
  -- the dominating function
  set b : Vec d → ℝ :=
    fun z => Ck * M * ((1 + 4 / a) * Real.sqrt τ * gaussianDecay (a / 4) τ (z - x)) with hb
  have hbi : Integrable b :=
    (((integrable_gaussianDecay_g9 (by positivity) hτ).comp_sub_right x).const_mul _).const_mul _
  have hpt : ∀ z, |D z * (g z - g x)| ≤ b z := by
    intro z
    have h1 := abs_homogenizedHeatKernel_sub_le (d := d) (A := A) hβ hε hT hC₁ hD x y z
    have h2 := norm_mul_exp_mul_gaussianDecay_le (d := d) ha hε hτ hT hτT (z - x)
    have hga := gaussianDecay_nonneg (α := a) hτ (z - x)
    have hn : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
    have hex := (Real.exp_pos (β * euclideanSq (z - x) / (4 * ε * T))).le
    rw [abs_mul]
    calc |D z| * |g z - g x|
        ≤ (Ck * gaussianDecay a τ (z - x)) * ((d : ℝ) * C₁ * euclideanNorm (z - x) /
            Real.sqrt T * (gaussianDecay (β / (1 + ε)) T (x - y) *
              Real.exp (β * euclideanSq (z - x) / (4 * ε * T)))) :=
          mul_le_mul (hDb z) h1 (abs_nonneg _) (by positivity)
      _ = Ck * M * (euclideanNorm (z - x) * Real.exp (β * euclideanSq (z - x) / (4 * ε * T)) *
            gaussianDecay a τ (z - x)) := by rw [hM]; ring
      _ ≤ b z := by
          rw [hb]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint1 : Integrable (fun z => D z * (g z - g x)) := by
    refine hbi.mono' (hDm.mul (hgc.sub continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hpt z
  have hDi : Integrable D := by
    refine (((integrable_gaussianDecay_g9 ha hτ).comp_sub_right x).const_mul Ck).mono' hDm
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hDb z
  have hsplit : ∫ z, D z * g z = ∫ z, D z * (g z - g x) := by
    have e : (fun z => D z * g z) = fun z => D z * (g z - g x) + g x * D z := by
      funext z
      ring
    rw [e, integral_add hint1 (hDi.const_mul _), integral_const_mul, hD0, mul_zero, add_zero]
  rw [hsplit]
  have hI := norm_integral_le_of_norm_le hbi
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hpt z)
  rw [Real.norm_eq_abs] at hI
  refine hI.trans (le_of_eq ?_)
  rw [hb, integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun z => gaussianDecay (a / 4) τ z) x,
    integral_gaussianDecay_g9 (by positivity) hτ, hM]
  ring

/-! ## Term 2 of the fill (c) -/

/-- **Theorem 8.20, Step 2, term 2** (erratum 8.20-x, fill (c)): for `d ≥ 2`, `α ∈ (0, Λ⁻¹)` and
`CA` of (8.47) there are `C` and `ρ₀ > 0` such that, for `aBar`, `P` a Green function with (8.47),
`τ, T > 0` with `τ ⩽ ρ₀ T` and every `x, y`,
`|∫ (P(τ, x, z) − P̄(τ, x − z)) P̄(T, z − y) dz| ⩽ C (τ/T)^{1/2} gaussianDecay α T (x − y)`.
Mass conservation (E.4) for `P(τ, x, ·)` and `∫ P̄ = 1`, the increment of `P̄(T, · − y)` and the
Gaussian envelopes of both kernels at the scale `√τ` (no homogenization input). -/
theorem theorem_8_20_second_term (d : ℕ) (Λ : ℝ) (α : ℝ) (hα : 0 < α) (hαΛ : α < Λ⁻¹)
    (CA : ℝ → ℝ) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d),
      aBar.transpose = aBar → HomogenizedMatrixBounds aBar Λ →
      ∀ (P : ℝ → Vec d → Vec d → ℝ) (DP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DP DyP → IsNashAronsonBounded Λ P CA →
      ∀ τ T : ℝ, 0 < τ → 0 < T → τ ≤ ρ₀ * T → ∀ x y : Vec d,
        |∫ z, (P τ x z - homogenizedHeatKernel aBar τ (x - z)) *
            homogenizedHeatKernel aBar T (z - y)| ≤
          C * (Real.sqrt τ / Real.sqrt T) * gaussianDecay α T (x - y) := by
  set a₀ := (α + Λ⁻¹) / 2 with ha₀
  have hαa : α < a₀ := by linarith
  have ha₀Λ : a₀ < Λ⁻¹ := by linarith
  have ha₀ : 0 < a₀ := by linarith
  have hmem : a₀ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨ha₀, ha₀Λ⟩
  obtain ⟨Cb, hCb, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hmem
  obtain ⟨C₁, hC₁, hD⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) hmem
  set ε := (a₀ - α) / α with hε
  have hε0 : 0 < ε := div_pos (by linarith) hα
  have hβε : a₀ / (1 + ε) = α := by
    have h1 : (1 + ε) * α = a₀ := by rw [hε, add_mul, div_mul_cancel₀ _ hα.ne']; ring
    rw [div_eq_iff (by positivity), mul_comm, h1]
  set Ck := max (CA a₀) 0 + Cb with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set C := Ck * ((d : ℝ) * C₁ * (1 + 4 / a₀) * (4 * Real.pi / (a₀ / 4)) ^ ((d : ℝ) / 2)) + 1
    with hC
  refine ⟨C, ε / 2, by positivity, by positivity, ?_⟩
  intro a aBar hsymm hbd P DP DyP hP hNA τ T hτ hT hτT x y
  have hτT' : 2 * a₀ * τ ≤ a₀ * ε * T := by
    have := mul_le_mul_of_nonneg_left hτT (by positivity : (0 : ℝ) ≤ 2 * a₀)
    nlinarith
  set D : Vec d → ℝ := fun z => P τ x z - homogenizedHeatKernel aBar τ (x - z) with hDdef
  have hPc : Continuous fun z => P τ x z := by
    have h := hP.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun z : Vec d =>
        (⟨hτ, mem_univ _⟩ : (τ, x, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d × Vec d))))
    exact h
  have hDm : AEStronglyMeasurable D volume :=
    (hPc.sub ((continuous_homogenizedHeatKernel_g9 aBar τ).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hDb : ∀ z, |D z| ≤ Ck * gaussianDecay a₀ τ (z - x) := by
    intro z
    have hsym : gaussianDecay a₀ τ (x - z) = gaussianDecay a₀ τ (z - x) := by
      unfold gaussianDecay
      rw [euclideanSq_sub_comm_t2]
    have h1 := hNA a₀ ha₀ ha₀Λ τ hτ x z
    have h2 := hb aBar hsymm hbd τ hτ (x - z)
    have hg := gaussianDecay_nonneg (α := a₀) hτ (x - z)
    calc |D z| ≤ |P τ x z| + |homogenizedHeatKernel aBar τ (x - z)| := abs_sub _ _
      _ ≤ max (CA a₀) 0 * gaussianDecay a₀ τ (x - z) + Cb * gaussianDecay a₀ τ (x - z) := by
          rw [abs_of_nonneg h2.1]
          exact add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)) h2.2
      _ = Ck * gaussianDecay a₀ τ (z - x) := by rw [hsym, hCk]; ring
  -- the masses
  have hPi : Integrable fun z => P τ x z := by
    refine (((integrable_gaussianDecay_g9 ha₀ hτ).comp_sub_right x).const_mul
      (max (CA a₀) 0)).mono' hPc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have h1 := hNA a₀ ha₀ ha₀Λ τ hτ x z
    have hsym : gaussianDecay a₀ τ (x - z) = gaussianDecay a₀ τ (z - x) := by
      unfold gaussianDecay
      rw [euclideanSq_sub_comm_t2]
    rw [Real.norm_eq_abs, ← hsym]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianDecay_nonneg hτ _))
  have hPmass : ∫ z, P τ x z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => hP.nonneg τ hτ x z)
      hPc.aestronglyMeasurable]
    have h := hP.mass_snd τ hτ x
    have e : (fun z => ENNReal.ofReal (P τ x z)) = fun z => ENNReal.ofReal |P τ x z| := by
      funext z
      rw [abs_of_nonneg (hP.nonneg τ hτ x z)]
    rw [e, h, ENNReal.toReal_one]
  have hBi : Integrable fun z => homogenizedHeatKernel aBar τ (x - z) :=
    (integrable_homogenizedHeatKernel hsymm hbd hτ).comp_sub_left x
  have hBmass : ∫ z, homogenizedHeatKernel aBar τ (x - z) = 1 := by
    rw [integral_sub_left_eq_self (fun z => homogenizedHeatKernel aBar τ z) volume x,
      integral_homogenizedHeatKernel hsymm hbd hτ]
  have hD0 : ∫ z, D z = 0 := by
    rw [hDdef, integral_sub hPi hBi, hPmass, hBmass, sub_self]
  have h := abs_integral_mul_homogenizedHeatKernel_le (d := d) (A := aBar) ha₀ ha₀.le hε0 hτ hT
    hC₁ hCk0 hτT' (fun w k => hD aBar hsymm hbd T hT w k) x y hDm hD0 hDb
  rw [hβε] at h
  refine h.trans ?_
  have hg := gaussianDecay_nonneg (α := α) hT (x - y)
  have hq : 0 ≤ Real.sqrt τ / Real.sqrt T := by positivity
  have hK0 : 0 ≤ (d : ℝ) * C₁ * (1 + 4 / a₀) * (4 * Real.pi / (a₀ / 4)) ^ ((d : ℝ) / 2) := by
    positivity
  gcongr
  rw [hC]
  linarith

end QSH
