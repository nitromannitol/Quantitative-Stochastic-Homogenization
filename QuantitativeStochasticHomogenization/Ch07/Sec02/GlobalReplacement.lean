import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Replacement
import QuantitativeStochasticHomogenization.Ch06.Sec03.BoundaryLayerSolution

/-!
# Lemma 7.15, Step 2 on `U`: the replacement `v_r` and the `F`-term

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15, Step 2, with `Ũ = U` and `u^ε_1 = u` (the global form
`theorem_7_7_global_statement`): the global analogues of Steps 3 and (7.25) of the proof of
Lemma 7.6 (`Ch07/Sec01/Lemma76Replacement.lean`).

* The replacement: `exists_globalReplacement`. For a solution `u ∈ H¹(U)` of
  `-∇·(a∇u) = ∇·F` in an open `U` and a ball `B_R(x)`, there is `w ∈ H¹₀(B_R(x) ∩ U)`, equal to
  `0` (with its gradient) outside `B_R(x) ∩ U`, such that `v = u + w` solves `-∇·(a∇v) = 0` in
  `B_R(x) ∩ U` and `‖∇w‖²_{L²(U)} ≤ ‖F‖²_{L²(B_R(x) ∩ U)}`. The function `v` is the book's
  `v_r ∈ u + H¹₀(B_{2r}(x) ∩ U)`, extended by `u` outside `B_{2r}(x) ∩ U` (with `R = 2r`). The
  Dirichlet problem on the bounded open set `B_R(x) ∩ U` is solved by
  `exists_boundaryLayerSolution`; the energy bound tests both equations with `w`.
* `exists_globalReplacement_of_H01`: if moreover `U` is bounded and `u ∈ H¹₀(U)`, then
  `w ∈ H¹₀(U)` and `v = u + w ∈ H¹₀(U)`.
* `H01.vanishesOnFrontierWithin`: a function of `H¹₀(U)` vanishes on `V ∩ ∂U` in the sense of
  `VanishesOnFrontierWithin` for every bounded open `V`; this is the boundary condition under
  which `BoundaryLipschitzEstimateAbove` applies to `v` at the balls `B_t(z)`, `z ∈ ∂U`.
* (7.25) on `U`: `ofReal_vectorRms_inter_le_eLpMeanNormOn_coarsenedMaximal`. With
  `G = (M_ρ(1_U |F|²))^{1/2}`, `‖F‖_{L̲²(B_{2r}(x) ∩ U)} ≤ 2^d κ^{-1/2} ‖G‖_{L̲²(B_{2r}(x) ∩ U)}`
  when `ρ(x) < 4r` and `|B_{2r}(x) ∩ U| ≥ κ |B_{2r}(x)|`. In Section 7.1 the lower volume bound
  is automatic (`B_{2r}(x) ⊆ B_1`); on `U` it is the lower density of a Lipschitz domain, a
  hypothesis here.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Small facts -/

private theorem dot_comm_gr (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_le_half_add_gr (x y : Vec d) :
    dot x y ≤ (euclideanSq x + euclideanSq y) / 2 := by
  have h : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg' _
  have e : euclideanSq (x - y) = euclideanSq x + euclideanSq y - 2 * dot x y := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- A weak divergence `0` is unchanged when the field is changed off the (measurable) set. -/
private theorem hasWeakDivergence_congr_on_gr {U : Set (Vec d)} (hU : MeasurableSet U)
    {F F' : Vec d → Vec d} (H : HasWeakDivergence U F (fun _ => 0))
    (hF : ∀ x ∈ U, F x = F' x) : HasWeakDivergence U F' (fun _ => 0) := by
  have hae : F =ᵐ[volume.restrict U] F' :=
    (ae_restrict_iff' hU).2 (Filter.Eventually.of_forall hF)
  refine ⟨fun i => (H.1 i).congr (hae.mono fun x hx => congrFun hx i), H.2.1, fun ψ hψ => ?_⟩
  rw [← H.2.2 ψ hψ]
  exact setIntegral_congr_fun hU fun x hx => by simp only [hF x hx]

/-- `M_ρ f(y) < ∞` for `f` integrable and `ρ(y) > 0`. -/
private theorem coarsenedMaximalFunction_ne_top_gr {ρ f : Vec d → ℝ} (hf : Integrable f volume)
    {y : Vec d} (hρ : 0 < ρ y) : coarsenedMaximalFunction ρ f y ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_ball_ne_zero' y hρ))
      (hasFiniteIntegral_iff_enorm.1 hf.2).ne) ?_
  unfold coarsenedMaximalFunction
  refine iSup₂_le fun s hs => mul_le_mul' (ENNReal.inv_le_inv.2 (measure_mono fun p hp => ?_))
    (setLIntegral_le_lintegral _ _)
  exact lt_trans (show euclideanNorm (p - y) < ρ y from hp) hs.2

/-! ## The boundary condition of `H¹₀(U)` -/

/-- **`u ∈ H¹₀(U)` vanishes on `V ∩ ∂U`**: for `U` open and bounded and every bounded open `V`,
the zero extension `1_U u` has the weak gradient `1_U g` in `V`. -/
theorem H01.vanishesOnFrontierWithin {U V : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : H01 U u g) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) : VanishesOnFrontierWithin V U u g :=
  ((h.zero_extend hUo (hVo.union hUo) (hVb.union hUb) subset_union_right).2.2.1).mono
    subset_union_left

/-! ## Step 2: the replacement `v_r = u + w` on `B_R(x) ∩ U` -/

/-- **The replacement `v_r`** (Step 2 of the proof of Lemma 7.15, with `Ũ = U`): for a solution
`u ∈ H¹(U)` of `-∇·(a∇u) = ∇·F` in an open set `U` and a ball `B_R(x)`, there is
`w ∈ H¹₀(B_R(x) ∩ U)` with weak gradient `∇w`, both `0` outside `B_R(x) ∩ U`, such that
`v = u + w` solves `-∇·(a∇v) = 0` in `B_R(x) ∩ U` and `‖∇w‖²_{L²(U)} ≤ ‖F‖²_{L²(B_R(x) ∩ U)}`. -/
theorem exists_globalReplacement {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUo : IsOpen U) {u : Vec d → ℝ} {g F : Vec d → Vec d}
    (hsol : IsDivergenceFormSolution a.field U u g F) (x : Vec d) (R : ℝ) :
    ∃ (w : Vec d → ℝ) (gw : Vec d → Vec d), H01 (ball x R ∩ U) w gw ∧
      (∀ y, y ∉ ball x R ∩ U → w y = 0 ∧ gw y = 0) ∧
      HasWeakDivergence (ball x R ∩ U) (fun y => (a.field y).mulVec (g y + gw y))
        (fun _ => 0) ∧
      ∫ y in U, euclideanSq (gw y) ≤ ∫ y in ball x R ∩ U, euclideanSq (F y) := by
  obtain ⟨hH, hF, hdiv⟩ := hsol
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  set V := ball x R ∩ U with hVdef
  have hVo : IsOpen V := (isOpen_ball x R).inter hUo
  have hVb : Bornology.IsBounded V := (isBounded_ball x R).subset inter_subset_left
  have hVm : MeasurableSet V := hVo.measurableSet
  have hVU : V ⊆ U := inter_subset_right
  have hmono : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  have huV : H1 V u g :=
    ⟨hH.1.mono_measure hmono, hH.2.1.mono_measure hmono, HasWeakGradient.mono hVU hH.2.2⟩
  have hgR : MemLp g 2 (volume.restrict V) := huV.2.1
  have hFR : MemLp F 2 (volume.restrict V) :=
    memLp_pi_iff.2 fun i => (hF i).mono_measure hmono
  -- the Dirichlet problem on `V` with boundary values `u`
  obtain ⟨v, gv, hw0, -, hdivv⟩ :=
    exists_boundaryLayerSolution hΛ a (ε := 1) one_pos hVo hVb huV
  set w₀ : Vec d → ℝ := fun y => v y - u y
  set g₀ : Vec d → Vec d := fun y => gv y - g y
  have hdivR : HasWeakDivergence V (fun p => (a.field p).mulVec (g₀ p + g p)) (fun _ => 0) := by
    have e : (fun p => (a.field ((1 : ℝ)⁻¹ • p)).mulVec (gv p)) =
        fun p => (a.field p).mulVec (g₀ p + g p) := by
      funext p
      simp only [inv_one, one_smul, g₀, sub_add_cancel]
    rw [e] at hdivv
    exact hdivv
  -- the energy bound: test both equations with `w₀`
  have hgwR : MemLp g₀ 2 (volume.restrict V) := hw0.2.1
  have hA1 : MemLp (fun p => (a.field p).mulVec (g₀ p + g p)) 2 (volume.restrict V) :=
    memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a
      (G := fun p => g₀ p + g p) (fun j => (hgwR.add hgR).eval j) i
  have hA2 : MemLp (fun p => (a.field p).mulVec (g p) + F p) 2 (volume.restrict V) :=
    (memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a
      (G := g) (fun j => hgR.eval j) i).add hFR
  have I1 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hA1 hdivR hw0
  have I2 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hA2
    (TwoScale.hasWeakDivergence_mono hVU hdiv) hw0
  have hI1 := integrable_dot_of_memLp_two hA1 hgwR
  have hI2 := integrable_dot_of_memLp_two hA2 hgwR
  have hIgw : Integrable (fun p => euclideanSq (g₀ p)) (volume.restrict V) :=
    integrable_dot_of_memLp_two hgwR hgwR
  have hIF : Integrable (fun p => euclideanSq (F p)) (volume.restrict V) :=
    integrable_dot_of_memLp_two hFR hFR
  have hpt : ∀ p, euclideanSq (g₀ p) ≤
      (dot ((a.field p).mulVec (g₀ p + g p)) (g₀ p) -
        dot ((a.field p).mulVec (g p) + F p) (g₀ p)) +
      (euclideanSq (F p) + euclideanSq (g₀ p)) / 2 := by
    intro p
    have e1 : dot ((a.field p).mulVec (g₀ p + g p)) (g₀ p) =
        dot ((a.field p).mulVec (g₀ p)) (g₀ p) + dot ((a.field p).mulVec (g p)) (g₀ p) := by
      simp only [dot, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have e2 : dot ((a.field p).mulVec (g p) + F p) (g₀ p) =
        dot ((a.field p).mulVec (g p)) (g₀ p) + dot (F p) (g₀ p) := by
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hell := (a.elliptic p (g₀ p)).1
    rw [dot_comm_gr] at hell
    have hy := dot_le_half_add_gr (F p) (g₀ p)
    rw [e1, e2]
    linarith
  have hJ : Integrable (fun p => dot ((a.field p).mulVec (g₀ p + g p)) (g₀ p) -
      dot ((a.field p).mulVec (g p) + F p) (g₀ p)) (volume.restrict V) := hI1.sub hI2
  have hK : Integrable (fun p => (euclideanSq (F p) + euclideanSq (g₀ p)) / 2)
      (volume.restrict V) := (hIF.add hIgw).div_const 2
  have hJK : Integrable (fun p => (dot ((a.field p).mulVec (g₀ p + g p)) (g₀ p) -
      dot ((a.field p).mulVec (g p) + F p) (g₀ p)) +
      (euclideanSq (F p) + euclideanSq (g₀ p)) / 2) (volume.restrict V) := hJ.add hK
  have hmain := integral_mono hIgw hJK hpt
  rw [integral_add hJ hK, integral_sub hI1 hI2, I1, I2, integral_div, integral_add hIF hIgw]
    at hmain
  have hE : ∫ p in V, euclideanSq (g₀ p) ≤ ∫ p in V, euclideanSq (F p) := by
    linarith
  -- the extension by zero outside `V`
  have hext : H01 V (V.indicator w₀) (V.indicator g₀) :=
    hw0.zero_extend hVo hVo hVb subset_rfl
  refine ⟨V.indicator w₀, V.indicator g₀, hext, fun y hy => ⟨indicator_of_notMem hy _,
    indicator_of_notMem hy _⟩, ?_, ?_⟩
  · refine hasWeakDivergence_congr_on_gr hVm hdivR fun p hp => ?_
    show (a.field p).mulVec (g₀ p + g p) = (a.field p).mulVec (g p + V.indicator g₀ p)
    rw [indicator_of_mem hp, add_comm]
  · have e : (fun y => euclideanSq (V.indicator g₀ y)) =
        V.indicator (fun y => euclideanSq (g₀ y)) := by
      funext y
      by_cases hy : y ∈ V
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
        simp [euclideanSq, dot]
    rw [e, setIntegral_indicator hVm, inter_eq_right.2 hVU]
    exact hE

/-- **The replacement `v_r` for `u ∈ H¹₀(U)`**: under the hypotheses of `exists_globalReplacement`,
if moreover `U` is bounded and `u ∈ H¹₀(U)`, the function `w` (`0` outside `B_R(x) ∩ U`) lies in
`H¹₀(U)` and `v = u + w ∈ H¹₀(U)`, so that `v` vanishes on `∂U`
(`H01.vanishesOnFrontierWithin`). -/
theorem exists_globalReplacement_of_H01 {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {u : Vec d → ℝ}
    {g F : Vec d → Vec d} (hsol : IsDivergenceFormSolution a.field U u g F) (hu0 : H01 U u g)
    (x : Vec d) (R : ℝ) :
    ∃ (w : Vec d → ℝ) (gw : Vec d → Vec d), H01 (ball x R ∩ U) w gw ∧ H01 U w gw ∧
      (∀ y, y ∉ ball x R ∩ U → w y = 0 ∧ gw y = 0) ∧
      HasWeakDivergence (ball x R ∩ U) (fun y => (a.field y).mulVec (g y + gw y))
        (fun _ => 0) ∧
      ∫ y in U, euclideanSq (gw y) ≤ ∫ y in ball x R ∩ U, euclideanSq (F y) ∧
      H01 U (fun y => u y + w y) (fun y => g y + gw y) := by
  obtain ⟨w, gw, hw, hw0, hdiv, hE⟩ := exists_globalReplacement hΛ a hUo hsol x R
  set V := ball x R ∩ U
  have hVo : IsOpen V := (isOpen_ball x R).inter hUo
  have hind : ∀ y, V.indicator w y = w y ∧ V.indicator gw y = gw y := fun y => by
    by_cases hy : y ∈ V
    · exact ⟨indicator_of_mem hy _, indicator_of_mem hy _⟩
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      exact ⟨(hw0 y hy).1.symm, (hw0 y hy).2.symm⟩
  have hwU : H01 U w gw :=
    (hw.zero_extend hVo hUo hUb inter_subset_right).congr (fun y => (hind y).1)
      (fun y => (hind y).2)
  refine ⟨w, gw, hw, hwU, hw0, hdiv, hE, ?_⟩
  exact (hu0.add_smul hwU 1).congr (fun y => by rw [one_mul]) (fun y => by rw [one_smul])

/-! ## (7.25) on `U`: the `F`-term by the coarsened maximal function -/

/-- **(7.25) on `U`**: let `ρ` be positive and 2-Lipschitz, `U` measurable, `F ∈ L²(U; ℝ^d)`,
`ρ(x) < 4r`, and `|B_{2r}(x) ∩ U| ≥ κ |B_{2r}(x)|` with `κ > 0`. Then, with
`G = (M_ρ(1_U |F|²))^{1/2}`,
`‖F‖_{L̲²(B_{2r}(x) ∩ U)} ≤ 2^d κ^{-1/2} ‖G‖_{L̲²(B_{2r}(x) ∩ U)}`: for `y ∈ B_{2r}(x)`,
`ρ(y) < 8r` and `B_{2r}(x) ⊆ B_{8r}(y)`, so `G(y)² ≥ |B_{8r}(y)|⁻¹ ∫_{B_{2r}(x) ∩ U} |F|²`. -/
theorem ofReal_vectorRms_inter_le_eLpMeanNormOn_coarsenedMaximal {ρ : Vec d → ℝ}
    (hρpos : ∀ x, 0 < ρ x) (hρ : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y))
    {U : Set (Vec d)} (hUm : MeasurableSet U) {F : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict U)) {x : Vec d} {r κ : ℝ}
    (hr : 0 < r) (hx : ρ x < 4 * r) (hκ : 0 < κ)
    (hdens : κ * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) ∩ U)) :
    ENNReal.ofReal (vectorRms volume (ball x (2 * r) ∩ U) F) ≤
      ENNReal.ofReal (2 ^ d / Real.sqrt κ) * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
        (fun y => Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm U F) y).toReal) := by
  set B := ball x (2 * r) with hBdef
  set V := vectorRms volume (B ∩ U) F with hVdef
  have hV0 : 0 ≤ V := vectorRms_nonneg _ _
  have h2r : 0 < 2 * r := by linarith
  have h8r : 0 < 8 * r := by linarith
  set f := indicatorSqNorm U F with hfdef
  have hF2 : MemLp F 2 (volume.restrict U) := memLp_pi_iff.2 hF
  have hFU : IntegrableOn (fun p => euclideanSq (F p)) U := integrable_dot_of_memLp_two hF2 hF2
  have hfi : Integrable f volume := (integrable_indicator_iff hUm).2 hFU
  have hf0 : ∀ p, 0 ≤ f p := indicatorSqNorm_nonneg _ F
  have hBm : MeasurableSet B := measurableSet_ball' x _
  have hBUm : MeasurableSet (B ∩ U) := hBm.inter hUm
  have hc : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  have hBr : volume.real B = (2 * r) ^ d * volume.real (ball (0 : Vec d) 1) :=
    volume_real_ball_eq_pow_mul x h2r
  have hBpos : 0 < volume.real B := by rw [hBr]; positivity
  have hBUpos : 0 < volume.real (B ∩ U) := lt_of_lt_of_le (mul_pos hκ hBpos) hdens
  have hBUt : volume (B ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x _) (measure_mono inter_subset_left)
  have hBU0 : volume (B ∩ U) ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hBUpos
    exact lt_irrefl _ hBUpos
  -- `∫_{B ∩ U} |F|² = |B ∩ U| V²`
  have havg0 : 0 ≤ ⨍ p in B ∩ U, euclideanSq (F p) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (setIntegral_nonneg hBUm fun p _ => euclideanSq_nonneg' _)
  have hV2 : V ^ 2 = ⨍ p in B ∩ U, euclideanSq (F p) := Real.sq_sqrt havg0
  have hint2 : ∫ p in B ∩ U, euclideanSq (F p) = volume.real (B ∩ U) * V ^ 2 := by
    rw [hV2, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hBUpos.ne', one_mul]
  have hfB : ∫ p in B, f p = ∫ p in B ∩ U, euclideanSq (F p) := by
    rw [hfdef, indicatorSqNorm, setIntegral_indicator hUm]
  have h4 : (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  -- the pointwise lower bound on `B ∩ U`
  have hpt : ∀ y ∈ B ∩ U, Real.sqrt κ / 2 ^ d * V ≤
      Real.sqrt (coarsenedMaximalFunction ρ f y).toReal := by
    intro y hy
    have hyx : euclideanNorm (y - x) < 2 * r := hy.1
    have hρy : ρ y < 8 * r := by
      have := (abs_le.1 (hρ y x)).2
      linarith
    have hball : B ⊆ ball y (8 * r) := fun p hp => by
      have hp' : euclideanNorm (p - x) < 2 * r := hp
      show euclideanNorm (p - y) < 8 * r
      have := euclideanNorm_sub_le_via x p y
      linarith
    have hM := average_ball_le_coarsenedMaximalFunction ρ f y h8r hρy
    rw [inv_volume_mul_lintegral_enorm_eq (volume_ball_ne_zero' y h8r)
      (volume_ball_ne_top' y _) hf0 hfi.integrableOn,
      ENNReal.ofReal_le_iff_le_toReal (coarsenedMaximalFunction_ne_top_gr hfi (hρpos y))] at hM
    have hmono : ∫ p in B, f p ≤ ∫ p in ball y (8 * r), f p :=
      setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall hf0) hball.eventuallyLE
    have h8 : volume.real (ball y (8 * r)) = 4 ^ d * volume.real B := by
      rw [volume_real_ball_eq_pow_mul y h8r, hBr, ← mul_assoc, ← mul_pow]
      congr 2
      ring
    have hlow : κ * V ^ 2 / 4 ^ d ≤ ⨍ p in ball y (8 * r), f p := by
      have h4d : (0 : ℝ) < 4 ^ d := by positivity
      rw [setAverage_eq, smul_eq_mul, h8]
      calc κ * V ^ 2 / 4 ^ d = (4 ^ d * volume.real B)⁻¹ * (κ * volume.real B * V ^ 2) := by
            field_simp
        _ ≤ (4 ^ d * volume.real B)⁻¹ * ∫ p in B ∩ U, euclideanSq (F p) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
            rw [hint2]
            exact mul_le_mul_of_nonneg_right hdens (sq_nonneg V)
        _ ≤ (4 ^ d * volume.real B)⁻¹ * ∫ p in ball y (8 * r), f p := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
            rw [← hfB]
            exact hmono
    have hsq : (Real.sqrt κ / 2 ^ d * V) ^ 2 = κ * V ^ 2 / 4 ^ d := by
      rw [mul_pow, div_pow, Real.sq_sqrt hκ.le, ← h4]
      ring
    exact Real.le_sqrt_of_sq_le (hsq ▸ hlow.trans hM)
  have h := ofReal_le_eLpMeanNormOn_two hBU0 hBUt hBUm hpt
  have hone : (2 : ℝ) ^ d / Real.sqrt κ * (Real.sqrt κ / 2 ^ d) = 1 := by
    field_simp
  calc ENNReal.ofReal V
      = ENNReal.ofReal (2 ^ d / Real.sqrt κ) * ENNReal.ofReal (Real.sqrt κ / 2 ^ d * V) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hone, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h

end QSH
