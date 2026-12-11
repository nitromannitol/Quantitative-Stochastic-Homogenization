import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalReplacement
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch01.Sec03.DirichletEnergyCorrectorBounds
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.AppC.GehringLevelSet
import QuantitativeStochasticHomogenization.AppC.GlobalMeyers
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing

/-!
# Lemma 7.15, Step 1: the decomposition `u = u₁ + u₂`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15, Step 1 (18125-18139): "It is convenient to decompose
`u^ε = u^ε_1 + u^ε_2`, where `u^ε_1 ∈ H¹₀(Ũ)` has zero boundary values and solves
`-∇·(a^ε∇u^ε_1) = ∇·F` in `Ũ`, whereas `u^ε_2 ∈ u^ε + H¹₀(Ũ)` solves the homogeneous problem
`-∇·(a^ε∇u^ε_2) = 0` with boundary values given by `u^ε`. [...] Due to subadditivity of the maximal
function, we have [...]".

Here `Ũ` is an open bounded set `V ⊆ W`, where `u` solves `-∇·(a∇u) = ∇·F` in `W` (in Lemma 7.15,
`W = B_1 ∩ U` and `V = Ũ`).

* `exists_lemma715Decomposition`: `u₂ ∈ u + H¹₀(V)` solving `-∇·(a∇u₂) = 0` in `V` (the Dirichlet
  problem on the bounded open set `V`, `exists_boundaryLayerSolution`), and `u₁ = u - u₂ ∈ H¹₀(V)`
  solving `-∇·(a∇u₁) = ∇·F` in `V`. Also the first display of Step 3 (18216-18220): since `u₂`
  agrees with `u` on `∂Ũ`, `‖∇u₂‖²_{L²(V)} ≤ Λ ‖∇u‖²_{L²(V)}` (test the equation of `u₂` with
  `u₂ - u ∈ H¹₀(V)`; `a` is symmetric).
* `vanishesOnFrontierWithin_lemma715Harmonic`: with `B_{3/4} ∩ U ⊆ V ⊆ U` and `u = 0` on
  `B_1 ∩ ∂U`, the function `u₂` vanishes on `B_{3/4} ∩ ∂U` (the boundary condition of `u₂` used
  in Step 3: "`u^ε_2` has zero boundary values on `∂Ũ ∩ ∂U`").
* `coarsenedMaximalFunction_indicatorSqNorm_le_lemma715`: the subadditivity of Step 1, at a point
  `x ∈ B_{1/2}`. The maximal function on the left of (7.37) is that of `1_{B_1 ∩ U} |∇u|²`, while
  the display of Step 1 has `1_{Ũ} |∇u|²`; they differ only on balls `B_r(x)` with `r > 1/4`
  (for `r ≤ 1/4`, `B_r(x) ∩ B_1 ∩ U = B_r(x) ∩ Ũ`), whose averages are at most
  `|B_{1/4}|⁻¹ ∫_{B_1 ∩ U} |∇u|²`. This term is written out here; the print passes over it.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Small facts -/

private theorem euclideanSq_nonneg_l715 (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanSq_add_le_two_l715 (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * (euclideanSq x + euclideanSq y) := by
  simp only [euclideanSq, dot, Pi.add_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

private theorem euclideanNorm_self_sub_l715 (x : Vec d) : euclideanNorm (x - x) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

/-- For a symmetric coefficient field, `2 ξ·aη ≤ η·aη + ξ·aξ`. -/
private theorem two_dot_mulVec_le_l715 {Λ : ℝ} (a : CoefficientField d Λ) (p ξ η : Vec d) :
    2 * dot ξ ((a.field p).mulVec η) ≤
      dot η ((a.field p).mulVec η) + dot ξ ((a.field p).mulVec ξ) := by
  have hs := dot_mulVec_comm_of_symm (a.symmetric p) ξ η
  have hpos := (a.elliptic p (ξ - η)).1
  have h0 := euclideanSq_nonneg_l715 (ξ - η)
  have hexp : dot (ξ - η) ((a.field p).mulVec (ξ - η)) =
      dot ξ ((a.field p).mulVec ξ) - dot ξ ((a.field p).mulVec η) -
        dot η ((a.field p).mulVec ξ) + dot η ((a.field p).mulVec η) := by
    simp only [Matrix.mulVec_sub, dot, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  linarith

/-! ## Step 1: the decomposition -/

/-- **Step 1 of the proof of Lemma 7.15: `u = u₁ + u₂`.** Let `u ∈ H¹(W)` (gradient `g`) solve
`-∇·(a∇u) = ∇·F` in `W`, and let `V ⊆ W` be open and bounded. There is `u₂ ∈ H¹(V)` (gradient
`g₂`) with `u₂ ∈ u + H¹₀(V)` and `-∇·(a∇u₂) = 0` in `V`; then `u₁ = u - u₂ ∈ H¹₀(V)` solves
`-∇·(a∇u₁) = ∇·F` in `V`. Moreover `‖∇u₂‖²_{L²(V)} ≤ Λ ‖∇u‖²_{L²(V)}` (Step 3: "since `u^ε_2`
agrees with `u^ε` on `∂Ũ`"): testing the equation of `u₂` with `u₂ - u ∈ H¹₀(V)` gives
`∫ ∇u₂·a∇u₂ = ∫ ∇u·a∇u₂ ≤ ½ ∫ ∇u₂·a∇u₂ + ½ ∫ ∇u·a∇u`. -/
theorem exists_lemma715Decomposition {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {W V : Set (Vec d)} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVW : V ⊆ W)
    {u : Vec d → ℝ} {g F : Vec d → Vec d} (hsol : IsDivergenceFormSolution a.field W u g F) :
    ∃ (u₂ : Vec d → ℝ) (g₂ : Vec d → Vec d),
      H01 V (fun x => u x - u₂ x) (fun x => g x - g₂ x) ∧
      IsDivergenceFormSolution a.field V (fun x => u x - u₂ x) (fun x => g x - g₂ x) F ∧
      H1 V u₂ g₂ ∧ HasWeakDivergence V (fun x => (a.field x).mulVec (g₂ x)) (fun _ => 0) ∧
      ∫ x in V, euclideanSq (g₂ x) ≤ Λ * ∫ x in V, euclideanSq (g x) := by
  obtain ⟨hH, hF, hdiv⟩ := hsol
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hmono : volume.restrict V ≤ volume.restrict W := Measure.restrict_mono hVW le_rfl
  have huV : H1 V u g := hH.mono hVW
  -- the Dirichlet problem on `V` with boundary values `u`
  obtain ⟨v, gv, hw0, hv1, hdivv⟩ :=
    exists_boundaryLayerSolution hΛ a (ε := 1) one_pos hVo hVb huV
  have hdivV : HasWeakDivergence V (fun x => (a.field x).mulVec (gv x)) (fun _ => 0) := by
    have e : (fun p => (a.field ((1 : ℝ)⁻¹ • p)).mulVec (gv p)) =
        fun p => (a.field p).mulVec (gv p) := by
      funext p
      simp only [inv_one, one_smul]
    rw [e] at hdivv
    exact hdivv
  have hneg : H01 V (fun x => u x - v x) (fun x => g x - gv x) :=
    (hw0.add_smul hw0 (-2)).congr (fun x => by ring) (fun x => by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring)
  have hgV : MemLp g 2 (volume.restrict V) := huV.2.1
  have hgvV : MemLp gv 2 (volume.restrict V) := hv1.2.1
  have hFV : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict V) := fun i =>
    (hF i).mono_measure hmono
  refine ⟨v, gv, hneg, ⟨hneg.h1, hFV, ?_⟩, hv1, hdivV, ?_⟩
  · -- the equation of `u₁ = u - u₂`
    show HasWeakDivergence V (fun x => (a.field x).mulVec (g x - gv x) + F x) (fun _ => 0)
    have h := (TwoScale.hasWeakDivergence_mono hVW hdiv).sub hdivV
    have e : (fun x => (a.field x).mulVec (g x - gv x) + F x) =
        fun x => ((a.field x).mulVec (g x) + F x) - (a.field x).mulVec (gv x) := by
      funext x
      rw [Matrix.mulVec_sub]
      abel
    rw [e]
    simpa only [sub_self] using h
  · -- the energy bound of `u₂`
    have hAv : MemLp (fun p => (a.field p).mulVec (gv p)) 2 (volume.restrict V) :=
      memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a (G := gv)
        (fun j => hgvV.eval j) i
    have hAg : MemLp (fun p => (a.field p).mulVec (g p)) 2 (volume.restrict V) :=
      memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a (G := g)
        (fun j => hgV.eval j) i
    have hT : ∫ p in V, dot ((a.field p).mulVec (gv p)) (gv p - g p) = 0 :=
      HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hAv hdivV hw0
    have hQ : Integrable (fun p => dot (gv p) ((a.field p).mulVec (gv p))) (volume.restrict V) :=
      integrable_dot_of_memLp_two hgvV hAv
    have hP : Integrable (fun p => dot (g p) ((a.field p).mulVec (g p))) (volume.restrict V) :=
      integrable_dot_of_memLp_two hgV hAg
    have hR : Integrable (fun p => dot (g p) ((a.field p).mulVec (gv p))) (volume.restrict V) :=
      integrable_dot_of_memLp_two hgV hAv
    have hS : Integrable (fun p => euclideanSq (gv p)) (volume.restrict V) :=
      integrable_dot_of_memLp_two hgvV hgvV
    have hG : Integrable (fun p => euclideanSq (g p)) (volume.restrict V) :=
      integrable_dot_of_memLp_two hgV hgV
    have e1 : ∀ p, dot ((a.field p).mulVec (gv p)) (gv p - g p) =
        dot (gv p) ((a.field p).mulVec (gv p)) - dot (g p) ((a.field p).mulVec (gv p)) := by
      intro p
      simp only [dot]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    have hQR : ∫ p in V, dot (gv p) ((a.field p).mulVec (gv p)) =
        ∫ p in V, dot (g p) ((a.field p).mulVec (gv p)) := by
      have h0 : ∫ p in V, (dot (gv p) ((a.field p).mulVec (gv p)) -
          dot (g p) ((a.field p).mulVec (gv p))) = 0 := by
        rw [← hT]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p => (e1 p).symm)
      rw [integral_sub hQ hR] at h0
      linarith
    have hQP : ∫ p in V, dot (gv p) ((a.field p).mulVec (gv p)) ≤
        ∫ p in V, dot (g p) ((a.field p).mulVec (g p)) := by
      have h2 := integral_mono (f := fun p => 2 * dot (g p) ((a.field p).mulVec (gv p)))
        (g := fun p => dot (gv p) ((a.field p).mulVec (gv p)) +
          dot (g p) ((a.field p).mulVec (g p)))
        (hR.const_mul 2) (hQ.add hP) fun p => two_dot_mulVec_le_l715 a p (g p) (gv p)
      rw [integral_const_mul, integral_add hQ hP, ← hQR] at h2
      linarith
    have hSQ : ∫ p in V, euclideanSq (gv p) ≤ ∫ p in V, dot (gv p) ((a.field p).mulVec (gv p)) :=
      integral_mono hS hQ fun p => (a.elliptic p (gv p)).1
    have hPG : ∫ p in V, dot (g p) ((a.field p).mulVec (g p)) ≤
        Λ * ∫ p in V, euclideanSq (g p) := by
      rw [← integral_const_mul]
      exact integral_mono hP (hG.const_mul Λ) fun p => (a.elliptic p (g p)).2
    linarith

/-- **`u₂` vanishes on `B_{3/4} ∩ ∂U`**: if `B_{3/4} ∩ U ⊆ V ⊆ U`, `V` is open and bounded,
`u = 0` on `B_1 ∩ ∂U` and `u - u₂ ∈ H¹₀(V)`, then `u₂ = 0` on `B_{3/4} ∩ ∂U`
(`VanishesOnFrontierWithin`): in `B_{3/4}`, `1_U u₂ = 1_U u - 1_V (u - u₂)`. -/
theorem vanishesOnFrontierWithin_lemma715Harmonic {U V : Set (Vec d)} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) (h34 : ball (0 : Vec d) (3 / 4) ∩ U ⊆ V) (hVU : V ⊆ U)
    {u u₂ : Vec d → ℝ} {g g₂ : Vec d → Vec d}
    (hvan : VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g)
    (h1 : H01 V (fun x => u x - u₂ x) (fun x => g x - g₂ x)) :
    VanishesOnFrontierWithin (ball (0 : Vec d) (3 / 4)) U u₂ g₂ := by
  have hB : ball (0 : Vec d) (3 / 4) ⊆ ball (0 : Vec d) 1 := ball_subset_ball_of_norm (by
    rw [euclideanNorm_self_sub_l715]
    norm_num)
  have hU' : HasWeakGradient (ball (0 : Vec d) (3 / 4)) (U.indicator u) (U.indicator g) :=
    HasWeakGradient.mono hB hvan
  have hV' : HasWeakGradient (ball (0 : Vec d) (3 / 4)) (V.indicator fun x => u x - u₂ x)
      (V.indicator fun x => g x - g₂ x) :=
    h1.vanishesOnFrontierWithin hVo hVb (isOpen_ball 0 (3 / 4)) (isBounded_ball 0 (3 / 4))
  have hsub := hasWeakGradient_sub hU' hV'
  have hBm : MeasurableSet (ball (0 : Vec d) (3 / 4)) := (isOpen_ball 0 (3 / 4)).measurableSet
  unfold VanishesOnFrontierWithin
  refine HasWeakGradient.congr_ae hsub ?_ ?_
  · refine (ae_restrict_iff' hBm).2 (Filter.Eventually.of_forall fun y hy => ?_)
    by_cases hyU : y ∈ U
    · have hyV : y ∈ V := h34 ⟨hy, hyU⟩
      simp only [indicator_of_mem hyU, indicator_of_mem hyV]
      ring
    · have hyV : y ∉ V := fun h => hyU (hVU h)
      simp only [indicator_of_notMem hyU, indicator_of_notMem hyV, sub_zero]
  · refine (ae_restrict_iff' hBm).2 (Filter.Eventually.of_forall fun y hy => ?_)
    by_cases hyU : y ∈ U
    · have hyV : y ∈ V := h34 ⟨hy, hyU⟩
      simp only [indicator_of_mem hyU, indicator_of_mem hyV]
      abel
    · have hyV : y ∉ V := fun h => hyU (hVU h)
      simp only [indicator_of_notMem hyU, indicator_of_notMem hyV, sub_zero]

/-! ## Step 1: subadditivity of the maximal function -/

/-- **The subadditivity of Step 1, at a point of `B_{1/2}`.** Let `B_{3/4} ∩ U ⊆ V`, `U`
measurable, and `g = g₁ + g₂` on `V`. For `x ∈ B_{1/2}`,
`M_ρ(1_{B_1 ∩ U}|g|²)(x) ≤ 2 (M_ρ(1_V|g₁|²)(x) + M_ρ(1_V|g₂|²)(x)) + |B_{1/4}|⁻¹ ∫_{B_1 ∩ U} |g|²`.
For `r ≤ 1/4`, `B_r(x) ⊆ B_{3/4}`, where `1_{B_1 ∩ U}|g|² ≤ 2 (1_V|g₁|² + 1_V|g₂|²)`; for
`r > 1/4`, the average over `B_r(x)` is at most `|B_{1/4}|⁻¹ ∫_{B_1 ∩ U} |g|²`. -/
theorem coarsenedMaximalFunction_indicatorSqNorm_le_lemma715 {U V : Set (Vec d)}
    (hUm : MeasurableSet U) (h34 : ball (0 : Vec d) (3 / 4) ∩ U ⊆ V) (ρ : Vec d → ℝ)
    {g g₁ g₂ : Vec d → Vec d} (hg : ∀ y ∈ V, g y = g₁ y + g₂ y)
    (hm : AEMeasurable (indicatorSqNorm V g₁) volume) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) (1 / 2)) :
    coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g) x ≤
      2 * (coarsenedMaximalFunction ρ (indicatorSqNorm V g₁) x +
        coarsenedMaximalFunction ρ (indicatorSqNorm V g₂) x) +
      (volume (ball (0 : Vec d) (1 / 4)))⁻¹ *
        ∫⁻ y in ball (0 : Vec d) 1 ∩ U, ‖euclideanSq (g y)‖ₑ := by
  have hx' : euclideanNorm (x - 0) < 1 / 2 := hx
  have hxx := euclideanNorm_self_sub_l715 x
  set S := ball (0 : Vec d) 1 ∩ U with hS
  have hSm : MeasurableSet S := (isOpen_ball 0 1).measurableSet.inter hUm
  refine iSup₂_le fun r hr => ?_
  rcases le_or_gt r (1 / 4) with hr4 | hr4
  · -- small radii: `B_r(x) ⊆ B_{3/4}`
    have hsub : ball x r ⊆ ball (0 : Vec d) (3 / 4) := ball_subset_ball_of_norm (by linarith)
    have hpt : ∀ y ∈ ball x r, ‖indicatorSqNorm S g y‖ₑ ≤
        2 * (‖indicatorSqNorm V g₁ y‖ₑ + ‖indicatorSqNorm V g₂ y‖ₑ) := by
      intro y hy
      have h1 := indicatorSqNorm_nonneg V g₁ y
      have h2 := indicatorSqNorm_nonneg V g₂ y
      rw [Real.enorm_of_nonneg (indicatorSqNorm_nonneg S g y), Real.enorm_of_nonneg h1,
        Real.enorm_of_nonneg h2, ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hyS : y ∈ S
      · have hyV : y ∈ V := h34 ⟨hsub hy, hyS.2⟩
        unfold indicatorSqNorm
        rw [indicator_of_mem hyS, indicator_of_mem hyV, indicator_of_mem hyV, hg y hyV]
        exact euclideanSq_add_le_two_l715 _ _
      · have e : indicatorSqNorm S g y = 0 := by
          unfold indicatorSqNorm
          rw [indicator_of_notMem hyS]
        rw [e]
        positivity
    have hint : ∫⁻ y in ball x r, ‖indicatorSqNorm S g y‖ₑ ≤
        2 * ((∫⁻ y in ball x r, ‖indicatorSqNorm V g₁ y‖ₑ) +
          ∫⁻ y in ball x r, ‖indicatorSqNorm V g₂ y‖ₑ) := by
      calc ∫⁻ y in ball x r, ‖indicatorSqNorm S g y‖ₑ
          ≤ ∫⁻ y in ball x r, 2 * (‖indicatorSqNorm V g₁ y‖ₑ + ‖indicatorSqNorm V g₂ y‖ₑ) :=
            setLIntegral_mono' (isOpen_ball x r).measurableSet hpt
        _ = _ := by
            rw [lintegral_const_mul' _ _ (by norm_num),
              lintegral_add_left' (f := fun y => ‖indicatorSqNorm V g₁ y‖ₑ) hm.enorm.restrict]
    have a₁ := average_ball_le_coarsenedMaximalFunction ρ (indicatorSqNorm V g₁) x hr.1 hr.2
    have a₂ := average_ball_le_coarsenedMaximalFunction ρ (indicatorSqNorm V g₂) x hr.1 hr.2
    calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖indicatorSqNorm S g y‖ₑ
        ≤ (volume (ball x r))⁻¹ * (2 * ((∫⁻ y in ball x r, ‖indicatorSqNorm V g₁ y‖ₑ) +
          ∫⁻ y in ball x r, ‖indicatorSqNorm V g₂ y‖ₑ)) := mul_le_mul' le_rfl hint
      _ = 2 * ((volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ‖indicatorSqNorm V g₁ y‖ₑ) +
          (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖indicatorSqNorm V g₂ y‖ₑ) := by ring
      _ ≤ 2 * (coarsenedMaximalFunction ρ (indicatorSqNorm V g₁) x +
          coarsenedMaximalFunction ρ (indicatorSqNorm V g₂) x) :=
          mul_le_mul' le_rfl (add_le_add a₁ a₂)
      _ ≤ _ := le_self_add
  · -- large radii: `B_{1/4}(x) ⊆ B_r(x)`
    have h14 : ball x (1 / 4) ⊆ ball x r := ball_subset_ball_of_norm (by linarith)
    have hvol : volume (ball x (1 / 4)) = volume (ball (0 : Vec d) (1 / 4)) := by
      rw [volume_ball_eq_ofReal_pow_mul x (by norm_num : (0 : ℝ) < 1 / 4),
        volume_ball_eq_ofReal_pow_mul 0 (by norm_num : (0 : ℝ) < 1 / 4)]
    have hI : ∫⁻ y in ball x r, ‖indicatorSqNorm S g y‖ₑ ≤
        ∫⁻ y in S, ‖euclideanSq (g y)‖ₑ := by
      calc ∫⁻ y in ball x r, ‖indicatorSqNorm S g y‖ₑ ≤ ∫⁻ y, ‖indicatorSqNorm S g y‖ₑ :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ y in S, ‖euclideanSq (g y)‖ₑ := by
            unfold indicatorSqNorm
            simp_rw [enorm_indicator_eq_indicator_enorm]
            exact lintegral_indicator hSm _
    calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖indicatorSqNorm S g y‖ₑ
        ≤ (volume (ball (0 : Vec d) (1 / 4)))⁻¹ * ∫⁻ y in S, ‖euclideanSq (g y)‖ₑ :=
          mul_le_mul' (by rw [← hvol]; exact ENNReal.inv_le_inv.2 (measure_mono h14)) hI
      _ ≤ _ := le_add_self

end QSH
