import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch01.Sec03.DirichletEnergyCorrectorBounds

/-!
# The minimizer `v(·, U, p)` of the Dirichlet energy: first variation and quadratic response

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.2, (1.12)–(1.13) and Lemma 1.1. The definitions and the existence of the minimizer are
in `DirichletMinimizer`; the results below use the symmetry of `a` through
`dot_mulVec_comm_of_symm`, so they live in this separate file.

* `dot_add_mulVec_add_eq` and `integral_energy_add`: the expansion of the energy of a perturbed
  gradient.
* `IsDirichletMinimizer.integral_dot_nonneg` and `IsDirichletMinimizer.integral_dot_eq_zero`: the
  first variation (1.12), `∫_U h·a(p + g) = 0` for every `w ∈ H¹₀(U)` of weak gradient `h`, by
  Step 1 of the proof of Lemma 1.1 (divide by `t > 0`, send `t → 0`, use `w` and `-w`).
* `SolvesDirichletProblem.ae_eq`: the solution of (1.12) is unique up to null sets (test both
  equations with the difference and subtract), hence `IsDirichletMinimizer.ae_eq`.
* `isDirichletMinimizer_iff_solvesDirichletProblem_of_isBounded`: the minimizers are exactly the
  solutions of (1.12), as in Step 1 (the minimizer is a solution and the solution is unique);
  `isDirichletMinimizer_iff_solvesDirichletProblem` is the same for any `U` of finite measure.
* `IsDirichletMinimizer.trialEnergy_sub_eq` and `IsDirichletMinimizer.quadraticResponse`: the
  quadratic response (1.13), Step 4.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- `(X + D)·A(X + D) = X·AX + 2 D·AX + D·AD` for a symmetric matrix `A`. -/
theorem dot_add_mulVec_add_eq {A : Mat d} (hA : A.transpose = A) (X D : Vec d) :
    dot (X + D) (A.mulVec (X + D)) = dot X (A.mulVec X) + 2 * dot D (A.mulVec X) +
      dot D (A.mulVec D) := by
  have hs := dot_mulVec_comm_of_symm hA X D
  have h : dot (X + D) (A.mulVec (X + D)) = dot X (A.mulVec X) + dot X (A.mulVec D) +
      dot D (A.mulVec X) + dot D (A.mulVec D) := by
    simp only [Matrix.mulVec_add, dot, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [h, hs]
  ring

/-- **The energy of a perturbed gradient**: `∫_U ½(p + G + D)·a(p + G + D) =
∫_U ½(p + G)·a(p + G) + ∫_U D·a(p + G) + ∫_U ½ D·aD`. -/
theorem integral_energy_add (a : CoefficientField d Λ) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (e : Vec d) {G D : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hD : MemLp D 2 (volume.restrict U)) :
    ∫ x in U, (1 / 2 : ℝ) * dot (e + (G x + D x)) ((a x).mulVec (e + (G x + D x))) =
      (∫ x in U, (1 / 2 : ℝ) * dot (e + G x) ((a x).mulVec (e + G x))) +
        (∫ x in U, dot (D x) ((a x).mulVec (e + G x))) +
        ∫ x in U, (1 / 2 : ℝ) * dot (D x) ((a x).mulVec (D x)) := by
  have := isFiniteMeasure_restrict.mpr hU
  have hEG : MemLp (fun x => e + G x) 2 (volume.restrict U) := (memLp_const e).add hG
  have i1 := (integrable_dot_mulVec a U hEG).const_mul (1 / 2 : ℝ)
  have i2 := integrable_dot_mulVec_of_memLp a hD hEG
  have i3 := (integrable_dot_mulVec a U hD).const_mul (1 / 2 : ℝ)
  have i12 : Integrable (fun x => (1 / 2 : ℝ) * dot (e + G x) ((a x).mulVec (e + G x)) +
      dot (D x) ((a x).mulVec (e + G x))) (volume.restrict U) := i1.add i2
  rw [← integral_add i1 i2, ← integral_add i12 i3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h := dot_add_mulVec_add_eq (a.symmetric x) (e + G x) (D x)
  dsimp only
  rw [show e + (G x + D x) = e + G x + D x by abel, h]
  ring

/-- **Step 1 of the proof of Lemma 1.1**, following the printed proof: comparing the energy of
`v_t = v + t w` with that of the minimizer `v` for `t > 0`, dividing by `t` and sending `t → 0`
gives `∫_U h·a(p + g) ≥ 0` for every `w ∈ H¹₀(U)` of weak gradient `h`. -/
theorem IsDirichletMinimizer.integral_dot_nonneg {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {e : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hmin : IsDirichletMinimizer a U e u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H01 U w h) : 0 ≤ ∫ x in U, dot (h x) ((a x).mulVec (e + g x)) := by
  rcases eq_or_ne (volume U) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  have hV : 0 < volume.real U := ENNReal.toReal_pos h0 hU
  have hg2 := hmin.1.2.1
  have hh2 := hw.2.1
  set B := ∫ x in U, dot (h x) ((a x).mulVec (e + g x))
  set A := ∫ x in U, (1 / 2 : ℝ) * dot (h x) ((a x).mulVec (h x))
  -- the energy of `v + t w` is at least that of `v`
  have hq : ∀ t : ℝ, 0 < t → 0 ≤ A * (t * t) + B * t + 0 := by
    intro t _
    have hle := dirichletEnergy_le_of_H01 a e (hmin.1.add_smul hw t)
    rw [← hmin.2, trialEnergy_eq, trialEnergy_eq] at hle
    have hexp := integral_energy_add a hU e hg2 (hh2.const_smul t)
    have hlin : ∫ x in U, dot ((t • h) x) ((a x).mulVec (e + g x)) = t * B := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, dot_eq_dotProduct, smul_dotProduct, smul_eq_mul]
    have hquad : ∫ x in U, (1 / 2 : ℝ) * dot ((t • h) x) ((a x).mulVec ((t • h) x)) =
        t * t * A := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, dot_eq_dotProduct, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      ring
    simp only [Pi.smul_apply] at hexp hlin hquad
    rw [hexp, hlin, hquad] at hle
    have := (mul_le_mul_iff_right₀ (inv_pos.mpr hV)).mp (by linarith : (volume.real U)⁻¹ *
      ∫ x in U, (1 / 2 : ℝ) * dot (e + g x) ((a x).mulVec (e + g x)) ≤ (volume.real U)⁻¹ *
      ((∫ x in U, (1 / 2 : ℝ) * dot (e + g x) ((a x).mulVec (e + g x))) + t * B + t * t * A))
    nlinarith
  -- dividing by `t`
  have hdiv : ∀ t : ℝ, 0 < t → 0 ≤ A * t + B := by
    intro t ht
    by_contra hneg
    have h1 := mul_neg_of_neg_of_pos (not_le.1 hneg) ht
    have h2 : (A * t + B) * t = A * (t * t) + B * t + 0 := by ring
    linarith [hq t ht]
  -- sending `t → 0`
  have hT : Tendsto (fun t : ℝ => A * t + B) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous fun t : ℝ => A * t + B := by fun_prop
    have h : Tendsto (fun t : ℝ => A * t + B) (𝓝[>] 0) (𝓝 (A * 0 + B)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [mul_zero, zero_add] at h
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun t ht => hdiv t ht)

/-- **The first variation (1.12)**, Step 1 of the proof of Lemma 1.1: applying
`IsDirichletMinimizer.integral_dot_nonneg` with both `w` and `-w`, the minimizer satisfies
`∫_U h·a(p + g) = 0` for every `w ∈ H¹₀(U)` of weak gradient `h`. -/
theorem IsDirichletMinimizer.integral_dot_eq_zero {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {e : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hmin : IsDirichletMinimizer a U e u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H01 U w h) : ∫ x in U, dot (h x) ((a x).mulVec (e + g x)) = 0 := by
  have h1 := hmin.integral_dot_nonneg hU hw
  have hnw : H01 U (fun x => -w x) (fun x => -h x) :=
    (hw.linearCombination hw (-1) 0).congr (fun x => by ring) (fun x => by simp)
  have h2 := hmin.integral_dot_nonneg hU hnw
  have hneg : ∫ x in U, dot (-h x) ((a x).mulVec (e + g x)) =
      -∫ x in U, dot (h x) ((a x).mulVec (e + g x)) := by
    simp only [dot_eq_dotProduct, neg_dotProduct, integral_neg]
  rw [hneg] at h2
  linarith

/-- Step 1 of the proof of Lemma 1.1: "this confirms that `v` is a solution of (1.12)". -/
theorem IsDirichletMinimizer.solvesDirichletProblem {a : CoefficientField d Λ}
    {U : Set (Vec d)} (hU : volume U ≠ ⊤) {e : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hmin : IsDirichletMinimizer a U e u g) : SolvesDirichletProblem a U e u g :=
  ⟨hmin.1, fun _ _ hw => hmin.integral_dot_eq_zero hU hw⟩

/-- **The minimizers are the solutions of the Dirichlet problem (1.12)**, for any `U` of finite
measure. For such `U` the minimizer need not exist, so a solution `v` is shown to be a minimizer
directly, by the computation of Step 4 of the proof of Lemma 1.1 with `v` in place of the
minimizer. Lemma 1.1 itself uses the printed argument,
`isDirichletMinimizer_iff_solvesDirichletProblem_of_isBounded`. -/
theorem isDirichletMinimizer_iff_solvesDirichletProblem (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : volume U ≠ ⊤) (e : Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d) :
    IsDirichletMinimizer a U e u g ↔ SolvesDirichletProblem a U e u g := by
  refine ⟨fun hmin => hmin.solvesDirichletProblem hU, fun hsol => ?_⟩
  refine ⟨hsol.1, le_antisymm ?_ (dirichletEnergy_le_of_H01 a e hsol.1)⟩
  refine le_csInf ⟨_, _, _, H01_zero U, rfl⟩ ?_
  rintro E ⟨w, h, hw, rfl⟩
  change trialEnergy a U e g ≤ trialEnergy a U e h
  have hg2 := hsol.1.2.1
  have hD := hw.sub hsol.1
  have hexp := integral_energy_add a hU e hg2 hD.2.1
  have h0 := hsol.2 _ _ hD
  have hpos : 0 ≤ ∫ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) :=
    integral_nonneg fun x => mul_nonneg (by norm_num)
      ((euclideanSq_nonneg _).trans (a.elliptic x _).1)
  have hhg : (fun x => e + (g x + (h x - g x))) = fun x => e + h x := by
    funext x; abel
  rw [trialEnergy_eq, trialEnergy_eq]
  simp only [add_sub_cancel] at hexp
  rw [hexp]
  have hVi : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  rw [h0]
  nlinarith

/-- **The quadratic response, exact form**: `⨍_U ½ (p + h)·a(p + h) - μ(U, p) =
⨍_U ½ (h - g)·a(h - g)`, the identity behind (1.13). -/
theorem IsDirichletMinimizer.trialEnergy_sub_eq {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {e : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hmin : IsDirichletMinimizer a U e u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H01 U w h) :
    trialEnergy a U e h - dirichletEnergy a U e =
      ⨍ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) := by
  have hD := hw.sub hmin.1
  have hexp := integral_energy_add a hU e hmin.1.2.1 hD.2.1
  have h0 := hmin.integral_dot_eq_zero hU hD
  simp only [add_sub_cancel] at hexp
  rw [← hmin.2, trialEnergy_eq, trialEnergy_eq, setAverage_eq, smul_eq_mul, hexp, h0]
  ring

/-- **The quadratic response (1.13)**:
`½ ⨍_U |h - g|² ≤ ⨍_U ½ (p + h)·a(p + h) - μ(U, p) ≤ ½Λ ⨍_U |h - g|²`. -/
theorem IsDirichletMinimizer.quadraticResponse {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {e : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hmin : IsDirichletMinimizer a U e u g) {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H01 U w h) :
    (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (h x - g x) ≤
        trialEnergy a U e h - dirichletEnergy a U e ∧
      trialEnergy a U e h - dirichletEnergy a U e ≤
        Λ / 2 * ⨍ x in U, euclideanSq (h x - g x) := by
  have := isFiniteMeasure_restrict.mpr hU
  have hD := hw.sub hmin.1
  have i1 := integrable_euclideanSq_of_memLp hD.2.1
  have i2 := (integrable_dot_mulVec a U hD.2.1).const_mul (1 / 2 : ℝ)
  have hVi : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  rw [hmin.trialEnergy_sub_eq hU hw, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  constructor
  · have hle : ∫ x in U, (1 / 2 : ℝ) * euclideanSq (h x - g x) ≤
        ∫ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) :=
      integral_mono (i1.const_mul _) i2 fun x => by
        have := (a.elliptic x (h x - g x)).1
        simp only
        linarith
    rw [integral_const_mul (1 / 2 : ℝ) (fun x => euclideanSq (h x - g x))] at hle
    calc (1 / 2 : ℝ) * ((volume.real U)⁻¹ * ∫ x in U, euclideanSq (h x - g x))
        = (volume.real U)⁻¹ * ((1 / 2 : ℝ) * ∫ x in U, euclideanSq (h x - g x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hVi
  · have hle : ∫ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) ≤
        ∫ x in U, Λ / 2 * euclideanSq (h x - g x) :=
      integral_mono i2 (i1.const_mul _) fun x => by
        have := (a.elliptic x (h x - g x)).2
        simp only
        linarith
    rw [integral_const_mul (Λ / 2) (fun x => euclideanSq (h x - g x))] at hle
    calc (volume.real U)⁻¹ * ∫ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x))
        ≤ (volume.real U)⁻¹ * (Λ / 2 * ∫ x in U, euclideanSq (h x - g x)) :=
          mul_le_mul_of_nonneg_left hle hVi
      _ = _ := by ring

/-- **Uniqueness of the solution of (1.12)**, Step 1 of the proof of Lemma 1.1, following the
printed proof: testing the equations of two solutions with their difference and subtracting gives
`½ ∫_U |∇v - ∇ṽ|² ≤ ½ ∫_U (∇v - ∇ṽ)·a(∇v - ∇ṽ) = 0`, so the gradients agree almost everywhere,
and then so do the functions, by the Poincaré inequality in `H¹₀(U)`. -/
theorem SolvesDirichletProblem.ae_eq [NeZero d] {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) {e : Vec d} {u₁ u₂ : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d}
    (h₁ : SolvesDirichletProblem a U e u₁ g₁) (h₂ : SolvesDirichletProblem a U e u₂ g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ ∧ u₁ =ᵐ[volume.restrict U] u₂ := by
  have hUt : volume U ≠ ⊤ := hU.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hUt
  have hD := h₂.1.sub h₁.1
  have hc₁ : MemLp (fun x => e + g₁ x) 2 (volume.restrict U) := (memLp_const e).add h₁.1.2.1
  have hc₂ : MemLp (fun x => e + g₂ x) 2 (volume.restrict U) := (memLp_const e).add h₂.1.2.1
  have i₁ := integrable_dot_mulVec_of_memLp a hD.2.1 hc₁
  have i₂ := integrable_dot_mulVec_of_memLp a hD.2.1 hc₂
  -- test the equations of both solutions with the difference and subtract
  have E₁ : ∫ x in U, dot (g₂ x - g₁ x) ((a x).mulVec (e + g₁ x)) = 0 := h₁.2 _ _ hD
  have E₂ : ∫ x in U, dot (g₂ x - g₁ x) ((a x).mulVec (e + g₂ x)) = 0 := h₂.2 _ _ hD
  have hsub : ∫ x in U, dot (g₂ x - g₁ x) ((a x).mulVec (g₂ x - g₁ x)) = 0 := by
    calc ∫ x in U, dot (g₂ x - g₁ x) ((a x).mulVec (g₂ x - g₁ x))
        = ∫ x in U, (dot (g₂ x - g₁ x) ((a x).mulVec (e + g₂ x)) -
            dot (g₂ x - g₁ x) ((a x).mulVec (e + g₁ x))) :=
          integral_congr_ae (Eventually.of_forall fun x => by
            simp only [dot_eq_dotProduct, ← dotProduct_sub, ← Matrix.mulVec_sub,
              add_sub_add_left_eq_sub])
      _ = 0 := by rw [integral_sub i₂ i₁, E₁, E₂, sub_zero]
  -- `∫_U |∇v - ∇ṽ|² ≤ ∫_U (∇v - ∇ṽ)·a(∇v - ∇ṽ) = 0`
  have hle : ∫ x in U, euclideanSq (g₂ x - g₁ x) ≤
      ∫ x in U, dot (g₂ x - g₁ x) ((a x).mulVec (g₂ x - g₁ x)) :=
    integral_mono (integrable_euclideanSq_of_memLp hD.2.1) (integrable_dot_mulVec a U hD.2.1)
      fun x => (a.elliptic x _).1
  rw [hsub] at hle
  have hint : ∫ x in U, euclideanSq (g₂ x - g₁ x) = 0 :=
    le_antisymm hle (integral_nonneg fun x => euclideanSq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => euclideanSq_nonneg _)
    (integrable_euclideanSq_of_memLp hD.2.1)).mp hint
  have hg : g₁ =ᵐ[volume.restrict U] g₂ := by
    filter_upwards [hae] with x hx
    have hx' : euclideanSq (g₂ x - g₁ x) = 0 := hx
    have hz : ∀ i, (g₂ x - g₁ x) i = 0 := fun i => by
      have := sq_apply_le_euclideanSq (g₂ x - g₁ x) i
      nlinarith [sq_nonneg ((g₂ x - g₁ x) i)]
    funext i
    have := hz i
    simp only [Pi.sub_apply] at this
    linarith
  refine ⟨hg, ?_⟩
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hU
  have hP := setIntegral_sq_le_of_H01 0 hR hUR hD
  rw [hint, mul_zero] at hP
  have hu0 : ∫ x in U, (u₂ x - u₁ x) ^ 2 = 0 :=
    le_antisymm hP (integral_nonneg fun x => sq_nonneg _)
  have hae' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    hD.1.integrable_sq).mp hu0
  filter_upwards [hae'] with x hx
  have hx' : (u₂ x - u₁ x) ^ 2 = 0 := hx
  have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp hx'
  linarith

/-- **Uniqueness of the minimizer**: two minimizers agree almost everywhere in `U`, since both
solve (1.12) (`IsDirichletMinimizer.solvesDirichletProblem`) and the solution of (1.12) is unique
(`SolvesDirichletProblem.ae_eq`), as in Step 1 of the proof of Lemma 1.1. -/
theorem IsDirichletMinimizer.ae_eq [NeZero d] {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) {e : Vec d} {u₁ u₂ : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d}
    (h₁ : IsDirichletMinimizer a U e u₁ g₁) (h₂ : IsDirichletMinimizer a U e u₂ g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ ∧ u₁ =ᵐ[volume.restrict U] u₂ :=
  (h₁.solvesDirichletProblem hU.measure_lt_top.ne).ae_eq hU
    (h₂.solvesDirichletProblem hU.measure_lt_top.ne)

/-- **The first variation characterizes the minimizer** (Lemma 1.1), following Step 1 of the
printed proof: the minimizer exists and solves (1.12), and the solution of (1.12) is unique, so the
solutions of (1.12) are exactly the minimizers. -/
theorem isDirichletMinimizer_iff_solvesDirichletProblem_of_isBounded [NeZero d]
    (a : CoefficientField d Λ) {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) (e : Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d) :
    IsDirichletMinimizer a U e u g ↔ SolvesDirichletProblem a U e u g := by
  have hUt : volume U ≠ ⊤ := hU.measure_lt_top.ne
  refine ⟨fun hmin => hmin.solvesDirichletProblem hUt, fun hsol => ?_⟩
  obtain ⟨u', g', hmin⟩ := exists_isDirichletMinimizer a hU hU0 e
  have hg := (hsol.ae_eq hU (hmin.solvesDirichletProblem hUt)).1
  refine ⟨hsol.1, ?_⟩
  rw [← hmin.2, trialEnergy_eq, trialEnergy_eq]
  congr 1
  exact integral_congr_ae (hg.mono fun x hx => by simp only [hx])

end QSH
