import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Base
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallZeroData
import QuantitativeStochasticHomogenization.Ch03.Sec03.SolutionLimit
import QuantitativeStochasticHomogenization.Ch03.Sec03.Lemma39Proof

/-!
# Solutions on half balls with traces, the algebra of `A_k(H_e)`, and limits of solutions

Armstrong–Kuusi–Mourrat, Section 3.5, Exercise 3.39 (AKM 7962-7966: "the proof of Theorem 3.38
follows closely that of Theorem 3.8"), plan row H10a: the tools of the proof of (3.46)
(AKM 6051-6156) on half balls `E_R = B_R ∩ H_e`, with the boundary data carried along.

* `HalfBallSolution a e R q gq u G`: `u ∈ H¹(E_R)` with weak gradient `G`, `−∇·(a G) = 0` in
  `E_R`, and `u = q` on `B_R ∩ ∂H_e` (the zero extension of `u − q` has the weak gradient the zero
  extension of `G − gq` in `B_R`, `VanishesOnFrontierWithin`); `IsSolutionHalfBall a e R q u` is
  the case `gq = ∇q` with some `G`. The membership in `A_k(H_e)` is `IsSolutionHalfBall` with a
  polynomial trace of degree `⩽ k` at every radius, and the growth (`mem_halfSpaceGrowthSpace_iff`).
* The algebra of `A_k(H_e)` (as `IsSolutionBall.add`, `add_mem_solutionGrowthSpace`, …,
  Implication348.lean, for `A_k`): sums, multiples and differences, `0`, finite sums. The traces
  add (`P + Q`, `C c * P`).
* `solution_limit_halfSpace`: the half-space analogue of `solution_limit` (Step 2 of the proof of
  (3.46), AKM 6094-6110: the solution on `ℝ^d` as the limit of the solutions `v_n` on growing
  balls). Filled gap (G9: the print is silent on the boundary condition of the limit): all `v_n`
  have the same trace `q`, so the increments `v_{n+1} − v_n` have zero trace and the boundary
  Caccioppoli estimate `halfBall_caccioppoli` replaces the interior one for the gradients; the
  limit keeps `H¹(E_R)`, the equation in `E_R` and the trace `q` on `B_R ∩ ∂H_e` (the zero
  extensions converge in `L²(B_R)`).
-/

open MeasureTheory Filter Set Topology MvPolynomial
open scoped ENNReal NNReal

noncomputable section

namespace QSH

namespace HalfSpace346

variable {d : ℕ} {Λ : ℝ}

/-- `u ∈ H¹(E_R)` with weak gradient `G` solves `−∇·(a G) = 0` in `E_R = B_R ∩ H_e`, with
`u = q` on `B_R ∩ ∂H_e`, `gq` playing the role of `∇q`: the zero extension of `u − q` has the weak
gradient the zero extension of `G − gq` in `B_R`. -/
def HalfBallSolution (a : CoefficientField d Λ) (e : Vec d) (R : ℝ) (q : Vec d → ℝ)
    (gq : Vec d → Vec d) (u : Vec d → ℝ) (G : Vec d → Vec d) : Prop :=
  H1 (ball 0 R ∩ halfSpace e) u G ∧
    HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) ∧
    VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - q x)
      (fun x => G x - gq x)

/-- `u ∈ A(E_R)` with trace `q` on `B_R ∩ ∂H_e`: `u ∈ H¹(E_R)`, `−∇·(a∇u) = 0` in `E_R`, and
`u = q` on the flat part, as in the definition of `A_k(H_e)` (`halfSpaceGrowthSpace`). -/
def IsSolutionHalfBall (a : CoefficientField d Λ) (e : Vec d) (R : ℝ) (q u : Vec d → ℝ) :
    Prop :=
  ∃ G : Vec d → Vec d, HalfBallSolution a e R q (gradient q) u G

/-- The membership in `A_k(H_e)`, in terms of `IsSolutionHalfBall`. -/
theorem mem_halfSpaceGrowthSpace_iff {a : CoefficientField d Λ} {e : Vec d} {k : ℕ}
    {u : Vec d → ℝ} :
    u ∈ halfSpaceGrowthSpace a e k ↔
      (∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ R : ℝ, 0 < R →
        IsSolutionHalfBall a e R (fun x => eval x P) u) ∧
      Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) u)
        atTop (𝓝 0) :=
  Iff.rfl

private theorem vanishes_add {V U : Set (Vec d)} {f₁ f₂ : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d}
    (h₁ : VanishesOnFrontierWithin V U f₁ g₁) (h₂ : VanishesOnFrontierWithin V U f₂ g₂) :
    VanishesOnFrontierWithin V U (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  have h := hasWeakGradient_add h₁ h₂
  unfold VanishesOnFrontierWithin
  convert h using 1 <;> funext x <;> by_cases hx : x ∈ U <;> simp [hx]

private theorem vanishes_const_mul {V U : Set (Vec d)} {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h : VanishesOnFrontierWithin V U f g) (c : ℝ) :
    VanishesOnFrontierWithin V U (fun x => c * f x) (fun x => c • g x) := by
  have h' := HasWeakGradient.const_mul' h c
  unfold VanishesOnFrontierWithin
  convert h' using 1 <;> funext x <;> by_cases hx : x ∈ U <;> simp [hx]

theorem HalfBallSolution.mono {a : CoefficientField d Λ} {e : Vec d} {r R : ℝ}
    {q u : Vec d → ℝ} {gq G : Vec d → Vec d} (h : HalfBallSolution a e R q gq u G)
    (hrR : r ≤ R) : HalfBallSolution a e r q gq u G := by
  obtain ⟨⟨h1, h2, h3⟩, hdiv, hvan⟩ := h
  have hsub : ball (0 : Vec d) r ∩ halfSpace e ⊆ ball 0 R ∩ halfSpace e :=
    inter_subset_inter_left _ (ball_zero_subset_ball_zero hrR)
  exact ⟨⟨h1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h2.mono_measure (Measure.restrict_mono hsub le_rfl), h3.mono hsub⟩, hdiv.mono' hsub,
    hvan.mono (ball_zero_subset_ball_zero hrR)⟩

theorem HalfBallSolution.add {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q₁ q₂ u₁ u₂ : Vec d → ℝ} {gq₁ gq₂ G₁ G₂ : Vec d → Vec d}
    (h₁ : HalfBallSolution a e R q₁ gq₁ u₁ G₁) (h₂ : HalfBallSolution a e R q₂ gq₂ u₂ G₂) :
    HalfBallSolution a e R (fun x => q₁ x + q₂ x) (fun x => gq₁ x + gq₂ x)
      (fun x => u₁ x + u₂ x) (fun x => G₁ x + G₂ x) := by
  obtain ⟨⟨h11, h12, h13⟩, h1d, h1v⟩ := h₁
  obtain ⟨⟨h21, h22, h23⟩, h2d, h2v⟩ := h₂
  refine ⟨⟨h11.add h21, h12.add h22, hasWeakGradient_add h13 h23⟩, ?_, ?_⟩
  · have h := hasWeakDivergence_add h1d h2d
    convert h using 1
    · funext x; rw [Matrix.mulVec_add]
    · funext x; simp
  · have h := vanishes_add h1v h2v
    convert h using 1
    · funext x; ring
    · funext x; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem HalfBallSolution.const_mul {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q u : Vec d → ℝ} {gq G : Vec d → Vec d} (h : HalfBallSolution a e R q gq u G) (c : ℝ) :
    HalfBallSolution a e R (fun x => c * q x) (fun x => c • gq x) (fun x => c * u x)
      (fun x => c • G x) := by
  obtain ⟨⟨h1, h2, h3⟩, hd, hv⟩ := h
  refine ⟨⟨h1.const_mul c, h2.const_smul c, h3.const_mul' c⟩, ?_, ?_⟩
  · convert hd.const_smul' c using 2 with x
    rw [Matrix.mulVec_smul]
  · have h' := vanishes_const_mul hv c
    convert h' using 1
    · funext x; ring
    · funext x; rw [smul_sub]

theorem HalfBallSolution.sub {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q₁ q₂ u₁ u₂ : Vec d → ℝ} {gq₁ gq₂ G₁ G₂ : Vec d → Vec d}
    (h₁ : HalfBallSolution a e R q₁ gq₁ u₁ G₁) (h₂ : HalfBallSolution a e R q₂ gq₂ u₂ G₂) :
    HalfBallSolution a e R (fun x => q₁ x - q₂ x) (fun x => gq₁ x - gq₂ x)
      (fun x => u₁ x - u₂ x) (fun x => G₁ x - G₂ x) := by
  have h := h₁.add (h₂.const_mul (-1))
  convert h using 1
  · funext x; ring
  · funext x; simp [sub_eq_add_neg]
  · funext x; ring
  · funext x; simp [sub_eq_add_neg]

/-- Two solutions with the same trace differ by a solution with zero trace. -/
theorem HalfBallSolution.sub_same {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q u₁ u₂ : Vec d → ℝ} {gq G₁ G₂ : Vec d → Vec d}
    (h₁ : HalfBallSolution a e R q gq u₁ G₁) (h₂ : HalfBallSolution a e R q gq u₂ G₂) :
    HalfBallSolution a e R (fun _ => 0) (fun _ => 0) (fun x => u₁ x - u₂ x)
      (fun x => G₁ x - G₂ x) := by
  have h := h₁.sub h₂
  simp only [sub_self] at h
  exact h

private theorem gradient_const_mul' {q : Vec d → ℝ} (hq : Differentiable ℝ q) (c : ℝ)
    (x : Vec d) : gradient (fun y => c * q y) x = c • gradient q x := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul (hq x) c]
  rfl

theorem IsSolutionHalfBall.mono {a : CoefficientField d Λ} {e : Vec d} {r R : ℝ}
    {q u : Vec d → ℝ} (h : IsSolutionHalfBall a e R q u) (hrR : r ≤ R) :
    IsSolutionHalfBall a e r q u := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.mono hrR⟩

theorem IsSolutionHalfBall.add {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q₁ q₂ u₁ u₂ : Vec d → ℝ} (hq₁ : Differentiable ℝ q₁) (hq₂ : Differentiable ℝ q₂)
    (h₁ : IsSolutionHalfBall a e R q₁ u₁) (h₂ : IsSolutionHalfBall a e R q₂ u₂) :
    IsSolutionHalfBall a e R (fun x => q₁ x + q₂ x) (fun x => u₁ x + u₂ x) := by
  obtain ⟨G₁, hG₁⟩ := h₁
  obtain ⟨G₂, hG₂⟩ := h₂
  refine ⟨fun x => G₁ x + G₂ x, ?_⟩
  have h := hG₁.add hG₂
  rwa [show (fun x => gradient q₁ x + gradient q₂ x) = gradient (fun x => q₁ x + q₂ x) from
    funext fun x => (gradient_add_of_differentiable hq₁ hq₂ x).symm] at h

theorem IsSolutionHalfBall.const_mul {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q u : Vec d → ℝ} (hq : Differentiable ℝ q) (h : IsSolutionHalfBall a e R q u) (c : ℝ) :
    IsSolutionHalfBall a e R (fun x => c * q x) (fun x => c * u x) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun x => c • G x, ?_⟩
  have h := hG.const_mul c
  rwa [show (fun x => c • gradient q x) = gradient (fun x => c * q x) from
    funext fun x => (gradient_const_mul' hq c x).symm] at h

theorem IsSolutionHalfBall.sub {a : CoefficientField d Λ} {e : Vec d} {R : ℝ}
    {q₁ q₂ u₁ u₂ : Vec d → ℝ} (hq₁ : Differentiable ℝ q₁) (hq₂ : Differentiable ℝ q₂)
    (h₁ : IsSolutionHalfBall a e R q₁ u₁) (h₂ : IsSolutionHalfBall a e R q₂ u₂) :
    IsSolutionHalfBall a e R (fun x => q₁ x - q₂ x) (fun x => u₁ x - u₂ x) := by
  have h := h₁.add hq₁ (hq₂.const_mul (-1)) (h₂.const_mul hq₂ (-1))
  convert h using 2 <;> ring

private theorem differentiable_eval (P : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ fun x : Vec d => eval x P :=
  (contDiff_eval_mvPolynomial P (n := 1)).differentiable one_ne_zero

/-- `0 ∈ A_k(H_e)`. -/
theorem zero_mem_halfSpaceGrowthSpace (a : CoefficientField d Λ) (e : Vec d) (k : ℕ) :
    (fun _ => (0 : ℝ)) ∈ halfSpaceGrowthSpace a e k := by
  refine ⟨⟨0, by rw [totalDegree_zero]; exact Nat.zero_le k, fun R _ => ⟨fun _ => 0,
    ⟨MemLp.zero, MemLp.zero, hasWeakGradient_mono (subset_univ _) (hasWeakGradient_const 0)⟩,
    ?_, ?_⟩⟩, ?_⟩
  · simpa only [Matrix.mulVec_zero] using
      (hasWeakDivergence_const_field (0 : Vec d)).mono' (subset_univ _)
  · have hg : gradient (fun _ : Vec d => (0 : ℝ)) = fun _ => 0 := by
      funext x i
      simp [gradient, coordinateDerivative]
    have h0 := hasWeakGradient_mono (subset_univ (ball (0 : Vec d) R))
      (hasWeakGradient_const (0 : ℝ))
    simpa [VanishesOnFrontierWithin, Set.indicator, hg] using h0
  · have h : ∀ r : ℝ, (r ^ (k + 1))⁻¹ *
        scalarRms volume (ball (0 : Vec d) r ∩ halfSpace e) (fun _ => (0 : ℝ)) = 0 := fun r => by
      unfold scalarRms; simp
    simp only [h]
    exact tendsto_const_nhds

/-- **`A_k(H_e)` is closed under sums** (as `add_mem_solutionGrowthSpace`); the traces add. -/
theorem add_mem_halfSpaceGrowthSpace {a : CoefficientField d Λ} {e : Vec d} {k : ℕ}
    {u v : Vec d → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k)
    (hv : v ∈ halfSpaceGrowthSpace a e k) :
    (fun x => u x + v x) ∈ halfSpaceGrowthSpace a e k := by
  obtain ⟨⟨P, hP, hPR⟩, hug⟩ := hu
  obtain ⟨⟨Q, hQ, hQR⟩, hvg⟩ := hv
  refine ⟨⟨P + Q, (totalDegree_add P Q).trans (max_le hP hQ), fun R hR => ?_⟩, ?_⟩
  · have h := IsSolutionHalfBall.add (differentiable_eval P) (differentiable_eval Q)
      (hPR R hR) (hQR R hR)
    show IsSolutionHalfBall a e R (fun x => eval x (P + Q)) _
    rwa [show (fun x => eval x (P + Q)) = fun x => eval x P + eval x Q from
      funext fun x => eval_add]
  · have hup := hug.add hvg
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨G, hG⟩ := hPR r hr
      obtain ⟨H, hH⟩ := hQR r hr
      exact scalarRms_add_le hG.1.1 hH.1.1

/-- **`A_k(H_e)` is closed under multiplication by constants**; the trace is multiplied. -/
theorem const_mul_mem_halfSpaceGrowthSpace {a : CoefficientField d Λ} {e : Vec d} {k : ℕ}
    {u : Vec d → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k) (c : ℝ) :
    (fun x => c * u x) ∈ halfSpaceGrowthSpace a e k := by
  obtain ⟨⟨P, hP, hPR⟩, hug⟩ := hu
  refine ⟨⟨C c * P, (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP),
    fun R hR => ?_⟩, ?_⟩
  · have h := IsSolutionHalfBall.const_mul (differentiable_eval P) (hPR R hR) c
    show IsSolutionHalfBall a e R (fun x => eval x (C c * P)) _
    rwa [show (fun x => eval x (C c * P)) = fun x => c * eval x P from
      funext fun x => by rw [eval_mul, eval_C]]
  · have h := hug.const_mul |c|
    rw [mul_zero] at h
    refine h.congr fun r => ?_
    rw [scalarRms_const_mul]
    ring

/-- **`A_k(H_e)` is closed under differences.** -/
theorem sub_mem_halfSpaceGrowthSpace {a : CoefficientField d Λ} {e : Vec d} {k : ℕ}
    {u v : Vec d → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k)
    (hv : v ∈ halfSpaceGrowthSpace a e k) :
    (fun x => u x - v x) ∈ halfSpaceGrowthSpace a e k := by
  have h := add_mem_halfSpaceGrowthSpace hu (const_mul_mem_halfSpaceGrowthSpace hv (-1))
  convert h using 2 with x
  ring

/-- **`A_k(H_e)` is closed under finite sums.** -/
theorem sum_mem_halfSpaceGrowthSpace {a : CoefficientField d Λ} {e : Vec d} {k : ℕ}
    (s : Finset ℕ) {Φ : ℕ → Vec d → ℝ} (hΦ : ∀ m ∈ s, Φ m ∈ halfSpaceGrowthSpace a e k) :
    (fun x => ∑ m ∈ s, Φ m x) ∈ halfSpaceGrowthSpace a e k := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_halfSpaceGrowthSpace a e k
  | insert m s hm ih =>
    have h := add_mem_halfSpaceGrowthSpace (hΦ m (Finset.mem_insert_self m s))
      (ih fun m' hm' => hΦ m' (Finset.mem_insert_of_mem hm'))
    simpa only [Finset.sum_insert hm] using h

/-- A polynomial is in `L²(E_R)`, with its gradient. -/
theorem memLp_eval_halfBall (P : MvPolynomial (Fin d) ℝ) (e : Vec d) (R : ℝ) :
    MemLp (fun x => eval x P) 2 (volume.restrict (ball 0 R ∩ halfSpace e)) ∧
      MemLp (gradient fun x => eval x P) 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := by
  have hEt : volume (ball (0 : Vec d) R ∩ halfSpace e) ≠ ⊤ :=
    ((isBounded_ball 0 R).subset inter_subset_left).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ∩ halfSpace e)) :=
    isFiniteMeasure_restrict.2 hEt
  have hb : ∀ f : Vec d → ℝ, Continuous f →
      MemLp f 2 (volume.restrict (ball (0 : Vec d) R ∩ halfSpace e)) := fun f hf => by
    obtain ⟨ρ, hρ⟩ := (isBounded_ball (0 : Vec d) R).subset_closedBall 0
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) ρ).exists_bound_of_continuousOn
      hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable M ?_
    exact (ae_restrict_iff' (((isOpen_ball 0 R).inter (halfSpace_isOpen e)).measurableSet)).2
      (Eventually.of_forall fun x hx => hM x (hρ hx.1))
  have hP : ContDiff ℝ 1 fun x : Vec d => eval x P := contDiff_eval_mvPolynomial P
  refine ⟨hb _ hP.continuous, memLp_pi_iff.2 fun i => hb _ ?_⟩
  exact continuous_coordinateDerivative hP i

/-- **Weak gradients pass to `L²(V)` limits** (the first half of the limit step of
`solution_limit`, on a set `V` of finite measure). -/
theorem hasWeakGradient_of_tendsto {V : Set (Vec d)} (hV : volume V ≠ ⊤)
    {f : ℕ → Vec d → ℝ} {F : Vec d → ℝ} {g : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hw : ∀ n, HasWeakGradient V (f n) (g n))
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict V)) (hF : MemLp F 2 (volume.restrict V))
    (hg : ∀ n i, MemLp (fun x => g n x i) 2 (volume.restrict V))
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict V))
    (hfl : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 2 (volume.restrict V)) atTop (𝓝 0))
    (hgl : ∀ i, Tendsto (fun n => eLpNorm (fun x => g n x i - G x i) 2 (volume.restrict V))
      atTop (𝓝 0)) :
    HasWeakGradient V F G := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  have hbdd : ∀ ψ : Vec d → ℝ, Continuous ψ → HasCompactSupport ψ →
      MemLp ψ 2 (volume.restrict V) := fun ψ hψ hψc => by
    obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
    exact MemLp.of_bound hψ.aestronglyMeasurable M (Eventually.of_forall hM)
  refine fun i => ⟨IntegrableOn.locallyIntegrableOn (hF.integrable one_le_two),
    IntegrableOn.locallyIntegrableOn ((hG i).integrable one_le_two), fun φ hφ => ?_⟩
  have hdφ : MemLp (coordinateDerivative i φ) 2 (volume.restrict V) :=
    hbdd _ (continuous_coordinateDerivative (hφ.1.of_le (by exact_mod_cast le_top)) i)
      (hasCompactSupport_coordinateDerivative hφ.2.1 i)
  have hφ2 : MemLp φ 2 (volume.restrict V) := hbdd _ hφ.1.continuous hφ.2.1
  have hL := tendsto_integral_mul_of_eLpNorm_sub hdφ hF hf hfl
  have hRt := (tendsto_integral_mul_of_eLpNorm_sub hφ2 (hG i) (hg · i) (hgl i)).neg
  have heq : ∀ n, ∫ x in V, coordinateDerivative i φ x * f n x =
      -∫ x in V, φ x * g n x i := fun n => by
    have h := (hw n i).2.2 φ hφ
    simp only [mul_comm (coordinateDerivative i φ _), mul_comm (φ _)]
    exact h
  have h := tendsto_nhds_unique hL (hRt.congr fun n => (heq n).symm)
  simp only [mul_comm (coordinateDerivative i φ _), mul_comm (φ _)] at h
  exact h

/-- **The equation passes to `L²(V)` limits of the gradients** (the second half of the limit step
of `solution_limit`, on a set `V` of finite measure). -/
theorem hasWeakDivergence_of_tendsto {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ)
    {V : Set (Vec d)} (hV : volume V ≠ ⊤) {g : ℕ → Vec d → Vec d} {G : Vec d → Vec d}
    (hw : ∀ n, HasWeakDivergence V (fun x => (a x).mulVec (g n x)) (fun _ => 0))
    (hg : ∀ n i, MemLp (fun x => g n x i) 2 (volume.restrict V))
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict V))
    (hgl : ∀ i, Tendsto (fun n => eLpNorm (fun x => g n x i - G x i) 2 (volume.restrict V))
      atTop (𝓝 0)) :
    HasWeakDivergence V (fun x => (a x).mulVec (G x)) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  refine ⟨fun i => IntegrableOn.locallyIntegrableOn
    ((memLp_coefficient_mulVec_apply_of_coord hΛ0 a hG i).integrable one_le_two),
    locallyIntegrableOn_zero, fun φ hφ => ?_⟩
  simp only [zero_mul, integral_zero, neg_zero]
  have hdφc : ∀ i, Continuous (coordinateDerivative i φ) := fun i =>
    continuous_coordinateDerivative (hφ.1.of_le (by exact_mod_cast le_top)) i
  choose M hM using fun i => (hdφc i).bounded_above_of_compact_support
    (hasCompactSupport_coordinateDerivative hφ.2.1 i)
  have hψm : ∀ k, AEStronglyMeasurable (fun x => ∑ i, a x i k * coordinateDerivative i φ x)
      (volume.restrict V) := fun k =>
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      ((a.locally_integrable i k).aestronglyMeasurable.restrict).mul
        (hdφc i).aestronglyMeasurable
  have hψb : ∀ k x, ‖∑ i, a x i k * coordinateDerivative i φ x‖ ≤ ∑ i, Λ * M i := fun k x => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (abs_coefficient_entry_le a x i k) (hM i x) (norm_nonneg _) hΛ0
  have hψ2 : ∀ k, MemLp (fun x => ∑ i, a x i k * coordinateDerivative i φ x) 2
      (volume.restrict V) := fun k =>
    MemLp.of_bound (hψm k) _ (Eventually.of_forall (hψb k))
  have hint : ∀ (h : Vec d → Vec d), (∀ k, MemLp (fun x => h x k) 2 (volume.restrict V)) →
      ∀ k, Integrable (fun x => h x k * ∑ i, a x i k * coordinateDerivative i φ x)
        (volume.restrict V) := fun h hh k =>
    Integrable.mono' (((hh k).integrable one_le_two).norm.mul_const (∑ i, Λ * M i))
      ((hh k).aestronglyMeasurable.mul (hψm k)) (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hψb k x) (norm_nonneg _))
  have hsplit : ∀ (h : Vec d → Vec d), (∀ k, MemLp (fun x => h x k) 2 (volume.restrict V)) →
      ∫ x in V, dot ((a x).mulVec (h x)) (gradient φ x) =
        ∑ k, ∫ x in V, h x k * ∑ i, a x i k * coordinateDerivative i φ x := by
    intro h hh
    simp_rw [dot_mulVec_gradient_eq a h φ]
    exact integral_finsetSum _ fun k _ => hint h hh k
  have hzero : ∀ n, ∑ k, ∫ x in V, g n x k * ∑ i, a x i k * coordinateDerivative i φ x = 0 :=
    fun n => by
      rw [← hsplit _ (hg n)]
      have h := (hw n).2.2 φ hφ
      simpa only [zero_mul, integral_zero, neg_zero] using h
  have hlimk : ∀ k, Tendsto (fun n => ∫ x in V, g n x k *
      ∑ i, a x i k * coordinateDerivative i φ x) atTop
      (𝓝 (∫ x in V, G x k * ∑ i, a x i k * coordinateDerivative i φ x)) := fun k => by
    have h := tendsto_integral_mul_of_eLpNorm_sub (hψ2 k) (hG k) (hg · k) (hgl k)
    simp only [mul_comm (∑ i, a _ i k * coordinateDerivative i φ _)] at h
    exact h
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ => hlimk k
  have h0 := tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun n => (hzero n).symm)
  rw [hsplit G hG]
  exact h0

/-- The limit on a set of finite positive measure of a sequence with geometrically small
increments in `L̲²` (`limit_on_ball` on a general set). -/
private theorem limit_on_set {U : Set (Vec d)} (hU0 : 0 < volume.real U) (hUt : volume U ≠ ⊤)
    {f : ℕ → Vec d → ℝ} {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict U))
    (hinc : ∀ n, scalarRms volume U (fun x => f (n + 1) x - f n x) ≤ c * ε ^ n) :
    (∀ᵐ x ∂(volume.restrict U), ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l)) ∧
      ∀ F : Vec d → ℝ, (∀ᵐ x ∂(volume.restrict U), Tendsto (fun n => f n x) atTop (𝓝 (F x))) →
        MemLp F 2 (volume.restrict U) ∧
          Tendsto (fun n => eLpNorm (f n - F) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  refine ae_limit_of_geometric hf (c := Real.sqrt (volume.real U) * c) (by positivity) hε0 hε1
    fun n => ?_
  rw [show f (n + 1) - f n = fun x => f (n + 1) x - f n x from rfl,
    eLpNorm_eq_ofReal_sqrt_mul_scalarRms (f := fun x => f (n + 1) x - f n x) hU0
      ((hf (n + 1)).sub (hf n))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hinc n) (Real.sqrt_nonneg _)

private theorem restrict_ball_halfSpace (e : Vec d) (R : ℝ) :
    (volume.restrict (ball (0 : Vec d) R)).restrict (halfSpace e) =
      volume.restrict (ball 0 R ∩ halfSpace e) := by
  rw [Measure.restrict_restrict (halfSpace_isOpen e).measurableSet, inter_comm]

private theorem volume_halfBall_ne_top (e : Vec d) (R : ℝ) :
    volume (ball (0 : Vec d) R ∩ halfSpace e) ≠ ⊤ :=
  ((isBounded_ball 0 R).subset inter_subset_left).measure_lt_top.ne

/-- A function equal to `ψ` on `H_e` and to `0` off `H_e` (a zero extension) has the same `L²`
norm on `B_R` as `ψ` on `E_R`. -/
private theorem eLpNorm_zeroExt {e : Vec d} {R : ℝ} {φ ψ : Vec d → ℝ}
    (h1 : ∀ x ∈ halfSpace e, φ x = ψ x) (h0 : ∀ x ∉ halfSpace e, φ x = 0) :
    eLpNorm φ 2 (volume.restrict (ball 0 R)) =
      eLpNorm ψ 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := by
  have h : φ = (halfSpace e).indicator ψ := funext fun x => by
    by_cases hx : x ∈ halfSpace e
    · rw [indicator_of_mem hx, h1 x hx]
    · rw [indicator_of_notMem hx, h0 x hx]
  rw [h, eLpNorm_indicator_eq_eLpNorm_restrict (halfSpace_isOpen e).measurableSet,
    restrict_ball_halfSpace]

private theorem memLp_zeroExt {e : Vec d} {R : ℝ} {φ ψ : Vec d → ℝ}
    (h1 : ∀ x ∈ halfSpace e, φ x = ψ x) (h0 : ∀ x ∉ halfSpace e, φ x = 0)
    (hψ : MemLp ψ 2 (volume.restrict (ball 0 R ∩ halfSpace e))) :
    MemLp φ 2 (volume.restrict (ball 0 R)) := by
  have h : φ = (halfSpace e).indicator ψ := funext fun x => by
    by_cases hx : x ∈ halfSpace e
    · rw [indicator_of_mem hx, h1 x hx]
    · rw [indicator_of_notMem hx, h0 x hx]
  rw [h, memLp_indicator_iff_restrict (halfSpace_isOpen e).measurableSet,
    restrict_ball_halfSpace]
  exact hψ

/-- **Limits of solutions on half balls with geometrically small increments** (the half-space
analogue of `solution_limit`; Step 2 of the proof of (3.46), AKM 6094-6110). If `v_n` solves
`−∇·(a∇v_n) = 0` in `E_{2^n r₀}` with gradient `g_n` and trace `q` on `B_{2^n r₀} ∩ ∂H_e`, and
`‖v_{n+1} − v_n‖_{L̲²(E_{2^j r₀})} ⩽ B_j ε^{n−j}` for `j ⩽ n` with `ε < 1`, then `v_n` converges in
`L̲²(E_{2^j r₀})` for every `j` to a solution `u` in every `E_R`, with the trace `q`.

Filled gap (G9: the print is silent on the boundary condition of the limit): the increments have
zero trace (`HalfBallSolution.sub_same`), so the boundary Caccioppoli estimate
`halfBall_caccioppoli` bounds the increments of the gradients on `E_{2^j r₀}`, as the interior
one does in `solution_limit`; the zero extensions of `v_n − q`, `g_n − gq` converge in `L²(B_R)`,
so the trace passes to the limit (`hasWeakGradient_of_tendsto` in `B_R`). -/
theorem solution_limit_halfSpace {n : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField (n + 1) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {q : Vec (n + 1) → ℝ} {gq : Vec (n + 1) → Vec (n + 1)}
    (hq : ∀ R : ℝ, MemLp q 2 (volume.restrict (ball 0 R ∩ halfSpace e)) ∧
      MemLp gq 2 (volume.restrict (ball 0 R ∩ halfSpace e)))
    (v : ℕ → Vec (n + 1) → ℝ) (g : ℕ → Vec (n + 1) → Vec (n + 1))
    (hv : ∀ m, HalfBallSolution a e (2 ^ m * r₀) q gq (v m) (g m))
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hinc : ∀ j m, j ≤ m → scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
      (fun x => v (m + 1) x - v m x) ≤ B j * ε ^ (m - j)) :
    ∃ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      (∀ R : ℝ, 0 < R → HalfBallSolution a e R q gq u G) ∧
      ∀ j, Tendsto (fun m => scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
        (fun x => v m x - u x)) atTop (𝓝 0) := by
  obtain ⟨Cc, hCc, hcacc⟩ := halfBall_caccioppoli (d := n + 1) hΛ
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hρ : ∀ j : ℕ, 0 < (2 : ℝ) ^ j * r₀ := fun j => by positivity
  have hρmono : ∀ m k : ℕ, m ≤ k → (2 : ℝ) ^ m * r₀ ≤ 2 ^ k * r₀ := fun m k h => by
    have : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
    nlinarith
  have hsubB : ∀ m k : ℕ, m ≤ k → ball (0 : Vec (n + 1)) (2 ^ m * r₀) ⊆ ball 0 (2 ^ k * r₀) :=
    fun m k h => ball_zero_subset_ball_zero (hρmono m k h)
  have hsub : ∀ m k : ℕ, m ≤ k → ball (0 : Vec (n + 1)) (2 ^ m * r₀) ∩ halfSpace e ⊆
      ball 0 (2 ^ k * r₀) ∩ halfSpace e := fun m k h => inter_subset_inter_left _ (hsubB m k h)
  have hres : ∀ m k : ℕ, m ≤ k → volume.restrict (ball (0 : Vec (n + 1)) (2 ^ m * r₀) ∩
      halfSpace e) ≤ volume.restrict (ball 0 (2 ^ k * r₀) ∩ halfSpace e) := fun m k h =>
    Measure.restrict_mono (hsub m k h) le_rfl
  obtain ⟨u, hu⟩ : ∃ u : Vec (n + 1) → ℝ, u = fun x => limUnder atTop (fun m => v m x) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Vec (n + 1) → Vec (n + 1),
      G = fun x i => limUnder atTop (fun m => g m x i) := ⟨_, rfl⟩
  -- convergence of the values on every half ball
  have hval : ∀ j, MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩
      halfSpace e)) ∧ Tendsto (fun m => eLpNorm (v (m + j) - u) 2
        (volume.restrict (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩ halfSpace e))) atTop (𝓝 0) := by
    intro j
    obtain ⟨hae, hlim⟩ := limit_on_set (f := fun m => v (m + j))
      (measureReal_halfBall_dir_pos he (hρ j)) (volume_halfBall_ne_top e _) (hB j) hε0 hε1
      (fun m => (hv (m + j)).1.1.mono_measure (hres j (m + j) (by omega)))
      (fun m => by
        have h := hinc j (m + j) (by omega)
        rwa [show m + j - j = m by omega, show m + j + 1 = m + 1 + j by omega] at h)
    refine hlim u ?_
    filter_upwards [hae] with x ⟨l, hl⟩
    have h1 : Tendsto (fun m => v m x) atTop (𝓝 l) := (Filter.tendsto_add_atTop_iff_nat j).1 hl
    have h2 : Tendsto (fun m => v m x) atTop (𝓝 (u x)) := by
      rw [hu]; exact tendsto_nhds_limUnder ⟨l, h1⟩
    exact (Filter.tendsto_add_atTop_iff_nat j).2 h2
  -- convergence of the gradients on every half ball (boundary Caccioppoli, zero trace)
  have hgrad : ∀ j i, MemLp (fun x => G x i) 2 (volume.restrict (ball (0 : Vec (n + 1))
      (2 ^ j * r₀) ∩ halfSpace e)) ∧ Tendsto (fun m => eLpNorm ((fun x => g (m + j + 1) x i) -
        fun x => G x i) 2 (volume.restrict (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩
          halfSpace e))) atTop (𝓝 0) := by
    intro j i
    have hρ2 : 1 / 2 * ((2 : ℝ) ^ (j + 1) * r₀) = 2 ^ j * r₀ := by rw [pow_succ]; ring
    have hK : 0 ≤ Cc * ((1 - 1 / 2) * ((2 : ℝ) ^ (j + 1) * r₀))⁻¹ := by
      have := hρ (j + 1); positivity
    have hincg : ∀ m, scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
        (fun x => g (m + 1 + j + 1) x i - g (m + j + 1) x i) ≤
          Cc * ((1 - 1 / 2) * ((2 : ℝ) ^ (j + 1) * r₀))⁻¹ * B (j + 1) * ε ^ m := fun m => by
      have hm1 : j + 1 ≤ m + j + 1 := by omega
      have hm2 : j + 1 ≤ m + 1 + j + 1 := by omega
      obtain ⟨⟨hd1, hd2, hd3⟩, hdd, hdv⟩ := ((hv (m + 1 + j + 1)).mono (hρmono _ _ hm2)).sub_same
        ((hv (m + j + 1)).mono (hρmono _ _ hm1))
      simp only [sub_zero] at hdv
      have hc := hcacc a e he _ _ _ hd1 (fun k => hd2.eval k) hd3 hdd hdv _ (1 / 2)
        (hρ (j + 1)) le_rfl (by norm_num) (by norm_num)
      rw [hρ2] at hc
      have hcomp := scalarRms_coord_le_vectorRms
        (U := ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩ halfSpace e)
        (G := fun x => g (m + 1 + j + 1) x - g (m + j + 1) x) (fun k =>
          (((hv _).1.2.1.eval k).mono_measure (hres _ _ (by omega))).sub
            (((hv _).1.2.1.eval k).mono_measure (hres _ _ (by omega)))) i
      have hi := hinc (j + 1) (m + j + 1) hm1
      rw [show m + j + 1 - (j + 1) = m by omega, show m + j + 1 + 1 = m + 1 + j + 1 by omega]
        at hi
      calc scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
            (fun x => g (m + 1 + j + 1) x i - g (m + j + 1) x i)
          ≤ vectorRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
              (fun x => g (m + 1 + j + 1) x - g (m + j + 1) x) := hcomp
        _ ≤ Cc * ((1 - 1 / 2) * ((2 : ℝ) ^ (j + 1) * r₀))⁻¹ *
              scalarRms volume (ball 0 (2 ^ (j + 1) * r₀) ∩ halfSpace e)
                (fun x => v (m + 1 + j + 1) x - v (m + j + 1) x) := hc
        _ ≤ Cc * ((1 - 1 / 2) * ((2 : ℝ) ^ (j + 1) * r₀))⁻¹ * (B (j + 1) * ε ^ m) :=
            mul_le_mul_of_nonneg_left hi hK
        _ = _ := by ring
    obtain ⟨hae, hlim⟩ := limit_on_set (f := fun m => fun x => g (m + j + 1) x i)
      (measureReal_halfBall_dir_pos he (hρ j)) (volume_halfBall_ne_top e _)
      (mul_nonneg hK (hB (j + 1))) hε0 hε1
      (fun m => ((hv (m + j + 1)).1.2.1.eval i).mono_measure (hres j (m + j + 1) (by omega)))
      hincg
    refine hlim (fun x => G x i) ?_
    filter_upwards [hae] with x ⟨l, hl⟩
    have h1 : Tendsto (fun m => g m x i) atTop (𝓝 l) :=
      (Filter.tendsto_add_atTop_iff_nat (j + 1)).1 (by simpa only [add_assoc] using hl)
    have h2 : Tendsto (fun m => g m x i) atTop (𝓝 (G x i)) := by
      rw [hG]; exact tendsto_nhds_limUnder ⟨l, h1⟩
    have h3 := (Filter.tendsto_add_atTop_iff_nat (j + 1)).2 h2
    simpa only [add_assoc] using h3
  refine ⟨u, G, fun R hR => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / r₀) (one_lt_two : (1 : ℝ) < 2)
    have hRj : R ≤ 2 ^ j * r₀ := by rw [div_lt_iff₀ hr₀] at hj; linarith
    have hsubR : ball (0 : Vec (n + 1)) R ∩ halfSpace e ⊆ ball 0 (2 ^ j * r₀) ∩ halfSpace e :=
      inter_subset_inter_left _ (ball_zero_subset_ball_zero hRj)
    have hresR : volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e) ≤
        volume.restrict (ball 0 (2 ^ j * r₀) ∩ halfSpace e) := Measure.restrict_mono hsubR le_rfl
    have huR : MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
      (hval j).1.mono_measure hresR
    have hGR : ∀ k, MemLp (fun x => G x k) 2
        (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) := fun k =>
      (hgrad j k).1.mono_measure hresR
    have hsubn : ∀ m, ball (0 : Vec (n + 1)) R ⊆ ball 0 (2 ^ (m + j + 1) * r₀) := fun m =>
      (ball_zero_subset_ball_zero hRj).trans (hsubB _ _ (by omega))
    have hsubnE : ∀ m, ball (0 : Vec (n + 1)) R ∩ halfSpace e ⊆
        ball 0 (2 ^ (m + j + 1) * r₀) ∩ halfSpace e := fun m =>
      inter_subset_inter_left _ (hsubn m)
    have hvR : ∀ m, MemLp (v (m + j + 1)) 2
        (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) := fun m =>
      (hv _).1.1.mono_measure (Measure.restrict_mono (hsubnE m) le_rfl)
    have hgR : ∀ m k, MemLp (fun x => g (m + j + 1) x k) 2
        (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) := fun m k =>
      ((hv _).1.2.1.eval k).mono_measure (Measure.restrict_mono (hsubnE m) le_rfl)
    have hvlim : Tendsto (fun m => eLpNorm (fun x => v (m + j + 1) x - u x) 2
        (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e))) atTop (𝓝 0) := by
      have h := (Filter.tendsto_add_atTop_iff_nat 1).2 (hval j).2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun m => ?_
      rw [show m + 1 + j = m + j + 1 by omega]
      exact eLpNorm_mono_measure _ hresR
    have hglim : ∀ k, Tendsto (fun m => eLpNorm (fun x => g (m + j + 1) x k - G x k) 2
        (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e))) atTop (𝓝 0) := fun k =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgrad j k).2
        (fun _ => zero_le) fun m => eLpNorm_mono_measure _ hresR
    have hEt := volume_halfBall_ne_top e R
    refine ⟨⟨huR, memLp_pi_iff.2 hGR, hasWeakGradient_of_tendsto hEt
      (fun m => (hv (m + j + 1)).1.2.2.mono (hsubnE m)) hvR huR hgR hGR hvlim hglim⟩,
      hasWeakDivergence_of_tendsto hΛ0 a hEt (fun m => (hv (m + j + 1)).2.1.mono' (hsubnE m))
        hgR hGR hglim, ?_⟩
    -- the trace: the zero extensions converge in `L²(B_R)`
    have hBt : volume (ball (0 : Vec (n + 1)) R) ≠ ⊤ := volume_ball_ne_top' 0 R
    refine hasWeakGradient_of_tendsto hBt
      (f := fun m => (halfSpace e).indicator fun x => v (m + j + 1) x - q x)
      (g := fun m => (halfSpace e).indicator fun x => g (m + j + 1) x - gq x)
      (fun m => (hv (m + j + 1)).2.2.mono (hsubn m))
      (fun m => memLp_zeroExt (fun x hx => indicator_of_mem hx _)
        (fun x hx => indicator_of_notMem hx _) ((hvR m).sub (hq R).1))
      (memLp_zeroExt (fun x hx => indicator_of_mem hx _) (fun x hx => indicator_of_notMem hx _)
        (huR.sub (hq R).1))
      (fun m k => memLp_zeroExt (fun x hx => by rw [indicator_of_mem hx]; rfl)
        (fun x hx => by rw [indicator_of_notMem hx]; rfl) ((hgR m k).sub ((hq R).2.eval k)))
      (fun k => memLp_zeroExt (fun x hx => by rw [indicator_of_mem hx]; rfl)
        (fun x hx => by rw [indicator_of_notMem hx]; rfl) ((hGR k).sub ((hq R).2.eval k)))
      ?_ fun k => ?_
    · refine hvlim.congr fun m => (eLpNorm_zeroExt (fun x hx => ?_) (fun x hx => ?_)).symm
      · simp only [indicator_of_mem hx]; ring
      · simp only [indicator_of_notMem hx, sub_zero]
    · refine (hglim k).congr fun m => (eLpNorm_zeroExt (fun x hx => ?_) (fun x hx => ?_)).symm
      · simp only [indicator_of_mem hx, Pi.sub_apply]; ring
      · simp only [indicator_of_notMem hx, Pi.zero_apply, sub_zero]
  · have hV := measureReal_halfBall_dir_pos he (hρ j)
    have hconv : ∀ m, scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
        (fun x => v (m + j) x - u x) =
        (eLpNorm (v (m + j) - u) 2 (volume.restrict (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩
          halfSpace e))).toReal /
          Real.sqrt (volume.real (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩ halfSpace e)) :=
      fun m => by
        rw [show v (m + j) - u = fun x => v (m + j) x - u x from rfl,
          eLpNorm_eq_ofReal_sqrt_mul_scalarRms (f := fun x => v (m + j) x - u x) hV
            (((hv (m + j)).1.1.mono_measure (hres j (m + j) (by omega))).sub (hval j).1),
          ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (scalarRms_nonneg _ _))]
        field_simp
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hval j).2).div_const
      (Real.sqrt (volume.real (ball (0 : Vec (n + 1)) (2 ^ j * r₀) ∩ halfSpace e)))
    rw [ENNReal.toReal_zero, zero_div] at h
    refine (Filter.tendsto_add_atTop_iff_nat j).1 ?_
    exact h.congr fun m => (hconv m).symm

/-- `solution_limit_halfSpace` for solutions with the trace `q` (`IsSolutionHalfBall`, with
`gq = ∇q`). -/
theorem solution_limit_isSolutionHalfBall {n : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (a : CoefficientField (n + 1) Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1) {r₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hε0 : 0 ≤ ε) (hε1 : ε < 1) {q : Vec (n + 1) → ℝ}
    (hq : ∀ R : ℝ, MemLp q 2 (volume.restrict (ball 0 R ∩ halfSpace e)) ∧
      MemLp (gradient q) 2 (volume.restrict (ball 0 R ∩ halfSpace e)))
    (v : ℕ → Vec (n + 1) → ℝ) (hv : ∀ m, IsSolutionHalfBall a e (2 ^ m * r₀) q (v m))
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hinc : ∀ j m, j ≤ m → scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
      (fun x => v (m + 1) x - v m x) ≤ B j * ε ^ (m - j)) :
    ∃ u : Vec (n + 1) → ℝ, (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R q u) ∧
      ∀ j, Tendsto (fun m => scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e)
        (fun x => v m x - u x)) atTop (𝓝 0) := by
  choose g hg using hv
  obtain ⟨u, G, hu, hlim⟩ := solution_limit_halfSpace hΛ a he hr₀ hε0 hε1 hq v g hg B hB hinc
  exact ⟨u, fun R hR => ⟨G, hu R hR⟩, hlim⟩

end HalfSpace346

end QSH
