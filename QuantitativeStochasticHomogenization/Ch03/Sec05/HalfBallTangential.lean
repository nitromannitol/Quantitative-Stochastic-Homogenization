import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallZeroData
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.AppC.VitaliCovering
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Lemma 3.30, second step: tangential derivatives

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30: after rotation `e = e_i`, and
"for every `m ∈ ℕ`, each component of `u_m := (∇')^m u` solves the same equation as `u` and
`u_m = 0` on `E⁰_R`", `∇'` the gradient in the variables other than `x_i`.

`HalfBallZeroSolution A i R u g` collects the hypotheses of (3.121) for the constant matrix `A`
on `E_R = B_R ∩ {x_i > 0}`: `u, g ∈ L²(E_R)`, `∇u = g` and `-∇·(A∇u) = 0` weakly in `E_R`, and
`u = 0` on `E⁰_R` in the form of the statement: the zero extensions `1_{x_i > 0} u`,
`1_{x_i > 0} g` form a weak (function, gradient) pair in `B_R`.

* `integral_halfBall_mul_coordinateDerivative_tangential`: for `k ≠ i`, a weak derivative `∂_k`
  in `E_ρ` integrates by parts against every test function of the full ball `B_ρ` (the test need
  not vanish on the flat part; truncation by `η(n x_i)` commutes with `∂_k`).
* `HalfBallZeroSolution.tangential`: for `k ≠ i`, `∂_k u` (the `k`-th component of `g`) is again
  a `HalfBallZeroSolution` on `E_{R/2}`. The weak derivatives `∂_k ∂_j u ∈ L²(E_{R/2})` come from
  the difference quotients of `AppB/HalfBallH2`
  (`exists_hasWeakPartialDerivative_halfBall_tangential`); the equation and the zero data of
  `∂_k u` are the ones of `u` tested with `∂_k φ`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The hypotheses of (3.121) on `E_R = B_R ∩ {x_i > 0}` for a constant matrix `A`, with
`u = 0` on the flat part `E⁰_R` in zero-extension form. -/
def HalfBallZeroSolution (A : Mat d) (i : Fin d) (R : ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d) :
    Prop :=
  MemLp u 2 (volume.restrict (ball 0 R ∩ {x | 0 < x i})) ∧
  (∀ j, MemLp (fun x => g x j) 2 (volume.restrict (ball 0 R ∩ {x | 0 < x i}))) ∧
  HasWeakGradient (ball 0 R ∩ {x | 0 < x i}) u g ∧
  HasWeakDivergence (ball 0 R ∩ {x | 0 < x i}) (fun x => A.mulVec (g x)) (fun _ => 0) ∧
  HasWeakGradient (ball 0 R) ({x | 0 < x i}.indicator u) ({x | 0 < x i}.indicator g)

/-- `x · e_i = x_i`. -/
theorem dot_unitVector_right_apply (x : Vec d) (i : Fin d) : dot x (unitVector i) = x i := by
  simp [dot, unitVector, Pi.single_apply]

theorem halfSpace_unitVector (i : Fin d) :
    {x : Vec d | 0 < dot x (unitVector i)} = {x | 0 < x i} := by
  ext x; simp only [mem_ofPred_eq, dot_unitVector_right_apply]

theorem measurableSet_halfSpace (i : Fin d) : MeasurableSet {x : Vec d | 0 < x i} :=
  measurableSet_lt measurable_const (measurable_pi_apply i)

theorem isOpen_halfBall (R : ℝ) (i : Fin d) : IsOpen (ball (0 : Vec d) R ∩ {x | 0 < x i}) :=
  (isOpen_ball_vitali 0 R).inter (isOpen_lt continuous_const (continuous_apply i))

theorem measurableSet_halfBall (R : ℝ) (i : Fin d) :
    MeasurableSet (ball (0 : Vec d) R ∩ {x | 0 < x i}) :=
  (isOpen_halfBall R i).measurableSet

theorem volume_halfBall_lt_top {R : ℝ} (hR : 0 < R) (i : Fin d) :
    volume (ball (0 : Vec d) R ∩ {x | 0 < x i}) < ⊤ :=
  (measure_mono inter_subset_left).trans_lt (isBounded_ball_of_pos 0 hR).measure_lt_top

/-- The integral of `f ψ` over a set containing the support of `ψ` is the integral over the
space. -/
private theorem setIntegral_mul_of_tsupport_subset {U : Set (Vec d)} (f : Vec d → ℝ)
    {ψ : Vec d → ℝ} (hψ : tsupport ψ ⊆ U) :
    (∫ x in U, f x * ψ x) = ∫ x, f x * ψ x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ h), mul_zero]

/-- A bounded continuous function times an integrable one is integrable. -/
private theorem integrableOn_mul_test {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : IntegrableOn f U) {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    IntegrableOn (fun x => f x * ψ x) U := by
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ
  exact hf.mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)

/-- The truncation `η(n x_i)` with `η = smoothTransition (· - 1)`. -/
private def halfSpaceTruncation (i : Fin d) (n : ℕ) (x : Vec d) : ℝ :=
  Real.smoothTransition ((n + 1 : ℝ) * x i - 1)

private theorem contDiff_halfSpaceTruncation (i : Fin d) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (halfSpaceTruncation (d := d) i n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ i)).sub contDiff_const)

private theorem tsupport_halfSpaceTruncation_subset (i : Fin d) (n : ℕ) :
    tsupport (halfSpaceTruncation (d := d) i n) ⊆ {x | 1 / ((n : ℝ) + 1) ≤ x i} := by
  refine closure_minimal (fun x hx => ?_)
    (isClosed_le continuous_const (continuous_apply i))
  have hpos : 0 < (n + 1 : ℝ) * x i - 1 := by
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
  have hn : (0 : ℝ) < n + 1 := by positivity
  change 1 / ((n : ℝ) + 1) ≤ x i
  rw [div_le_iff₀ hn]
  linarith

private theorem coordinateDerivative_halfSpaceTruncation {i k : Fin d} (hki : k ≠ i)
    (n : ℕ) (x : Vec d) : coordinateDerivative k (halfSpaceTruncation (d := d) i n) x = 0 := by
  have hl : HasFDerivAt (fun y : Vec d => (n + 1 : ℝ) * y i - 1)
      ((n + 1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
      (x := x)).const_mul (n + 1 : ℝ)
    simpa using this.sub_const 1
  have h := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    ((n + 1 : ℝ) * x i - 1) |>.hasFDerivAt.comp x hl
  rw [coordinateDerivative, show halfSpaceTruncation (d := d) i n =
    Real.smoothTransition ∘ fun y : Vec d => (n + 1 : ℝ) * y i - 1 from rfl, h.fderiv]
  simp [unitVector, hki]

private theorem tendsto_halfSpaceTruncation {i : Fin d} {x : Vec d} (hx : 0 < x i) :
    Tendsto (fun n : ℕ => halfSpaceTruncation (d := d) i n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x i)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (Real.smoothTransition.one_of_one_le ?_).symm
  have : 2 / x i < n + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_lt_iff₀ hx] at this
  linarith

/-- **Tangential integration by parts on the half ball.** For `k ≠ i`, if `∂_k f = G` weakly in
`E_ρ = B_ρ ∩ {x_i > 0}`, then `∫_{E_ρ} f ∂_k φ = -∫_{E_ρ} G φ` for every test function `φ` of the
full ball `B_ρ`. -/
theorem integral_halfBall_mul_coordinateDerivative_tangential {i k : Fin d} (hki : k ≠ i)
    {ρ : ℝ} {f G : Vec d → ℝ} (hf : IntegrableOn f (ball 0 ρ ∩ {x | 0 < x i}))
    (hG : IntegrableOn G (ball 0 ρ ∩ {x | 0 < x i}))
    (h : HasWeakPartialDerivative (ball 0 ρ ∩ {x | 0 < x i}) k f G)
    {φ : Vec d → ℝ} (hφ : IsSpatialTest (ball 0 ρ) φ) :
    (∫ x in ball 0 ρ ∩ {x | 0 < x i}, f x * coordinateDerivative k φ x) =
      -∫ x in ball 0 ρ ∩ {x | 0 < x i}, G x * φ x := by
  set E := ball (0 : Vec d) ρ ∩ {x | 0 < x i} with hE
  set θ := halfSpaceTruncation (d := d) i with hθ
  have hθs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (θ n) := contDiff_halfSpaceTruncation i
  -- the truncated tests
  have htest : ∀ n, IsSpatialTest E (fun x => θ n x * φ x) := by
    intro n
    refine ⟨(hθs n).mul hφ.1, hφ.2.1.mul_left, ?_⟩
    intro x hx
    have hx' := tsupport_mul_subset_left (f := θ n) (g := φ) hx
    have hx'' := tsupport_mul_subset_right (f := θ n) (g := φ) hx
    have h1 := tsupport_halfSpaceTruncation_subset i n hx'
    refine ⟨hφ.2.2 hx'', ?_⟩
    change 0 < x i
    exact lt_of_lt_of_le (by positivity) h1
  have hderiv : ∀ n x, coordinateDerivative k (fun y => θ n y * φ y) x =
      θ n x * coordinateDerivative k φ x := by
    intro n x
    have hθd : DifferentiableAt ℝ (θ n) x := ((hθs n).differentiable (by simp)) x
    have hφd : DifferentiableAt ℝ φ x := (hφ.1.differentiable (by simp)) x
    have := coordinateDerivative_halfSpaceTruncation (d := d) hki n x
    simp only [coordinateDerivative] at this ⊢
    rw [fderiv_fun_mul hθd hφd]
    simp [hθ, this]
  have heq : ∀ n, (∫ x in E, θ n x * (f x * coordinateDerivative k φ x)) =
      -∫ x in E, θ n x * (G x * φ x) := by
    intro n
    have := h.2.2 _ (htest n)
    simp only [hderiv] at this
    convert this using 2
    · funext x; ring
    · congr 1; funext x; ring
  -- dominated convergence on both sides
  have hdc : ∀ {F : Vec d → ℝ}, IntegrableOn F E →
      Tendsto (fun n => ∫ x in E, θ n x * F x) atTop (𝓝 (∫ x in E, F x)) := by
    intro F hF
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => ((hθs n).continuous.aestronglyMeasurable).mul hF.aestronglyMeasurable)
      hF.norm (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      change |Real.smoothTransition _| ≤ 1
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · filter_upwards [ae_restrict_mem (measurableSet_halfBall ρ i)] with x hx
      simpa using (tendsto_halfSpaceTruncation (d := d) hx.2).mul_const (F x)
  have h1 := hdc (integrableOn_mul_test hf
    (continuous_coordinateDerivative (hφ.1.of_le (by simp)) k) (hφ.2.1.fderiv_apply ℝ _))
  have h2 := (hdc (integrableOn_mul_test hG hφ.1.continuous hφ.2.1)).neg
  exact tendsto_nhds_unique (h1.congr fun n => heq n) h2

/-- `∫_E (A v)·∇φ = Σ_{l,m} A_{lm} ∫_E v_m ∂_l φ`. -/
private theorem integral_dot_mulVec_gradient (A : Mat d) {U : Set (Vec d)} {v : Vec d → Vec d}
    (hv : ∀ m, IntegrableOn (fun x => v x m) U) {φ : Vec d → ℝ}
    (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x in U, dot (A.mulVec (v x)) (gradient φ x)) =
      ∑ l, ∑ m, A l m * ∫ x in U, v x m * coordinateDerivative l φ x := by
  have hI : ∀ l m, IntegrableOn (fun x => v x m * coordinateDerivative l φ x) U := fun l m =>
    integrableOn_mul_test (hv m) (continuous_coordinateDerivative (hφs.of_le (by simp)) l)
      (hφc.fderiv_apply ℝ _)
  calc (∫ x in U, dot (A.mulVec (v x)) (gradient φ x))
      = ∫ x in U, ∑ l, ∑ m, A l m * (v x m * coordinateDerivative l φ x) := by
        congr 1; funext x
        simp only [dot, Matrix.mulVec, dotProduct, gradient, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ l, ∑ m, A l m * ∫ x in U, v x m * coordinateDerivative l φ x := by
        have h1 : ∀ l, Integrable (fun x => ∑ m, A l m * (v x m * coordinateDerivative l φ x))
            (volume.restrict U) := fun l =>
          integrable_finsetSum _ fun m _ => (hI l m).const_mul (A l m)
        rw [integral_finsetSum _ fun l _ => h1 l]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h2 : ∀ m, Integrable (fun x => A l m * (v x m * coordinateDerivative l φ x))
            (volume.restrict U) := fun m => (hI l m).const_mul (A l m)
        rw [integral_finsetSum _ fun m _ => h2 m]
        exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

private theorem indicator_apply_apply (s : Set (Vec d)) (g : Vec d → Vec d) (x : Vec d)
    (j : Fin d) : s.indicator g x j = s.indicator (fun y => g y j) x := by
  by_cases hx : x ∈ s <;> simp [hx]

private theorem setIntegral_indicator_mul {B : Set (Vec d)} (i : Fin d) (f ψ : Vec d → ℝ) :
    (∫ x in B, {x : Vec d | 0 < x i}.indicator f x * ψ x) =
      ∫ x in B ∩ {x | 0 < x i}, f x * ψ x := by
  simp_rw [← Set.indicator_mul_left]
  exact setIntegral_indicator (measurableSet_halfSpace i)

/-- The zero data in cutoff form on a smaller half ball `B_ρ(c) ∩ {x_i > 0} ⊆ E_R` (first step,
`h01_halfBall_cutoff_of_zeroExtension`, at the center `c`). -/
theorem HalfBallZeroSolution.h01_cutoff {A : Mat d} {i : Fin d} {R : ℝ} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : HalfBallZeroSolution A i R u g) {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hcB : ball c ρ ⊆ ball 0 R) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηB : tsupport η ⊆ ball c ρ) :
    H01 (ball c ρ ∩ {x | 0 < x i}) (fun x => η x * u x)
      (fun x => η x • g x + u x • gradient η x) := by
  obtain ⟨hu, hg, -, -, hext⟩ := h
  have hne : (unitVector i : Vec d) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [unitVector] at this
  have hsub : ball c ρ ∩ {x | 0 < x i} ⊆ ball 0 R ∩ {x | 0 < x i} := inter_subset_inter_left _ hcB
  have := h01_halfBall_cutoff_of_zeroExtension (c := c) hne hρ (u := u) (g := g)
    (by rw [halfSpace_unitVector]; exact hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    (by rw [halfSpace_unitVector]; exact fun j =>
      (hg j).mono_measure (Measure.restrict_mono hsub le_rfl))
    (by rw [halfSpace_unitVector]; exact hasWeakGradient_mono hcB hext) hη hηc hηB
  rwa [halfSpace_unitVector] at this

/-- **The tangential derivatives solve the same problem** (the proof of Lemma 3.30: "each
component of `u_m := (∇')^m u` solves the same equation as `u` and `u_m = 0` on `E⁰_R`"), one
derivative at a time: for `k ≠ i`, if the components `g_j` of `∇u` have weak derivatives
`∂_k g_j = G_j ∈ L²(E_{R'})` on a smaller half ball, then `∂_k u = g_k` is a
`HalfBallZeroSolution` on `E_{R'}` with gradient `G`: `∇∂_k u = ∂_k ∇u` by the symmetry of second
weak derivatives, the equation is the one of `u` tested with `∂_k φ`, and the zero data follow by
tangential integration by parts up to the flat part. -/
theorem HalfBallZeroSolution.of_tangentialDerivative {A : Mat d} {i k : Fin d} (hki : k ≠ i)
    {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d} (h : HalfBallZeroSolution A i R u g) {R' : ℝ}
    (hR' : 0 < R') (hR'R : R' ≤ R) {G : Vec d → Vec d}
    (hGL2 : ∀ j, MemLp (fun x => G x j) 2 (volume.restrict (ball 0 R' ∩ {x | 0 < x i})))
    (hGd : ∀ j, HasWeakPartialDerivative (ball 0 R' ∩ {x | 0 < x i}) k (fun x => g x j)
      (fun x => G x j)) :
    HalfBallZeroSolution A i R' (fun x => g x k) G := by
  obtain ⟨hu, hg, hgrad, hdiv, hext⟩ := h
  set E := ball (0 : Vec d) R ∩ {x | 0 < x i} with hEdef
  set E' := ball (0 : Vec d) R' ∩ {x | 0 < x i} with hE'def
  have hB'B : ball (0 : Vec d) R' ⊆ ball 0 R := fun x hx =>
    (show euclideanNorm (x - 0) < R from lt_of_lt_of_le hx hR'R)
  have hE'E : E' ⊆ E := inter_subset_inter_left _ hB'B
  have : IsFiniteMeasure (volume.restrict E') :=
    isFiniteMeasure_restrict.mpr (volume_halfBall_lt_top hR' i).ne
  have hint' : ∀ {f : Vec d → ℝ}, MemLp f 2 (volume.restrict E') → IntegrableOn f E' :=
    fun hf => hf.integrable one_le_two
  have hg' : ∀ j, MemLp (fun x => g x j) 2 (volume.restrict E') := fun j =>
    (hg j).mono_measure (Measure.restrict_mono hE'E le_rfl)
  refine ⟨hg' k, hGL2, ?_, ?_, ?_⟩
  · -- `∇ ∂_k u = (∂_k ∂_j u)_j`: the symmetry of the second weak derivatives
    intro j
    refine ⟨(hint' (hg' k)).locallyIntegrableOn, (hint' (hGL2 j)).locallyIntegrableOn,
      fun φ hφ => ?_⟩
    have hu' := hasWeakGradient_mono hE'E hgrad
    have h1 := (hu' k).2.2 _ (isSpatialTest_coordinateDerivative hφ j)
    have h2 := (hu' j).2.2 _ (isSpatialTest_coordinateDerivative hφ k)
    have h3 := (hGd j).2.2 φ hφ
    rw [coordinateDerivative_comm_of_contDiff hφ.1 k j] at h1
    beta_reduce at h1 h2 h3 ⊢
    linarith
  · -- the equation for `∂_k u`: the one of `u` tested with `∂_k φ`
    refine ⟨fun l => ?_, hdiv.2.1.mono_set hE'E, fun φ hφ => ?_⟩
    · have e : (fun x => (A.mulVec fun j => G x j) l) = fun x => ∑ m, A l m * G x m := by
        funext x; simp [Matrix.mulVec, dotProduct]
      rw [e]
      exact IntegrableOn.locallyIntegrableOn (s := E')
        (integrable_finsetSum _ fun m _ => (hint' (hGL2 m)).const_mul _)
    · rw [integral_dot_mulVec_gradient A (v := G) (fun m => hint' (hGL2 m))
        hφ.1 hφ.2.1]
      simp only [zero_mul, integral_zero, neg_zero]
      have hrep : ∀ l m, (∫ x in E', G x m * coordinateDerivative l φ x) =
          -∫ x in E', g x m * coordinateDerivative l (coordinateDerivative k φ) x := by
        intro l m
        have := (hGd m).2.2 _ (isSpatialTest_coordinateDerivative hφ l)
        rw [coordinateDerivative_comm_of_contDiff hφ.1 k l] at this
        beta_reduce at this ⊢
        linarith
      have hφk := isSpatialTest_coordinateDerivative hφ k
      have heqn := (hdiv.mono' hE'E).2.2 _ hφk
      rw [integral_dot_mulVec_gradient A (fun m => hint' (hg' m)) hφk.1 hφk.2.1] at heqn
      simp only [zero_mul, integral_zero, neg_zero] at heqn
      simp only [hrep, mul_neg, Finset.sum_neg_distrib, heqn, neg_zero]
  · -- the zero data of `∂_k u`: tangential integration by parts up to the flat part
    intro j
    have hloc : IntegrableOn (fun x => G x j) {x | 0 < x i} (volume.restrict (ball 0 R')) := by
      rw [IntegrableOn, Measure.restrict_restrict (measurableSet_halfSpace i), inter_comm]
      exact hint' (hGL2 j)
    refine ⟨?_, ?_, fun φ hφ => ?_⟩
    · have := ((hext k).2.1).mono_set hB'B
      simpa only [indicator_apply_apply] using this
    · have := IntegrableOn.locallyIntegrableOn (s := ball (0 : Vec d) R')
        (hloc.integrable_indicator (measurableSet_halfSpace i))
      simpa only [indicator_apply_apply] using this
    have hext' := hasWeakGradient_mono hB'B hext
    have e1 := (hext' k).2.2 _ (isSpatialTest_coordinateDerivative hφ j)
    have e2 := (hext' j).2.2 _ (isSpatialTest_coordinateDerivative hφ k)
    rw [coordinateDerivative_comm_of_contDiff hφ.1 k j] at e1
    have e4 := integral_halfBall_mul_coordinateDerivative_tangential hki (hint' (hg' j))
      (hint' (hGL2 j)) (hGd j) hφ
    simp only [indicator_apply_apply, setIntegral_indicator_mul] at e1 e2 ⊢
    beta_reduce at e1 e2 e4 ⊢
    linarith


/-- **The tangential second derivatives** on a half ball `B_ρ(c) ∩ {x_i > 0} ⊆ E_R` centered on
the flat part: for `k ≠ i` the weak derivatives `∂_k g_j ∈ L²` exist on `B_{ρ/2}(c) ∩ {x_i > 0}`,
from the tangential difference quotients (`exists_hasWeakPartialDerivative_halfBall_tangential`). -/
theorem HalfBallZeroSolution.exists_tangentialDerivative {A : Mat d} {Λ : ℝ}
    (hcoer : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hbdd : ∀ ξ : Vec d, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ)
    {i k : Fin d} (hki : k ≠ i) {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HalfBallZeroSolution A i R u g) {c : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hcB : ball c ρ ⊆ ball 0 R) :
    ∃ G : Vec d → Vec d,
      (∀ j, MemLp (fun x => G x j) 2 (volume.restrict (ball c (ρ / 2) ∩ {x | 0 < x i}))) ∧
      ∀ j, HasWeakPartialDerivative (ball c (ρ / 2) ∩ {x | 0 < x i}) k (fun x => g x j)
        (fun x => G x j) := by
  have hsub : ball c ρ ∩ {x | 0 < x i} ⊆ ball 0 R ∩ {x | 0 < x i} := inter_subset_inter_left _ hcB
  have hbc := fun η hη hηc hηB => h.h01_cutoff (η := η) hρ hcB hη hηc hηB
  obtain ⟨hu, hg, hgrad, hdiv, -⟩ := h
  have hH1 : H1 (ball c ρ ∩ {x | 0 < x i}) u g :=
    ⟨hu.mono_measure (Measure.restrict_mono hsub le_rfl),
      memLp_pi_iff.2 fun j => (hg j).mono_measure (Measure.restrict_mono hsub le_rfl),
      hasWeakGradient_mono hsub hgrad⟩
  have hdiv' : HasWeakDivergence (ball c ρ ∩ {x | 0 < x i})
      (fun x => Matrix.mulVec ((fun _ : Vec d => A) x) (g x))
      (fun x => -(fun _ : Vec d => (0 : ℝ)) x) := by
    have e : (fun x : Vec d => -(fun _ : Vec d => (0 : ℝ)) x) = fun _ => 0 := by
      funext x; simp
    rw [e]; exact hdiv.mono' hsub
  have hfor := fun j => exists_hasWeakPartialDerivative_halfBall_tangential (Λ := Λ) (L := 0)
    hki (z := c) hρ (B := fun _ => A) (fun x _ ξ => hcoer ξ) (fun x _ ξ => hbdd ξ)
    (fun x _ y _ ξ => by
      rw [sub_self, Matrix.zero_mulVec, zero_mul, zero_mul]
      exact le_of_eq (by simp [euclideanNorm, euclideanSq, dot]))
    hH1 hbc MemLp.zero' hdiv' j
  choose G hGL2 _ hGd using hfor
  exact ⟨fun x j => G j x, hGL2, hGd⟩

/-- The tangential step on `E_{R/2}`: for `k ≠ i`, `∂_k u = g_k` is a `HalfBallZeroSolution` on
`E_{R/2}`, the weak derivatives `∂_k ∂_j u ∈ L²(E_{R/2})` coming from the tangential difference
quotients (`exists_hasWeakPartialDerivative_halfBall_tangential`). -/
theorem HalfBallZeroSolution.tangential {A : Mat d} {Λ : ℝ}
    (hcoer : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hbdd : ∀ ξ : Vec d, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ)
    {i k : Fin d} (hki : k ≠ i) {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HalfBallZeroSolution A i R u g) :
    ∃ G : Vec d → Vec d, HalfBallZeroSolution A i (R / 2) (fun x => g x k) G := by
  obtain ⟨G, hGL2, hGd⟩ := h.exists_tangentialDerivative hcoer hbdd hki (c := 0) (ρ := R) hR
    subset_rfl
  exact ⟨G, h.of_tangentialDerivative hki (half_pos hR) (by linarith) hGL2 hGd⟩

end QSH
