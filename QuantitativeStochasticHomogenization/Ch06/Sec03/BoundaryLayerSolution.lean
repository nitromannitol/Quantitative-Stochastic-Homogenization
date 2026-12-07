import QuantitativeStochasticHomogenization.Ch11.Sec05.DirichletExistence
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch04.Sec03.MatrixPerturbation

/-!
# Existence of the boundary layer solution

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the function `v^ε` of (6.40) in the proof of Theorem 6.11: the solution of
`-∇·(a(·/ε) ∇v^ε) = 0` in `U` with `v^ε - G ∈ H¹₀(U)`, where `G = w^ε - u` is a given function of
`H¹(U)`.

* `exists_boundaryLayerSolution`: for a coefficient field `a`, `ε > 0`, a bounded open set `U` and
  `G ∈ H¹(U)` with weak gradient `DG`, there are `v` and `gv` with `v - G ∈ H¹₀(U)` and weak
  gradient `gv - DG`, `v ∈ H¹(U)` with weak gradient `gv`, and `∇·(a(·/ε) gv) = 0` weakly in `U`.

The proof applies the existence theorem of Chapter 11 (Proposition 11.14, the direct method) to the
quadratic Lagrangian `L(p, x) = ½ p·a(x/ε)p`, which satisfies (11.8), (11.10) and (11.11) with
`K = 0`. A coefficient field of the library is only locally integrable, so the Lagrangian is built
from a measurable representative of `x ↦ a(x/ε)` that is symmetric and elliptic at every point and
equals `a(x/ε)` almost everywhere; the weak equation does not see the difference. Neither
`volume U ≠ 0` nor `d ≠ 0` is used: boundedness and openness of `U` suffice.
-/

open MeasureTheory

noncomputable section

namespace QSH

section QuadraticLagrangian

variable {d : ℕ} {Λ : ℝ}

/-- The gradient of the quadratic form `q ↦ ½ q·Mq` of a symmetric matrix `M` is `Mq`. -/
private theorem gradient_quadraticForm {M : Mat d} (hM : M.transpose = M) (p : Vec d) :
    gradient (fun q : Vec d => (1 / 2 : ℝ) * dot q (M.mulVec q)) p = M.mulVec p := by
  have hMs : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hM j) i
    simpa [Matrix.transpose_apply] using this
  have hf : (fun q : Vec d => (1 / 2 : ℝ) * dot q (M.mulVec q)) =
      fun q => ∑ i, ∑ j, (1 / 2 * M i j) * (q i * q j) := by
    funext q
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hproj : ∀ i : Fin d, HasFDerivAt (fun q : Vec d => q i)
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) p := fun i => hasFDerivAt_apply i p
  have hd := fun i j : Fin d => ((hproj i).mul (hproj j)).const_mul (1 / 2 * M i j)
  have hsum : HasFDerivAt (fun q : Vec d => ∑ i, ∑ j, (1 / 2 * M i j) * (q i * q j)) _ p :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hd i j
  funext k
  simp only [gradient, coordinateDerivative, hf, hsum.fderiv]
  simp [unitVector, Pi.single_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have h1 : ∑ x, 2⁻¹ * M x k * p x = ∑ x, 2⁻¹ * M k x * p x :=
    Finset.sum_congr rfl fun x _ => by rw [hMs x k]
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The midpoint identity for a quadratic form, (11.10) with equality. -/
private theorem quadraticForm_midpoint (M : Mat d) (p₁ p₂ : Vec d) :
    (1 / 2 : ℝ) * dot p₁ (M.mulVec p₁) + (1 / 2 : ℝ) * dot p₂ (M.mulVec p₂) -
      2 * ((1 / 2 : ℝ) * dot ((1 / 2 : ℝ) • (p₁ + p₂)) (M.mulVec ((1 / 2 : ℝ) • (p₁ + p₂)))) =
    (1 / 4 : ℝ) * dot (p₁ - p₂) (M.mulVec (p₁ - p₂)) := by
  have e : ∀ x y : Vec d, dot x y = dotProduct x y := fun _ _ => rfl
  simp only [e, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, smul_dotProduct,
    dotProduct_smul, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul]
  ring

/-- A locally integrable matrix field that is symmetric and elliptic at every point has a
measurable representative with the same properties. -/
private theorem exists_measurable_representative {b : Vec d → Mat d}
    (hb : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume) (hΛ : 1 ≤ Λ)
    (hsymm : ∀ x, (b x).transpose = b x)
    (hell : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((b x).mulVec ξ) ∧
      dot ξ ((b x).mulVec ξ) ≤ Λ * euclideanSq ξ) :
    ∃ c : Vec d → Mat d, (∀ i j, Measurable fun x => c x i j) ∧ (∀ x, (c x).transpose = c x) ∧
      (∀ x ξ, euclideanSq ξ ≤ dot ξ ((c x).mulVec ξ) ∧
        dot ξ ((c x).mulVec ξ) ≤ Λ * euclideanSq ξ) ∧ ∀ᵐ x, c x = b x := by
  classical
  have hae : ∀ᵐ x, ∀ i j, (hb i j).mk _ x = b x i j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact (hb i j).ae_eq_mk.mono fun x hx => hx.symm
  set N : Set (Vec d) := toMeasurable volume {x | ¬ ∀ i j, (hb i j).mk _ x = b x i j} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hae
  let c : Vec d → Mat d := fun x =>
    Matrix.of fun i j => if x ∈ N then (1 : Mat d) i j else (hb i j).mk _ x
  have hcN : ∀ x ∈ N, c x = 1 := fun x hx => by
    ext i j
    simp [c, hx]
  have hcb : ∀ x ∉ N, c x = b x := fun x hx => by
    have h : ∀ i j, (hb i j).mk _ x = b x i j := by
      by_contra h
      exact hx (subset_toMeasurable _ _ h)
    ext i j
    simp [c, hx, h i j]
  refine ⟨c, fun i j => ?_, fun x => ?_, fun x ξ => ?_, ?_⟩
  · show Measurable fun x => if x ∈ N then (1 : Mat d) i j else (hb i j).mk _ x
    exact Measurable.ite hNm measurable_const (hb i j).stronglyMeasurable_mk.measurable
  · by_cases hx : x ∈ N
    · rw [hcN x hx]
      exact Matrix.transpose_one
    · rw [hcb x hx]
      exact hsymm x
  · by_cases hx : x ∈ N
    · rw [hcN x hx, Matrix.one_mulVec]
      have h : dot ξ ξ = euclideanSq ξ := rfl
      rw [h]
      exact ⟨le_rfl, by nlinarith [mul_nonneg (sub_nonneg.2 hΛ) (euclideanSq_nonneg ξ)]⟩
    · rw [hcb x hx]
      exact hell x ξ
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact hcb x hx

/-- The quadratic Lagrangian `L(p, x) = ½ p·c(x)p` of a measurable field `c` of symmetric
matrices with `|ξ|² ≤ ξ·c ξ ≤ Λ|ξ|²`: it belongs to the set `Ω` of Chapter 11 with `K = 0`. -/
private def quadraticLagrangian (hΛ : 0 ≤ Λ) (c : Vec d → Mat d)
    (hmeas : ∀ i j, Measurable fun x => c x i j) (hsymm : ∀ x, (c x).transpose = c x)
    (hell : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((c x).mulVec ξ) ∧
      dot ξ ((c x).mulVec ξ) ≤ Λ * euclideanSq ξ) : Lagrangian d Λ 0 where
  toFun p x := (1 / 2 : ℝ) * dot p ((c x).mulVec p)
  measurable := by
    have hcij : ∀ i j, Measurable fun z : Vec d × Vec d => c z.2 i j := fun i j =>
      (hmeas i j).comp measurable_snd
    simp only [Function.uncurry_def, dot, Matrix.mulVec, dotProduct]
    exact Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst).mul (Finset.measurable_sum _ fun j _ =>
        (hcij i j).mul ((measurable_pi_apply j).comp measurable_fst))) _
  flux_le p := Filter.Eventually.of_forall fun x => by
    show euclideanNorm (gradient (fun q : Vec d => (1 / 2 : ℝ) * dot q ((c x).mulVec q)) p) ≤
      0 + Λ * euclideanNorm p
    rw [gradient_quadraticForm (hsymm x) p, zero_add]
    refine euclideanNorm_mulVec_le_of_abs_dot_le (hsymm x) hΛ (fun u => ?_) p
    rw [abs_of_nonneg ((euclideanSq_nonneg u).trans (hell x u).1)]
    exact (hell x u).2
  quarter_le_midpoint p₁ p₂ x := by
    show (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤ (1 / 2 : ℝ) * dot p₁ ((c x).mulVec p₁) +
      (1 / 2 : ℝ) * dot p₂ ((c x).mulVec p₂) - 2 * ((1 / 2 : ℝ) *
        dot ((1 / 2 : ℝ) • (p₁ + p₂)) ((c x).mulVec ((1 / 2 : ℝ) • (p₁ + p₂))))
    rw [quadraticForm_midpoint]
    linarith [(hell x (p₁ - p₂)).1]
  midpoint_le p₁ p₂ x := by
    show (1 / 2 : ℝ) * dot p₁ ((c x).mulVec p₁) +
      (1 / 2 : ℝ) * dot p₂ ((c x).mulVec p₂) - 2 * ((1 / 2 : ℝ) *
        dot ((1 / 2 : ℝ) • (p₁ + p₂)) ((c x).mulVec ((1 / 2 : ℝ) • (p₁ + p₂)))) ≤
      Λ / 4 * euclideanSq (p₁ - p₂)
    rw [quadraticForm_midpoint]
    linarith [(hell x (p₁ - p₂)).2]
  growth_lower p x := by
    show (1 / 2 : ℝ) * euclideanSq p - 0 * euclideanNorm p ≤
      (1 / 2 : ℝ) * dot p ((c x).mulVec p)
    linarith [(hell x p).1]
  growth_upper p x := by
    show (1 / 2 : ℝ) * dot p ((c x).mulVec p) ≤
      Λ / 2 * euclideanSq p + 0 * euclideanNorm p
    linarith [(hell x p).2]

/-- The flux of the quadratic Lagrangian is `p ↦ c(x)p`. -/
private theorem flux_quadraticLagrangian (hΛ : 0 ≤ Λ) (c : Vec d → Mat d)
    (hmeas : ∀ i j, Measurable fun x => c x i j) (hsymm : ∀ x, (c x).transpose = c x)
    (hell : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((c x).mulVec ξ) ∧
      dot ξ ((c x).mulVec ξ) ≤ Λ * euclideanSq ξ) (p x : Vec d) :
    (quadraticLagrangian hΛ c hmeas hsymm hell).flux p x = (c x).mulVec p :=
  gradient_quadraticForm (hsymm x) p

end QuadraticLagrangian

/-- **Existence of the boundary layer solution** (the function `v^ε` of (6.40) in the proof of
Theorem 6.11). For a coefficient field `a`, `ε > 0`, a bounded open set `U` and `G ∈ H¹(U)` with
weak gradient `DG`, there are `v` and `gv` such that `v - G ∈ H¹₀(U)` with weak gradient
`gv - DG` (so `v ∈ H¹(U)` has weak gradient `gv` and `v = G` on `∂U`), and
`-∇·(a(·/ε) gv) = 0` weakly in `U`. -/
theorem exists_boundaryLayerSolution {d : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {G : Vec d → ℝ} {DG : Vec d → Vec d} (hG : H1 U G DG) :
    ∃ (v : Vec d → ℝ) (gv : Vec d → Vec d),
      H01 U (fun x => v x - G x) (fun x => gv x - DG x) ∧ H1 U v gv ∧
        HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) := by
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d))
    (inv_ne_zero hε.ne')
  obtain ⟨c, hcm, hcs, hce, hcb⟩ := exists_measurable_representative
    (b := fun x => a (ε⁻¹ • x))
    (fun i j => (a.locally_integrable i j).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    hΛ (fun x => a.symmetric _) (fun x ξ => a.elliptic _ ξ)
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨v, gv, hH, hsol⟩ :=
    (quadraticLagrangian hΛ0 c hcm hcs hce).exists_dirichlet_solution hUb hG
  refine ⟨v, gv, hH, ?_, ?_⟩
  · simpa using hH.h1.add hG
  · refine hsol.2.congr_ae_restrict hUo ?_
    filter_upwards [ae_restrict_of_ae hcb] with x hx
    rw [flux_quadraticLagrangian hΛ0 c hcm hcs hce, hx]

end QSH
