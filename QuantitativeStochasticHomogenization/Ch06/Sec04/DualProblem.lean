import QuantitativeStochasticHomogenization.Ch11.Sec05.DirichletExistence
import QuantitativeStochasticHomogenization.Ch04.Sec03.MatrixPerturbation
import QuantitativeStochasticHomogenization.Ch10.Sec01.Proposition103

/-!
# The dual Dirichlet problem with an `L²` source

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 6.4, the dual problem used in the proof of Proposition 6.19: for a bounded set `U`, a
measurable symmetric matrix field `b` with `|ξ|² ≤ ξ·b(x)ξ` and `|b(x)ξ| ≤ Λ|ξ|`, and a source
`h ∈ L²(U)`, there is a function `ψ ∈ H¹₀(U)` with weak gradient `Dψ` solving
`-∇·(b∇ψ) = h` in `U`, that is `∫_U ∇φ·b∇ψ = ∫_U φ h` for every `φ ∈ H¹₀(U)`, and
`‖Dψ‖_{L²(U)}² ≤ C(U, d) ‖h‖²_{L²(U)}` with `C` independent of `Λ`, of `b` and of `h`.

* `IsSymmetricEllipticField Λ b`: the hypotheses on `b`. It holds for `x ↦ a(x/ε)` with `a` a
  `CoefficientField` (`IsSymmetricEllipticField.of_coefficientField`) and for a constant symmetric
  matrix with ellipticity `[1, Λ]` (`IsSymmetricEllipticField.of_const`).
* `H01_of_tendsto_L2`: `H¹₀(U)` is closed under limits in `L²(U)` of the function and of its weak
  gradient (a copy, as a public lemma, of the closedness step of the existence theorem of
  Chapter 11).
* `exists_H01_minimizer_source`: the energy `½∫_U ∇w·b∇w - ∫_U w h` has a minimizer over `H¹₀(U)`.
  The direct method: a minimizing sequence is Cauchy for the gradients by the parallelogram
  identity, and Cauchy for the functions by the Poincaré inequality of `H¹₀(U)`.
* `exists_dual_dirichlet_solution`: the solution, its weak equation (and the form
  `HasWeakDivergence U (b∇ψ) (-h)`) and the energy bound.
* `exists_dual_dirichlet_solution_coefficientField`, `exists_dual_dirichlet_solution_const`: the
  two instances.

The dimension is positive: for `d = 0` the space `ℝ^d` is a point, a constant is an element of
`H¹₀`, and the equation cannot hold for a nonzero source.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Closedness of `H¹₀(U)` -/

private theorem euclideanSq_add_le_double (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

/-- `H¹₀(U)` is closed under limits in `L²(U)` of the function and of its weak gradient: the
approximating tests are chosen along a diagonal. -/
theorem H01_of_tendsto_L2 {U : Set (Vec d)} (hU : volume U ≠ ⊤) {u : ℕ → Vec d → ℝ}
    {g : ℕ → Vec d → Vec d} (hH : ∀ n, H01 U (u n) (g n)) {u₀ : Vec d → ℝ} {g₀ : Vec d → Vec d}
    (hu₀ : MemLp u₀ 2 (volume.restrict U)) (hg₀ : MemLp g₀ 2 (volume.restrict U))
    (hu : Tendsto (fun n => ∫ x in U, (u n x - u₀ x) ^ 2) atTop (𝓝 0))
    (hg : Tendsto (fun n => ∫ x in U, euclideanSq (g n x - g₀ x)) atTop (𝓝 0)) :
    H01 U u₀ g₀ := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  choose v hv hvu hvg using fun n => (hH n).2.2.2
  have hex : ∀ n : ℕ, ∃ k, (∫ x in U, (v n k x - u n x) ^ 2) < 1 / ((n : ℝ) + 1) ∧
      ∫ x in U, euclideanSq (gradient (v n k) x - g n x) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (((hvu n).eventually (gt_mem_nhds hpos)).and
      ((hvg n).eventually (gt_mem_nhds hpos))).exists
  choose k hk1 hk2 using hex
  have hw2 : ∀ n, MemLp (v n (k n)) 2 (volume.restrict U) := fun n => (hv n (k n)).memLp_two _
  have hdw : ∀ n, MemLp (gradient (v n (k n))) 2 (volume.restrict U) := fun n =>
    (hv n (k n)).memLp_gradient _
  have h1n : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have wu : Tendsto (fun n => ∫ x in U, (v n (k n) x - u₀ x) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) +
        2 * ∫ x in U, (u n x - u₀ x) ^ 2) atTop (𝓝 0) := by
      simpa using (h1n.const_mul 2).add (hu.const_mul 2)
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hlim
    have j1 : Integrable (fun x => (v n (k n) x - u n x) ^ 2) (volume.restrict U) :=
      ((hw2 n).sub (hH n).1).integrable_sq
    have j2 : Integrable (fun x => (u n x - u₀ x) ^ 2) (volume.restrict U) :=
      ((hH n).1.sub hu₀).integrable_sq
    calc ∫ x in U, (v n (k n) x - u₀ x) ^ 2
        ≤ ∫ x in U, (2 * (v n (k n) x - u n x) ^ 2 + 2 * (u n x - u₀ x) ^ 2) :=
          integral_mono ((hw2 n).sub hu₀).integrable_sq ((j1.const_mul 2).add (j2.const_mul 2))
            fun x => by nlinarith [sq_nonneg (v n (k n) x - u n x - (u n x - u₀ x))]
      _ = 2 * (∫ x in U, (v n (k n) x - u n x) ^ 2) + 2 * ∫ x in U, (u n x - u₀ x) ^ 2 := by
          rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by linarith [hk1 n]
  have wg : Tendsto (fun n => ∫ x in U, euclideanSq (gradient (v n (k n)) x - g₀ x)) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) +
        2 * ∫ x in U, euclideanSq (g n x - g₀ x)) atTop (𝓝 0) := by
      simpa using (h1n.const_mul 2).add (hg.const_mul 2)
    refine squeeze_zero (fun n => integral_nonneg fun x => euclideanSq_nonneg _) (fun n => ?_)
      hlim
    have j1 : Integrable (fun x => euclideanSq (gradient (v n (k n)) x - g n x))
        (volume.restrict U) := integrable_euclideanSq_of_memLp ((hdw n).sub (hH n).2.1)
    have j2 : Integrable (fun x => euclideanSq (g n x - g₀ x)) (volume.restrict U) :=
      integrable_euclideanSq_of_memLp ((hH n).2.1.sub hg₀)
    calc ∫ x in U, euclideanSq (gradient (v n (k n)) x - g₀ x)
        ≤ ∫ x in U, (2 * euclideanSq (gradient (v n (k n)) x - g n x) +
            2 * euclideanSq (g n x - g₀ x)) :=
          integral_mono (integrable_euclideanSq_of_memLp ((hdw n).sub hg₀))
            ((j1.const_mul 2).add (j2.const_mul 2)) fun x => by
              have := euclideanSq_add_le_double (gradient (v n (k n)) x - g n x)
                (g n x - g₀ x)
              rwa [sub_add_sub_cancel] at this
      _ = 2 * (∫ x in U, euclideanSq (gradient (v n (k n)) x - g n x)) +
            2 * ∫ x in U, euclideanSq (g n x - g₀ x) := by
          rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by linarith [hk2 n]
  refine ⟨hu₀, hg₀, fun i => ⟨?_, ?_, fun φ hφ => ?_⟩, fun n => v n (k n),
    fun n => hv n (k n), wu, wg⟩
  · exact (show IntegrableOn u₀ U volume from hu₀.integrable one_le_two).locallyIntegrableOn
  · exact (show IntegrableOn (fun x => g₀ x i) U volume from
      (MemLp.eval hg₀ i).integrable one_le_two).locallyIntegrableOn
  · have hdφ : MemLp (fun x => coordinateDerivative i φ x) 2 (volume.restrict U) :=
      MemLp.eval (hφ.memLp_gradient (volume.restrict U)) i
    have t1 := tendsto_integral_mul_of_tendsto_integral_sq_sub hu₀ hdφ (fun n => (hH n).1) hu
    have hgi : Tendsto (fun n => ∫ x in U, (g n x i - g₀ x i) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hg
      exact integral_mono (MemLp.eval ((hH n).2.1.sub hg₀) i).integrable_sq
        (integrable_euclideanSq_of_memLp ((hH n).2.1.sub hg₀)) fun x =>
          sq_apply_le_euclideanSq (g n x - g₀ x) i
    have t2 := tendsto_integral_mul_of_tendsto_integral_sq_sub (MemLp.eval hg₀ i)
      (hφ.memLp_two _) (fun n => MemLp.eval (hH n).2.1 i) hgi
    have t3 := t1.congr fun n => ((hH n).2.2.1 i).2.2 φ hφ
    exact tendsto_nhds_unique t3 t2.neg

/-! ## The coefficient field and the pairing -/

/-- The hypotheses on the matrix field `b` of the dual problem: entries that are almost
everywhere strongly measurable, symmetry, `|ξ|² ≤ ξ·b(x)ξ` and `|b(x)ξ| ≤ Λ|ξ|`. -/
structure IsSymmetricEllipticField (Λ : ℝ) (b : Vec d → Mat d) : Prop where
  aestronglyMeasurable : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume
  symmetric : ∀ x, (b x).transpose = b x
  elliptic : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((b x).mulVec ξ) ∧
    euclideanNorm ((b x).mulVec ξ) ≤ Λ * euclideanNorm ξ

/-- A field that is symmetric with `|ξ|² ≤ ξ·b(x)ξ ≤ Λ|ξ|²` satisfies the hypotheses. -/
theorem IsSymmetricEllipticField.of_dot_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {b : Vec d → Mat d}
    (hmeas : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (hsymm : ∀ x, (b x).transpose = b x)
    (hell : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((b x).mulVec ξ) ∧
      dot ξ ((b x).mulVec ξ) ≤ Λ * euclideanSq ξ) : IsSymmetricEllipticField Λ b where
  aestronglyMeasurable := hmeas
  symmetric := hsymm
  elliptic x ξ := ⟨(hell x ξ).1, by
    refine euclideanNorm_mulVec_le_of_abs_dot_le (hsymm x) hΛ (fun u => ?_) ξ
    rw [abs_of_nonneg ((euclideanSq_nonneg u).trans (hell x u).1)]
    exact (hell x u).2⟩

/-- The rescaled field `x ↦ a(x/ε)` of a coefficient field satisfies the hypotheses. -/
theorem IsSymmetricEllipticField.of_coefficientField {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {ε : ℝ} (hε : 0 < ε) :
    IsSymmetricEllipticField Λ (fun x => a (ε⁻¹ • x)) := by
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d))
    (inv_ne_zero hε.ne')
  exact IsSymmetricEllipticField.of_dot_le (by linarith)
    (fun i j => (a.locally_integrable i j).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
    (fun x => a.symmetric _) (fun x ξ => a.elliptic _ ξ)

/-- A constant symmetric matrix with ellipticity `[1, Λ]` satisfies the hypotheses. -/
theorem IsSymmetricEllipticField.of_const {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat d}
    (hsymm : A.transpose = A)
    (hell : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) :
    IsSymmetricEllipticField Λ (fun _ => A) :=
  IsSymmetricEllipticField.of_dot_le (by linarith) (fun i j => aestronglyMeasurable_const)
    (fun _ => hsymm) (fun _ ξ => hell ξ)

/-- The flux `b G` of a field `G ∈ L²(U)` is in `L²(U)`. -/
theorem IsSymmetricEllipticField.memLp_mulVec {Λ : ℝ} {b : Vec d → Mat d}
    (hb : IsSymmetricEllipticField Λ b) {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (b x).mulVec (G x)) 2 (volume.restrict U) := by
  refine memLp_pi_iff.2 fun i => ?_
  have hmeas : AEStronglyMeasurable (fun x => (b x).mulVec (G x) i) (volume.restrict U) :=
    (aemeasurable_pi_iff.1 (aestronglyMeasurable_mulVec_of_entries
      (fun i j => (hb.aestronglyMeasurable i j).mono_measure Measure.restrict_le_self)
        hG.aestronglyMeasurable).aemeasurable i).aestronglyMeasurable
  have hg : MemLp (fun x => |Λ| * ∑ j, ‖G x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hG.eval j).norm).const_mul |Λ|
  refine hg.of_le hmeas (Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ |Λ| * ∑ j, ‖G x j‖ :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  have e1 := abs_coord_le_euclideanNorm ((b x).mulVec (G x)) i
  have e2 : euclideanNorm ((b x).mulVec (G x)) ≤ |Λ| * euclideanNorm (G x) :=
    (hb.elliptic x (G x)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (euclideanNorm_nonneg _))
  have e3 := euclideanNorm_le_sum_abs_apply (G x)
  simp only [Real.norm_eq_abs]
  calc |(b x).mulVec (G x) i| ≤ euclideanNorm ((b x).mulVec (G x)) := e1
    _ ≤ |Λ| * euclideanNorm (G x) := e2
    _ ≤ |Λ| * ∑ j, |G x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

/-- The pairing `∫_U f·b g` of two vector fields. -/
def fieldPairing (b : Vec d → Mat d) (U : Set (Vec d)) (f g : Vec d → Vec d) : ℝ :=
  ∫ x in U, dot (f x) ((b x).mulVec (g x))

/-- The energy `½∫_U ∇w·b∇w - ∫_U w h` of the dual problem, for `w` with gradient `g`. -/
def dualProblemEnergy (b : Vec d → Mat d) (U : Set (Vec d)) (h : Vec d → ℝ) (w : Vec d → ℝ)
    (g : Vec d → Vec d) : ℝ :=
  (1 / 2 : ℝ) * fieldPairing b U g g - ∫ x in U, w x * h x

section Pairing

variable {Λ : ℝ} {b : Vec d → Mat d} {U : Set (Vec d)}

private theorem integrable_dot_of_memLp {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

theorem IsSymmetricEllipticField.integrable_dot_mulVec (hb : IsSymmetricEllipticField Λ b)
    {f g : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => dot (f x) ((b x).mulVec (g x))) (volume.restrict U) :=
  integrable_dot_of_memLp hf (hb.memLp_mulVec hg)

private theorem dot_comb_mulVec {M : Mat d} (hM : M.transpose = M) (c₁ c₂ : ℝ) (p q : Vec d) :
    dot (c₁ • p + c₂ • q) (M.mulVec (c₁ • p + c₂ • q)) =
      c₁ ^ 2 * dot p (M.mulVec p) + 2 * c₁ * c₂ * dot p (M.mulVec q) +
        c₂ ^ 2 * dot q (M.mulVec q) := by
  have hc := BaseExponent.dot_mulVec_comm hM q p
  have e : ∀ x y : Vec d, dot x y = dotProduct x y := fun _ _ => rfl
  simp only [e, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at hc ⊢
  linear_combination (c₁ * c₂) * hc

theorem fieldPairing_comm (hb : IsSymmetricEllipticField Λ b) (f g : Vec d → Vec d) :
    fieldPairing b U f g = fieldPairing b U g f :=
  integral_congr_ae (Eventually.of_forall fun x => BaseExponent.dot_mulVec_comm (hb.symmetric x) _ _)

/-- Expansion of the quadratic form of a linear combination. -/
theorem fieldPairing_comb (hb : IsSymmetricEllipticField Λ b) {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) (c₁ c₂ : ℝ) :
    fieldPairing b U (fun x => c₁ • f x + c₂ • g x) (fun x => c₁ • f x + c₂ • g x) =
      c₁ ^ 2 * fieldPairing b U f f + 2 * c₁ * c₂ * fieldPairing b U f g +
        c₂ ^ 2 * fieldPairing b U g g := by
  have i1 := hb.integrable_dot_mulVec (U := U) hf hf
  have i2 := hb.integrable_dot_mulVec (U := U) hf hg
  have i3 := hb.integrable_dot_mulVec (U := U) hg hg
  have j1 : Integrable (fun x => c₁ ^ 2 * dot (f x) ((b x).mulVec (f x))) (volume.restrict U) :=
    i1.const_mul _
  have j2 : Integrable (fun x => 2 * c₁ * c₂ * dot (f x) ((b x).mulVec (g x)))
      (volume.restrict U) := i2.const_mul _
  have j3 : Integrable (fun x => c₂ ^ 2 * dot (g x) ((b x).mulVec (g x))) (volume.restrict U) :=
    i3.const_mul _
  have j12 : Integrable (fun x => c₁ ^ 2 * dot (f x) ((b x).mulVec (f x)) +
      2 * c₁ * c₂ * dot (f x) ((b x).mulVec (g x))) (volume.restrict U) := j1.add j2
  unfold fieldPairing
  rw [integral_congr_ae (Eventually.of_forall fun x =>
    dot_comb_mulVec (hb.symmetric x) c₁ c₂ (f x) (g x)), integral_add j12 j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul]

theorem fieldPairing_sub (hb : IsSymmetricEllipticField Λ b) {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    fieldPairing b U (fun x => f x - g x) (fun x => f x - g x) =
      fieldPairing b U f f - 2 * fieldPairing b U f g + fieldPairing b U g g := by
  have h := fieldPairing_comb hb hf hg 1 (-1)
  have e : (fun x => (1 : ℝ) • f x + (-1 : ℝ) • g x) = fun x => f x - g x := by
    funext x
    simp [sub_eq_add_neg]
  rw [e] at h
  rw [h]
  ring

theorem fieldPairing_midpoint (hb : IsSymmetricEllipticField Λ b) {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    fieldPairing b U (fun x => (1 / 2 : ℝ) • (f x + g x)) (fun x => (1 / 2 : ℝ) • (f x + g x)) =
      (1 / 2 : ℝ) * fieldPairing b U f f + (1 / 2 : ℝ) * fieldPairing b U g g -
        (1 / 4 : ℝ) * fieldPairing b U (fun x => f x - g x) (fun x => f x - g x) := by
  have h := fieldPairing_comb hb hf hg (1 / 2) (1 / 2)
  have e : (fun x => (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • g x) = fun x => (1 / 2 : ℝ) • (f x + g x) := by
    funext x
    rw [smul_add]
  rw [e] at h
  rw [h, fieldPairing_sub hb hf hg]
  ring

/-- Coercivity: `∫_U |f|² ≤ ∫_U f·b f`. -/
theorem integral_euclideanSq_le_fieldPairing (hb : IsSymmetricEllipticField Λ b) {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) :
    ∫ x in U, euclideanSq (f x) ≤ fieldPairing b U f f :=
  integral_mono (integrable_euclideanSq_of_memLp hf) (hb.integrable_dot_mulVec hf hf)
    fun x => (hb.elliptic x (f x)).1

theorem fieldPairing_self_nonneg (hb : IsSymmetricEllipticField Λ b) {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) : 0 ≤ fieldPairing b U f f :=
  (integral_nonneg fun _ => euclideanSq_nonneg _).trans (integral_euclideanSq_le_fieldPairing hb hf)

end Pairing

/-! ## The Poincaré bound on the source term -/

/-- For `u ∈ H¹₀(U)` with `U ⊆ □_R`: `∫ u h ≤ ½ ∫ |∇u|² + ½ (C_P R² + 1) ∫ h²`. -/
private theorem integral_mul_le_of_H01 [NeZero d] {U : Set (Vec d)} {R : ℝ} (hR : 0 < R)
    (hUR : U ⊆ cube 0 R) {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U))
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hH : H01 U u g) :
    ∫ x in U, u x * h x ≤ (1 / 2 : ℝ) * (∫ x in U, euclideanSq (g x)) +
      (testPoincareConstant d * R ^ 2 + 1) / 2 * ∫ x in U, h x ^ 2 := by
  set P : ℝ := testPoincareConstant d * R ^ 2 with hP
  have hP0 : 0 ≤ P := mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)
  have hQ : 0 < P + 1 := by linarith
  have hA : 0 ≤ ∫ x in U, euclideanSq (g x) := integral_nonneg fun x => euclideanSq_nonneg _
  have hpoin := setIntegral_sq_le_of_H01 0 hR hUR hH
  have i1 : Integrable (fun x => u x ^ 2) (volume.restrict U) := hH.1.integrable_sq
  have i2 : Integrable (fun x => h x ^ 2) (volume.restrict U) := hh.integrable_sq
  have i3 : Integrable (fun x => u x * h x) (volume.restrict U) := hH.1.integrable_mul hh
  have key : ∀ a c : ℝ, a * c ≤ a ^ 2 / (2 * (P + 1)) + (P + 1) / 2 * c ^ 2 := by
    intro a c
    have h0 : a ^ 2 / (2 * (P + 1)) + (P + 1) / 2 * c ^ 2 - a * c =
        (a - (P + 1) * c) ^ 2 / (2 * (P + 1)) := by
      field_simp
      ring
    have h1 : 0 ≤ (a - (P + 1) * c) ^ 2 / (2 * (P + 1)) := by positivity
    linarith
  have k1 : Integrable (fun x => u x ^ 2 / (2 * (P + 1))) (volume.restrict U) := i1.div_const _
  have k2 : Integrable (fun x => (P + 1) / 2 * h x ^ 2) (volume.restrict U) := i2.const_mul _
  have k12 : Integrable (fun x => u x ^ 2 / (2 * (P + 1)) + (P + 1) / 2 * h x ^ 2)
      (volume.restrict U) := k1.add k2
  have hle := integral_mono i3 k12 fun x => key (u x) (h x)
  rw [integral_add k1 k2, integral_div, integral_const_mul] at hle
  have h2 : (∫ x in U, u x ^ 2) / (2 * (P + 1)) ≤ (1 / 2 : ℝ) * ∫ x in U, euclideanSq (g x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem dualProblemEnergy_lower [NeZero d] {Λ : ℝ} {b : Vec d → Mat d}
    (hb : IsSymmetricEllipticField Λ b) {U : Set (Vec d)} {R : ℝ} (hR : 0 < R)
    (hUR : U ⊆ cube 0 R) {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U))
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hH : H01 U u g) :
    -((testPoincareConstant d * R ^ 2 + 1) / 2 * ∫ x in U, h x ^ 2) ≤
      dualProblemEnergy b U h u g := by
  have h1 := integral_mul_le_of_H01 hR hUR hh hH
  have h2 := integral_euclideanSq_le_fieldPairing hb hH.2.1
  unfold dualProblemEnergy
  linarith

/-! ## Existence of a minimizer -/

/-- **Existence of a minimizer of the dual energy**: for a bounded set `U` and `h ∈ L²(U)`, the
functional `(w, ∇w) ↦ ½∫_U ∇w·b∇w - ∫_U w h` attains its infimum over `H¹₀(U)`. -/
theorem exists_H01_minimizer_source [NeZero d] {Λ : ℝ} {b : Vec d → Mat d}
    (hb : IsSymmetricEllipticField Λ b) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U)) :
    ∃ (u₀ : Vec d → ℝ) (g₀ : Vec d → Vec d), H01 U u₀ g₀ ∧
      ∀ (w : Vec d → ℝ) (k : Vec d → Vec d), H01 U w k →
        dualProblemEnergy b U h u₀ g₀ ≤ dualProblemEnergy b U h w k := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  set S : Set ℝ := {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
    E = dualProblemEnergy b U h u g} with hS
  have hne : S.Nonempty := ⟨_, _, _, H01_zero U, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨-((testPoincareConstant d * R ^ 2 + 1) / 2 * ∫ x in U, h x ^ 2), ?_⟩
    rintro E ⟨u, g, hH, rfl⟩
    exact dualProblemEnergy_lower hb hR hUR hh hH
  set m : ℝ := sInf S with hm_def
  have hmle : ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g →
      m ≤ dualProblemEnergy b U h u g := fun u g hH => csInf_le hbdd ⟨u, g, hH, rfl⟩
  have hex : ∀ n : ℕ, ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
      dualProblemEnergy b U h u g < m + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨E, ⟨u, g, hH, rfl⟩, hE⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right m (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨u, g, hH, hE⟩
  choose u g hH hlt using hex
  have hdg : ∀ n, MemLp (g n) 2 (volume.restrict U) := fun n => (hH n).2.1
  have hgrad : ∀ n k, ∫ x in U, euclideanSq (g n x - g k x) ≤
      4 / ((n : ℝ) + 1) + 4 / ((k : ℝ) + 1) := by
    intro n k
    have hm := (hH n).midpoint (hH k)
    have hJm := hmle _ _ hm
    have hfm := fieldPairing_midpoint hb (hdg n) (hdg k)
    have hLm : ∫ x in U, (1 / 2 : ℝ) * (u n x + u k x) * h x =
        (1 / 2 : ℝ) * (∫ x in U, u n x * h x) + (1 / 2 : ℝ) * ∫ x in U, u k x * h x := by
      have j1 : Integrable (fun x => (1 / 2 : ℝ) * (u n x * h x)) (volume.restrict U) :=
        ((hH n).1.integrable_mul hh).const_mul _
      have j2 : Integrable (fun x => (1 / 2 : ℝ) * (u k x * h x)) (volume.restrict U) :=
        ((hH k).1.integrable_mul hh).const_mul _
      rw [integral_congr_ae (Eventually.of_forall fun x => (by ring :
        (1 / 2 : ℝ) * (u n x + u k x) * h x =
          (1 / 2 : ℝ) * (u n x * h x) + (1 / 2 : ℝ) * (u k x * h x))),
        integral_add j1 j2, integral_const_mul, integral_const_mul]
    have hco : ∫ x in U, euclideanSq (g n x - g k x) ≤
        fieldPairing b U (fun x => g n x - g k x) (fun x => g n x - g k x) :=
      integral_euclideanSq_le_fieldPairing hb ((hdg n).sub (hdg k))
    have hn := hlt n
    have hk := hlt k
    unfold dualProblemEnergy at hJm hn hk
    rw [hfm, hLm] at hJm
    have e3 : (4 : ℝ) / ((n : ℝ) + 1) = 4 * (1 / ((n : ℝ) + 1)) := by ring
    have e4 : (4 : ℝ) / ((k : ℝ) + 1) = 4 * (1 / ((k : ℝ) + 1)) := by ring
    rw [e3, e4]
    linarith
  set bb : ℕ → ℝ := fun N => 8 / ((N : ℝ) + 1) with hbb_def
  have hbb : ∀ n k N, N ≤ n → N ≤ k →
      ∫ x in U, euclideanSq (g n x - g k x) ≤ bb N := by
    intro n k N hn hk
    refine (hgrad n k).trans ?_
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 4 / ((n : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h2 : 4 / ((k : ℝ) + 1) ≤ 4 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN (by exact_mod_cast Nat.add_le_add_right hk 1)
    have : (8 : ℝ) / ((N : ℝ) + 1) = 4 / ((N : ℝ) + 1) + 4 / ((N : ℝ) + 1) := by ring
    simp only [hbb_def]
    linarith
  have hbb0 : Tendsto bb atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (8 : ℝ)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [hbb_def]; ring
  have hcoord : ∀ i : Fin d, ∃ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) ∧
      Tendsto (fun n => ∫ x in U, (g n x i - f x) ^ 2) atTop (𝓝 0) := by
    intro i
    refine exists_memLp_tendsto_integral_sq_sub (F := fun n x => g n x i)
      (fun n => MemLp.eval (hdg n) i) bb (fun n k N hn hk => ?_) hbb0
    refine le_trans (integral_mono ((MemLp.eval ((hdg n).sub (hdg k)) i).integrable_sq)
      (integrable_euclideanSq_of_memLp ((hdg n).sub (hdg k))) fun x => ?_) (hbb n k N hn hk)
    exact sq_apply_le_euclideanSq (g n x - g k x) i
  choose G hG hGlim using hcoord
  set g₀ : Vec d → Vec d := fun x i => G i x with hg₀_def
  have hg2 : MemLp g₀ 2 (volume.restrict U) := memLp_pi_iff.mpr fun i => hG i
  have hu : ∃ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) ∧
      Tendsto (fun n => ∫ x in U, (u n x - f x) ^ 2) atTop (𝓝 0) := by
    refine exists_memLp_tendsto_integral_sq_sub (fun n => (hH n).1)
      (fun N => testPoincareConstant d * R ^ 2 * bb N) (fun n k N hn hk => ?_) ?_
    · exact (setIntegral_sq_le_of_H01 0 hR hUR ((hH n).sub (hH k))).trans
        (mul_le_mul_of_nonneg_left (hbb n k N hn hk)
          (mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)))
    · simpa using hbb0.const_mul (testPoincareConstant d * R ^ 2)
  obtain ⟨u₀, hu2, hulim⟩ := hu
  have hglim : Tendsto (fun n => ∫ x in U, euclideanSq (g n x - g₀ x)) atTop (𝓝 0) := by
    have hsum : ∀ n, ∫ x in U, euclideanSq (g n x - g₀ x) =
        ∑ i, ∫ x in U, (g n x i - G i x) ^ 2 := by
      intro n
      have hI : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun x => (g n x i - G i x) ^ 2) (volume.restrict U) :=
        fun i _ => (MemLp.eval ((hdg n).sub hg2) i).integrable_sq
      rw [← integral_finsetSum _ hI]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [euclideanSq, dot, g₀, pow_two]
    simp_rw [hsum]
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hGlim i
  have hH01 : H01 U u₀ g₀ := H01_of_tendsto_L2 hUt hH hu2 hg2 hulim hglim
  refine ⟨u₀, g₀, hH01, fun w k hwk => ?_⟩
  refine le_trans ?_ (hmle w k hwk)
  -- the energies of the minimizing sequence converge to `m`
  have hEn : Tendsto (fun n => dualProblemEnergy b U h (u n) (g n)) atTop (𝓝 m) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m)
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => hmle _ _ (hH n)) fun n => (hlt n).le
  -- `∫ g_n · b g₀ → ∫ g₀ · b g₀`
  have hbg : MemLp (fun x => (b x).mulVec (g₀ x)) 2 (volume.restrict U) := hb.memLp_mulVec hg2
  have hsum : ∀ F : Vec d → Vec d, MemLp F 2 (volume.restrict U) →
      fieldPairing b U F g₀ = ∑ i, ∫ x in U, F x i * (b x).mulVec (g₀ x) i := fun F hF => by
    unfold fieldPairing
    simp only [dot]
    exact integral_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hbg i)
  have hT : Tendsto (fun n => fieldPairing b U (g n) g₀) atTop (𝓝 (fieldPairing b U g₀ g₀)) := by
    have hTi : ∀ i : Fin d, Tendsto (fun n => ∫ x in U, g n x i * (b x).mulVec (g₀ x) i) atTop
        (𝓝 (∫ x in U, g₀ x i * (b x).mulVec (g₀ x) i)) := fun i =>
      tendsto_integral_mul_of_tendsto_integral_sq_sub (F := fun n x => g n x i)
        (f := fun x => g₀ x i) (h := fun x => (b x).mulVec (g₀ x) i) (MemLp.eval hg2 i)
        (MemLp.eval hbg i) (fun n => MemLp.eval (hdg n) i) (hGlim i)
    rw [hsum g₀ hg2]
    exact (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hTi i).congr fun n =>
      (hsum (g n) (hdg n)).symm
  have hL : Tendsto (fun n => ∫ x in U, u n x * h x) atTop (𝓝 (∫ x in U, u₀ x * h x)) :=
    tendsto_integral_mul_of_tendsto_integral_sq_sub hu2 hh (fun n => (hH n).1) hulim
  have hlow := (hT.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * fieldPairing b U g₀ g₀))).sub hL
  have hle := le_of_tendsto_of_tendsto' hlow hEn fun n => by
    have hs := fieldPairing_sub hb (hdg n) hg2
    have hn0 : 0 ≤ fieldPairing b U (fun x => g n x - g₀ x) (fun x => g n x - g₀ x) :=
      fieldPairing_self_nonneg hb ((hdg n).sub hg2)
    unfold dualProblemEnergy
    linarith
  unfold dualProblemEnergy
  linarith

/-! ## The weak equation and the energy bound -/

/-- `ψ` with weak gradient `Dψ` solves `-∇·(b∇ψ) = h` in `U` with zero boundary values: `ψ ∈ H¹₀(U)`,
`∫_U ∇φ·b∇ψ = ∫_U φ h` for every `φ ∈ H¹₀(U)`, and `∇·(b∇ψ) = -h` in the weak sense. -/
def IsDualDirichletSolution (b : Vec d → Mat d) (U : Set (Vec d)) (h : Vec d → ℝ)
    (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d) : Prop :=
  H01 U ψ Dψ ∧
    (∀ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), H01 U φ Dφ →
      ∫ x in U, dot (Dφ x) ((b x).mulVec (Dψ x)) = ∫ x in U, φ x * h x) ∧
    HasWeakDivergence U (fun x => (b x).mulVec (Dψ x)) (fun x => -h x)

/-- The first variation at a minimizer: `∫_U ∇φ·b∇u₀ = ∫_U φ h` for `φ ∈ H¹₀(U)`. -/
private theorem fieldPairing_eq_of_minimizer {Λ : ℝ} {b : Vec d → Mat d}
    (hb : IsSymmetricEllipticField Λ b) {U : Set (Vec d)} {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict U)) {u₀ : Vec d → ℝ} {g₀ : Vec d → Vec d}
    (h₀ : H01 U u₀ g₀)
    (hmin : ∀ (w : Vec d → ℝ) (k : Vec d → Vec d), H01 U w k →
      dualProblemEnergy b U h u₀ g₀ ≤ dualProblemEnergy b U h w k)
    {w : Vec d → ℝ} {k : Vec d → Vec d} (hw : H01 U w k) :
    fieldPairing b U k g₀ = ∫ x in U, w x * h x := by
  have hq : ∀ t : ℝ, 0 ≤ ((1 / 2 : ℝ) * fieldPairing b U k k) * (t * t) +
      (fieldPairing b U k g₀ - ∫ x in U, w x * h x) * t + 0 := by
    intro t
    have hle := hmin _ _ (h₀.linearCombination hw 1 t)
    have hcomb := fieldPairing_comb hb h₀.2.1 hw.2.1 1 t
    have hc := fieldPairing_comm (U := U) hb g₀ k
    have j1 : Integrable (fun x => u₀ x * h x) (volume.restrict U) := h₀.1.integrable_mul hh
    have j2 : Integrable (fun x => w x * h x) (volume.restrict U) := hw.1.integrable_mul hh
    have hL : ∫ x in U, (1 * u₀ x + t * w x) * h x =
        (∫ x in U, u₀ x * h x) + t * ∫ x in U, w x * h x := by
      have j3 : Integrable (fun x => t * (w x * h x)) (volume.restrict U) := j2.const_mul t
      rw [integral_congr_ae (Eventually.of_forall fun x => (by ring :
        (1 * u₀ x + t * w x) * h x = u₀ x * h x + t * (w x * h x))),
        integral_add j1 j3, integral_const_mul]
    unfold dualProblemEnergy at hle
    rw [hcomb, hL, hc] at hle
    nlinarith
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  have hB2 : (fieldPairing b U k g₀ - ∫ x in U, w x * h x) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hB2 (sq_nonneg _))
  linarith

/-- **The dual Dirichlet problem with an `L²` source.** For a bounded set `U` in positive dimension
there is a constant `C ≥ 0`, depending only on `U` and `d`, such that for every `Λ`, every
symmetric measurable field `b` with `|ξ|² ≤ ξ·b(x)ξ`, `|b(x)ξ| ≤ Λ|ξ|` and every `h ∈ L²(U)` there
are `ψ ∈ H¹₀(U)` with weak gradient `Dψ` solving `-∇·(b∇ψ) = h` in `U`
(`IsDualDirichletSolution`), with `∫_U |Dψ|² ≤ C ∫_U h²`. -/
theorem exists_dual_dirichlet_solution [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} {b : Vec d → Mat d}, IsSymmetricEllipticField Λ b →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
        ∃ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d), IsDualDirichletSolution b U h ψ Dψ ∧
          ∫ x in U, euclideanSq (Dψ x) ≤ C * ∫ x in U, h x ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  have hP0 : 0 ≤ testPoincareConstant d * R ^ 2 :=
    mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)
  refine ⟨testPoincareConstant d * R ^ 2 + 1, by linarith, fun {Λ b} hb {h} hh => ?_⟩
  obtain ⟨u₀, g₀, h₀, hmin⟩ := exists_H01_minimizer_source hb hUb hh
  have hweak := fun w k (hw : H01 U w k) => fieldPairing_eq_of_minimizer hb hh h₀ hmin hw
  have hbg := hb.memLp_mulVec h₀.2.1
  refine ⟨u₀, g₀, ⟨h₀, hweak, ?_, ?_, fun φ hφ => ?_⟩, ?_⟩
  · intro i
    exact (show IntegrableOn (fun x => (b x).mulVec (g₀ x) i) U volume from
      (MemLp.eval hbg i).integrable one_le_two).locallyIntegrableOn
  · exact (show IntegrableOn (fun x => -h x) U volume from
      (hh.integrable one_le_two).neg).locallyIntegrableOn
  · have h1 := hweak φ (gradient φ) hφ.h01
    unfold fieldPairing at h1
    have h2 : ∫ x in U, dot ((b x).mulVec (g₀ x)) (gradient φ x) =
        ∫ x in U, dot (gradient φ x) ((b x).mulVec (g₀ x)) :=
      integral_congr_ae (Eventually.of_forall fun x => dot_comm' _ _)
    have h3 : ∫ x in U, -h x * φ x = -∫ x in U, φ x * h x := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [h2, h3, neg_neg]
    exact h1
  · have h1 := hweak u₀ g₀ h₀
    have h2 := integral_mul_le_of_H01 hR hUR hh h₀
    have h3 := integral_euclideanSq_le_fieldPairing hb h₀.2.1
    unfold fieldPairing at h1 h3
    linarith

/-- The dual problem for the rescaled field `x ↦ a(x/ε)` of a coefficient field. -/
theorem exists_dual_dirichlet_solution_coefficientField [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ (a : CoefficientField d Λ) {ε : ℝ}, 0 < ε →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
        ∃ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d),
          IsDualDirichletSolution (fun x => a (ε⁻¹ • x)) U h ψ Dψ ∧
            ∫ x in U, euclideanSq (Dψ x) ≤ C * ∫ x in U, h x ^ 2 := by
  obtain ⟨C, hC, H⟩ := exists_dual_dirichlet_solution hUb
  exact ⟨C, hC, fun {_} hΛ a {_} hε {_} hh =>
    H (IsSymmetricEllipticField.of_coefficientField hΛ a hε) hh⟩

/-- The dual problem for a constant symmetric matrix with ellipticity `[1, Λ]`. -/
theorem exists_dual_dirichlet_solution_const [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {A : Mat d}, A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
        ∃ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d),
          IsDualDirichletSolution (fun _ => A) U h ψ Dψ ∧
            ∫ x in U, euclideanSq (Dψ x) ≤ C * ∫ x in U, h x ^ 2 := by
  obtain ⟨C, hC, H⟩ := exists_dual_dirichlet_solution hUb
  exact ⟨C, hC, fun {_} hΛ {_} hs hell {_} hh =>
    H (IsSymmetricEllipticField.of_const hΛ hs hell) hh⟩

end QSH
