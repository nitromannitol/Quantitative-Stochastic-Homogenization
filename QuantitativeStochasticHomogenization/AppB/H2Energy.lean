import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch06.Sec04.Theorem617
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing

/-!
# The Dirichlet problem `-∇·B∇ψ = h` in `H¹₀(U)`: uniqueness, energy bound, localization

Armstrong–Kuusi–Mourrat, Appendix B, preliminaries to the proof of Proposition B.18 (global `H²`
estimate) for the operator `-∇·B∇` with a measurable symmetric coefficient field `B` of
ellipticity `[1, Λ]` (`IsSymmetricEllipticField Λ B`; the constant matrix of (6.77) is the case
`B = fun _ => A`), on a bounded set `U`, in positive dimension.

* `ae_eq_of_H01_of_hasWeakDivergence_mulVec`: the solution `ψ ∈ H¹₀(U)` of `-∇·B∇ψ = h` (in the
  weak sense against test functions) is unique up to null sets, with its gradient.
* `IsDualDirichletSolution.of_hasWeakDivergence`: such a solution satisfies the weak equation
  against every `φ ∈ H¹₀(U)`.
* `exists_eLpNorm_add_eLpNorm_euclideanNorm_le_of_H01`, `exists_w1pNorm_le_of_H01`: the bound
  `‖ψ‖_{L²(U)} + ‖∇ψ‖_{L²(U)} ≤ C(U, d) ‖h‖_{L²(U)}` (energy and Poincaré); the constant does not
  depend on `Λ` or `B`.
* `H01.smooth_mul`, `H01.smooth_mul_of_subset`: for `ζ` smooth with compact support (not
  necessarily in `U`), `ζψ ∈ H¹₀(U)`, and `ζψ ∈ H¹₀(V)` when `V ⊆ U` and `supp ζ ∩ U ⊆ V`.
* `hasWeakDivergence_mulVec_smooth_mul`: the localized equation
  `-∇·B∇(ζψ) = ζh - B∇ψ·∇ζ - ∇·(ψ B∇ζ)` in `U`, written as the weak divergence of the field
  `B∇(ζψ) - ψ B∇ζ`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Weak divergences on an arbitrary set -/

private theorem integrableOn_dot_gradient_of_isSpatialTest {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ i, LocallyIntegrableOn (fun x => F x i) U volume) {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) : IntegrableOn (fun x => dot (F x) (gradient φ x)) U volume := by
  show IntegrableOn (fun x => ∑ i, F x i * coordinateDerivative i φ x) U volume
  exact integrable_finsetSum _ fun i _ =>
    integrableOn_mul_spatialTest (hF i) (isSpatialTest_coordinateDerivative hφ i)

private theorem locallyIntegrableOn_finsetSum_aux {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    {f : ι → Vec d → ℝ} (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) U volume) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using
      (locallyIntegrableOn_zero : LocallyIntegrableOn (fun _ : Vec d => (0 : ℝ)) U volume)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The difference of two weak divergences in `U`. -/
theorem HasWeakDivergence.sub {U : Set (Vec d)} {F G : Vec d → Vec d} {f g : Vec d → ℝ}
    (hF : HasWeakDivergence U F f) (hG : HasWeakDivergence U G g) :
    HasWeakDivergence U (fun x => F x - G x) (fun x => f x - g x) := by
  refine ⟨fun i => (hF.1 i).sub (hG.1 i), hF.2.1.sub hG.2.1, fun φ hφ => ?_⟩
  have IF := integrableOn_dot_gradient_of_isSpatialTest hF.1 hφ
  have IG := integrableOn_dot_gradient_of_isSpatialTest hG.1 hφ
  have Jf := integrableOn_mul_spatialTest hF.2.1 hφ
  have Jg := integrableOn_mul_spatialTest hG.2.1 hφ
  have e1 : ∀ x, dot (F x - G x) (gradient φ x) =
      dot (F x) (gradient φ x) - dot (G x) (gradient φ x) := fun x => by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have e2 : ∀ x, (f x - g x) * φ x = f x * φ x - g x * φ x := fun x => sub_mul _ _ _
  show (∫ x in U, dot (F x - G x) (gradient φ x)) = -(∫ x in U, (f x - g x) * φ x)
  simp_rw [e1, e2]
  rw [integral_sub IF IG, integral_sub Jf Jg, hF.2.2 φ hφ, hG.2.2 φ hφ]
  ring

/-- **Product rule for weak divergences** in `U` with a smooth compactly supported `ζ`:
`∇·(ζF) = ζ ∇·F + F·∇ζ`. The support of `ζ` need not lie in `U`. -/
theorem HasWeakDivergence.smooth_smul {U : Set (Vec d)} {F : Vec d → Vec d} {f ζ : Vec d → ℝ}
    (H : HasWeakDivergence U F f) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    HasWeakDivergence U (fun x => ζ x • F x) (fun x => ζ x * f x + dot (F x) (gradient ζ x)) := by
  have hdζ := contDiff_top_coordinateDerivative hζ
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨M', -, hM'⟩ := exists_forall_norm_le_of_hasCompactSupport (fun i => (hdζ i).continuous)
    (fun i => HasCompactSupport.coordinateDerivative hζc i)
  refine ⟨fun i => locallyIntegrableOn_mul_of_forall_norm_le (H.1 i) hζ.continuous hM,
    (locallyIntegrableOn_mul_of_forall_norm_le H.2.1 hζ.continuous hM).add ?_, fun ψ hψ => ?_⟩
  · show LocallyIntegrableOn (fun x => ∑ i, F x i * coordinateDerivative i ζ x) U volume
    exact locallyIntegrableOn_finsetSum_aux _ fun i _ =>
      locallyIntegrableOn_mul_of_forall_norm_le' (H.1 i) (hdζ i).continuous (hM' i)
  have hχ := hψ.smooth_mul hζ
  have key : (∫ x in U, dot (F x) (gradient (fun y => ζ y * ψ y) x)) =
      -(∫ x in U, f x * (ζ x * ψ x)) := H.2.2 _ hχ
  have IA := integrableOn_dot_gradient_of_isSpatialTest H.1 hχ
  have IB : IntegrableOn (fun x => ∑ i, F x i * (coordinateDerivative i ζ x * ψ x)) U volume :=
    integrable_finsetSum _ fun i _ =>
      integrableOn_mul_spatialTest (H.1 i) (hψ.smooth_mul (hdζ i))
  have IC : IntegrableOn (fun x => f x * (ζ x * ψ x)) U volume :=
    integrableOn_mul_spatialTest H.2.1 hχ
  have e1 : ∀ x, dot (ζ x • F x) (gradient ψ x) =
      dot (F x) (gradient (fun y => ζ y * ψ y) x) -
        ∑ i, F x i * (coordinateDerivative i ζ x * ψ x) := by
    intro x
    simp only [dot, gradient, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordinateDerivative_mul' (hζ.differentiable (by simp)) (hψ.1.differentiable (by simp)) i x]
    ring
  have e2 : ∀ x, (ζ x * f x + dot (F x) (gradient ζ x)) * ψ x =
      f x * (ζ x * ψ x) + ∑ i, F x i * (coordinateDerivative i ζ x * ψ x) := by
    intro x
    simp only [dot, gradient, add_mul, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  show (∫ x in U, dot (ζ x • F x) (gradient ψ x)) =
    -(∫ x in U, (ζ x * f x + dot (F x) (gradient ζ x)) * ψ x)
  simp_rw [e1, e2]
  rw [integral_sub IA IB, integral_add IC IB, key]
  ring

/-! ## Uniqueness and the weak equation against `H¹₀(U)` -/

private theorem dot_comm_aux (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem eq_zero_of_euclideanSq_eq_zero {v : Vec d} (h : euclideanSq v = 0) : v = 0 := by
  funext i
  have hs : ∑ j, v j * v j = 0 := h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).1 hs i
    (Finset.mem_univ i)
  simpa using mul_self_eq_zero.1 this

/-- **Uniqueness of the `H¹₀` solution.** For a bounded `U` in positive dimension and a
measurable symmetric field `B` with ellipticity `[1, Λ]`, two solutions `ψ₁, ψ₂ ∈ H¹₀(U)` of
`-∇·B∇ψ = h` (in the weak sense against test functions in `U`) agree almost everywhere in `U`,
together with their gradients. -/
theorem ae_eq_of_H01_of_hasWeakDivergence_mulVec [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {Λ : ℝ} {b : Vec d → Mat d} (hb : IsSymmetricEllipticField Λ b)
    {h ψ₁ ψ₂ : Vec d → ℝ} {Dψ₁ Dψ₂ : Vec d → Vec d} (h₁ : H01 U ψ₁ Dψ₁) (h₂ : H01 U ψ₂ Dψ₂)
    (hd₁ : HasWeakDivergence U (fun x => (b x).mulVec (Dψ₁ x)) (fun x => -h x))
    (hd₂ : HasWeakDivergence U (fun x => (b x).mulVec (Dψ₂ x)) (fun x => -h x)) :
    ψ₁ =ᵐ[volume.restrict U] ψ₂ ∧ Dψ₁ =ᵐ[volume.restrict U] Dψ₂ := by
  have hφ : H01 U (fun x => ψ₁ x - ψ₂ x) (fun x => Dψ₁ x - Dψ₂ x) := h₁.sub h₂
  have hG2 : MemLp (fun x => Dψ₁ x - Dψ₂ x) 2 (volume.restrict U) := h₁.2.1.sub h₂.2.1
  have hdiv : HasWeakDivergence U (fun x => (b x).mulVec (Dψ₁ x - Dψ₂ x)) (fun _ => 0) := by
    have H := hd₁.sub hd₂
    have e1 : (fun x => (b x).mulVec (Dψ₁ x) - (b x).mulVec (Dψ₂ x)) =
        fun x => (b x).mulVec (Dψ₁ x - Dψ₂ x) :=
      funext fun x => (Matrix.mulVec_sub _ _ _).symm
    have e2 : (fun x => -h x - -h x) = fun _ : Vec d => (0 : ℝ) := funext fun x => sub_self _
    rw [e1, e2] at H
    exact H
  have h0 : ∫ x in U, dot ((b x).mulVec (Dψ₁ x - Dψ₂ x)) (Dψ₁ x - Dψ₂ x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 (hb.memLp_mulVec hG2) hdiv hφ
  have h3 : ∫ x in U, euclideanSq (Dψ₁ x - Dψ₂ x) ≤
      ∫ x in U, dot (Dψ₁ x - Dψ₂ x) ((b x).mulVec (Dψ₁ x - Dψ₂ x)) :=
    integral_euclideanSq_le_fieldPairing hb hG2
  have e : ∫ x in U, dot (Dψ₁ x - Dψ₂ x) ((b x).mulVec (Dψ₁ x - Dψ₂ x)) =
      ∫ x in U, dot ((b x).mulVec (Dψ₁ x - Dψ₂ x)) (Dψ₁ x - Dψ₂ x) :=
    integral_congr_ae (Eventually.of_forall fun x => dot_comm_aux _ _)
  have hle : ∫ x in U, euclideanSq (Dψ₁ x - Dψ₂ x) ≤ 0 := by linarith
  have hGint : Integrable (fun x => euclideanSq (Dψ₁ x - Dψ₂ x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hG2
  have hz : (fun x => euclideanSq (Dψ₁ x - Dψ₂ x)) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => euclideanSq_nonneg _) hGint).1
      (le_antisymm hle (integral_nonneg fun x => euclideanSq_nonneg _))
  have hG0 : ∀ᵐ x ∂(volume.restrict U), Dψ₁ x - Dψ₂ x = 0 :=
    hz.mono fun x hx => eq_zero_of_euclideanSq_eq_zero hx
  refine ⟨?_, hG0.mono fun x hx => sub_eq_zero.1 hx⟩
  obtain ⟨K, -, hK⟩ := exists_poincare_eLpNorm_le_of_H01 hUb
  have hP := hK _ _ hφ
  have hn : eLpNorm (fun x => euclideanNorm (Dψ₁ x - Dψ₂ x)) 2 (volume.restrict U) = 0 := by
    rw [eLpNorm_congr_ae (g := fun _ => (0 : ℝ)) (hG0.mono fun x hx => by
      show euclideanNorm (Dψ₁ x - Dψ₂ x) = (0 : ℝ)
      rw [hx]
      simp [euclideanNorm, euclideanSq, dot])]
    simp
  rw [hn, mul_zero] at hP
  have hz' := (eLpNorm_eq_zero_iff two_ne_zero).1 (le_antisymm hP zero_le)
  exact hz'.mono fun x hx => sub_eq_zero.1 hx

/-- **The weak equation against `H¹₀(U)`.** A solution `ψ ∈ H¹₀(U)` of `-∇·B∇ψ = h` in the weak
sense against test functions, with `h ∈ L²(U)`, satisfies `∫_U ∇φ·B∇ψ = ∫_U φ h` for every
`φ ∈ H¹₀(U)`: it is an `IsDualDirichletSolution`. -/
theorem IsDualDirichletSolution.of_hasWeakDivergence [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {Λ : ℝ} {b : Vec d → Mat d} (hb : IsSymmetricEllipticField Λ b)
    {h ψ : Vec d → ℝ} {Dψ : Vec d → Vec d} (hh : MemLp h 2 (volume.restrict U))
    (hψ : H01 U ψ Dψ) (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (Dψ x)) (fun x => -h x)) :
    IsDualDirichletSolution b U h ψ Dψ := by
  obtain ⟨C, -, H⟩ := exists_dual_dirichlet_solution hUb
  obtain ⟨ψ₀, Dψ₀, hsol, -⟩ := H hb hh
  have hD := (ae_eq_of_H01_of_hasWeakDivergence_mulVec hUb hb hsol.1 hψ hsol.2.2 hdiv).2
  refine ⟨hψ, fun φ Dφ hφ => ?_, hdiv⟩
  rw [← hsol.2.1 φ Dφ hφ]
  exact integral_congr_ae (hD.mono fun x hx => by simp only [hx])

/-! ## The energy bound -/

private theorem sq_euclideanNorm_aux (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

/-- **The energy bound** `‖ψ‖_{L²(U)} + ‖∇ψ‖_{L²(U)} ≤ C ‖h‖_{L²(U)}` for the solution
`ψ ∈ H¹₀(U)` of `-∇·B∇ψ = h`, with `C` depending only on `U` and `d` (not on `Λ` or `B`). -/
theorem exists_eLpNorm_add_eLpNorm_euclideanNorm_le_of_H01 [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} {b : Vec d → Mat d}, IsSymmetricEllipticField Λ b →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
      ∀ {ψ : Vec d → ℝ} {Dψ : Vec d → Vec d}, H01 U ψ Dψ →
        HasWeakDivergence U (fun x => (b x).mulVec (Dψ x)) (fun x => -h x) →
        eLpNorm ψ 2 (volume.restrict U) +
            eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) ≤
          ENNReal.ofReal C * eLpNorm h 2 (volume.restrict U) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_dual_dirichlet_solution hUb
  obtain ⟨K, hK0, hK⟩ := exists_poincare_eLpNorm_le_of_H01 hUb
  refine ⟨(K + 1) * Real.sqrt C₀, mul_nonneg (by linarith) (Real.sqrt_nonneg _),
    fun {Λ b} hb {h} hh {ψ Dψ} hψ hdiv => ?_⟩
  obtain ⟨ψ₀, Dψ₀, hsol, hbound⟩ := H hb hh
  have hD := (ae_eq_of_H01_of_hasWeakDivergence_mulVec hUb hb hsol.1 hψ hsol.2.2 hdiv).2
  have hE₀ : eLpNorm (fun x => euclideanNorm (Dψ₀ x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Real.sqrt C₀) * eLpNorm h 2 (volume.restrict U) := by
    refine eLpNorm_le_mul_of_integral_sq_le (memLp_euclideanNorm_of_memLp_two hsol.1.2.1) hh
      (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hC₀]
    calc ∫ x in U, euclideanNorm (Dψ₀ x) ^ 2 = ∫ x in U, euclideanSq (Dψ₀ x) :=
          integral_congr_ae (Eventually.of_forall fun x => sq_euclideanNorm_aux (Dψ₀ x))
      _ ≤ C₀ * ∫ x in U, h x ^ 2 := hbound
  have hE : eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) =
      eLpNorm (fun x => euclideanNorm (Dψ₀ x)) 2 (volume.restrict U) :=
    eLpNorm_congr_ae (hD.mono fun x hx => by simp only [hx])
  have hP := hK ψ Dψ hψ
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ K + 1 by linarith), ENNReal.ofReal_add hK0 zero_le_one,
    ENNReal.ofReal_one]
  calc eLpNorm ψ 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U)
      ≤ ENNReal.ofReal K * eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) +
          eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) :=
        add_le_add hP le_rfl
    _ = (ENNReal.ofReal K + 1) *
          eLpNorm (fun x => euclideanNorm (Dψ₀ x)) 2 (volume.restrict U) := by
        rw [hE]
        ring
    _ ≤ (ENNReal.ofReal K + 1) *
          (ENNReal.ofReal (Real.sqrt C₀) * eLpNorm h 2 (volume.restrict U)) :=
        by gcongr
    _ = _ := by ring

/-- **The energy bound in the norm (B.1)**: `‖ψ‖_{W^{1,2}(U)} ≤ C ‖h‖_{L²(U)}` (`w1pNorm`), with
`C` depending only on `U` and `d`. -/
theorem exists_w1pNorm_le_of_H01 [NeZero d] {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} {b : Vec d → Mat d}, IsSymmetricEllipticField Λ b →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
      ∀ {ψ : Vec d → ℝ} {Dψ : Vec d → Vec d}, H01 U ψ Dψ →
        HasWeakDivergence U (fun x => (b x).mulVec (Dψ x)) (fun x => -h x) →
        w1pNorm U 2 ψ Dψ ≤ ENNReal.ofReal C * eLpNorm h 2 (volume.restrict U) := by
  obtain ⟨C, hC, H⟩ := exists_eLpNorm_add_eLpNorm_euclideanNorm_le_of_H01 hUb
  refine ⟨((d : ℝ) + 1) * C, mul_nonneg (by positivity) hC,
    fun {Λ b} hb {h} hh {ψ Dψ} hψ hdiv => ?_⟩
  have hb' := H hb hh hψ hdiv
  have hi : ∀ i, eLpNorm (fun x => Dψ x i) 2 (volume.restrict U) ≤
      eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) := fun i =>
    eLpNorm_mono_real (hψ.2.1.eval i).aestronglyMeasurable fun x =>
      norm_apply_le_euclideanNorm (Dψ x) i
  set a := eLpNorm ψ 2 (volume.restrict U)
  set E := eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U)
  have hdC : ENNReal.ofReal (((d : ℝ) + 1) * C) = ((d : ℝ≥0∞) + 1) * ENNReal.ofReal C := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  calc w1pNorm U 2 ψ Dψ ≤ a + ∑ _i : Fin d, E :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => hi i)
    _ = a + (d : ℝ≥0∞) * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (a + E) + (d : ℝ≥0∞) * (a + E) := add_le_add le_self_add (by gcongr; exact le_add_self)
    _ = ((d : ℝ≥0∞) + 1) * (a + E) := by ring
    _ ≤ ((d : ℝ≥0∞) + 1) * (ENNReal.ofReal C * eLpNorm h 2 (volume.restrict U)) :=
        by gcongr
    _ = ENNReal.ofReal (((d : ℝ) + 1) * C) * eLpNorm h 2 (volume.restrict U) := by
        rw [hdC]
        ring

/-! ## Localization -/

/-- **Localization in `H¹₀`.** If `ψ ∈ H¹₀(U)` and `ζ` is smooth with compact support, then
`ζψ ∈ H¹₀(V)` with gradient `ζ∇ψ + ψ∇ζ` for every `V ⊆ U` with `supp ζ ∩ U ⊆ V` (the chart case;
`V = U` is always allowed, see `H01.smooth_mul`). -/
theorem H01.smooth_mul_of_subset {U V : Set (Vec d)} {ψ ζ : Vec d → ℝ} {Dψ : Vec d → Vec d}
    (hψ : H01 U ψ Dψ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hVU : V ⊆ U)
    (hζV : tsupport ζ ∩ U ⊆ V) :
    H01 V (fun x => ζ x * ψ x) (fun x => ζ x • Dψ x + ψ x • gradient ζ x) := by
  obtain ⟨hψ2, hD2, hw, v, hv, hvψ, hvD⟩ := hψ
  have hW' := ((show IsW1p U 2 ψ Dψ from ⟨hψ2, hD2, hw⟩).smooth_mul hζ hζc).mono hVU
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨M', -, hM'⟩ := exists_forall_norm_le_of_hasCompactSupport
    (fun i => (contDiff_top_coordinateDerivative hζ i).continuous)
    (fun i => HasCompactSupport.coordinateDerivative hζc i)
  have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  have hζ2 : ∀ x, ζ x ^ 2 ≤ M ^ 2 := fun x => by
    have h1 : |ζ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
    nlinarith [abs_nonneg (ζ x), sq_abs (ζ x)]
  have hdζ2 : ∀ i x, coordinateDerivative i ζ x ^ 2 ≤ M' ^ 2 := fun i x => by
    have h1 : |coordinateDerivative i ζ x| ≤ M' := by simpa only [Real.norm_eq_abs] using hM' i x
    nlinarith [abs_nonneg (coordinateDerivative i ζ x), sq_abs (coordinateDerivative i ζ x)]
  have hvL2 : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    (hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1
  have hgradL2 : ∀ n, MemLp (gradient (v n)) 2 (volume.restrict U) := fun n =>
    memLp_pi_iff.2 fun i =>
      (isSpatialTest_coordinateDerivative (hv n) i).1.continuous.memLp_of_hasCompactSupport
        (isSpatialTest_coordinateDerivative (hv n) i).2.1
  have I1 : ∀ n, Integrable (fun x => euclideanSq (gradient (v n) x - Dψ x)) (volume.restrict U) :=
    fun n => integrable_euclideanSq_of_memLp ((hgradL2 n).sub hD2)
  have I2 : ∀ n, Integrable (fun x => (v n x - ψ x) ^ 2) (volume.restrict U) := fun n =>
    ((hvL2 n).sub hψ2).integrable_sq
  refine ⟨hW'.1, hW'.2.1, hW'.2.2, fun n x => ζ x * v n x, fun n => ?_, ?_, ?_⟩
  · exact ⟨hζ.mul (hv n).1, (hv n).2.1.mul_left, fun x hx =>
      hζV ⟨tsupport_mul_subset_left hx, (hv n).2.2 (tsupport_mul_subset_right hx)⟩⟩
  · have hT : Tendsto (fun n => M ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2) atTop (𝓝 0) := by
      have := hvψ.const_mul (M ^ 2)
      rwa [mul_zero] at this
    refine squeeze_zero (g := fun n => M ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2)
      (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hT
    show ∫ x in V, (ζ x * v n x - ζ x * ψ x) ^ 2 ≤ M ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2
    calc ∫ x in V, (ζ x * v n x - ζ x * ψ x) ^ 2 ≤ ∫ x in V, M ^ 2 * (v n x - ψ x) ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            (((I2 n).const_mul (M ^ 2)).mono_measure hμ) (Eventually.of_forall fun x =>
              show (ζ x * v n x - ζ x * ψ x) ^ 2 ≤ M ^ 2 * (v n x - ψ x) ^ 2 by
                rw [show (ζ x * v n x - ζ x * ψ x) ^ 2 = ζ x ^ 2 * (v n x - ψ x) ^ 2 by ring]
                exact mul_le_mul_of_nonneg_right (hζ2 x) (sq_nonneg _))
      _ ≤ ∫ x in U, M ^ 2 * (v n x - ψ x) ^ 2 :=
          setIntegral_mono_set ((I2 n).const_mul (M ^ 2))
            (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (Eventually.of_forall fun x hx => hVU hx)
      _ = M ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2 := integral_const_mul _ _
  · have key : ∀ n x, euclideanSq (gradient (fun y => ζ y * v n y) x -
        (ζ x • Dψ x + ψ x • gradient ζ x)) ≤
        2 * M ^ 2 * euclideanSq (gradient (v n) x - Dψ x) +
          2 * (d : ℝ) * M' ^ 2 * (v n x - ψ x) ^ 2 := by
      intro n x
      have hgi : ∀ i, coordinateDerivative i (fun y => ζ y * v n y) x =
          ζ x * coordinateDerivative i (v n) x + v n x * coordinateDerivative i ζ x := fun i =>
        coordinateDerivative_mul' (hζ.differentiable (by simp))
          ((hv n).1.differentiable (by simp)) i x
      have hs : 2 * (d : ℝ) * M' ^ 2 * (v n x - ψ x) ^ 2 =
          ∑ _i : Fin d, 2 * M' ^ 2 * (v n x - ψ x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hs]
      simp only [euclideanSq, dot, gradient, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hgi]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (ζ x * (coordinateDerivative i (v n) x - Dψ x i) -
          coordinateDerivative i ζ x * (v n x - ψ x)),
        mul_le_mul_of_nonneg_right (hζ2 x) (sq_nonneg (coordinateDerivative i (v n) x - Dψ x i)),
        mul_le_mul_of_nonneg_right (hdζ2 i x) (sq_nonneg (v n x - ψ x))]
    have hT : Tendsto (fun n => 2 * M ^ 2 * (∫ x in U, euclideanSq (gradient (v n) x - Dψ x)) +
        2 * (d : ℝ) * M' ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2) atTop (𝓝 0) := by
      have := (hvD.const_mul (2 * M ^ 2)).add (hvψ.const_mul (2 * (d : ℝ) * M' ^ 2))
      rwa [mul_zero, mul_zero, add_zero] at this
    refine squeeze_zero
      (g := fun n => 2 * M ^ 2 * (∫ x in U, euclideanSq (gradient (v n) x - Dψ x)) +
        2 * (d : ℝ) * M' ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2)
      (fun n => integral_nonneg fun x => euclideanSq_nonneg _) (fun n => ?_) hT
    show ∫ x in V, euclideanSq (gradient (fun y => ζ y * v n y) x -
        (ζ x • Dψ x + ψ x • gradient ζ x)) ≤
      2 * M ^ 2 * (∫ x in U, euclideanSq (gradient (v n) x - Dψ x)) +
        2 * (d : ℝ) * M' ^ 2 * ∫ x in U, (v n x - ψ x) ^ 2
    have I3 : Integrable (fun x => 2 * M ^ 2 * euclideanSq (gradient (v n) x - Dψ x) +
        2 * (d : ℝ) * M' ^ 2 * (v n x - ψ x) ^ 2) (volume.restrict U) :=
      ((I1 n).const_mul _).add ((I2 n).const_mul _)
    have hc1 : (0 : ℝ) ≤ 2 * M ^ 2 := by positivity
    have hc2 : (0 : ℝ) ≤ 2 * (d : ℝ) * M' ^ 2 := by positivity
    calc ∫ x in V, euclideanSq (gradient (fun y => ζ y * v n y) x -
          (ζ x • Dψ x + ψ x • gradient ζ x))
        ≤ ∫ x in V, (2 * M ^ 2 * euclideanSq (gradient (v n) x - Dψ x) +
            2 * (d : ℝ) * M' ^ 2 * (v n x - ψ x) ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => euclideanSq_nonneg _)
            (I3.mono_measure hμ) (Eventually.of_forall fun x => key n x)
      _ ≤ ∫ x in U, (2 * M ^ 2 * euclideanSq (gradient (v n) x - Dψ x) +
            2 * (d : ℝ) * M' ^ 2 * (v n x - ψ x) ^ 2) :=
          setIntegral_mono_set I3 (Eventually.of_forall fun x =>
              add_nonneg (mul_nonneg hc1 (euclideanSq_nonneg _)) (mul_nonneg hc2 (sq_nonneg _)))
            (Eventually.of_forall fun x hx => hVU hx)
      _ = _ := by
          rw [integral_add ((I1 n).const_mul _) ((I2 n).const_mul _), integral_const_mul,
            integral_const_mul]

/-- **Localization in `H¹₀(U)`**: `ζψ ∈ H¹₀(U)` with gradient `ζ∇ψ + ψ∇ζ` for `ψ ∈ H¹₀(U)` and
`ζ` smooth with compact support. -/
theorem H01.smooth_mul {U : Set (Vec d)} {ψ ζ : Vec d → ℝ} {Dψ : Vec d → Vec d}
    (hψ : H01 U ψ Dψ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    H01 U (fun x => ζ x * ψ x) (fun x => ζ x • Dψ x + ψ x • gradient ζ x) :=
  hψ.smooth_mul_of_subset hζ hζc subset_rfl Set.inter_subset_right

/-- **The localized equation.** If `-∇·B∇ψ = h` weakly in `U` (with `B∇ψ` and `h` locally
integrable in `U`) and `ζ` is smooth with compact support, then
`-∇·B∇(ζψ) = ζh - B∇ψ·∇ζ - ∇·(ψ B∇ζ)` weakly in `U`, where `∇(ζψ) = ζ∇ψ + ψ∇ζ`: the field
`B∇(ζψ) - ψ B∇ζ` has weak divergence `-(ζh - B∇ψ·∇ζ)` in `U`. No symmetry or ellipticity of `B`
is used. -/
theorem hasWeakDivergence_mulVec_smooth_mul {U : Set (Vec d)} {b : Vec d → Mat d}
    {h ψ ζ : Vec d → ℝ} {Dψ : Vec d → Vec d}
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (Dψ x)) (fun x => -h x))
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) :
    HasWeakDivergence U
      (fun x => (b x).mulVec (ζ x • Dψ x + ψ x • gradient ζ x) - ψ x • (b x).mulVec (gradient ζ x))
      (fun x => -(ζ x * h x - dot ((b x).mulVec (Dψ x)) (gradient ζ x))) := by
  have H := hdiv.smooth_smul hζ hζc
  have e1 : (fun x => (b x).mulVec (ζ x • Dψ x + ψ x • gradient ζ x) -
      ψ x • (b x).mulVec (gradient ζ x)) = fun x => ζ x • (b x).mulVec (Dψ x) := by
    funext x
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_sub_cancel_right]
  have e2 : (fun x => -(ζ x * h x - dot ((b x).mulVec (Dψ x)) (gradient ζ x))) =
      fun x => ζ x * -h x + dot ((b x).mulVec (Dψ x)) (gradient ζ x) := by
    funext x
    ring
  rw [e1, e2]
  exact H

end QSH
