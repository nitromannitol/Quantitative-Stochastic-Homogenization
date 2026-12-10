import QuantitativeStochasticHomogenization.AppB.PropositionB18C11
import QuantitativeStochasticHomogenization.AppB.SmoothConvexApprox
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.AppB.HalfBallH2
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices
import QuantitativeStochasticHomogenization.Ch01.Sec04.SubcubeAverages
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests

/-!
# Proposition B.18 on bounded convex domains, from Kadlec's inequality

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.18 (global `H²` estimate) on bounded convex domains. The book cites
Grisvard, *Elliptic Problems in Nonsmooth Domains*, 3.1.2.1; the route is Grisvard's (plan
`plans/qsh-appB-18-14-plan.md`, "B.18 on convex domains", row K4; ruling `RULING-B18-B14.md`):
approximate `U` from inside by smooth convex domains `U_m` (`exists_smoothConvexDomain_approx`),
solve `-Δu_m = f` in `H¹₀(U_m)`, use `u_m ∈ H²(U_m)` (the `C^{1,1}` case,
`proposition_B_18_matrix_c11`) and Kadlec's inequality `‖∇²u_m‖_{L²(U_m)} ≤ ‖Δu_m‖_{L²(U_m)}`
on `U_m`, and pass to the limit:

* `u_m → u` in `H¹`: `∇u - ∇u_m` is orthogonal in `L²(U_m)` to the gradients of `H¹₀(U_m)`, and a
  test function close to `u` in `H¹₀(U)` lies in `H¹₀(U_m)` for `m` large
  (`tendsto_integral_euclideanSq_sub_of_exhaustion`);
* `u - u_m` is harmonic in `U_m`, so the interior estimate (Lemma B.17,
  `exists_isW2p_of_hasWeakDivergence_of_isCompact_closure`) gives `∇²u_m → ∇²u` in `L²(U_{m₀})`;
* the bound `∫_{U_{m₀}} |∇²u|² ≤ ∫_U f²` passes to the limit (`exists_isW2p_inner_of_kadlec`),
  and the bounds on the `U_m` glue to `u ∈ H²(U)` (`exists_isW2p_of_exhaustion`).

The limit is taken by `H¹` convergence and Lemma B.17 on `u - u_m` (plan row K4) rather than by
a uniform `H²` bound and weak compactness.

Filled gap / cited proof (AKM.txt 28572–28586 cites Grisvard; route per `RULING-B18-B14.md` §2).

Kadlec's inequality on smooth convex domains (plan rows K2, K3) is a hypothesis here
(`KadlecInequality`, in the form of row K3: `∫_V |∇²u|² ≤ ∫_V (Δu)²` for `u ∈ H²(V) ∩ H¹₀(V)`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Kadlec's inequality -/

/-- **Kadlec's inequality on `V`** (Grisvard 3.1.2.1; plan row K3): for every `u ∈ H²(V) ∩ H¹₀(V)`,
`‖∇²u‖_{L²(V)} ≤ ‖Δu‖_{L²(V)}`, written with the squares of the norms. -/
def KadlecInequality (V : Set (Vec d)) : Prop :=
  ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d), H01 V u Du →
    IsW2p V 2 u Du D2u →
    ∫ x in V, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2 ≤ ∫ x in V, (∑ k : Fin d, D2u k x k) ^ 2

/-! ## Pointwise algebra -/

private theorem k4_euclideanSq_add_two_dot_le (a b : Vec d) :
    euclideanSq a + 2 * dot a (b - a) ≤ euclideanSq b := by
  have h : euclideanSq b - euclideanSq a - 2 * dot a (b - a) = ∑ i, (b i - a i) ^ 2 := by
    simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ ∑ i, (b i - a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem k4_dot_sub_left (a b c : Vec d) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem k4_euclideanSq_sub_comm (a b : Vec d) :
    euclideanSq (a - b) = euclideanSq (b - a) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem k4_locallyIntegrableOn_finsetSum {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    {f : ι → Vec d → ℝ} (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) U volume) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using
      (locallyIntegrableOn_zero : LocallyIntegrableOn (fun _ : Vec d => (0 : ℝ)) U volume)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem k4_hasWeakGradient_sub {S : Set (Vec d)} {u v : Vec d → ℝ} {g h : Vec d → Vec d}
    (hu : HasWeakGradient S u g) (hv : HasWeakGradient S v h) :
    HasWeakGradient S (fun x => u x - v x) (fun x => g x - h x) := fun i =>
  ⟨(hu i).1.sub (hv i).1, (hu i).2.1.sub (hv i).2.1, fun φ hφ => by
    have e1 := (hu i).2.2 φ hφ
    have e2 := (hv i).2.2 φ hφ
    have i1 := integrableOn_mul_spatialTest (hu i).1 (isSpatialTest_coordinateDerivative hφ i)
    have i2 := integrableOn_mul_spatialTest (hv i).1 (isSpatialTest_coordinateDerivative hφ i)
    have i3 := integrableOn_mul_spatialTest (hu i).2.1 hφ
    have i4 := integrableOn_mul_spatialTest (hv i).2.1 hφ
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub i1 i2, integral_sub i3 i4, e1, e2]
    ring⟩

/-- `∫ |a|² ≤ ∫ |b|²` when `a ⊥ b - a` in `L²`. -/
private theorem k4_integral_euclideanSq_le {S : Set (Vec d)} {a b : Vec d → Vec d}
    (ha : MemLp a 2 (volume.restrict S)) (hb : MemLp b 2 (volume.restrict S))
    (horth : ∫ x in S, dot (a x) (b x - a x) = 0) :
    ∫ x in S, euclideanSq (a x) ≤ ∫ x in S, euclideanSq (b x) := by
  have hia := integrable_euclideanSq_of_memLp ha
  have hib := integrable_euclideanSq_of_memLp hb
  have hid : Integrable (fun x => dot (a x) (b x - a x)) (volume.restrict S) :=
    integrable_dot_of_memLp_two ha (hb.sub ha)
  have h : ∫ x in S, (euclideanSq (a x) + 2 * dot (a x) (b x - a x)) ≤
      ∫ x in S, euclideanSq (b x) :=
    integral_mono (hia.add (hid.const_mul 2)) hib fun x =>
      k4_euclideanSq_add_two_dot_le (a x) (b x)
  rw [integral_add hia (hid.const_mul 2), integral_const_mul, horth, mul_zero, add_zero] at h
  exact h

/-! ## The trace of the weak Hessian -/

/-- The trace of a weak Hessian is a weak divergence of the weak gradient. -/
theorem hasWeakDivergence_trace_of_isW2p {V : Set (Vec d)} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (h : IsW2p V 2 u Du D2u) :
    HasWeakDivergence V Du (fun x => ∑ k : Fin d, D2u k x k) := by
  have hloc : ∀ k, LocallyIntegrableOn (fun x => Du x k) V volume := fun k => ((h.2 k).2.2 k).1
  have hloc2 : ∀ k, LocallyIntegrableOn (fun x => D2u k x k) V volume := fun k =>
    ((h.2 k).2.2 k).2.1
  refine ⟨hloc, k4_locallyIntegrableOn_finsetSum _ fun k _ => hloc2 k, fun φ hφ => ?_⟩
  have i1 : ∀ k, IntegrableOn (fun x => Du x k * coordinateDerivative k φ x) V volume := fun k =>
    integrableOn_mul_spatialTest (hloc k) (isSpatialTest_coordinateDerivative hφ k)
  have i2 : ∀ k, IntegrableOn (fun x => D2u k x k * φ x) V volume := fun k =>
    integrableOn_mul_spatialTest (hloc2 k) hφ
  have e1 : (∫ x in V, dot (Du x) (gradient φ x)) =
      ∑ k : Fin d, ∫ x in V, Du x k * coordinateDerivative k φ x := by
    rw [← integral_finsetSum _ fun k _ => i1 k]
    rfl
  have e2 : (∫ x in V, (∑ k : Fin d, D2u k x k) * φ x) =
      ∑ k : Fin d, ∫ x in V, D2u k x k * φ x := by
    rw [← integral_finsetSum _ fun k _ => i2 k]
    simp only [Finset.sum_mul]
  rw [e1, e2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => ((h.2 k).2.2 k).2.2 φ hφ

/-- On an open set, the trace of a weak Hessian equals the weak Laplacian almost everywhere. -/
theorem ae_trace_eq_of_isW2p {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (h : IsW2p V 2 u Du D2u) {g : Vec d → ℝ}
    (hg : HasWeakDivergence V Du g) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → ∑ k : Fin d, D2u k x k = g x :=
  (hasWeakDivergence_trace_of_isW2p h).ae_eq hV hg

/-! ## Convergence of the approximating solutions in `H¹` -/

/-- **`u_m → u` in `H¹`.** Let `V_m ⊆ U` be open sets of finite measure, increasing, such that every
compact subset of `U` lies in some `V_m`. If `u ∈ H¹₀(U)` and `u_m ∈ H¹₀(V_m)` solve `-Δ = f` in
`U`, resp. `V_m`, then `∫_{V_m} |∇u - ∇u_m|² → 0`. -/
theorem tendsto_integral_euclideanSq_sub_of_exhaustion {U : Set (Vec d)}
    {V : ℕ → Set (Vec d)} (hVo : ∀ m, IsOpen (V m)) (hVt : ∀ m, volume (V m) ≠ ⊤)
    (hVU : ∀ m, V m ⊆ U) (hmono : Monotone V) (hK : ∀ K, IsCompact K → K ⊆ U → ∃ m, K ⊆ V m)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : H01 U u Du) (hdiv : HasWeakDivergence U Du (fun x => -f x))
    {w : ℕ → Vec d → ℝ} {Dw : ℕ → Vec d → Vec d} (hw : ∀ m, H01 (V m) (w m) (Dw m))
    (hwdiv : ∀ m, HasWeakDivergence (V m) (Dw m) (fun x => -f x)) :
    Tendsto (fun m => ∫ x in V m, euclideanSq (Du x - Dw m x)) atTop (𝓝 0) := by
  have hnn : ∀ m, 0 ≤ ∫ x in V m, euclideanSq (Du x - Dw m x) := fun m =>
    integral_nonneg fun x => (euclideanSq_nonneg _)
  -- the comparison with a test function supported in `V_m`
  have key : ∀ m (φ : Vec d → ℝ), IsSpatialTest (V m) φ →
      ∫ x in V m, euclideanSq (Du x - Dw m x) ≤
        ∫ x in V m, euclideanSq (Du x - gradient φ x) := by
    intro m φ hφ
    have hφH : H01 (V m) φ (gradient φ) :=
      CauchyDirichlet.H01_of_contDiff_one (hVo m) (hVt m)
        (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 hφ.2.2
    have hψ := (hw m).sub hφH
    have hrestr : volume.restrict (V m) ≤ volume.restrict U := Measure.restrict_mono (hVU m) le_rfl
    have hDu : MemLp Du 2 (volume.restrict (V m)) := hu.2.1.mono_measure hrestr
    have hfm : MemLp (fun x => -f x) 2 (volume.restrict (V m)) := (hf.mono_measure hrestr).neg
    have e1 := (hdiv.mono' (hVU m)).setIntegral_dot_eq_neg_of_H01 hDu hfm hψ
    have e2 := (hwdiv m).setIntegral_dot_eq_neg_of_H01 (hw m).2.1 hfm hψ
    have hG : MemLp (fun x => Dw m x - gradient φ x) 2 (volume.restrict (V m)) :=
      (hw m).2.1.sub hφH.2.1
    refine k4_integral_euclideanSq_le (hDu.sub (hw m).2.1) (hDu.sub hφH.2.1) ?_
    have e3 : (fun x => dot (Du x - Dw m x) ((Du x - gradient φ x) - (Du x - Dw m x))) =
        fun x => dot (Du x) (Dw m x - gradient φ x) - dot (Dw m x) (Dw m x - gradient φ x) := by
      funext x
      rw [show (Du x - gradient φ x) - (Du x - Dw m x) = Dw m x - gradient φ x by abel,
        k4_dot_sub_left]
    rw [e3, integral_sub (integrable_dot_of_memLp_two hDu hG)
      (integrable_dot_of_memLp_two (hw m).2.1 hG), e1, e2, sub_self]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ, hφε⟩ := hu.exists_test_lt hε
  obtain ⟨N, hN⟩ := hK (tsupport φ) hφ.2.1 hφ.2.2
  refine ⟨N, fun m hm => ?_⟩
  have hφm : IsSpatialTest (V m) φ := ⟨hφ.1, hφ.2.1, hN.trans (hmono hm)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn m)]
  have hint : Integrable (fun x => euclideanSq (gradient φ x - Du x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp ((hφ.memLp_gradient _).sub hu.2.1)
  calc ∫ x in V m, euclideanSq (Du x - Dw m x) ≤ ∫ x in V m, euclideanSq (Du x - gradient φ x) :=
        key m φ hφm
    _ = ∫ x in V m, euclideanSq (gradient φ x - Du x) := by
        simp only [k4_euclideanSq_sub_comm (Du _)]
    _ ≤ ∫ x in U, euclideanSq (gradient φ x - Du x) :=
        setIntegral_mono_set hint (Eventually.of_forall fun x => euclideanSq_nonneg _)
          (Eventually.of_forall (hVU m))
    _ < ε := hφε

/-! ## The Hessian bound on a fixed inner domain -/

private theorem k4_sq_add_le (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have key : (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by
    field_simp
    ring
  have : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  linarith

private theorem k4_sum_sq_add_le (a b : Fin d → Vec d) {ε : ℝ} (hε : 0 < ε) :
    ∑ k : Fin d, ∑ j : Fin d, (a k j + b k j) ^ 2 ≤
      (1 + ε) * ∑ k : Fin d, ∑ j : Fin d, a k j ^ 2 +
        (1 + 1 / ε) * ∑ k : Fin d, ∑ j : Fin d, b k j ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => k4_sq_add_le _ _ hε

private theorem k4_integrable_sum_sq {S : Set (Vec d)} {a : Fin d → Vec d → Vec d}
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict S)) :
    Integrable (fun x => ∑ k : Fin d, ∑ j : Fin d, a k x j ^ 2) (volume.restrict S) :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => ((ha k).eval j).integrable_sq

/-- The splitting `|a + b|² ≤ (1 + ε)|a|² + (1 + ε⁻¹)|b|²`, integrated. -/
private theorem k4_integral_sum_sq_le {S : Set (Vec d)} {D2u a b : Fin d → Vec d → Vec d}
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict S)) (hb : ∀ k, MemLp (b k) 2 (volume.restrict S))
    (hae : ∀ᵐ x ∂(volume.restrict S), ∀ k, D2u k x = a k x + b k x) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in S, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2 ≤
      (1 + ε) * (∫ x in S, ∑ k : Fin d, ∑ j : Fin d, a k x j ^ 2) +
        (1 + 1 / ε) * ∑ k : Fin d, ∑ j : Fin d, ∫ x in S, b k x j ^ 2 := by
  have hia := k4_integrable_sum_sq ha
  have hib := k4_integrable_sum_sq hb
  calc ∫ x in S, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2
      ≤ ∫ x in S, ((1 + ε) * ∑ k : Fin d, ∑ j : Fin d, a k x j ^ 2 +
          (1 + 1 / ε) * ∑ k : Fin d, ∑ j : Fin d, b k x j ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
          Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          ((hia.const_mul _).add (hib.const_mul _)) (hae.mono fun x hx => ?_)
        simp only [hx, Pi.add_apply]
        exact k4_sum_sq_add_le (fun k => a k x) (fun k => b k x) hε
    _ = (1 + ε) * (∫ x in S, ∑ k : Fin d, ∑ j : Fin d, a k x j ^ 2) +
          (1 + 1 / ε) * ∑ k : Fin d, ∑ j : Fin d, ∫ x in S, b k x j ^ 2 := by
        rw [integral_add (hia.const_mul _) (hib.const_mul _), integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun k _ =>
            integrable_finsetSum _ fun j _ => ((hb k).eval j).integrable_sq]
        rw [Finset.sum_congr rfl fun k _ =>
          integral_finsetSum _ fun j _ => ((hb k).eval j).integrable_sq]

/-- `A ≤ F` when `A ≤ (1 + ε) F` for every `ε > 0` and `F ≥ 0`. -/
private theorem k4_le_of_forall_one_add_mul {A F : ℝ} (hF : 0 ≤ F)
    (h : ∀ ε : ℝ, 0 < ε → A ≤ (1 + ε) * F) : A ≤ F := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (A - F) / (F + 1) := div_pos (by linarith) (by linarith)
  have h1 := h _ hε
  have h2 : (1 + (A - F) / (F + 1)) * F = F + (A - F) * (F / (F + 1)) := by
    field_simp
  have h3 : F / (F + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h4 : (A - F) * (F / (F + 1)) < A - F := by
    have := mul_lt_mul_of_pos_left h3 (sub_pos.2 hlt)
    linarith
  linarith

/-- The solutions on the smooth convex domains of `exists_smoothConvexDomain_approx`, with their
weak Hessians and Kadlec's bound. -/
private theorem k4_exists_solutions (hd : 2 ≤ d) {U : Set (Vec d)} {V : ℕ → Set (Vec d)}
    (hVs : ∀ m, IsSmoothConvexDomain (V m)) (hVb : ∀ m, Bornology.IsBounded (V m))
    (hVU : ∀ m, V m ⊆ U)
    (hK : ∀ W : Set (Vec d), IsSmoothConvexDomain W → Bornology.IsBounded W → KadlecInequality W)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∃ (w : ℕ → Vec d → ℝ) (Dw : ℕ → Vec d → Vec d) (D2w : ℕ → Fin d → Vec d → Vec d),
      (∀ m, H01 (V m) (w m) (Dw m)) ∧ (∀ m, HasWeakDivergence (V m) (Dw m) (fun x => -f x)) ∧
      (∀ m, IsW2p (V m) 2 (w m) (Dw m) (D2w m)) ∧
      ∀ m, ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, D2w m k x j ^ 2 ≤ ∫ x in U, f x ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hone : ∀ v : Vec d, (1 : Mat d).mulVec v = v := fun v => Matrix.one_mulVec v
  have hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ ((1 : Mat d).mulVec ξ) ∧
      dot ξ ((1 : Mat d).mulVec ξ) ≤ 1 * euclideanSq ξ := fun ξ => by
    rw [hone, one_mul, euclideanSq]
    exact ⟨le_rfl, le_rfl⟩
  have hfm : ∀ m, MemLp f 2 (volume.restrict (V m)) := fun m =>
    hf.mono_measure (Measure.restrict_mono (hVU m) le_rfl)
  have hsol : ∀ m, ∃ (w : Vec d → ℝ) (Dw : Vec d → Vec d), H01 (V m) w Dw ∧
      HasWeakDivergence (V m) Dw (fun x => -f x) := by
    intro m
    obtain ⟨C, -, H⟩ := exists_dual_dirichlet_solution_const (hVb m)
    obtain ⟨w, Dw, hs, -⟩ := H le_rfl Matrix.transpose_one hell (hfm m)
    refine ⟨w, Dw, hs.1, ?_⟩
    have h3 := hs.2.2
    simp only [hone] at h3
    exact h3
  choose w Dw hw hwdiv using hsol
  have hhess : ∀ m, ∃ D2w : Fin d → Vec d → Vec d, IsW2p (V m) 2 (w m) (Dw m) D2w := by
    intro m
    obtain ⟨C, -, H⟩ := proposition_B_18_matrix_c11 hd 1 (V m) (hVb m) ((hVs m).isCkAlphaDomain 1)
    have hdiv' :
        HasWeakDivergence (V m) (fun x => (1 : Mat d).mulVec (Dw m x)) (fun x => -f x) := by
      simp only [hone]
      exact hwdiv m
    obtain ⟨D2w, hD2w, -⟩ := H 1 Matrix.transpose_one hell f (hfm m) (w m) (Dw m) (hw m) hdiv'
    exact ⟨D2w, hD2w⟩
  choose D2w hD2w using hhess
  refine ⟨w, Dw, D2w, hw, hwdiv, hD2w, fun m => ?_⟩
  have hVo : IsOpen (V m) := (hVs m).1
  have htr := ae_trace_eq_of_isW2p hVo (hD2w m) (hwdiv m)
  calc ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, D2w m k x j ^ 2
      ≤ ∫ x in V m, (∑ k : Fin d, D2w m k x k) ^ 2 :=
        hK (V m) (hVs m) (hVb m) (w m) (Dw m) (D2w m) (hw m) (hD2w m)
    _ = ∫ x in V m, f x ^ 2 := by
        refine setIntegral_congr_ae hVo.measurableSet (htr.mono fun x hx hxV => ?_)
        rw [hx hxV, neg_sq]
    _ ≤ ∫ x in U, f x ^ 2 :=
        setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
          (Eventually.of_forall (hVU m))

/-- **The Hessian bound on an inner domain** (plan row K4). Let `U` be a nonempty bounded convex
open set, `d ≥ 2`, and assume Kadlec's inequality on bounded smooth convex domains. If `u ∈ H¹₀(U)`
solves `-Δu = f` with `f ∈ L²(U)`, then there are smooth convex domains `V_m` exhausting `U` such
that on each `V_m`, `u ∈ H²(V_m)` with `∫_{V_m} |∇²u|² ≤ ∫_U f²`. -/
theorem exists_isW2p_inner_of_kadlec (hd : 2 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : U.Nonempty) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hK : ∀ W : Set (Vec d), IsSmoothConvexDomain W → Bornology.IsBounded W → KadlecInequality W)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : H01 U u Du) (hdiv : HasWeakDivergence U Du (fun x => -f x)) :
    ∃ V : ℕ → Set (Vec d), (∀ m, IsSmoothConvexDomain (V m)) ∧ (∀ m, V m ⊆ U) ∧ Monotone V ∧
      ⋃ m, V m = U ∧ (∀ K, IsCompact K → K ⊆ U → ∃ m, K ⊆ V m) ∧
      ∀ m, ∃ D2u : Fin d → Vec d → Vec d, IsW2p (V m) 2 u Du D2u ∧
        ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2 ≤ ∫ x in U, f x ^ 2 := by
  obtain ⟨V, hVs, -, hVcl, hmono, hunion, hKc⟩ := exists_smoothConvexDomain_approx hUo hne hc hb
  have hVU : ∀ m, V m ⊆ U := fun m => subset_closure.trans (hVcl m)
  have hVb : ∀ m, Bornology.IsBounded (V m) := fun m => hb.subset (hVU m)
  have hVo : ∀ m, IsOpen (V m) := fun m => (hVs m).1
  have hVt : ∀ m, volume (V m) ≠ ⊤ := fun m => (hVb m).measure_lt_top.ne
  obtain ⟨w, Dw, D2w, hw, hwdiv, hD2w, hKad⟩ := k4_exists_solutions hd hVs hVb hVU hK hf
  have hE :=
    tendsto_integral_euclideanSq_sub_of_exhaustion hVo hVt hVU hmono hKc hf hu hdiv hw hwdiv
  refine ⟨V, hVs, hVU, hmono, hunion, hKc, fun m₀ => ?_⟩
  set F : ℝ := ∫ x in U, f x ^ 2 with hFdef
  have hF : 0 ≤ F := integral_nonneg fun x => sq_nonneg _
  -- the interior estimate for the harmonic differences `u - w m` on `V m₀ ⋐ V m₁`
  obtain ⟨m₁, hm₁⟩ := hKc (closure (V m₀)) (hVb m₀).isCompact_closure (hVcl m₀)
  obtain ⟨C, hC, HC⟩ := exists_isW2p_of_hasWeakDivergence_of_isCompact_closure (hVo m₁)
    (hVb m₀).isCompact_closure hm₁ 1 0
  have hrU : ∀ m, volume.restrict (V m) ≤ volume.restrict U := fun m =>
    Measure.restrict_mono (hVU m) le_rfl
  have hdiff : ∀ m, m₁ ≤ m → ∃ D2e : Fin d → Vec d → Vec d,
      IsW2p (V m₀) 2 (fun x => u x - w m x) (fun x => Du x - Dw m x) D2e ∧
      ∀ j k : Fin d, ∫ x in V m₀, D2e j x k ^ 2 ≤
        C * ∫ x in V m, euclideanSq (Du x - Dw m x) := by
    intro m hm
    have h1m : V m₁ ⊆ V m := hmono hm
    have hr1 : volume.restrict (V m₁) ≤ volume.restrict (V m) := Measure.restrict_mono h1m le_rfl
    have hH1 : H1 (V m₁) (fun x => u x - w m x) (fun x => Du x - Dw m x) :=
      ⟨(hu.1.mono_measure (hr1.trans (hrU m))).sub ((hw m).1.mono_measure hr1),
        (hu.2.1.mono_measure (hr1.trans (hrU m))).sub ((hw m).2.1.mono_measure hr1),
        k4_hasWeakGradient_sub (hu.2.2.1.mono (h1m.trans (hVU m))) ((hw m).2.2.1.mono h1m)⟩
    have hmem0 : MemLp (fun _ : Vec d => (0 : ℝ)) 2 (volume.restrict (V m₁)) := MemLp.zero'
    have hdivm : HasWeakDivergence (V m₁) (fun x => (1 : Mat d) *ᵥ (Du x - Dw m x))
        (fun _ => -(0 : ℝ)) := by
      have h := (hdiv.mono' (h1m.trans (hVU m))).sub ((hwdiv m).mono' h1m)
      have e1 : (fun x => (1 : Mat d) *ᵥ (Du x - Dw m x)) = fun x => Du x - Dw m x :=
        funext fun x => Matrix.one_mulVec _
      have e2 : (fun _ : Vec d => -(0 : ℝ)) = fun x => -f x - -f x := funext fun x => by ring
      rw [e1, e2]
      exact h
    obtain ⟨D2e, hD2e, hbd⟩ := HC (fun _ => 1) (fun x => u x - w m x) (fun x => Du x - Dw m x)
      (fun _ => 0) (fun x _ ξ => by rw [Matrix.one_mulVec]; exact le_rfl)
      (fun x _ ξ => by rw [Matrix.one_mulVec, one_mul])
      (fun x _ y _ ξ => by simp [euclideanNorm, euclideanSq, dot]) hH1 hmem0 hdivm
    refine ⟨D2e, hD2e, fun j k => (hbd j k).trans ?_⟩
    have hint : Integrable (fun x => euclideanSq (Du x - Dw m x)) (volume.restrict (V m)) :=
      integrable_euclideanSq_of_memLp ((hu.2.1.mono_measure (hrU m)).sub (hw m).2.1)
    have h0 : ∫ x in V m₁, ((fun _ : Vec d => (0 : ℝ)) x) ^ 2 = 0 := by simp
    rw [h0, add_zero]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint
      (Eventually.of_forall fun x => euclideanSq_nonneg _) (Eventually.of_forall h1m)) hC
  have hsub : ∀ m, m₁ ≤ m → V m₀ ⊆ V m := fun m hm =>
    (subset_closure.trans hm₁).trans (hmono hm)
  have hW2 : ∀ m, m₁ ≤ m → ∀ D2e : Fin d → Vec d → Vec d,
      IsW2p (V m₀) 2 (fun x => u x - w m x) (fun x => Du x - Dw m x) D2e →
      IsW2p (V m₀) 2 u Du (fun k x => D2w m k x + D2e k x) := fun m hm D2e hD2e =>
    (((hD2w m).mono (hsub m hm)).add hD2e).congr_ae
      (Eventually.of_forall fun x => by dsimp only; ring)
      (Eventually.of_forall fun x => by dsimp only; abel) fun k => EventuallyEq.rfl
  obtain ⟨D2e₁, hD2e₁, -⟩ := hdiff m₁ le_rfl
  have hD2u := hW2 m₁ le_rfl D2e₁ hD2e₁
  refine ⟨fun k x => D2w m₁ k x + D2e₁ k x, hD2u, ?_⟩
  refine k4_le_of_forall_one_add_mul hF fun ε hε => ?_
  have hlim : Tendsto (fun m => (1 + ε) * F + (1 + 1 / ε) * ((d : ℝ) * d *
      (C * ∫ x in V m, euclideanSq (Du x - Dw m x)))) atTop (𝓝 ((1 + ε) * F)) := by
    have h := (((hE.const_mul C).const_mul ((d : ℝ) * d)).const_mul (1 + 1 / ε)).const_add
      ((1 + ε) * F)
    simpa using h
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨m₁, fun m hm => ?_⟩)
  obtain ⟨D2e, hD2e, hbd⟩ := hdiff m hm
  have hWm := hW2 m hm D2e hD2e
  have hae0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V m₀ → ∀ k,
      D2w m₁ k x + D2e₁ k x = D2w m k x + D2e k x := by
    filter_upwards [ae_all_iff.2 fun k =>
      HasWeakGradient.ae_eq (hVo m₀) (hD2u.2 k).2.2 (hWm.2 k).2.2] with x hx hxV k
    exact hx k hxV
  have hae := (ae_restrict_iff' (hVo m₀).measurableSet).2 hae0
  have hrs : volume.restrict (V m₀) ≤ volume.restrict (V m) :=
    Measure.restrict_mono (hsub m hm) le_rfl
  have hA := k4_integral_sum_sq_le (D2u := fun k x => D2w m₁ k x + D2e₁ k x)
    (fun k => ((hD2w m).2 k).2.1.mono_measure hrs) (fun k => (hD2e.2 k).2.1) hae hε
  have h1 : ∫ x in V m₀, ∑ k : Fin d, ∑ j : Fin d, D2w m k x j ^ 2 ≤ F :=
    (setIntegral_mono_set (k4_integrable_sum_sq fun k => ((hD2w m).2 k).2.1)
      (Eventually.of_forall fun x => Finset.sum_nonneg fun k _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Eventually.of_forall (hsub m hm))).trans (hKad m)
  have h2 : ∑ k : Fin d, ∑ j : Fin d, ∫ x in V m₀, D2e k x j ^ 2 ≤
      (d : ℝ) * d * (C * ∫ x in V m, euclideanSq (Du x - Dw m x)) := by
    calc ∑ k : Fin d, ∑ j : Fin d, ∫ x in V m₀, D2e k x j ^ 2
        ≤ ∑ k : Fin d, ∑ j : Fin d, C * ∫ x in V m, euclideanSq (Du x - Dw m x) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hbd k j
      _ = (d : ℝ) * d * (C * ∫ x in V m, euclideanSq (Du x - Dw m x)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε1 : 0 ≤ 1 + 1 / ε := by positivity
  have hε0 : 0 ≤ 1 + ε := by linarith
  exact hA.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hε0)
    (mul_le_mul_of_nonneg_left h2 hε1))

/-! ## Gluing the Hessians of the inner domains -/

/-- A function vanishing outside `V ⊆ U` has the same integral over `V` and over `U`. -/
private theorem k4_setIntegral_eq_of_forall_notMem {V U : Set (Vec d)} (hVU : V ⊆ U)
    {g : Vec d → ℝ} (hg : ∀ x, x ∉ V → g x = 0) : ∫ x in U, g x = ∫ x in V, g x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x fun h => hx (hVU h),
    setIntegral_eq_integral_of_forall_compl_eq_zero hg]

/-- **Gluing.** Let `V_m` be increasing open sets with union `U`, such that every compact subset of
`U` lies in some `V_m`. If `u ∈ H¹(U)`, and on each `V_m` the function `u` has a weak Hessian
`D2_m ∈ L²(V_m)` with `∫_{V_m} |D2_m|² ≤ F`, then `u ∈ H²(U)` with a weak Hessian `D2u` such that
`∫_U |D2u|² ≤ F`. -/
theorem exists_isW2p_of_exhaustion {U : Set (Vec d)} {V : ℕ → Set (Vec d)}
    (hVo : ∀ m, IsOpen (V m)) (hmono : Monotone V) (hunion : ⋃ m, V m = U)
    (hK : ∀ K, IsCompact K → K ⊆ U → ∃ m, K ⊆ V m) (hUt : volume U ≠ ⊤) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : IsW1p U 2 u Du) {D2 : ℕ → Fin d → Vec d → Vec d}
    (hW : ∀ m, IsW2p (V m) 2 u Du (D2 m)) {F : ℝ}
    (hbd : ∀ m, ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, D2 m k x j ^ 2 ≤ F) :
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧
      ∫ x in U, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2 ≤ F := by
  classical
  have hVU : ∀ m, V m ⊆ U := fun m => hunion ▸ subset_iUnion V m
  -- the glued Hessian: on `V_m \ V_{m-1}` it is `D2_m`
  let idx : Vec d → ℕ := fun x => if h : ∃ m, x ∈ V m then Nat.find h else 0
  let G : Fin d → Vec d → Vec d := fun k x => D2 (idx x) k x
  have hidx : ∀ x m, x ∈ V m → x ∈ V (idx x) := fun x m hx => by
    have h : ∃ m, x ∈ V m := ⟨m, hx⟩
    simp only [idx, h, ↓reduceDIte]
    exact Nat.find_spec h
  have hpair : ∀ n m, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V n → x ∈ V m →
      ∀ k, D2 n k x = D2 m k x := by
    intro n m
    have hmin : ∀ x, x ∈ V n → x ∈ V m → x ∈ V (min n m) := fun x hn hm => by
      rcases le_total n m with h | h
      · rw [min_eq_left h]; exact hn
      · rw [min_eq_right h]; exact hm
    filter_upwards [ae_all_iff.2 fun k => HasWeakGradient.ae_eq (hVo (min n m))
      (((hW n).mono (hmono (min_le_left n m))).2 k).2.2
      (((hW m).mono (hmono (min_le_right n m))).2 k).2.2] with x hx hxn hxm k
    exact hx k (hmin x hxn hxm)
  have hagree : ∀ m, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V m → ∀ k, G k x = D2 m k x := by
    intro m
    filter_upwards [ae_all_iff.2 fun n => hpair n m] with x hx hxm k
    exact hx (idx x) (hidx x m hxm) hxm k
  have hagreeR : ∀ m, ∀ᵐ x ∂(volume.restrict (V m)), ∀ k, G k x = D2 m k x := fun m =>
    (ae_restrict_iff' (hVo m).measurableSet).2 (hagree m)
  -- measurability on `U`
  have hmeasG : ∀ k j, AEStronglyMeasurable (fun x => G k x j) (volume.restrict U) := by
    intro k j
    rw [← hunion, aestronglyMeasurable_iUnion_iff]
    intro m
    refine (((hW m).2 k).2.1.eval j).aestronglyMeasurable.congr ?_
    filter_upwards [hagreeR m] with x hx
    rw [hx k]
  have hmeasg : AEStronglyMeasurable (fun x => ∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2)
      (volume.restrict U) := by
    rw [← hunion, aestronglyMeasurable_iUnion_iff]
    intro m
    refine (k4_integrable_sum_sq fun k => ((hW m).2 k).2.1).aestronglyMeasurable.congr ?_
    filter_upwards [hagreeR m] with x hx
    simp only [hx]
  -- the bound on each `V_m`
  have hgV : ∀ m, ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2 ≤ F := fun m => by
    have heq : ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2 =
        ∫ x in V m, ∑ k : Fin d, ∑ j : Fin d, D2 m k x j ^ 2 :=
      setIntegral_congr_ae (hVo m).measurableSet ((hagree m).mono fun x hx hxm => by
        simp only [hx hxm])
    rw [heq]
    exact hbd m
  have hgVi : ∀ m, Integrable (fun x => ∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2)
      (volume.restrict (V m)) := by
    intro m
    refine (k4_integrable_sum_sq fun k => ((hW m).2 k).2.1).congr ?_
    filter_upwards [hagreeR m] with x hx
    simp only [hx]
  have hnn : ∀ x, 0 ≤ ∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2 := fun x =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hF : 0 ≤ F := (integral_nonneg hnn).trans (hgV 0)
  have hlin : ∫⁻ x in U, ENNReal.ofReal (∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2) ≤
      ENNReal.ofReal F := by
    rw [← hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine iSup_le fun m => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgVi m) (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal (hgV m)
  have hgU : Integrable (fun x => ∑ k : Fin d, ∑ j : Fin d, G k x j ^ 2) (volume.restrict U) :=
    ⟨hmeasg, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hGL : ∀ k j, MemLp (fun x => G k x j) 2 (volume.restrict U) := by
    intro k j
    refine (memLp_two_iff_integrable_sq (hmeasG k j)).2 (hgU.mono' ((hmeasG k j).pow 2)
      (Eventually.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun j => G k x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun k => ∑ j : Fin d, G k x j ^ 2)
        (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  refine ⟨G, ⟨hu, fun k => ⟨hu.2.1.eval k, MemLp.of_eval fun j => hGL k j, fun i => ?_⟩⟩, ?_⟩
  · refine ⟨(hu.2.2 k).2.1,
      IntegrableOn.locallyIntegrableOn ((hGL k i).integrable one_le_two), fun φ hφ => ?_⟩
    obtain ⟨m, hm⟩ := hK (tsupport φ) hφ.2.1 hφ.2.2
    have hφm : IsSpatialTest (V m) φ := ⟨hφ.1, hφ.2.1, hm⟩
    have e := (((hW m).2 k).2.2 i).2.2 φ hφm
    have hz1 : ∀ x, x ∉ V m → coordinateDerivative i φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx
        ((isSpatialTest_coordinateDerivative hφm i).2.2 h)
    have hz2 : ∀ x, x ∉ V m → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hm h)
    have hc : ∫ x in V m, G k x i * φ x = ∫ x in V m, D2 m k x i * φ x :=
      setIntegral_congr_ae (hVo m).measurableSet ((hagree m).mono fun x hx hxm => by
        rw [hx hxm k])
    rw [k4_setIntegral_eq_of_forall_notMem (hVU m) fun x hx => by rw [hz1 x hx, mul_zero],
      k4_setIntegral_eq_of_forall_notMem (hVU m) fun x hx => by rw [hz2 x hx, mul_zero], e]
    congr 1
    exact hc.symm
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeasg]
    exact ENNReal.toReal_le_of_le_ofReal hF hlin

/-! ## Proposition B.18 on convex domains -/

/-- **Proposition B.18, Hessian bound, convex case, from Kadlec's inequality** (plan row K4). For
`d ≥ 2` and a nonempty bounded convex open `U`, assuming Kadlec's inequality on bounded smooth
convex domains: if `u ∈ H¹₀(U)` solves `-Δu = f` with `f ∈ L²(U)`, then `u ∈ H²(U)` and
`‖∇²u‖_{L²(U)} ≤ ‖f‖_{L²(U)}`. -/
theorem exists_isW2p_hessian_le_of_kadlec (hd : 2 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : U.Nonempty) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hK : ∀ W : Set (Vec d), IsSmoothConvexDomain W → Bornology.IsBounded W → KadlecInequality W)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : H01 U u Du) (hdiv : HasWeakDivergence U Du (fun x => -f x)) :
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧
      ∫ x in U, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2 ≤ ∫ x in U, f x ^ 2 := by
  obtain ⟨V, hVs, -, hmono, hunion, hKc, hloc⟩ :=
    exists_isW2p_inner_of_kadlec hd hUo hne hc hb hK hf hu hdiv
  choose D2 hD2 hbd using hloc
  exact exists_isW2p_of_exhaustion (fun m => (hVs m).1) hmono hunion hKc hb.measure_lt_top.ne
    ⟨hu.1, hu.2.1, hu.2.2.1⟩ hD2 hbd

private theorem k4_sq_le_sum_sum (a : Fin d → Vec d) (k j : Fin d) :
    a k j ^ 2 ≤ ∑ k : Fin d, ∑ j : Fin d, a k j ^ 2 :=
  (Finset.single_le_sum (f := fun j => a k j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ j : Fin d, a k j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- Each entry of a weak Hessian with `∫_U |D2u|² ≤ ∫_U f²` has `L²(U)` norm at most `‖f‖`. -/
private theorem k4_eLpNorm_entry_le {U : Set (Vec d)} {D2u : Fin d → Vec d → Vec d}
    (hD2 : ∀ k, MemLp (D2u k) 2 (volume.restrict U)) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U))
    (hbd : ∫ x in U, ∑ k : Fin d, ∑ j : Fin d, D2u k x j ^ 2 ≤ ∫ x in U, f x ^ 2) (k j : Fin d) :
    eLpNorm (fun x => D2u k x j) 2 (volume.restrict U) ≤ eLpNorm f 2 (volume.restrict U) := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq ((hD2 k).eval j),
    eLpNorm_two_eq_ofReal_sqrt_integral_sq hf]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (le_trans ?_ hbd))
  exact integral_mono ((hD2 k).eval j).integrable_sq (k4_integrable_sum_sq hD2) fun x =>
    k4_sq_le_sum_sum (fun k => D2u k x) k j

/-- **Proposition B.18, convex case, from Kadlec's inequality** (plan row K4), in the form of
`proposition_B_18_statement`: `‖u‖_{H²(U)} ≤ C ‖f‖_{L²(U)}` with `C` depending on `U` and `d`;
the lower-order terms by the energy bound (`exists_w1pNorm_le_of_H01`). -/
theorem proposition_B_18_convex_of_kadlec (hd : 2 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : U.Nonempty) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hK : ∀ W : Set (Vec d), IsSmoothConvexDomain W → Bornology.IsBounded W → KadlecInequality W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), H01 U u Du →
        HasWeakDivergence U Du (fun x => -f x) →
        ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧
          w2pNorm U 2 u Du D2u ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict U) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, H₁⟩ := exists_w1pNorm_le_of_H01 hb
  have hone : ∀ v : Vec d, (1 : Mat d).mulVec v = v := fun v => Matrix.one_mulVec v
  have hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ ((1 : Mat d).mulVec ξ) ∧
      dot ξ ((1 : Mat d).mulVec ξ) ≤ 1 * euclideanSq ξ := fun ξ => by
    rw [hone, one_mul, euclideanSq]
    exact ⟨le_rfl, le_rfl⟩
  have hfield := IsSymmetricEllipticField.of_const le_rfl Matrix.transpose_one hell
  refine ⟨C₁ + d * d, by positivity, fun f hf u Du hu hdiv => ?_⟩
  obtain ⟨D2u, hD2u, hbd⟩ := exists_isW2p_hessian_le_of_kadlec hd hUo hne hc hb hK hf hu hdiv
  refine ⟨D2u, hD2u, ?_⟩
  have hdiv1 : HasWeakDivergence U (fun x => (1 : Mat d).mulVec (Du x)) (fun x => -f x) := by
    simp only [hone]
    exact hdiv
  have hw1 := H₁ hfield hf hu hdiv1
  have hent := k4_eLpNorm_entry_le (fun k => (hD2u.2 k).2.1) hf hbd
  have hsplit : w2pNorm U 2 u Du D2u = w1pNorm U 2 u Du +
      ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2u k x j) 2 (volume.restrict U) := rfl
  have hhess : ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2u k x j) 2 (volume.restrict U) ≤
      ENNReal.ofReal ((d : ℝ) * d) * eLpNorm f 2 (volume.restrict U) := by
    calc ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2u k x j) 2 (volume.restrict U)
        ≤ ∑ k : Fin d, ∑ j : Fin d, eLpNorm f 2 (volume.restrict U) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hent k j
      _ = ENNReal.ofReal ((d : ℝ) * d) * eLpNorm f 2 (volume.restrict U) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hsplit, ENNReal.ofReal_add hC₁ (by positivity), add_mul]
  exact add_le_add hw1 hhess

/-- **Proposition B.18 from Kadlec's inequality**: `proposition_B_18_statement` holds once Kadlec's
inequality holds on bounded smooth convex domains (plan rows K2, K3). The convex case is
`proposition_B_18_convex_of_kadlec`, the `C^{1,1}` case is `proposition_B_18_matrix_c11` with
`A = 1`. -/
theorem proposition_B_18_of_kadlec
    (hK : ∀ (d : ℕ) (W : Set (Vec d)), IsSmoothConvexDomain W → Bornology.IsBounded W →
      KadlecInequality W) :
    proposition_B_18_statement := by
  intro d hd U hb hU
  rcases hU with ⟨hUo, hne, hc⟩ | hU
  · exact proposition_B_18_convex_of_kadlec hd hUo hne hc hb (hK d)
  · obtain ⟨C, hC, H⟩ := proposition_B_18_matrix_c11 hd 1 U hb hU
    refine ⟨C, hC, fun f hf u Du hu hdiv => H 1 Matrix.transpose_one (fun ξ => ?_) f hf u Du hu ?_⟩
    · rw [Matrix.one_mulVec, one_mul, euclideanSq]
      exact ⟨le_rfl, le_rfl⟩
    · simp only [Matrix.one_mulVec]
      exact hdiv

end QSH
