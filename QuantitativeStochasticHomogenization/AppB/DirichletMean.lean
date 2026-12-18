import QuantitativeStochasticHomogenization.AppB.DirichletSquare
import QuantitativeStochasticHomogenization.AppB.DirichletTests
import QuantitativeStochasticHomogenization.Ch07.Sec01.GoodLambda
import PDEFoundation.PDE.HarmonicEnergy

/-!
# Mean bounds for the local Dirichlet comparison

The gradient mean inequality applies only on interior balls. The square of the
solution satisfies the corresponding inequality across the boundary. Both use
the zero extension, so all means below use full balls.
-/
open MeasureTheory Set Filter
open scoped Topology

namespace QSH.Dirichlet

variable {d : ℕ} [NeZero d] {u : Vec d → ℝ} {g : Vec d → Vec d} {U V : Set (Vec d)}

omit [NeZero d] in
private theorem harmonic_on_subset
    (hh : ∀ w G, H01 U w G → (∫ y in U, dot (g y) (G y)) = 0)
    (hs : V ⊆ U) (φ : PDE.WeakTestFunction V) :
    (∫ y in V, PDE.vecDot (g y) (φ.grad y)) = 0 := by
  have ht : IsSpatialTest U φ.toFun :=
    ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hs⟩
  have h := hh _ _ ht.h01
  have he (S : Set (Vec d)) (hS : tsupport φ.toFun ⊆ S) :
      (∫ y in S, dot (g y) (gradient φ.toFun y)) =
        ∫ y, dot (g y) (gradient φ.toFun y) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hn : y ∉ tsupport φ.toFun := fun hy' => hy (hS hy')
    simp [gradient_eq_zero_of_notMem_tsupport' hn, dot]
  change (∫ y in V, dot (g y) (gradient φ.toFun y)) = 0
  rw [he V φ.tsupport_subset, ← he U ht.2.2]
  exact h

omit [NeZero d] in
private theorem mean_eq (S : Set (Vec d)) (f : Vec d → ℝ) :
    PDE.integralAverage S f = ⨍ y in S, f y := by
  rw [setAverage_eq, smul_eq_mul, measureReal_def]
  rfl

/-- A single full-measure set of centers works for all interior radii. -/
theorem interior_gradient_mean (hu : H1 univ u g)
    (hh : ∀ w G, H01 U w G → (∫ y in U, dot (g y) (G y)) = 0) :
    ∀ᵐ x ∂volume, ∀ b : ℝ, 0 < b → ball x b ⊆ U →
      euclideanSq (g x) ≤ ⨍ y in ball x b, euclideanSq (g y) := by
  have hi : Integrable (fun y => euclideanSq (g y)) := by
    simpa only [Measure.restrict_univ] using integrable_euclideanSq_of_memLp hu.2.1
  filter_upwards [ae_tendsto_ballAverage_abs_sub hi.locallyIntegrable] with x hx
  intro b hb hs
  have hsub : PDE.euclideanBall x b ⊆ U := by rwa [← ball_eq_euclideanBall x hb]
  let w := (hu.mono (subset_univ (PDE.euclideanBall x b))).toPDEH1Function
  apply le_of_tendsto (tendsto_ballAverage_of_abs_sub hi.locallyIntegrable hx)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with a (ha : 0 < a) (hab : a < b)
  rw [← mean_eq, ← mean_eq, ball_eq_euclideanBall x ha, ball_eq_euclideanBall x hb]
  exact PDE.integralAverage_vecNormSq_weakHarmonic_grad_mono hb w
    (harmonic_on_subset hh hsub) ha hab.le le_rfl

/-- Below the outer cutoff radius, the mean of u² is increasing even
if the center or either ball meets the exterior. -/
theorem boundary_square_mean (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hu : H01 univ u g) (h0 : ∀ y ∉ U, u y = 0 ∧ g y = 0)
    (hh : ∀ w G, H01 (V ∩ U) w G → (∫ y in V ∩ U, dot (g y) (G y)) = 0)
    {x : Vec d} {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hR : ball x R ⊆ V) :
    (⨍ y in ball x a, u y ^ 2) ≤ ⨍ y in ball x b, u y ^ 2 := by
  rw [← mean_eq, ← mean_eq, ball_eq_euclideanBall x ha, ball_eq_euclideanBall x (ha.trans_le hab)]
  apply square_mean_mono hu ha hab hbR
  intro ψ hψ
  rw [ball_eq_euclideanBall x ((ha.trans_le hab).trans hbR)] at hR
  exact (cutoff_pairing hU hb hV hVb (hu.h1.mono (subset_univ _)).2.1
    (fun y hy => (h0 y hy).2) hh (hu.h1.mono (subset_univ _))
    (fun y _ hy => h0 y hy) hψ.1 (hψ.2.2.trans hR)).2

end QSH.Dirichlet
