import QuantitativeStochasticHomogenization.Ch07.Sec02.Theorem77Maximal
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension
import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicMultipliers
import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition619
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.LipschitzDirichlet
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# The local zero-boundary test in Lemma 7.15

Filled gap, Step 3 of Lemma 7.15. Let V be a bounded open set. Choose
a smooth function χ supported in V and equal to one near the support of the
desired cutoff ψ. The zero extension of u across the boundary of U in V is
Sobolev by the boundary condition. Multiplication by χ gives a zero-boundary
function on V. Extend by zero to a ball containing both V and the closure of U.
The localized Lipschitz characterization now applies on U. Multiplication by ψ
localizes its compactly supported smooth approximants to V ∩ U. This argument
requires no regularity of the corners of V ∩ U.
-/

open MeasureTheory Filter Set Topology

namespace QSH

variable {d : ℕ}

/-- Localizing the Lipschitz zero-trace criterion to any bounded open set. -/
theorem H01.mul_of_vanishesOnFrontierWithin {U V : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 (V ∩ U) u g)
    (hv : VanishesOnFrontierWithin V U u g)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψV : tsupport ψ ⊆ V) :
    H01 (V ∩ U) (fun y => ψ y * u y) (fun y => ψ y • g y + u y • gradient ψ y) := by
  have hψc : HasCompactSupport ψ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hVb.subset hψV)
  obtain ⟨χ, hχ, hχc, hχV, hχ1⟩ := exists_cutoff_one_nhds hV hψc hψV
  have hm := hU.1.measurableSet
  have hu' : MemLp (U.indicator u) 2 (volume.restrict V) := by
    rw [memLp_indicator_iff_restrict hm, Measure.restrict_restrict hm, inter_comm]
    exact hu.1
  have hg' : MemLp (U.indicator g) 2 (volume.restrict V) := by
    rw [memLp_indicator_iff_restrict hm, Measure.restrict_restrict hm, inter_comm]
    exact hu.2.1
  let w := fun x => χ x * U.indicator u x
  let G := fun x => χ x • U.indicator g x + U.indicator u x • gradient χ x
  have hw : H01 V w G :=
    h01_cutoff_mul_of_isOpen hV hu' (fun i => hg'.eval i) hv hχ hχc hχV
  obtain ⟨R, hR⟩ := (hb.closure.union hVb).subset_ball (0 : Vec d)
  let O := Metric.ball (0 : Vec d) R
  have hO : IsOpen O := Metric.isOpen_ball
  have hVO : V ⊆ O := subset_union_right.trans hR
  have hUO : closure U ⊆ O := subset_union_left.trans hR
  have he := hw.zero_extend hV hO Metric.isBounded_ball hVO
  have hwU : H01 U (V.indicator w) (V.indicator G) := by
    refine LipschitzDirichlet.H01_of_vanishesOnFrontierWithin hU hb hO hUO
      (he.h1.mono inter_subset_left) ?_
    have h1 : U.indicator (V.indicator w) = V.indicator w := by
      funext x
      by_cases hx : x ∈ U
      · exact indicator_of_mem hx _
      by_cases hx' : x ∈ V <;> simp [w, hx, hx']
    have h2 : U.indicator (V.indicator G) = V.indicator G := by
      funext x
      by_cases hx : x ∈ U
      · exact indicator_of_mem hx _
      by_cases hx' : x ∈ V <;> simp [G, hx, hx']
    unfold VanishesOnFrontierWithin
    rw [h1, h2]
    exact he.2.2.1
  have hcut := hwU.smooth_mul_of_subset hψ hψc (V := V ∩ U) inter_subset_right
    (fun _ hx => ⟨hψV hx.1, hx.2⟩)
  have hD := hV.inter hU.1
  have near (x : Vec d) (hx : x ∈ tsupport ψ) : χ x = 1 ∧ gradient χ x = 0 := by
    have heq : ∀ᶠ y in 𝓝 x, χ y = 1 := hχ1.filter_mono (nhds_le_nhdsSet hx)
    exact ⟨heq.self_of_nhds, funext (coordinateDerivative_eq_zero_of_eventually_one heq)⟩
  refine hcut.congr_ae hD ?_ ?_
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    by_cases h : x ∈ tsupport ψ
    · simp [w, hx.1, hx.2, (near x h).1]
    simp [image_eq_zero_of_notMem_tsupport h]
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    by_cases h : x ∈ tsupport ψ
    · simp [w, G, hx.1, hx.2, (near x h).1, (near x h).2]
    have hd : gradient ψ x = 0 := by
      funext i
      simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ h]
    simp [image_eq_zero_of_notMem_tsupport h, hd]

/-- The localized test in the boundary Caccioppoli estimate of Step 3. -/
theorem h01InterBallMulHypothesis_holds (d : ℕ) : H01InterBallMulHypothesis d := by
  intro U hU hb x R u g hu hv ψ hψ hψV
  exact H01.mul_of_vanishesOnFrontierWithin hU hb (isOpen_ball x R)
    (isBounded_ball x R) hu hv hψ hψV

/-- Lemma 7.15, estimate (7.37) for the auxiliary domain of the statement. -/
theorem lemma_7_15 : lemma_7_15_statement :=
  lemma_7_15_of_h01InterBallMulHypothesis h01InterBallMulHypothesis_holds

/-- The maximal estimate (7.29) of Theorem 7.7 under the deterministic scale hypotheses. -/
theorem theorem_7_7_maximal : theorem_7_7_maximal_statement :=
  theorem_7_7_maximal_of_h01InterBallMulHypothesis h01InterBallMulHypothesis_holds

end QSH
