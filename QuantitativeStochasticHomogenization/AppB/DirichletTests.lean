import QuantitativeStochasticHomogenization.AppB.DirichletShift
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryCutoff

/-!
# Local tests for the Dirichlet Laplacian in Proposition B.16

A translate pointing into a Lipschitz graph is zero on the exterior wherever
the chart is valid. Thus the difference of two zero extensions is admissible
after multiplication by the cutoff. The argument only uses the chart on the
test neighborhood and imposes no condition on its intersection with the graph.
-/

open MeasureTheory Set Filter

namespace QSH.Dirichlet

variable {d : ℕ} {U V : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}

/-- A bounded support permits the zero extension on the whole space. -/
theorem zero_extend_univ (hU : IsOpen U) (hb : Bornology.IsBounded U) (hu : H01 U u g) :
    H01 univ (U.indicator u) (U.indicator g) := by
  obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : Vec d)
  exact H01.of_forall_notMem_eq_zero Metric.isOpen_ball isOpen_univ hb.isCompact_closure
    hR (subset_univ _) (fun _ hx => indicator_of_notMem (fun h => hx (subset_closure h)) _)
    (fun _ hx => indicator_of_notMem (fun h => hx (subset_closure h)) _)
    (hu.zero_extend hU Metric.isOpen_ball Metric.isBounded_ball (subset_closure.trans hR))

private theorem agrees_with_indicator {E : Type} [Zero E] {w : Vec d → E}
    (hV : IsOpen V) (hw : ∀ x ∈ V, x ∉ U → w x = 0) :
    w =ᵐ[volume.restrict V] U.indicator w := by
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  by_cases h : x ∈ U
  · exact (indicator_of_mem h _).symm
  rw [indicator_of_notMem h, hw x hx h]

/-- The local weak equation holds as an absolutely convergent whole-space
integral for every cutoff product with zero exterior values and gradient. -/
theorem cutoff_pairing (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hg : MemLp g 2 (volume.restrict (V ∩ U))) (hg0 : ∀ x ∉ U, g x = 0)
    (hh : ∀ w G, H01 (V ∩ U) w G → (∫ x in V ∩ U, dot (g x) (G x)) = 0)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H1 V w G)
    (h0 : ∀ x ∈ V, x ∉ U → w x = 0 ∧ G x = 0)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : tsupport χ ⊆ V) :
    let f := fun x => dot (g x) (χ x • G x + w x • gradient χ x)
    Integrable f ∧ (∫ x, f x) = 0 := by
  let f := fun x => dot (g x) (χ x • G x + w x • gradient χ x)
  have hz : VanishesOnFrontierWithin V U w G :=
    hw.2.2.congr_ae (agrees_with_indicator hV fun x hx h => (h0 x hx h).1)
      (agrees_with_indicator hV fun x hx h => (h0 x hx h).2)
  have ht := H01.mul_of_vanishesOnFrontierWithin hU hb hV hVb (hw.mono inter_subset_left)
    hz hχ hc
  have hm : MeasurableSet (V ∩ U) := (hV.inter hU.1).measurableSet
  have he : (V ∩ U).indicator f = f := by
    funext x
    by_cases hx : x ∈ V ∩ U
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    by_cases hv : x ∈ V
    · have h := hg0 x (fun h => hx ⟨hv,h⟩)
      simp [f, h, dot]
    have h : x ∉ tsupport χ := fun hx => hv (hc hx)
    simp [f, image_eq_zero_of_notMem_tsupport h, gradient_eq_zero_of_notMem_tsupport' h, dot]
  have hi : Integrable ((V ∩ U).indicator f) :=
    (integrable_indicator_iff hm).mpr (integrable_dot_of_memLp_two hg ht.2.1)
  have heq : (∫ x, (V ∩ U).indicator f x) = 0 :=
    (integral_indicator hm).trans (hh _ _ ht)
  rw [he] at hi heq
  exact ⟨hi, heq⟩

/-- The difference test in a chart with inward shift v. -/
theorem shift_pairing (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hu : H1 univ u g) (h0 : ∀ x ∉ U, u x = 0 ∧ g x = 0)
    (hh : ∀ w G, H01 (V ∩ U) w G → (∫ x in V ∩ U, dot (g x) (G x)) = 0)
    {v : Vec d} (hv : ∀ x ∈ V, x - v ∈ U → x ∈ U)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : tsupport χ ⊆ V) :
    let f := fun x => dot (g x) (shiftTestGradient u χ g (gradient χ) v x)
    Integrable f ∧ (∫ x, f x) = 0 := by
  have hw : H1 V (fun x => u (x - v)) (fun x => g (x - v)) :=
    (H1.comp_sub_of_isOpen v isOpen_univ hu).mono (fun _ _ => mem_univ _)
  refine cutoff_pairing hU hb hV hVb (hu.mono (subset_univ _)).2.1
    (fun x hx => (h0 x hx).2) hh ((hu.mono (subset_univ _)).sub hw) ?_ hχ hc
  intro x hx hn
  have hn' := mt (hv x hx) hn
  simp only [(h0 x hn).1, (h0 x hn).2, (h0 (x-v) hn').1, (h0 (x-v) hn').2, sub_zero, and_self]

end QSH.Dirichlet
