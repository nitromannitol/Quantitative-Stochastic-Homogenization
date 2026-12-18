import QuantitativeStochasticHomogenization.AppB.DirichletLocal
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch07.Sec02.C1GammaChartCover

/-!
# A finite cover for the Dirichlet gradient estimate

A chart is used only to fix one radius and one constant around each
point of the closure. The compactness argument works without a uniform
bound on the slopes or a common chart radius.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem cover_bound {ι : Type*} (t : Finset ι) (V : ι → Set (Vec d))
    (hm : ∀ i, MeasurableSet (V i)) (hs : U ⊆ ⋃ i ∈ t, V i)
    (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hn : ∀ x, 0 ≤ f x) (h0 : ∀ x ∉ U, f x = 0) :
    eLpNorm f p volume ≤ ∑ i ∈ t, eLpNorm f p (volume.restrict (V i)) := by
  let g := fun i => (V i).indicator f
  have hgn (i : ι) (x : Vec d) : 0 ≤ g i x := indicator_nonneg (fun y _ => hn y) x
  have h : ∀ x, ‖f x‖ ≤ (∑ i ∈ t, g i) x := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x), Finset.sum_apply]
    by_cases hx : x ∈ U
    · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hx)
      have he : g i x = f x := indicator_of_mem hi' _
      exact he.ge.trans (Finset.single_le_sum (fun j _ => hgn j x) hi)
    rw [h0 x hx]
    exact Finset.sum_nonneg fun i _ => hgn i x
  refine (eLpNorm_mono_real hf h).trans ((eLpNorm_sum_le hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => eLpNorm_indicator_eq_eLpNorm_restrict (hm i)

variable [NeZero d]

private theorem chart (hU : IsLipschitzDomain U) (z : closure U) :
    ∃ (R L : ℝ) (e : Vec d) (N : Set (Vec d)), 0 < R ∧ 1 ≤ L ∧
      euclideanNorm e = 1 ∧ Inward U N L e ∧ ball z.val (3*R) ⊆ N := by
  have h : ∃ N : Set (Vec d), IsOpen N ∧ z.val ∈ N ∧ ∃ L : ℝ, 1 ≤ L ∧
      ∃ e : Vec d, euclideanNorm e = 1 ∧ Inward U N L e := by
    by_cases hz : z.val ∈ U
    · exact ⟨U,hU.1,hz,1,le_rfl,unitVector 0,euclideanNorm_unitVector _,
        fun _ _ _ _ _ _ hy _ => hy⟩
    apply exists_inward hU
    rw [frontier, hU.1.interior_eq]
    exact ⟨z.property,hz⟩
  obtain ⟨N,ho,hz,L,hL,e,he,hn⟩ := h
  obtain ⟨ρ,hρ,hs⟩ := C1GammaBall.exists_ball_subset_of_isOpen ho hz
  exact ⟨ρ/3,L,e,N,by positivity,hL,he,hn,by rwa [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]⟩

theorem global_bound {p : ℝ} (hp : 2 < p) (hp3 : p < 3) (hU : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      MemLp F 2 volume → MemLp F (ENNReal.ofReal p) volume → H01 U u g →
      (∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) →
      eLpNorm (fun x => euclideanNorm (U.indicator g x)) (ENNReal.ofReal p) volume ≤
      D * (eLpNorm (fun x => euclideanNorm (U.indicator g x)) 2 volume +
        eLpNorm (fun x => euclideanNorm (F x)) (ENNReal.ofReal p) volume) := by
  classical
  choose R L e N hR hL he hn hN using chart hU
  choose D hD h using fun z => local_bound hp hp3 hU hb (hL z) (he z) (hn z) (hR z) (hN z)
  let V := fun z : closure U => ball z.val (R z / 2)
  have ho (z : closure U) : IsOpen (V z) := isOpen_ball _ _
  obtain ⟨t,ht⟩ := hb.isCompact_closure.elim_finite_subcover V ho fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩, mem_ball_self z (half_pos (hR ⟨z,hz⟩))⟩
  refine ⟨∑ z ∈ t, D z, ENNReal.sum_ne_top.mpr (fun z _ => hD z), ?_⟩
  intro u g F hF hFp hu heq
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hg : MemLp (U.indicator g) 2 volume := by
    simpa using (zero_extend_univ hU.1 hb hu).2.1
  have hgm := (memLp_euclideanNorm_of_coord (G := U.indicator g) fun i => hg.eval i).aestronglyMeasurable
  have h0 : ∀ x ∉ U, euclideanNorm (U.indicator g x) = 0 := by
    intro x hx
    simp [indicator_of_notMem hx, euclideanNorm, euclideanSq, dot]
  rw [Finset.sum_mul]
  exact (cover_bound t V (fun i => (ho i).measurableSet) (subset_closure.trans ht)
    hp' hgm (fun _ => zero_le_euclideanNorm _) h0).trans
    (Finset.sum_le_sum fun i _ => h i u g F hF hFp hu heq)

end QSH.Dirichlet
