import QuantitativeStochasticHomogenization.AppB.HigherFractionalChart
import QuantitativeStochasticHomogenization.AppB.LinearLpRepresentative

/-!
# Proposition B.14 at higher noninteger orders

For m+α with 0<α<1 the same special-domain operator is bounded at both
integer orders m and m+1. Local shifted mollification gives the fractional
estimate between them, then finite smooth chart localization gives the
linear right inverse on any bounded Lipschitz domain. A linear choice of
measurable representatives makes the operator valid for arbitrary input
Sobolev families (Definition B.3).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- Finite chart pieces assemble without changing their associated
partition or their integer membership property. -/
theorem assemble_fractionalPieces {ι : Type*} [Fintype ι] (m : ℕ) {α p : ℝ} (hp : 1 < p)
    {U : Set (Vec d)} {χ : ι → Vec d → ℝ} (hχ : ∀ x ∈ U, ∑ i,χ i x = 1)
    (hpieces : ∀ i, ∃ E C, FractionalPiece U m α p (χ i) E C) :
    ∃ E C, FractionalPiece U m α p (fun _ => 1) E C := by
  classical
  let q := ENNReal.ofReal p
  choose E C hE using hpieces
  let L : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) := ∑ i,E i
  have hLfun (u : Vec d → ℝ) : L u = fun x => ∑ i,E i u x := by
    funext x
    change (∑ i,E i) u x = _
    rw [LinearMap.sum_apply,Finset.sum_apply]
  have hright (u : Vec d → ℝ) (he : ∀ i, EqOn (E i u) (fun x => u x*χ i x) U) :
      EqOn (L u) (fun x => u x*1) U := by
    intro x hx
    change (∑ i,E i) u x = _
    rw [LinearMap.sum_apply,Finset.sum_apply]
    simp_rw [fun i => he i hx]
    rw [← Finset.mul_sum,hχ x hx]
  refine ⟨L,∑ i,C i,⟨?_,?_⟩⟩
  · intro u g hu
    choose G hG he using fun i => (hE i).1 u g hu
    exact ⟨fun l x => ∑ i,G i l x,by
      rw [hLfun u]
      exact sum_family Finset.univ (fun i _ => hG i),hright u he⟩
  · intro u g hu hg
    choose G hG he hGb using fun i => (hE i).2 u g hu hg
    let Gsum := fun l x => ∑ i,G i l x
    let N := fractionalSobolevNormOn m α q U g
    have hN : N ≠ ⊤ := fractionalSobolevNormOn_ne_top_of_isWkαp hu
    have hGsum : IsWkp univ q m (L u) Gsum := by
      rw [hLfun u]
      exact sum_family Finset.univ (fun i _ => (hG i).1)
    have hfrac (w : Fin m → Fin d) :
        fractionalSeminormOn α q univ (Gsum (List.ofFn w)) ≤
          ∑ i, fractionalSeminormOn α q univ (G i (List.ofFn w)) :=
      fractionalSeminormOn_sum_le_ae hp.le univ _ (fun i =>
        ((hG i).1.memLp (List.ofFn w) (by simp)).aemeasurable)
    have hfracfin (w : Fin m → Fin d) :
        (∑ i, fractionalSeminormOn α q univ (G i (List.ofFn w))) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun i _ => ((hG i).2 w).ne
    refine ⟨Gsum,⟨hGsum,fun w => (hfrac w).trans_lt (hfracfin w).lt_top⟩,hright u he,?_⟩
    unfold fractionalSobolevNormOn
    calc _ ≤ (∑ i,wkpNorm univ q m (G i)) +
        ∑ w : Fin m → Fin d, ∑ i, fractionalSeminormOn α q univ (G i (List.ofFn w)) :=
        add_le_add (norm_sum (ENNReal.one_le_ofReal.2 hp.le) Finset.univ G)
          (Finset.sum_le_sum fun w _ => hfrac w)
      _ = ∑ i,fractionalSobolevNormOn m α q univ (G i) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),← Finset.sum_add_distrib]
        rfl
      _ ≤ ∑ i,(C i : ℝ≥0∞)*N := Finset.sum_le_sum fun i _ => hGb i
      _ = _ := by push_cast; rw [Finset.sum_mul]; rfl

/-- The higher fractional extension for measurable derivative families;
the map also extends every integer-order input family. -/
theorem exists_fractionalLipschitzExtension_measurable (hd : 0 < d) (m : ℕ)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU : IsLipschitzDomain U) :
    ∃ E C, FractionalPiece U m α p (fun _ => 1) E C := by
  classical
  let q := ENNReal.ofReal p
  have hq : 1 < q := ENNReal.one_lt_ofReal.2 hp
  obtain ⟨E₀,hE₀⟩ := exists_integerExtension_allOrders m hq ENNReal.ofReal_ne_top hUb hU
  obtain ⟨C₀,hC₀,hI⟩ := hE₀ m le_rfl
  have hI' : ∀ u g, IsWkp U q m u g →
      ∃ v G, IsWkp univ q m v G ∧ u =ᵐ[volume.restrict U] v ∧
        wkpNorm univ q m G ≤ (C₀.toNNReal : ℝ≥0∞)*wkpNorm U q m g := by
    intro u g hu
    obtain ⟨G,hG,he,hb⟩ := hI u g hu
    exact ⟨E₀ u,G,hG,(ae_restrict_mem hU.1.measurableSet).mono fun x hx => (he hx).symm,
      by simpa only [ENNReal.ofNNReal_toNNReal] using hb⟩
  obtain ⟨M,hM,hcontrol⟩ := exists_allDerivative_fractional_control hd m hα hα1 hp hU.1
    C₀.toNNReal hI'
  obtain ⟨J,L,x,ρ,Q,i,γ,hρ,hQ,hγ,hchart,hcover⟩ := exists_lipschitzChartBalls hU hUb
  let V : Option (Fin J) → Set (Vec d) := fun j => j.elim U (fun j => Metric.ball (x j) (ρ j))
  have hVo (j : Option (Fin J)) : IsOpen (V j) := by cases j <;> simp [V,hU.1,Metric.isOpen_ball]
  have hVb (j : Option (Fin J)) : Bornology.IsBounded (V j) := by cases j <;> simp [V,hUb,Metric.isBounded_ball]
  have hKV : closure U ⊆ ⋃ j, V j := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact mem_iUnion.mpr ⟨none,hyU⟩
    · have hf : y ∈ frontier U := by rw [hU.1.frontier_eq]; exact ⟨hy,hyU⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hf)
      exact mem_iUnion.mpr ⟨some j,Metric.ball_subset_ball (by linarith [hρ j]) hj⟩
  obtain ⟨χ,δ,hδ,hχ,hχV,_,hχsum⟩ := exists_smooth_partition_of_isCompact hUb.isCompact_closure V hVo hKV
  have hχc (j : Option (Fin J)) : HasCompactSupport (χ j) :=
    (hVb j).isCompact_closure.of_isClosed_subset (isClosed_tsupport (χ j)) ((hχV j).trans subset_closure)
  have hpieces (j : Option (Fin J)) : ∃ E C, FractionalPiece U m α p (χ j) E C := by
    cases j with
    | none =>
      exact exists_fractional_interiorPiece hd m hα hα1 hp hU.1 M hM hcontrol
        (hχ none) (hχc none) (hχV none)
    | some j =>
      let H := depthOfChart (Q j) (hQ j) (i j) (hγ j)
      have hEq : U ∩ V (some j) = H.interior ∩ V (some j) := by
        rw [show V (some j) = Metric.ball (x j) (ρ j) from rfl,hchart j]
        ext y
        simp [H,Depth.interior,depthOfChart,sub_neg,Set.mem_inter_iff,and_comm]
      exact exists_fractional_chartPiece H hd m hα hα1 hp hU.1 (hVo (some j)) hEq M hM hcontrol
        (hχ (some j)) (hχc (some j)) (hχV (some j))
  exact assemble_fractionalPieces m hp (fun y hy => hχsum y
    (Metric.self_subset_thickening hδ _ (subset_closure hy))) hpieces

end QSH.SteinLipschitz

namespace QSH
open SteinLipschitz
variable {d : ℕ}

/-- **Proposition B.14 at order m+α, 0<α<1** (pp. 469–470).
The operator also extends integer-order inputs. This includes arbitrary
representatives of the weak families, with exact equality almost everywhere
on the original bounded Lipschitz domain. The noninteger proof follows
the cited reduction to adjacent integer orders and fractional differences.
No printed proof (the citations [124, Chap. VI, Theorem 5] and [47, Theorem 5.4]
are unavailable); standard argument, reconstructed, not compared with the
sources. No deviation row. -/
theorem proposition_B_14_higher_fractional (hd : 0 < d) (m : ℕ)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU : IsLipschitzDomain U) :
    ∃ (E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) (C : ℝ≥0),
      (∀ u g, IsWkp U (ENNReal.ofReal p) m u g →
        ∃ G, IsWkp univ (ENNReal.ofReal p) m (E u) G ∧
          E u =ᵐ[volume.restrict U] u) ∧
      ∀ u g, IsWkαp U (ENNReal.ofReal p) m α u g →
        ∃ G, IsWkαp univ (ENNReal.ofReal p) m α (E u) G ∧
          E u =ᵐ[volume.restrict U] u ∧
          fractionalSobolevNormOn m α (ENNReal.ofReal p) univ G ≤
            C*fractionalSobolevNormOn m α (ENNReal.ofReal p) U g := by
  classical
  let q := ENNReal.ofReal p
  obtain ⟨P,hP⟩ := exists_linear_measurable_representative (volume.restrict U)
  obtain ⟨L,C,hL⟩ := exists_fractionalLipschitzExtension_measurable hd m hα hα1 hp hUb hU
  let repr := fun (g : List (Fin d) → Vec d → ℝ) l => if l.length ≤ m then P (g l) else 0
  have hr (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ) (hu : IsWkp U q m u g) :
      (∀ l, Measurable (repr g l)) ∧ IsWkp U q m (P u) (repr g) ∧
        (∀ l, l.length ≤ m → repr g l =ᵐ[volume.restrict U] g l) ∧
        P u =ᵐ[volume.restrict U] u := by
    have he (l : List (Fin d)) (hl : l.length ≤ m) :
        repr g l =ᵐ[volume.restrict U] g l := by
      simpa [repr,hl] using (hP (g l) (hu.memLp l hl).aestronglyMeasurable).2
    refine ⟨fun l => ?_,⟨by simp [repr,hu.nil],fun l hl =>
      (hu.memLp l hl).ae_eq (he l hl).symm,fun l i hl => ?_⟩,he,?_⟩
    · by_cases hl : l.length ≤ m
      · simpa [repr,hl] using (hP (g l) (hu.memLp l hl).aestronglyMeasurable).1
      · simp only [repr,ite_eq_right hl]
        exact measurable_const
    · exact (hu.weak l i hl).congr_ae (he l hl.le).symm (he (i::l) (by simp; omega)).symm
    · simpa [repr,hu.nil] using he [] (by simp)
  have heq (u : Vec d → ℝ) (h : EqOn (L (P u)) (fun x => P u x*1) U)
      (hu : P u =ᵐ[volume.restrict U] u) :
      (L.comp P) u =ᵐ[volume.restrict U] u := by
    have hL : (L.comp P) u =ᵐ[volume.restrict U] P u :=
      (ae_restrict_mem hU.1.measurableSet).mono fun x hx => by
        change L (P u) x = P u x
        simpa only [mul_one] using h hx
    exact hL.trans hu
  refine ⟨L.comp P,C,⟨?_,?_⟩⟩
  · intro u g hu
    obtain ⟨_,hW,_,he⟩ := hr u g hu
    obtain ⟨G,hG,hEq⟩ := hL.1 (P u) (repr g) hW
    exact ⟨G,hG,heq u hEq he⟩
  · intro u g hu
    obtain ⟨hm,hW,hge,he⟩ := hr u g hu.1
    have hF : IsWkαp U q m α (P u) (repr g) := ⟨hW,fun w => by
      rw [fractionalSeminormOn_congr_restrict (hge _ (by simp)) α q]
      exact hu.2 w⟩
    obtain ⟨G,hG,hEq,hGb⟩ := hL.2 (P u) (repr g) hF hm
    refine ⟨G,hG,heq u hEq he,?_⟩
    have hN : fractionalSobolevNormOn m α q U (repr g) = fractionalSobolevNormOn m α q U g := by
      unfold fractionalSobolevNormOn wkpNorm
      congr 1
      · exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w _ =>
          eLpNorm_congr_ae (hge (List.ofFn w) (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
      · exact Finset.sum_congr rfl fun w _ =>
          fractionalSeminormOn_congr_restrict (hge _ (by simp)) α q
    rwa [hN] at hGb

end QSH
