import QuantitativeStochasticHomogenization.AppB.SteinLipschitzClosure
import QuantitativeStochasticHomogenization.AppB.LipschitzChartCover
import QuantitativeStochasticHomogenization.AppB.C11ChartCover
import QuantitativeStochasticHomogenization.AppB.PropositionB14K

/-!
# Proposition B.14 at all integer orders

A finite smooth partition on the closure of a bounded Lipschitz domain
has one interior piece and one for each graph chart. Localize the weak
families, transfer each supported piece to its special Lipschitz domain,
apply the special-domain operator and multiply by a second cutoff equal
to one on the original support. Summing the linear maps yields the
required bounded linear right inverse. Order zero is extension by zero.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

open Wkp
variable {d : ℕ}

/-- Linear localization by a smooth multiplier followed by zero extension. -/
def localizeLinear (U : Set (Vec d)) (χ : Vec d → ℝ) : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) where
  toFun u := U.indicator (fun x => u x * χ x)
  map_add' u v := by
    funext x; by_cases hx : x ∈ U <;> simp [hx,add_mul]
  map_smul' c u := by
    funext x; by_cases hx : x ∈ U <;> simp [hx,mul_assoc]

private def multiplyLinear (χ : Vec d → ℝ) : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) where
  toFun u := fun x => u x * χ x
  map_add' u v := by funext x; simp [add_mul]
  map_smul' c u := by funext x; simp [mul_assoc]

/-- An interior-supported piece extends by zero with a uniform norm bound. -/
theorem exists_interiorPiece {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Set (Vec d)} (hU : IsOpen U)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u g, IsWkp U p m u g → ∃ G : List (Fin d) → Vec d → ℝ,
        IsWkp univ p m (E u) G ∧ EqOn (E u) (fun x => u x * χ x) U ∧
        wkpNorm univ p m G ≤ ENNReal.ofReal C * wkpNorm U p m g := by
  refine ⟨localizeLinear U χ, fun m => ?_⟩
  obtain ⟨C,hC,hb⟩ := exists_norm_mul_bound (k := m) hp hχ hχc
  refine ⟨C,hC,fun u g hu => ?_⟩
  have hmul := mul_family hu hχ hχc
  have ht := transfer hU.measurableSet MeasurableSet.univ hU hχc.isCompact hχU
    (by ext x; simp) hp hmul (fun l _ x hx => leibniz_zero_off_support (g := g) hχ hχc l hx)
  refine ⟨_,ht.1,fun x hx => ?_,ht.2.trans (hb U u g hu)⟩
  change U.indicator (fun x => u x * χ x) x = u x * χ x
  exact indicator_of_mem hx _

/-- A single chart-supported piece. The two multipliers and special-domain
extension map are chosen before any input function. -/
theorem exists_chartPiece (H : Depth d) (k : ℕ) {p : ℝ} (hp : 1 < p)
    {U B : Set (Vec d)} (hU : IsOpen U) (hB : IsOpen B) (hEq : U ∩ B = H.interior ∩ B)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχB : tsupport χ ⊆ B) :
    ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, m ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u g, IsWkp U (ENNReal.ofReal p) m u g → ∃ G : List (Fin d) → Vec d → ℝ,
        IsWkp univ (ENNReal.ofReal p) m (E u) G ∧ EqOn (E u) (fun x => u x*χ x) U ∧
        wkpNorm univ (ENNReal.ofReal p) m G ≤ ENNReal.ofReal C * wkpNorm U (ENNReal.ofReal p) m g := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨η,hη,hηc,hηB,_,hη1⟩ := exists_cutoff_of_isCompact hB hχc.isCompact hχB
  obtain ⟨E,hE⟩ := exists_specialExtensionLinear H k
  let L := (multiplyLinear η).comp (E.comp (localizeLinear U χ))
  refine ⟨L,fun m hm => ?_⟩
  obtain ⟨C₁,hC₁,hb₁⟩ := exists_norm_mul_bound (k := m) hq hχ hχc
  obtain ⟨C₂,hC₂,hb₂⟩ := specialExtension_supported_bound H hm hp
  obtain ⟨C₃,hC₃,hb₃⟩ := exists_norm_mul_bound (k := m) hq hη hηc
  refine ⟨C₃*C₂*C₁,by positivity,fun u g hu => ?_⟩
  let f := U.indicator (fun x => u x*χ x)
  let h := leibnizFamily g χ
  have hf := (transfer hU.measurableSet H.interior_open.measurableSet hB hχc.isCompact hχB hEq hq
    (mul_family hu hχ hχc) (fun l _ x hx => leibniz_zero_off_support (g := g) hχ hχc l hx))
  have hmem : MemLp f q (volume.restrict H.interior) := by
    change MemLp (U.indicator (fun x => u x * χ x)) q (volume.restrict H.interior)
    rw [← hf.1.nil]
    exact hf.1.memLp [] (by simp)
  have hfA := admissible_of_memLp H hq hmem
  obtain ⟨G,hG,hGb⟩ := hb₂ hf.1 ⟨tsupport χ,hχc.isCompact,fun x hx => by
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hxU : x ∈ U <;> simp [hxU,hz]⟩
  rw [← hE f hfA] at hG
  refine ⟨leibnizFamily G η,mul_family hG hη hηc,fun x hx => ?_,?_⟩
  · change E f x * η x = u x * χ x
    by_cases hxB : x ∈ B
    · have hxD := (show x ∈ H.interior ∩ B by rw [← hEq]; exact ⟨hx,hxB⟩).1
      rw [hE f hfA,specialExtension_on_interior H k f hxD]
      by_cases hxK : x ∈ tsupport χ
      · rw [(hη1 x hxK).self_of_nhds, mul_one,show f x = u x*χ x from indicator_of_mem hx _]
      · simp [f,hx,image_eq_zero_of_notMem_tsupport hxK]
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hxB (hηB hx))
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hxB (hχB hx))
      rw [hη0,hχ0,mul_zero,mul_zero]
  · calc _ ≤ ENNReal.ofReal C₃ * wkpNorm univ q m G := hb₃ univ _ _ hG
      _ ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal C₂ * wkpNorm H.interior q m (fun l => U.indicator (h l))) :=
        mul_le_mul_right hGb _
      _ ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * wkpNorm U q m g)) :=
        mul_le_mul_right (mul_le_mul_right (hf.2.trans (hb₁ U u g hu)) _) _
      _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg hC₃ hC₂),ENNReal.ofReal_mul hC₃,mul_assoc,mul_assoc]

/-- Finite local operators with a partition of unity assemble into a single
bounded linear operator on the entire domain. -/
theorem assemble_pieces {ι : Type*} [Fintype ι] {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (Vec d)} {χ : ι → Vec d → ℝ} (hχ : ∀ x ∈ U, ∑ i, χ i x = 1)
    (hpieces : ∀ i, ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, m ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u g, IsWkp U p m u g → ∃ G : List (Fin d) → Vec d → ℝ,
        IsWkp univ p m (E u) G ∧ EqOn (E u) (fun x => u x*χ i x) U ∧
        wkpNorm univ p m G ≤ ENNReal.ofReal C * wkpNorm U p m g) :
    ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, m ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u g, IsWkp U p m u g → ∃ G : List (Fin d) → Vec d → ℝ,
        IsWkp univ p m (E u) G ∧ EqOn (E u) u U ∧
        wkpNorm univ p m G ≤ ENNReal.ofReal C * wkpNorm U p m g := by
  classical
  choose E hE using hpieces
  let L : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) := ∑ i, E i
  refine ⟨L,fun m hm => ?_⟩
  choose C hC hb using fun i => hE i m hm
  refine ⟨∑ i,C i,Finset.sum_nonneg fun i _ => hC i,fun u g hu => ?_⟩
  choose G hG he hGb using fun i => hb i u g hu
  let Gsum := fun l x => ∑ i,G i l x
  refine ⟨Gsum,?_,fun x hx => ?_,?_⟩
  · have heL : L u = fun x => ∑ i, E i u x := by
      funext x
      simp [L,LinearMap.sum_apply,Finset.sum_apply]
    rw [heL]
    exact sum_family Finset.univ (fun i _ => hG i)
  · change (∑ i,E i) u x = u x
    rw [LinearMap.sum_apply,Finset.sum_apply]
    simp_rw [fun i => he i hx]
    rw [← Finset.mul_sum,hχ x hx,mul_one]
  · refine (norm_sum hp Finset.univ G).trans ((Finset.sum_le_sum fun i _ => hGb i).trans_eq ?_)
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hC i)]

/-- One linear extension map is bounded at each integer order m ≤ k.
The reproduction order k fixes the local maps independently of m. -/
theorem exists_integerExtension_allOrders (k : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ⊤)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU : IsLipschitzDomain U) :
    ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, m ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u g, IsWkp U p m u g → ∃ G : List (Fin d) → Vec d → ℝ,
        IsWkp univ p m (E u) G ∧ EqOn (E u) u U ∧
        wkpNorm univ p m G ≤ ENNReal.ofReal C * wkpNorm U p m g := by
  classical
  let r := p.toReal
  have hr : 1 < r := by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp
  have hpr : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hpTop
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
  have hpieces (j : Option (Fin J)) : ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, m ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u g, IsWkp U p m u g → ∃ G : List (Fin d) → Vec d → ℝ,
        IsWkp univ p m (E u) G ∧ EqOn (E u) (fun x => u x*χ j x) U ∧
        wkpNorm univ p m G ≤ ENNReal.ofReal C * wkpNorm U p m g := by
    cases j with
    | none =>
      obtain ⟨E,hE⟩ := exists_interiorPiece hp.le hU.1 (hχ none) (hχc none) (hχV none)
      exact ⟨E,fun m _ => hE m⟩
    | some j =>
      let H := depthOfChart (Q j) (hQ j) (i j) (hγ j)
      have hEq : U ∩ V (some j) = H.interior ∩ V (some j) := by
        rw [show V (some j) = Metric.ball (x j) (ρ j) from rfl,hchart j]
        ext y
        simp [H,Depth.interior,depthOfChart,sub_neg,Set.mem_inter_iff,and_comm]
      rw [← hpr]
      exact exists_chartPiece H k hr hU.1 (hVo (some j)) hEq
        (hχ (some j)) (hχc (some j)) (hχV (some j))
  exact assemble_pieces hp.le (fun y hy => hχsum y
    (Metric.self_subset_thickening hδ _ (subset_closure hy))) hpieces

end QSH.SteinLipschitz

namespace QSH
open SteinLipschitz

/-- **Proposition B.14 at integer orders**, including `k = 0` (pp. 469–470).

No printed proof (p. 469: citation [124, Chap. VI, Theorem 5] for α ∈ ℕ,
not available); standard argument, reconstructed, not compared with the source;
no deviation row. Use the Stein-type operator with a mollified-depth
weight and k-node polynomial reproduction, then the finite chart partition. -/
theorem proposition_B_14_k : proposition_B_14_k_statement := by
  intro d hd k p hp hpTop U hUb hU
  obtain ⟨E,hE⟩ := exists_integerExtension_allOrders k hp hpTop hUb hU
  obtain ⟨C,hC,hb⟩ := hE k le_rfl
  refine ⟨C,E,hC,fun u g hu => ?_⟩
  obtain ⟨G,hG,hEq,hGb⟩ := hb u g hu
  exact ⟨G,hG,(ae_restrict_mem hU.1.measurableSet).mono hEq,hGb⟩

end QSH
