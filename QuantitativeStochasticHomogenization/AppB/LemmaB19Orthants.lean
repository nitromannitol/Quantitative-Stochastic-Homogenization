import QuantitativeStochasticHomogenization.AppB.LemmaB19Transport
import QuantitativeStochasticHomogenization.AppB.HalfSpaceReflectionH2

/-!
# Lemma B.19, step P2: the even reflection to `(-1, 1)^d`

Armstrong–Kuusi–Mourrat, Appendix B, proof of Lemma B.19 (AKM 28603-28609): `□ = (0, 1)^d`,
`□̃ = (-1, 1)^d` and `f̃(x₁, …, x_d) = f(|x₁|, …, |x_d|)`.

The cube `□̃` is, up to the null set of the coordinate planes, the disjoint union of the `2^d`
reflected copies `σ_ε □` of `□`, where `σ_ε x = (±x₁, …, ±x_d)` changes the signs of the
coordinates with `ε i = true` (`flip`). Hence (`restrict_cell_eq_sum`)

  `volume|□̃ = ∑_ε σ_ε # (volume|□)`,

and `∫_□̃ H = ∑_ε ∫_□ H ∘ σ_ε` (`integral_cell_eq_sum`), `H ∈ L²(□̃)` when every `H ∘ σ_ε` is in
`L²(□)` (`memLp_cell_of_forall`). The reflections with prescribed parities (`parityRefl`) are even
or odd in each coordinate; `parityRefl_flip` computes them on `σ_ε □`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH.LemmaB19

variable {d : ℕ}

/-- The unit cube `□ = (0, 1)^d`. -/
abbrev unitCube (d : ℕ) : Set (Vec d) := cube (halfVec d) 1

/-- The periodic cell `□̃ = (-1, 1)^d`. -/
abbrev reflCell (d : ℕ) : Set (Vec d) := cube (0 : Vec d) 2

/-- `y ∈ □` iff `0 < y_i < 1` for every `i`. -/
theorem mem_unitCube {y : Vec d} : y ∈ unitCube d ↔ ∀ i, 0 < y i ∧ y i < 1 := by
  simp only [unitCube, cube, Set.mem_ofPred_eq, halfVec, abs_lt]
  exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- `x ∈ □̃` iff `|x_i| < 1` for every `i`. -/
theorem mem_reflCell {x : Vec d} : x ∈ reflCell d ↔ ∀ i, |x i| < 1 := by
  simp only [reflCell, cube, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero]
  exact forall_congr' fun i => by norm_num

/-- The sign `-1` (if `ε i`) or `1`. -/
def flipSign (ε : Fin d → Bool) (i : Fin d) : ℝ := if ε i then -1 else 1

/-- The reflection `σ_ε x = (flipSign ε i * x i)_i`. -/
def flip (ε : Fin d → Bool) (x : Vec d) : Vec d := fun i => flipSign ε i * x i

/-- The signs of `σ_ε` square to `1`. -/
theorem flipSign_mul_self (ε : Fin d → Bool) (i : Fin d) : flipSign ε i * flipSign ε i = 1 := by
  unfold flipSign
  split_ifs <;> norm_num

private theorem abs_flipSign (ε : Fin d → Bool) (i : Fin d) : |flipSign ε i| = 1 := by
  unfold flipSign
  split_ifs <;> norm_num

/-- `σ_ε` is an involution. -/
theorem flip_flip (ε : Fin d → Bool) (x : Vec d) : flip ε (flip ε x) = x := by
  funext i
  simp only [flip, ← mul_assoc, flipSign_mul_self, one_mul]

/-- `σ_ε` preserves the absolute values of the coordinates. -/
theorem abs_flip_apply (ε : Fin d → Bool) (x : Vec d) (i : Fin d) : |flip ε x i| = |x i| := by
  simp only [flip, abs_mul, abs_flipSign, one_mul]

private theorem continuous_flip (ε : Fin d → Bool) : Continuous (flip ε) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

/-- `σ_ε` as a measurable equivalence (an involution). -/
private def flipEquiv (ε : Fin d → Bool) : Vec d ≃ᵐ Vec d where
  toFun := flip ε
  invFun := flip ε
  left_inv := flip_flip ε
  right_inv := flip_flip ε
  measurable_toFun := (continuous_flip ε).measurable
  measurable_invFun := (continuous_flip ε).measurable

/-- `σ_ε` preserves the Lebesgue measure on `ℝ^d`. -/
theorem measurePreserving_flip (ε : Fin d → Bool) :
    MeasurePreserving (flip ε) (volume : Measure (Vec d)) volume := by
  have h : ∀ i : Fin d, MeasurePreserving (fun t : ℝ => flipSign ε i * t) volume volume := by
    intro i
    unfold flipSign
    split_ifs
    · simpa only [neg_mul, one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
    · simp only [one_mul]
      exact MeasurePreserving.id volume
  exact volume_preserving_pi h

/-- The reflected copy `σ_ε □ = σ_ε⁻¹ □`. -/
private theorem map_flip_restrict_unitCube (ε : Fin d → Bool) :
    Measure.map (flip ε) (volume.restrict (unitCube d)) =
      volume.restrict (flip ε ⁻¹' unitCube d) := by
  have h := (measurePreserving_flip (d := d) ε).restrict_preimage_emb
    (flipEquiv ε).measurableEmbedding (flip ε ⁻¹' unitCube d)
  have e : flip ε ⁻¹' (flip ε ⁻¹' unitCube d) = unitCube d := by
    ext y
    simp only [Set.mem_preimage, flip_flip]
  rw [e] at h
  exact h.map_eq

private theorem flip_mem_unitCube_iff {ε : Fin d → Bool} {x : Vec d} :
    flip ε x ∈ unitCube d ↔ ∀ i, |x i| < 1 ∧ 0 < flipSign ε i * x i := by
  rw [mem_unitCube]
  refine forall_congr' fun i => ?_
  have := abs_flip_apply ε x i
  simp only [flip] at this ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← this, abs_of_pos h1]; exact h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [← abs_of_pos h2, this]; exact h1⟩

private theorem pairwise_disjoint_flip_preimage :
    Pairwise (Function.onFun Disjoint fun ε : Fin d → Bool => flip ε ⁻¹' unitCube d) := by
  intro ε ε' hne
  refine Set.disjoint_left.2 fun x hx hx' => hne (funext fun i => ?_)
  have h1 := ((flip_mem_unitCube_iff.1 hx) i).2
  have h2 := ((flip_mem_unitCube_iff.1 hx') i).2
  unfold flipSign at h1 h2
  cases hε : ε i <;> cases hε' : ε' i <;>
    simp only [hε, hε', Bool.false_eq_true, ite_true, ite_false] at h1 h2 <;> first
    | rfl | (exfalso; linarith)

private theorem iUnion_flip_preimage_ae_eq :
    (⋃ ε : Fin d → Bool, flip ε ⁻¹' unitCube d) =ᵐ[volume] reflCell d := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · rw [show (⋃ ε : Fin d → Bool, flip ε ⁻¹' unitCube d) \ reflCell d = ∅ from ?_,
      measure_empty]
    refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxc⟩ => hxc ?_
    obtain ⟨ε, hε⟩ := Set.mem_iUnion.1 hx
    exact mem_reflCell.2 fun i => ((flip_mem_unitCube_iff.1 hε) i).1
  · refine measure_mono_null (t := ⋃ i : Fin d, {x : Vec d | x i = 0}) ?_
      (measure_iUnion_null fun i => volume_coordinatePlane i)
    intro x ⟨hx, hxc⟩
    by_contra h0
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at h0
    refine hxc (Set.mem_iUnion.2 ⟨fun i => decide (x i < 0), flip_mem_unitCube_iff.2 fun i =>
      ⟨mem_reflCell.1 hx i, ?_⟩⟩)
    unfold flipSign
    by_cases hneg : x i < 0
    · simp only [hneg, decide_true, ite_true]
      linarith
    · simp only [hneg, decide_false, Bool.false_eq_true, ite_false, one_mul]
      exact lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm (h0 i))

/-- **The orthant decomposition** `volume|□̃ = ∑_ε σ_ε # (volume|□)`. -/
theorem restrict_cell_eq_sum :
    volume.restrict (reflCell d) =
      Measure.sum fun ε : Fin d → Bool => Measure.map (flip ε) (volume.restrict (unitCube d)) := by
  simp only [map_flip_restrict_unitCube]
  rw [← Measure.restrict_iUnion pairwise_disjoint_flip_preimage fun ε =>
    (isOpen_cube _ _).measurableSet.preimage (continuous_flip ε).measurable]
  exact Measure.restrict_congr_set iUnion_flip_preimage_ae_eq.symm

/-- `σ_ε` is a measurable embedding. -/
theorem measurableEmbedding_flip (ε : Fin d → Bool) : MeasurableEmbedding (flip ε) :=
  (flipEquiv ε).measurableEmbedding

/-- Integrability on `□̃` is integrability of `H ∘ σ_ε` on `□` for every `ε`. -/
theorem integrable_cell_iff {E : Type*} [NormedAddCommGroup E] {H : Vec d → E} :
    Integrable H (volume.restrict (reflCell d)) ↔
      ∀ ε : Fin d → Bool, Integrable (fun y => H (flip ε y)) (volume.restrict (unitCube d)) := by
  rw [restrict_cell_eq_sum, integrable_sum_measure_iff]
  simp only [(measurableEmbedding_flip _).integrable_map_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Summable.of_finite⟩⟩

/-- **The integral over `□̃` as a sum over the reflected copies of `□`.** -/
theorem integral_cell_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Vec d → E} (hH : Integrable H (volume.restrict (reflCell d))) :
    ∫ x in reflCell d, H x = ∑ ε : Fin d → Bool, ∫ y in unitCube d, H (flip ε y) := by
  rw [restrict_cell_eq_sum] at hH ⊢
  rw [integral_sum_measure hH, tsum_fintype]
  exact Finset.sum_congr rfl fun ε _ => (measurableEmbedding_flip ε).integral_map _

/-- Square integrability on `□̃` from square integrability of the reflected pieces. -/
private theorem memLp_cell_of_forall {H : Vec d → ℝ}
    (h : ∀ ε : Fin d → Bool, MemLp (fun y => H (flip ε y)) 2 (volume.restrict (unitCube d))) :
    MemLp H 2 (volume.restrict (reflCell d)) := by
  have hm : AEStronglyMeasurable H (volume.restrict (reflCell d)) := by
    rw [restrict_cell_eq_sum]
    exact aestronglyMeasurable_sum_measure_iff.2 fun ε =>
      (measurableEmbedding_flip ε).aestronglyMeasurable_map_iff.2 (h ε).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 (integrable_cell_iff.2 fun ε => ?_)
  exact (memLp_two_iff_integrable_sq (h ε).aestronglyMeasurable).1 (h ε)

/-- `∫_□̃ H = 2^d ∫_□ G` when `H ∘ σ_ε = G` almost everywhere in `□` for every `ε`. -/
theorem integral_cell_of_flip_ae_eq {H G : Vec d → ℝ}
    (hG : Integrable G (volume.restrict (unitCube d)))
    (h : ∀ ε : Fin d → Bool, (fun y => H (flip ε y)) =ᵐ[volume.restrict (unitCube d)] G) :
    ∫ x in reflCell d, H x = 2 ^ d * ∫ y in unitCube d, G y := by
  have hH : Integrable H (volume.restrict (reflCell d)) :=
    integrable_cell_iff.2 fun ε => hG.congr (h ε).symm
  rw [integral_cell_eq_sum hH]
  simp only [integral_congr_ae (h _), Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Reflections with prescribed parities -/

/-- The sign `∏_{i : p i, ε i} (-1)` of a reflection with parities `p` on the copy `σ_ε □`. -/
def paritySign (p ε : Fin d → Bool) : ℝ := ∏ i, if p i = true ∧ ε i = true then -1 else 1

private theorem paritySign_mul_self (p ε : Fin d → Bool) : paritySign p ε * paritySign p ε = 1 := by
  rw [paritySign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num

/-- The reflection of `g` with parities `p`: `x ↦ (∏_{i : p i, x_i < 0} (-1)) g(|x₁|, …, |x_d|)`,
odd in the coordinates with `p i = true` and even in the others. With `p = false` this is the
even reflection `f̃` of the book. -/
def parityRefl (p : Fin d → Bool) (g : Vec d → ℝ) (x : Vec d) : ℝ :=
  (∏ i, if p i = true ∧ x i < 0 then (-1 : ℝ) else 1) * g fun i => |x i|

private theorem parityRefl_flip (p ε : Fin d → Bool) (g : Vec d → ℝ) {y : Vec d}
    (hy : y ∈ unitCube d) : parityRefl p g (flip ε y) = paritySign p ε * g y := by
  have hy' := mem_unitCube.1 hy
  have habs : (fun i => |flip ε y i|) = y := funext fun i => by
    rw [abs_flip_apply, abs_of_pos (hy' i).1]
  unfold parityRefl paritySign
  rw [habs]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hneg : flip ε y i < 0 ↔ ε i = true := by
    simp only [flip, flipSign]
    cases ε i <;> simp [(hy' i).1, (hy' i).1.le]
  simp only [hneg]

/-- On the copy `σ_ε □` the reflection with parities `p` is `paritySign p ε` times `g`. -/
theorem parityRefl_flip_ae (p ε : Fin d → Bool) (g : Vec d → ℝ) :
    (fun y => parityRefl p g (flip ε y)) =ᵐ[volume.restrict (unitCube d)]
      fun y => paritySign p ε * g y := by
  filter_upwards [ae_restrict_mem (isOpen_cube _ _).measurableSet] with y hy
  exact parityRefl_flip p ε g hy

/-- The reflection with parities of `g ∈ L²(□)` is in `L²(□̃)`. -/
theorem memLp_parityRefl (p : Fin d → Bool) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (unitCube d))) :
    MemLp (parityRefl p g) 2 (volume.restrict (reflCell d)) :=
  memLp_cell_of_forall fun ε =>
    (hg.const_mul (paritySign p ε)).ae_eq (parityRefl_flip_ae p ε g).symm

/-- `∫_□̃ g̃ h̃ = 2^d ∫_□ g h` for two reflections with the same parities. -/
theorem integral_cell_parityRefl_mul (p : Fin d → Bool) {g h : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (unitCube d)))
    (hh : MemLp h 2 (volume.restrict (unitCube d))) :
    ∫ x in reflCell d, parityRefl p g x * parityRefl p h x =
      2 ^ d * ∫ y in unitCube d, g y * h y := by
  refine integral_cell_of_flip_ae_eq (hg.integrable_mul hh) fun ε => ?_
  filter_upwards [parityRefl_flip_ae p ε g, parityRefl_flip_ae p ε h] with y h1 h2
  rw [h1, h2]
  linear_combination (g y * h y) * paritySign_mul_self p ε

/-- `∫_□̃ f̃ = 2^d ∫_□ f` for the even reflection. -/
theorem integral_cell_parityRefl_even {g : Vec d → ℝ}
    (hg : Integrable g (volume.restrict (unitCube d))) :
    ∫ x in reflCell d, parityRefl (fun _ => false) g x = 2 ^ d * ∫ y in unitCube d, g y := by
  refine integral_cell_of_flip_ae_eq hg fun ε => ?_
  filter_upwards [parityRefl_flip_ae (fun _ => false) ε g] with y h1
  rw [h1, paritySign]
  simp

end QSH.LemmaB19
