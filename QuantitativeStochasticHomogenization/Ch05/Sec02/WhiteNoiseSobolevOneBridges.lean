import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOne
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseLocNegSobolev
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation
import QuantitativeStochasticHomogenization.Ch06.Sec02.WeakDerivativeSmooth

/-!
# Proposition 5.14 on `W^{α,1}` tests: the smooth tests

Bridges between the statement `WhiteNoiseSobolevOneTests` and (5.20) on smooth tests:

* `wAlphaOneNorm_listDerivative`: for a smooth `φ` with its classical derivatives along lists,
  `wAlphaOneNorm α = sobolevNormOn α 1 univ φ`;
* `smoothSobolevOneNorm_le_wAlphaOneNorm`: the multi-index norm of (5.20) on smooth tests is at
  most the list norm, with constant `1` (each multi-index is one list, `multiIndexList`, and the
  map is injective, so its sums are sub-sums);
* `isWAlphaOne_listDerivative`: a smooth test with its classical derivatives is in `W^{α,1}`.

Not in the print: nothing (lists against multi-indices is a difference of form, the norms agree up
to `C(α, d)`; see the difference of form in the statement module).
-/

open MeasureTheory Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Multi-indices as lists -/

theorem multiIndexDerivative_eq_foldr {m : ℕ} (w : Fin d → Fin (m + 1)) (φ : Vec d → ℝ) :
    multiIndexDerivative w φ = (multiIndexList w).foldr coordinateDerivative φ := rfl

private theorem count_multiIndexList' {m : ℕ} (w : Fin d → Fin (m + 1)) (j : Fin d) :
    (multiIndexList w).count j = (w j).val :=
  QSH.count_multiIndexList w j

theorem multiIndexList_injective {m : ℕ} :
    Function.Injective (multiIndexList (d := d) (m := m)) := fun w₁ w₂ h =>
  funext fun j => Fin.ext (by rw [← count_multiIndexList', h, count_multiIndexList'])

/-- A list of length `m` is a permutation of the list of its multi-index. -/
theorem perm_multiIndexList {m : ℕ} (l : List (Fin d)) (hl : l.length = m) :
    l.Perm (multiIndexList fun j => (⟨l.count j, Nat.lt_succ_of_le
      (hl ▸ List.count_le_length)⟩ : Fin (m + 1))) :=
  List.perm_iff_count.2 fun a => by rw [count_multiIndexList']

/-- `Σ_w a(l w)` over an injective `l` with values in a set `B` is at most `Σ_B a`. -/
private theorem sum_comp_le_sum {ι κ : Type*} [DecidableEq κ] (A : Finset ι) (B : Finset κ)
    (l : ι → κ) (hl : Function.Injective l) (hB : ∀ w ∈ A, l w ∈ B) (a : κ → ℝ≥0∞) :
    ∑ w ∈ A, a (l w) ≤ ∑ x ∈ B, a x := by
  rw [← Finset.sum_image fun x _ y _ h => hl h]
  exact Finset.sum_le_sum_of_subset fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact hB w hw

/-- The sum over lists of each length `j ≤ k` is the sum over the lists of length `≤ k`. -/
private theorem sum_range_sum_ofFn (k : ℕ) (a : List (Fin d) → ℝ≥0∞) :
    ∑ j ∈ Finset.range (k + 1), ∑ u : Fin j → Fin d, a (List.ofFn u) =
      ∑ x ∈ ((Finset.range (k + 1)).sigma fun j => (Finset.univ : Finset (Fin j → Fin d))).image
        (fun p => List.ofFn p.2), a x := by
  rw [Finset.sum_image fun p _ q _ h => List.ofFn_inj'.1 h, Finset.sum_sigma]

private theorem mem_sigma_image {k : ℕ} (l : List (Fin d)) (hl : l.length ≤ k) :
    l ∈ ((Finset.range (k + 1)).sigma fun j => (Finset.univ : Finset (Fin j → Fin d))).image
      (fun p => List.ofFn p.2) :=
  Finset.mem_image.2 ⟨⟨l.length, l.get⟩, Finset.mem_sigma.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hl), Finset.mem_univ _⟩, List.ofFn_get l⟩

private theorem mem_image_ofFn {m : ℕ} (l : List (Fin d)) (hl : l.length = m) :
    l ∈ (Finset.univ : Finset (Fin m → Fin d)).image List.ofFn := by
  subst hl
  exact Finset.mem_image.2 ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩

theorem fractionalSeminorm_eq_fractionalSeminormOn_univ (σ : ℝ) (v : Vec d → ℝ) :
    fractionalSeminorm σ 1 v = fractionalSeminormOn σ 1 univ v := by
  simp [fractionalSeminorm, fractionalSeminormOn]

/-! ## The norms on smooth tests -/

/-- **The list norm of a smooth function** is (B.3) on `ℝ^d` (`sobolevNormOn`). -/
theorem wAlphaOneNorm_listDerivative (α : ℝ) (φ : Vec d → ℝ) :
    wAlphaOneNorm α (fun l => listDerivative l φ) = sobolevNormOn α 1 univ φ := by
  unfold wAlphaOneNorm sobolevNormOn fractionalSobolevNormOn wkpNorm
  rw [ENNReal.ofReal_one]
  split_ifs <;> simp [listDerivative]

/-- **`‖φ‖_{W^{α,1}}` in multi-indices is at most the list norm** (constant `1`). -/
theorem smoothSobolevOneNorm_le_wAlphaOneNorm (α : ℝ≥0) (φ : NoiseTest d) :
    smoothSobolevOneNorm α φ ≤ wAlphaOneNorm α (fun l => listDerivative l φ) := by
  rw [wAlphaOneNorm_listDerivative]
  set m := ⌊(α : ℝ)⌋₊ with hm
  simp only [smoothSobolevOneNorm, sobolevNormOn, ← hm, ENNReal.ofReal_one,
    Measure.restrict_univ]
  refine add_le_add ?_ ?_
  · have hmem : ∀ w ∈ Finset.univ.filter (fun w : Fin d → Fin (m + 1) => ∑ j, (w j).val ≤ m),
        multiIndexList w ∈ ((Finset.range (m + 1)).sigma fun j =>
          (Finset.univ : Finset (Fin j → Fin d))).image (fun p => List.ofFn p.2) := fun w hw =>
      mem_sigma_image _ (by rw [length_multiIndexList]; exact (Finset.mem_filter.1 hw).2)
    have key := (sum_comp_le_sum _ _ multiIndexList multiIndexList_injective hmem
      (fun l => eLpNorm (l.foldr coordinateDerivative (φ : Vec d → ℝ)) 1 volume)).trans_eq
      (sum_range_sum_ofFn m _).symm
    rw [Finset.sum_filter] at key
    exact key
  · split_ifs with h0 h1 h1
    · exact le_rfl
    · exact bot_le
    · exact absurd (by rw [h1, sub_self]) h0
    · have hmem : ∀ w ∈ Finset.univ.filter (fun w : Fin d → Fin (m + 1) => ∑ j, (w j).val = m),
          multiIndexList w ∈ (Finset.univ : Finset (Fin m → Fin d)).image List.ofFn := fun w hw =>
        mem_image_ofFn _ (by rw [length_multiIndexList]; exact (Finset.mem_filter.1 hw).2)
      have key := (sum_comp_le_sum _ _ multiIndexList multiIndexList_injective hmem
        (fun l => fractionalSeminormOn ((α : ℝ) - m) 1 univ
          (l.foldr coordinateDerivative (φ : Vec d → ℝ)))).trans_eq
        (Finset.sum_image fun x _ y _ h => List.ofFn_injective h)
      rw [Finset.sum_filter] at key
      simp only [fractionalSeminorm_eq_fractionalSeminormOn_univ]
      exact key

/-! ## Smooth tests are `W^{α,1}` tests -/

/-- The derivatives of a smooth test along a list of length `k` have finite Gagliardo seminorm:
the list is a permutation of a multi-index of order `k`, a term of `smoothSobolevOneNorm`. -/
private theorem fractionalSeminormOn_listDerivative_lt_top (α : ℝ≥0) (φ : NoiseTest d)
    (hσ : (α : ℝ) ≠ ⌊(α : ℝ)⌋₊) (u : Fin ⌊(α : ℝ)⌋₊ → Fin d) :
    fractionalSeminormOn ((α : ℝ) - ⌊(α : ℝ)⌋₊) 1 univ
      (listDerivative (List.ofFn u) φ) < ⊤ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ x y : Vec 0, listDerivative (List.ofFn u) (φ : Vec 0 → ℝ) x -
        listDerivative (List.ofFn u) (φ : Vec 0 → ℝ) y = 0 := fun x y => by
      rw [Subsingleton.elim x y, sub_self]
    simp [fractionalSeminormOn, h0]
  let w : Fin d → Fin (⌊(α : ℝ)⌋₊ + 1) := fun j => ⟨(List.ofFn u).count j,
    Nat.lt_succ_of_le (le_of_le_of_eq List.count_le_length List.length_ofFn)⟩
  have hp : (List.ofFn u).Perm (multiIndexList w) := perm_multiIndexList _ List.length_ofFn
  have hder : listDerivative (List.ofFn u) (φ : Vec d → ℝ) = multiIndexDerivative w φ := by
    rw [multiIndexDerivative_eq_foldr]
    exact foldr_coordinateDerivative_perm φ.contDiff hp
  have hlen : ∑ j, (w j).val = ⌊(α : ℝ)⌋₊ := by
    rw [← length_multiIndexList, ← hp.length_eq, List.length_ofFn]
  rw [hder, ← fractionalSeminorm_eq_fractionalSeminormOn_univ]
  refine lt_of_le_of_lt ?_ (smoothSobolevOneNorm_ne_top hd α φ).lt_top
  simp only [smoothSobolevOneNorm]
  refine le_trans ?_ le_add_self
  simp only [sub_eq_zero, hσ, ↓reduceIte]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ w))
  simp [hlen]

/-- **A smooth test with its classical derivatives is in `W^{α,1}(ℝ^d)`**, `α ≥ 0`. -/
theorem isWAlphaOne_listDerivative (α : ℝ≥0) (φ : NoiseTest d) :
    IsWAlphaOne α φ (fun l => listDerivative l φ) := by
  have hk : ∀ k, IsWkp univ 1 k (φ : Vec d → ℝ) (fun l => listDerivative l φ) := fun k =>
    { nil := rfl
      memLp := fun l _ => by
        rw [Measure.restrict_univ]
        exact (foldr_coordinateDerivative_contDiff φ.contDiff l).continuous
          |>.memLp_of_hasCompactSupport
          (hasCompactSupport_foldr_coordinateDerivative φ.hasCompactSupport l)
      weak := fun l i _ =>
        hasWeakPartialDerivative_of_contDiff (foldr_coordinateDerivative_contDiff φ.contDiff l) i }
  unfold IsWAlphaOne
  split_ifs with h
  · exact hk _
  · exact ⟨hk _, fractionalSeminormOn_listDerivative_lt_top α φ h⟩

end QSH.WhiteNoise
