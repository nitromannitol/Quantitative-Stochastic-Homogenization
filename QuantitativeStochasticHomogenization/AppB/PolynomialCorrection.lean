import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.Ch03.Sec03.PolynomialDerivatives
import QuantitativeStochasticHomogenization.Ch03.Sec03.SkewHessian
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub

/-!
# Polynomial corrections in `W^{k,p}(U)` (for Theorem B.9 with every `k`)

Tools for the proof of Theorem B.9 for every `k` (AKM 28419-28427; no proof printed, "They can be
found in [96]", 28266):
- `listPderiv l Q`: the formal derivative `∂_{l₁} ⋯ ∂_{l_m} Q` of a polynomial, with
  `listDerivative l (x ↦ Q(x)) = (x ↦ (listPderiv l Q)(x))` (`listDerivative_eval`).
- `topPolynomial k c`: a polynomial of degree `≤ k` whose derivatives `∂^l`, `|l| = k`, are the
  prescribed constants `c l`, for `c` invariant under permutations of `l`
  (`listPderiv_topPolynomial`).
- The weak derivatives `g l` of a `W^{k,p}(U)` family depend on `l` only up to permutation, almost
  everywhere in `U` (`IsWkp.ae_eq_of_perm`); so their averages are symmetric, and there is a
  polynomial `P` of degree `≤ k` with `∂^l P = (g l)_U` for `|l| = k`
  (`IsWkp.exists_polynomial_correction`).
- `u - P` with the derivatives `g l - ∂^l P` is again a `W^{k,p}(U)` family on bounded `U`
  (`IsWkp.sub_eval`).
-/

open MeasureTheory Filter MvPolynomial
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The formal derivative `∂_{l₁} ⋯ ∂_{l_m} Q` of a polynomial, for a list `l` of coordinates. -/
def listPderiv (l : List (Fin d)) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  l.foldr (fun i L => (pderiv i).toLinearMap ∘ₗ L) LinearMap.id

@[simp]
theorem listPderiv_nil (Q : MvPolynomial (Fin d) ℝ) : listPderiv [] Q = Q := rfl

@[simp]
theorem listPderiv_cons (i : Fin d) (l : List (Fin d)) (Q : MvPolynomial (Fin d) ℝ) :
    listPderiv (i :: l) Q = pderiv i (listPderiv l Q) := rfl

theorem listDerivative_cons (i : Fin d) (l : List (Fin d)) (φ : Vec d → ℝ) :
    listDerivative (i :: l) φ = coordinateDerivative i (listDerivative l φ) := rfl

/-- Classical derivatives of a polynomial function are the formal ones. -/
theorem listDerivative_eval (l : List (Fin d)) (Q : MvPolynomial (Fin d) ℝ) :
    listDerivative l (fun y => eval y Q) = fun x => eval x (listPderiv l Q) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listDerivative_cons, ih, listPderiv_cons]
    exact coordinateDerivative_eval_mvPolynomial _ i

/-- The multiplicities of the coordinates in a list. -/
def listCount (l : List (Fin d)) : Fin d →₀ ℕ := Multiset.toFinsupp (l : Multiset (Fin d))

theorem listCount_apply (l : List (Fin d)) (i : Fin d) : listCount l i = l.count i := by
  rw [listCount, Multiset.toFinsupp_apply, Multiset.coe_count]

theorem listCount_cons (i : Fin d) (l : List (Fin d)) :
    listCount (i :: l) = listCount l + Finsupp.single i 1 := by
  ext j
  rw [Finsupp.add_apply, listCount_apply, listCount_apply, List.count_cons, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h]

theorem listCount_eq_iff_perm {l l' : List (Fin d)} : listCount l = listCount l' ↔ l.Perm l' := by
  rw [listCount, listCount, Multiset.toFinsupp.injective.eq_iff, Multiset.coe_eq_coe]

theorem listCount_toList (β : Fin d →₀ ℕ) : listCount (Finsupp.toMultiset β).toList = β := by
  rw [listCount, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]

theorem sum_listCount (l : List (Fin d)) : (listCount l).sum (fun _ => id) = l.length := by
  rw [listCount, Multiset.toFinsupp_sum_eq, Multiset.coe_card]

/-- Derivatives of a monomial: `∂^l (a x^β) = a ∏_i β_i (β_i - 1) ⋯ (β_i - n_i + 1) x^{β - n}`,
`n` the multiplicities of `l`. -/
theorem listPderiv_monomial (l : List (Fin d)) (β : Fin d →₀ ℕ) (a : ℝ) :
    listPderiv l (monomial β a) =
      monomial (β - listCount l) (a * ∏ i, ((β i).descFactorial (listCount l i) : ℝ)) := by
  induction l with
  | nil => simp [listCount]
  | cons i l ih =>
    rw [listPderiv_cons, ih, pderiv_monomial, listCount_cons, tsub_add_eq_tsub_tsub]
    congr 1
    have h : ∀ j, ((β j).descFactorial ((listCount l + Finsupp.single i 1 : Fin d →₀ ℕ) j) : ℝ) =
        ((β j).descFactorial (listCount l j) : ℝ) *
          if i = j then (((β i - listCount l i : ℕ)) : ℝ) else 1 := by
      intro j
      rw [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, Nat.descFactorial_succ, Nat.cast_mul]
        ring
      · simp [hij]
    simp_rw [h, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true,
      Finsupp.tsub_apply]
    ring

/-- `Σ_β c(β)/β! x^β` over the multiplicity vectors `β` of the lists of length `k`, where `c(β)` is
`c` at one list with multiplicities `β`: the polynomial with `∂^l = c l` for `|l| = k`. -/
def topPolynomial (k : ℕ) (c : List (Fin d) → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ β ∈ Finset.univ.image (fun w : Fin k → Fin d => listCount (List.ofFn w)),
    monomial β (c (Finsupp.toMultiset β).toList / ∏ i, ((β i).factorial : ℝ))

theorem totalDegree_topPolynomial_le (k : ℕ) (c : List (Fin d) → ℝ) :
    (topPolynomial k c).totalDegree ≤ k := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hβ
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [sum_listCount, List.length_ofFn]

/-- Two lists of the same length whose multiplicities differ: some coordinate is more frequent in
the first. -/
theorem exists_lt_listCount {l l' : List (Fin d)} (hlen : l'.length = l.length)
    (hne : listCount l' ≠ listCount l) : ∃ i, listCount l' i < listCount l i := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hle : (l : Multiset (Fin d)) ≤ (l' : Multiset (Fin d)) := by
    rw [Multiset.le_iff_count]
    intro a
    have := hcon a
    rwa [listCount_apply, listCount_apply, ← Multiset.coe_count, ← Multiset.coe_count] at this
  have heq := Multiset.eq_of_le_of_card_le hle (by simp [hlen])
  exact hne (by rw [listCount, listCount, heq])

/-- **The prescribed top derivatives**: for `c` invariant under permutations of the lists of
length `k`, `∂^l (topPolynomial k c) = c l` for every `|l| = k`. -/
theorem listPderiv_topPolynomial {k : ℕ} {c : List (Fin d) → ℝ}
    (hc : ∀ l l' : List (Fin d), l.length = k → l.Perm l' → c l = c l') {l : List (Fin d)}
    (hl : l.length = k) : listPderiv l (topPolynomial k c) = C (c l) := by
  rw [topPolynomial, map_sum]
  simp_rw [listPderiv_monomial]
  rw [Finset.sum_eq_single (listCount l)]
  · have hperm : l.Perm (Finsupp.toMultiset (listCount l)).toList :=
      listCount_eq_iff_perm.1 (listCount_toList _).symm
    rw [tsub_self, ← hc l _ hl hperm, ← C_apply]
    congr 1
    simp_rw [Nat.descFactorial_self]
    have hF : (∏ i, ((listCount l i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  · intro β hβ hne
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hβ
    obtain ⟨i, hi⟩ := exists_lt_listCount (by rw [List.length_ofFn, hl]) hne
    have hz : ∏ j, (((listCount (List.ofFn w)) j).descFactorial (listCount l j) : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Nat.descFactorial_eq_zero_iff_lt.2 hi, Nat.cast_zero])
    rw [hz, mul_zero, monomial_zero]
  · intro hn
    subst hl
    exact absurd (Finset.mem_image.2 ⟨fun m => l.get m, Finset.mem_univ _,
      by rw [List.ofFn_get]⟩) hn

variable {U : Set (Vec d)} {p : ℝ≥0∞}

/-- A continuous function is in `L^p` of a bounded set. -/
theorem memLp_restrict_of_continuous_of_isBounded {f : Vec d → ℝ} (hf : Continuous f)
    (hU : Bornology.IsBounded U) (p : ℝ≥0∞) : MemLp f p (volume.restrict U) := by
  have hK : IsCompact (closure U) := hU.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (closure U)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine (MemLp.of_bound hf.aestronglyMeasurable C ?_).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  exact (ae_restrict_iff' isClosed_closure.measurableSet).2 (Eventually.of_forall hC)

/-- The weak derivatives of a polynomial function are its classical derivatives. -/
theorem hasWeakPartialDerivative_eval (U : Set (Vec d)) (i : Fin d) (Q : MvPolynomial (Fin d) ℝ) :
    HasWeakPartialDerivative U i (fun x => eval x Q) (fun x => eval x (pderiv i Q)) := by
  have h := hasWeakGradient_of_contDiff (U := U) (contDiff_eval_mvPolynomial Q) i
  simpa only [gradient, coordinateDerivative_eval_mvPolynomial] using h

/-- `u - P ∈ W^{k,p}(U)` with the derivatives `g l - ∂^l P`, on a bounded `U`. -/
theorem IsWkp.sub_eval {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hU : Bornology.IsBounded U) (h : IsWkp U p k u g) (P : MvPolynomial (Fin d) ℝ) :
    IsWkp U p k (fun x => u x - eval x P) (fun l x => g l x - eval x (listPderiv l P)) where
  nil := by rw [← h.nil]; rfl
  memLp l hl := (h.memLp l hl).sub
    (memLp_restrict_of_continuous_of_isBounded (MvPolynomial.continuous_eval _) hU p)
  weak l i hl := hasWeakPartialDerivative_sub (h.weak l i hl) (hasWeakPartialDerivative_eval U i _)

/-- Weak derivatives commute: `g (j :: i :: l)` is also a weak `∂_i` of `g (j :: l)`. -/
theorem IsWkp.hasWeakPartialDerivative_swap {k : ℕ} {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (h : IsWkp U p k u g) {i j : Fin d} {l : List (Fin d)}
    (hl : l.length + 2 ≤ k) : HasWeakPartialDerivative U i (g (j :: l)) (g (j :: i :: l)) := by
  have hj := h.weak l j (by omega)
  have hi := h.weak l i (by omega)
  have hji := h.weak (i :: l) j (by simp only [List.length_cons]; omega)
  refine ⟨hj.2.1, hji.2.1, fun φ hφ => ?_⟩
  have h1 := hj.2.2 (coordinateDerivative i φ) (isSpatialTest_coordinateDerivative hφ i)
  have h2 := hi.2.2 (coordinateDerivative j φ) (isSpatialTest_coordinateDerivative hφ j)
  have h3 := hji.2.2 φ hφ
  have hc : coordinateDerivative j (coordinateDerivative i φ) =
      coordinateDerivative i (coordinateDerivative j φ) :=
    funext fun x => coordinateDerivative_comm_of_contDiff_two (hφ.1.of_le (by simp)) j i x
  rw [hc] at h1
  linarith

/-- The weak derivatives along permuted lists agree almost everywhere in an open `U`. -/
theorem IsWkp.ae_eq_of_perm {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hU : IsOpen U) (h : IsWkp U p k u g) {l l' : List (Fin d)} (hp : l.Perm l')
    (hl : l.length ≤ k) : ∀ᵐ x, x ∈ U → g l x = g l' x := by
  induction hp with
  | nil => exact Eventually.of_forall fun _ _ => rfl
  | cons a hp ih =>
    rename_i l₁ l₂
    simp only [List.length_cons] at hl
    have h1 := h.weak l₁ a (by omega)
    have h2 := h.weak l₂ a (by rw [← hp.length_eq]; omega)
    have hae : g l₂ =ᵐ[volume.restrict U] g l₁ :=
      ((ae_restrict_iff' hU.measurableSet).2 (ih (by omega))).mono fun x hx => hx.symm
    exact HasWeakPartialDerivative.ae_eq hU h1
      (hasWeakPartialDerivative_congr_ae hU h2 hae EventuallyEq.rfl)
  | swap a b l₁ =>
    simp only [List.length_cons] at hl
    exact HasWeakPartialDerivative.ae_eq hU (h.hasWeakPartialDerivative_swap (by omega))
      (h.weak (b :: l₁) a (by simp only [List.length_cons]; omega))
  | trans hp₁ _ ih₁ ih₂ =>
    filter_upwards [ih₁ hl, ih₂ (by rw [← hp₁.length_eq]; exact hl)] with x hx₁ hx₂ hxU
    rw [hx₁ hxU, hx₂ hxU]

/-- **The polynomial correction**: for `u ∈ W^{k,p}(U)`, `U` open, there is a polynomial `P` of
degree `≤ k` whose derivatives `∂^l P`, `|l| = k`, are the averages `(g l)_U`. -/
theorem IsWkp.exists_polynomial_correction {k : ℕ} {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hU : IsOpen U) (h : IsWkp U p k u g) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧
      ∀ l : List (Fin d), l.length = k → listPderiv l P = C (PDE.integralAverage U (g l)) := by
  refine ⟨topPolynomial k fun l => PDE.integralAverage U (g l), totalDegree_topPolynomial_le _ _,
    fun l hl => listPderiv_topPolynomial (fun l l' hl hp => ?_) hl⟩
  rw [PDE.integralAverage, PDE.integralAverage,
    setIntegral_congr_ae hU.measurableSet (h.ae_eq_of_perm hU hp hl.le)]

end QSH
