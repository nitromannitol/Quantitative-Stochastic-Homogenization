import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Dyadic cells

The half-open cells represent the open dyadic interiors used in the proof of
Proposition 5.14 up to their null boundaries. They form an exact partition.
-/

open MeasureTheory Set

noncomputable section

namespace QSH.WhiteNoise

/-- The half-open dyadic cell of scale `n` and integer index `z`. -/
def dyadicCell {d : ℕ} (n : ℤ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico ((2 : ℝ) ^ (-n) * (z i : ℝ))
    ((2 : ℝ) ^ (-n) * ((z i : ℝ) + 1))

theorem mem_dyadicCell_iff {d : ℕ} {n : ℤ} {z : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ dyadicCell n z ↔ ∀ i, (2 : ℝ) ^ (-n) * (z i : ℝ) ≤ x i ∧
      x i < (2 : ℝ) ^ (-n) * ((z i : ℝ) + 1) := by
  simp [dyadicCell]

theorem measurableSet_dyadicCell {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    MeasurableSet (dyadicCell n z) := by
  apply MeasurableSet.univ_pi
  intro i
  exact measurableSet_Ico

theorem volume_dyadicCell {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    volume (dyadicCell n z) = ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ d) := by
  rw [dyadicCell, Real.volume_pi_Ico]
  simp only [show ∀ i, (2 : ℝ) ^ (-n) * ((z i : ℝ) + 1) -
      (2 : ℝ) ^ (-n) * (z i : ℝ) = (2 : ℝ) ^ (-n) by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

theorem dyadicCell_ae_eq_open {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    dyadicCell n z =ᵐ[volume] Set.pi Set.univ (fun i =>
      Set.Ioo ((2 : ℝ) ^ (-n) * (z i : ℝ))
        ((2 : ℝ) ^ (-n) * ((z i : ℝ) + 1))) := by
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioo_ae_eq_Icc.symm

theorem pairwise_disjoint_dyadicCell {d : ℕ} (n : ℤ) :
    Pairwise (Function.onFun Disjoint (dyadicCell (d := d) n)) := by
  intro z w hzw
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hzw
  have hx := (mem_dyadicCell_iff.mp hx) i
  have hy := (mem_dyadicCell_iff.mp hy) i
  have ht : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  rcases lt_or_gt_of_ne hi with h | h
  · have h' : (z i : ℝ) + 1 ≤ (w i : ℝ) := by exact_mod_cast h
    nlinarith
  · have h' : (w i : ℝ) + 1 ≤ (z i : ℝ) := by exact_mod_cast h
    nlinarith

theorem mem_dyadicCell_floor {d : ℕ} (n : ℤ) (x : Fin d → ℝ) :
    x ∈ dyadicCell n (fun i => ⌊(2 : ℝ) ^ n * x i⌋) := by
  rw [mem_dyadicCell_iff]
  intro i
  have ht : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  have hid : (2 : ℝ) ^ (-n) * ((2 : ℝ) ^ n * x i) = x i := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  constructor
  · calc
      (2 : ℝ) ^ (-n) * (⌊(2 : ℝ) ^ n * x i⌋ : ℤ) ≤
          (2 : ℝ) ^ (-n) * ((2 : ℝ) ^ n * x i) :=
        mul_le_mul_of_nonneg_left (Int.floor_le _) ht.le
      _ = x i := hid
  · calc
      x i = (2 : ℝ) ^ (-n) * ((2 : ℝ) ^ n * x i) := hid.symm
      _ < (2 : ℝ) ^ (-n) * ((⌊(2 : ℝ) ^ n * x i⌋ : ℤ) + 1) :=
        mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) ht

theorem iUnion_dyadicCell {d : ℕ} (n : ℤ) :
    (⋃ z : Fin d → ℤ, dyadicCell n z) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨_, mem_dyadicCell_floor n x⟩


/-- Each cell is the union of its `2 ^ d` half-open children. -/
theorem dyadicCell_eq_iUnion_children {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    dyadicCell n z = ⋃ η : Fin d → Fin 2,
      dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ)) := by
  classical
  have hs : (2 : ℝ) ^ (-n) = 2 * (2 : ℝ) ^ (-(n + 1)) := by
    have h : -(n + 1) = -n + (-1) := by omega
    rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  have ht : 0 < (2 : ℝ) ^ (-(n + 1)) := by positivity
  ext x
  simp only [mem_iUnion, mem_dyadicCell_iff]
  constructor
  · intro hx
    let η : Fin d → Fin 2 := fun i =>
      if x i < (2 : ℝ) ^ (-(n + 1)) * (2 * (z i : ℝ) + 1) then 0 else 1
    refine ⟨η, ?_⟩
    intro i
    have hi := hx i
    rw [hs] at hi
    by_cases h : x i < (2 : ℝ) ^ (-(n + 1)) * (2 * (z i : ℝ) + 1)
    · simp only [η, h, ↓reduceIte, Fin.val_zero, Nat.cast_zero, add_zero,
        Int.cast_mul, Int.cast_ofNat]
      constructor
      · nlinarith
      · exact True.intro
    · simp only [η, h, ↓reduceIte, Fin.val_one, Nat.cast_one,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      constructor <;> nlinarith
  · rintro ⟨η, hη⟩ i
    have hi := hη i
    rw [hs]
    have hzero : (0 : ℝ) ≤ ((η i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hone : ((η i : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.le_of_lt_succ (η i).isLt)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hi
    constructor <;> nlinarith

/-- Distinct child indices give disjoint cells. -/
theorem pairwise_disjoint_dyadicCell_children {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    Pairwise (Function.onFun Disjoint (fun η : Fin d → Fin 2 =>
      dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ)))) := by
  intro η θ hne
  apply pairwise_disjoint_dyadicCell (n + 1)
  intro h
  apply hne
  funext i
  have hi := congrFun h i
  have : (η i : ℕ) = (θ i : ℕ) := by exact_mod_cast (add_left_cancel hi)
  exact Fin.ext this

end QSH.WhiteNoise
