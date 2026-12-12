import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationMeasurable

/-!
# The representation (9.3) of the corrector: lattice weights at scale `√T` (library, P4 piece E8a)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r). By the route sketched in batches/b23r-chk2.md (c) (lc-team-c), the average
"over the √T box": probability weights `p_k = ∏_i q(k_i)` on the lattice points
`ζ_k ∈ [-M, M]^d`, `M = ⌈√T⌉`, with the discrete Gaussian
`q(k) ∝ e^{-(k - M)²/T}`, such that the average of the unit-scale Gaussians `e^{-c|w - ζ_k|²}`
is a Gaussian at scale `√T`:
`∑_k p_k e^{-c|w - ζ_k|²} ≤ C T^{-d/2} e^{-(c'/T)|w|²}` (`exists_latticeAverage_gauss_le`).

The `d`-dimensional sum is a product of one-dimensional ones (`Finset.prod_univ_sum`); in one
dimension `∑_k e^{-b(w - k)²} ≤ e^b √(2π/b)` by comparison with an integral
(`sum_gauss_shift_le`), and the normalisation is `≥ √T e^{-4}` (`sqrt_mul_exp_le_latticeMass`).
-/

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ}

/-- `M = ⌈√T⌉`. -/
def latticeCount (T : ℝ) : ℕ := ⌈Real.sqrt T⌉₊

/-- The one-dimensional mass `∑_{k ≤ 2M} e^{-(k - M)²/T}`. -/
def latticeMass (T : ℝ) : ℝ :=
  ∑ j ∈ range (2 * latticeCount T + 1), Real.exp (-((j : ℝ) - latticeCount T) ^ 2 / T)

/-- The one-dimensional weight `q(k) = e^{-(k - M)²/T}` normalised. -/
def latticeQ (T : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) - latticeCount T) ^ 2 / T) / latticeMass T

/-- The index box `{0, …, 2M}^d`. -/
def latticeIdx (T : ℝ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ => range (2 * latticeCount T + 1)

/-- The lattice point `ζ_k = k - (M, …, M)`. -/
def latticeBoxPoint (T : ℝ) (k : Fin d → ℕ) : LatticeIndex d :=
  fun i => (k i : ℤ) - latticeCount T

/-- The weight `p_k = ∏_i q(k_i)`. -/
def latticeP (T : ℝ) (k : Fin d → ℕ) : ℝ := ∏ i, latticeQ T (k i)

theorem latticeShift_latticeBoxPoint (T : ℝ) (k : Fin d → ℕ) (i : Fin d) :
    latticeShift (latticeBoxPoint T k) i = (k i : ℝ) - latticeCount T := by
  simp [latticeShift, latticeBoxPoint]

/-- **In one dimension**: `∑_{k ≤ 2M} e^{-b(w - (k - M))²} ≤ e^b √(2π/b)`. -/
theorem sum_gauss_shift_le {b : ℝ} (hb : 0 < b) (M : ℕ) (w : ℝ) :
    ∑ k ∈ range (2 * M + 1), Real.exp (-b * (w - ((k : ℝ) - M)) ^ 2) ≤
      Real.exp b * Real.sqrt (2 * Real.pi / b) := by
  set g : ℝ → ℝ := fun u => Real.exp b * Real.exp (-(b / 2) * (w - u) ^ 2) with hg
  have hgc : Continuous g := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)))
  set a : ℕ → ℝ := fun k => (k : ℝ) - M with ha
  have hpt : ∀ k : ℕ, Real.exp (-b * (w - ((k : ℝ) - M)) ^ 2) ≤ ∫ u in a k..a (k + 1), g u := by
    intro k
    have hak : a (k + 1) = a k + 1 := by simp only [ha]; push_cast; ring
    have hle : a k ≤ a (k + 1) := by rw [hak]; linarith
    calc Real.exp (-b * (w - ((k : ℝ) - M)) ^ 2)
        = ∫ _u in a k..a (k + 1), Real.exp (-b * (w - ((k : ℝ) - M)) ^ 2) := by
          rw [intervalIntegral.integral_const, hak, smul_eq_mul]
          ring
      _ ≤ ∫ u in a k..a (k + 1), g u := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (hgc.intervalIntegrable _ _) fun u hu => ?_
          rw [hak] at hu
          simp only [hg, ha] at hu ⊢
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h1 : (w - u) ^ 2 ≤ 2 * (w - ((k : ℝ) - M)) ^ 2 + 2 := by
            nlinarith [sq_nonneg (w - ((k : ℝ) - M) + (u - ((k : ℝ) - M))), hu.1, hu.2]
          nlinarith
  have hgi : Integrable g := by
    have h := ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).comp_sub_right w).const_mul
      (Real.exp b)
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [hg]
    congr 2
    ring
  have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
  have h0n : a 0 ≤ a (2 * M + 1) := by simp only [ha]; push_cast; linarith
  calc ∑ k ∈ range (2 * M + 1), Real.exp (-b * (w - ((k : ℝ) - M)) ^ 2)
      ≤ ∑ k ∈ range (2 * M + 1), ∫ u in a k..a (k + 1), g u := sum_le_sum fun k _ => hpt k
    _ = ∫ u in a 0..a (2 * M + 1), g u :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ => hgc.intervalIntegrable _ _
    _ ≤ ∫ u, g u := by
        rw [intervalIntegral.integral_of_le h0n]
        exact setIntegral_le_integral hgi (Eventually.of_forall hg0)
    _ = Real.exp b * Real.sqrt (2 * Real.pi / b) := by
        simp only [hg]
        rw [integral_const_mul]
        congr 1
        have h := integral_sub_right_eq_self (μ := volume)
          (fun u : ℝ => Real.exp (-(b / 2) * u ^ 2)) w
        rw [show (fun u => Real.exp (-(b / 2) * (w - u) ^ 2)) =
            fun u => Real.exp (-(b / 2) * (u - w) ^ 2) from
          funext fun u => by rw [← neg_sub u w, neg_sq], h, integral_gaussian]
        congr 1
        field_simp

/-- **The normalisation**: `√T e^{-4} ≤ ∑_{k ≤ 2M} e^{-(k - M)²/T}` for `T ≥ 1`. -/
theorem sqrt_mul_exp_le_latticeMass {T : ℝ} (hT : 1 ≤ T) :
    Real.sqrt T * Real.exp (-4) ≤ latticeMass T := by
  have hT0 : 0 < T := by linarith
  set M := latticeCount T with hM
  have hM1 : (M : ℝ) < Real.sqrt T + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg T)
  have hM2 : Real.sqrt T ≤ M := Nat.le_ceil _
  have hs1 : 1 ≤ Real.sqrt T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT
  have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hterm : ∀ j ∈ range (2 * M + 1), Real.exp (-4) ≤
      Real.exp (-((j : ℝ) - M) ^ 2 / T) := fun j hj => by
    refine Real.exp_le_exp.2 ?_
    have hj' : (j : ℝ) ≤ 2 * M := by
      have := mem_range.1 hj
      exact_mod_cast Nat.lt_succ_iff.1 this
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hsq : ((j : ℝ) - M) ^ 2 ≤ 4 * T := by
      have h1 : ((j : ℝ) - M) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      have h2 : (M : ℝ) ^ 2 ≤ (2 * Real.sqrt T) ^ 2 := by
        have : (M : ℝ) ≤ 2 * Real.sqrt T := by linarith
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith
      nlinarith
    rw [le_div_iff₀ hT0]
    linarith
  have hcard := card_nsmul_le_sum (range (2 * M + 1)) _ _ hterm
  rw [card_range, nsmul_eq_mul] at hcard
  unfold latticeMass
  rw [← hM]
  refine le_trans ?_ hcard
  push_cast
  have : 0 < Real.exp (-4) := Real.exp_pos _
  nlinarith

theorem latticeMass_pos {T : ℝ} (hT : 1 ≤ T) : 0 < latticeMass T :=
  lt_of_lt_of_le (by have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < T); positivity)
    (sqrt_mul_exp_le_latticeMass hT)

theorem latticeQ_nonneg (T : ℝ) (k : ℕ) (hT : 1 ≤ T) : 0 ≤ latticeQ T k :=
  div_nonneg (Real.exp_pos _).le (latticeMass_pos hT).le

theorem latticeP_nonneg {T : ℝ} (hT : 1 ≤ T) (k : Fin d → ℕ) : 0 ≤ latticeP T k :=
  prod_nonneg fun _ _ => latticeQ_nonneg T _ hT

/-- **The weights sum to one.** -/
theorem sum_latticeP {T : ℝ} (hT : 1 ≤ T) : ∑ k ∈ latticeIdx (d := d) T, latticeP T k = 1 := by
  unfold latticeIdx latticeP
  rw [← prod_univ_sum (fun _ => range (2 * latticeCount T + 1)) (fun _ k => latticeQ T k)]
  refine prod_eq_one fun _ _ => ?_
  unfold latticeQ
  rw [← sum_div]
  exact div_self (latticeMass_pos hT).ne'

/-- **The average of unit-scale Gaussians over the lattice weights is a Gaussian at scale
`√T`**: `∑_k p_k e^{-c|w - ζ_k|²} ≤ C T^{-d/2} e^{-(c'/T)|w|²}` for `T ≥ 1`. -/
theorem exists_latticeAverage_gauss_le {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 ≤ C ∧ 0 < c' ∧ ∀ T : ℝ, 1 ≤ T → ∀ w : Vec d,
      ∑ k ∈ latticeIdx T, latticeP T k *
          Real.exp (-c * euclideanSq (w - latticeShift (latticeBoxPoint T k))) ≤
        C * T ^ (-(d : ℝ) / 2) * Real.exp (-(c' / T) * euclideanSq w) := by
  set c' : ℝ := min (1 / 2) (c / 4) with hc'
  have hc'0 : 0 < c' := lt_min (by norm_num) (by positivity)
  set B : ℝ := Real.exp 4 * (Real.exp (c / 2) * Real.sqrt (2 * Real.pi / (c / 2))) with hB
  refine ⟨B ^ d, c', by positivity, hc'0, fun T hT w => ?_⟩
  have hT0 : 0 < T := by linarith
  set M := latticeCount T with hM
  have hZ := sqrt_mul_exp_le_latticeMass hT
  have hZ0 := latticeMass_pos hT
  -- the one-dimensional bound
  have h1 : ∀ x : ℝ, ∑ j ∈ range (2 * M + 1), latticeQ T j *
      Real.exp (-c * (x - ((j : ℝ) - M)) ^ 2) ≤
        B * T ^ (-(1 : ℝ) / 2) * Real.exp (-(c' / T) * x ^ 2) := fun x => by
    have hpt : ∀ j : ℕ, latticeQ T j * Real.exp (-c * (x - ((j : ℝ) - M)) ^ 2) ≤
        (latticeMass T)⁻¹ * Real.exp (-(c' / T) * x ^ 2) *
          Real.exp (-(c / 2) * (x - ((j : ℝ) - M)) ^ 2) := fun j => by
      unfold latticeQ
      rw [div_eq_inv_mul, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ0.le)
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      set k : ℝ := (j : ℝ) - M
      have hw : x ^ 2 ≤ 2 * k ^ 2 + 2 * (x - k) ^ 2 := by nlinarith [sq_nonneg (x - 2 * k)]
      have hc1 : c' ≤ 1 / 2 := min_le_left _ _
      have hc2 : c' ≤ c / 4 := min_le_right _ _
      have e1 : c' / T * x ^ 2 ≤ k ^ 2 / T + c / 2 * (x - k) ^ 2 := by
        have hA : c' / T * x ^ 2 ≤ c' / T * (2 * k ^ 2 + 2 * (x - k) ^ 2) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
        have hB1 : c' / T * (2 * k ^ 2) ≤ k ^ 2 / T := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT0]
          nlinarith [sq_nonneg k]
        have hB2 : c' / T * (2 * (x - k) ^ 2) ≤ c / 2 * (x - k) ^ 2 := by
          have : c' / T ≤ c' := div_le_self hc'0.le hT
          nlinarith [sq_nonneg (x - k)]
        nlinarith
      have : -k ^ 2 / T = -(k ^ 2 / T) := by ring
      nlinarith
    calc ∑ j ∈ range (2 * M + 1), latticeQ T j * Real.exp (-c * (x - ((j : ℝ) - M)) ^ 2)
        ≤ ∑ j ∈ range (2 * M + 1), (latticeMass T)⁻¹ * Real.exp (-(c' / T) * x ^ 2) *
            Real.exp (-(c / 2) * (x - ((j : ℝ) - M)) ^ 2) := sum_le_sum fun j _ => hpt j
      _ = (latticeMass T)⁻¹ * Real.exp (-(c' / T) * x ^ 2) *
            ∑ j ∈ range (2 * M + 1), Real.exp (-(c / 2) * (x - ((j : ℝ) - M)) ^ 2) := by
          rw [mul_sum]
      _ ≤ (latticeMass T)⁻¹ * Real.exp (-(c' / T) * x ^ 2) *
            (Real.exp (c / 2) * Real.sqrt (2 * Real.pi / (c / 2))) := by
          gcongr
          exact sum_gauss_shift_le (by positivity) M x
      _ ≤ (Real.sqrt T * Real.exp (-4))⁻¹ * Real.exp (-(c' / T) * x ^ 2) *
            (Real.exp (c / 2) * Real.sqrt (2 * Real.pi / (c / 2))) := by
          gcongr
      _ = B * T ^ (-(1 : ℝ) / 2) * Real.exp (-(c' / T) * x ^ 2) := by
          rw [hB, Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2) by ring,
            Real.rpow_neg hT0.le, mul_inv, ← Real.exp_neg, neg_neg]
          ring
  -- the product structure
  have hprod : ∀ k : Fin d → ℕ, latticeP T k *
      Real.exp (-c * euclideanSq (w - latticeShift (latticeBoxPoint T k))) =
        ∏ i, latticeQ T (k i) * Real.exp (-c * (w i - ((k i : ℝ) - M)) ^ 2) := fun k => by
    unfold latticeP
    rw [prod_mul_distrib]
    congr 1
    unfold euclideanSq dot
    rw [mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, latticeShift_latticeBoxPoint, sq]
  calc ∑ k ∈ latticeIdx T, latticeP T k *
        Real.exp (-c * euclideanSq (w - latticeShift (latticeBoxPoint T k)))
      = ∏ i, ∑ j ∈ range (2 * M + 1), latticeQ T j *
          Real.exp (-c * (w i - ((j : ℝ) - M)) ^ 2) := by
        rw [prod_univ_sum (fun _ => range (2 * M + 1))
          (fun i j => latticeQ T j * Real.exp (-c * (w i - ((j : ℝ) - M)) ^ 2))]
        exact sum_congr rfl fun k _ => hprod k
    _ ≤ ∏ i : Fin d, B * T ^ (-(1 : ℝ) / 2) * Real.exp (-(c' / T) * w i ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
          mul_nonneg (latticeQ_nonneg T j hT) (Real.exp_pos _).le) fun i _ => h1 (w i)
    _ = B ^ d * T ^ (-(d : ℝ) / 2) * Real.exp (-(c' / T) * euclideanSq w) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ,
          Fintype.card_fin, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0.le, ← Real.exp_sum]
        unfold euclideanSq dot
        rw [mul_sum]
        congr 2
        · ring
        · exact sum_congr rfl fun i _ => by ring

end CorrectorRepresentation

end QSH
