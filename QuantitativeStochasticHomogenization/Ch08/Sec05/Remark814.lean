import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416Steps
import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodizedGaussian
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43

/-!
# Remark 8.14: the random scale `X_σ(x)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5, Remark 8.14 (AKM.txt 19934-20010).

Proved here: `remark_8_14 : remark_8_14_statement`. For a lattice family `Y(z) ≥ 0` with
`Y(z) ≤ O_{(σ+d)/2}(C₀)`, the scale `X(x) = sup_z (2d Y(z) - |x - z|)` (`latticeSupScale`) is

* 1-Lipschitz, for every realization (`abs_latticeSupScale_sub_le`);
* at least `2d Y(z)` at every lattice point `z` (`le_latticeSupScale_latticeShift`), and at least
  `1` when `Y ≥ 1` (`one_le_latticeSupScale`);
* bounded by `O_σ(C)` at every `x` (`remark814_key`).

The proof of the last point is the printed one:

1. the dyadic bound `(2dY - r)₊ ≤ C r^{-(d-σ)/(2σ)} Y^{(σ+d)/(2σ)}` for `r ≥ 1/2`
   (`max_sub_le_dyadic`), so that `(1 + |x - z|)^{(d-σ)/(2σ)} (2dY(z) - |x - z|)₊ ≤ O_σ(C)`
   (`osBound_supWeightTerm`); the case `|x - z| < 1/2`, which the book leaves to the reader, is
   bounded by `(3/2)^{(d-σ)/(2σ)} 2d Y(z)`;
2. the supremum is at most the `ℓ^q` norm, with `q = 4dσ/(d - σ)` (erratum 8.5-b: the printed `q`
   is the reciprocal of the exponent for which `q (d - σ)/(2σ) = 2d`);
3. Lemma A.4 for the series
   `∑_z (1 + |x - z|)^{-2d} [(1 + |x - z|)^{(d-σ)/(2σ)} (2dY(z) - |x - z|)₊]^q`
   (`osBound_tsum_nat`, through an enumeration of `ℤ^d`); the weights are summable uniformly in `x`
   (`tsum_latticeDecayWeight_le`).

The almost sure finiteness of the supremum is the same bound at `x = 0`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The deterministic properties of `latticeSupScale` -/

section Deterministic

theorem euclideanNorm_zero_vec : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

theorem euclideanNorm_neg_vec (x : Vec d) : euclideanNorm (-x) = euclideanNorm x := by
  simp only [euclideanNorm, euclideanSq, dot, Pi.neg_apply, neg_mul_neg]

theorem euclideanNorm_sub_symm (x y : Vec d) : euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [← neg_sub, euclideanNorm_neg_vec]

/-- Boundedness of the family `2d Y(z) - |x - z|` does not depend on `x`. -/
theorem bddAbove_supTerm_shift {Y : LatticeIndex d → ℝ} {x : Vec d}
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x - latticeShift z)))
    (x' : Vec d) :
    BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x' - latticeShift z)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M + euclideanNorm (x' - x), ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : 2 * d * Y z - euclideanNorm (x - latticeShift z) ≤ M := hM ⟨z, rfl⟩
  have h2 := euclideanNorm_add_le (x - x') (x' - latticeShift z)
  rw [sub_add_sub_cancel, euclideanNorm_sub_symm x x'] at h2
  linarith

/-- The boundedness of the statement (at the origin) gives the boundedness at every `x`. -/
theorem bddAbove_supTerm_of_origin {Y : LatticeIndex d → ℝ}
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z))) (x : Vec d) :
    BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x - latticeShift z)) := by
  refine bddAbove_supTerm_shift (x := 0) ?_ x
  simpa only [zero_sub, euclideanNorm_neg_vec] using h

theorem latticeSupScale_le_add {Y : LatticeIndex d → ℝ} (x x' : Vec d)
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x' - latticeShift z))) :
    latticeSupScale Y x ≤ latticeSupScale Y x' + euclideanNorm (x - x') := by
  unfold latticeSupScale
  refine ciSup_le fun z => ?_
  have h1 : 2 * d * Y z - euclideanNorm (x' - latticeShift z) ≤
      ⨆ w, (2 * d * Y w - euclideanNorm (x' - latticeShift w)) := le_ciSup h z
  have h2 := euclideanNorm_add_le (x' - x) (x - latticeShift z)
  rw [sub_add_sub_cancel, euclideanNorm_sub_symm x' x] at h2
  linarith

/-- **Remark 8.14**: `x ↦ X(x)` is 1-Lipschitz, for every realization (with the junk value `0` on
both sides when the family is unbounded, since the boundedness does not depend on `x`). -/
theorem abs_latticeSupScale_sub_le (Y : LatticeIndex d → ℝ) (x x' : Vec d) :
    |latticeSupScale Y x - latticeSupScale Y x'| ≤ euclideanNorm (x - x') := by
  by_cases h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x' - latticeShift z))
  · have h1 := latticeSupScale_le_add x x' h
    have h2 := latticeSupScale_le_add x' x (bddAbove_supTerm_shift h x)
    rw [euclideanNorm_sub_symm x' x] at h2
    rw [abs_le]
    constructor <;> linarith
  · have hx : ¬BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x - latticeShift z)) :=
      fun hx => h (bddAbove_supTerm_shift hx x')
    unfold latticeSupScale
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove hx, sub_zero, abs_zero]
    exact euclideanNorm_nonneg _

/-- **Remark 8.14**: `X(z) ≥ 2d Y(z)` at every lattice point. -/
theorem le_latticeSupScale_latticeShift {Y : LatticeIndex d → ℝ}
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)))
    (z : LatticeIndex d) : 2 * d * Y z ≤ latticeSupScale Y (latticeShift z) := by
  have h1 := le_ciSup (bddAbove_supTerm_of_origin h (latticeShift z)) z
  simp only [sub_self, euclideanNorm_zero_vec, sub_zero] at h1
  exact h1

/-- `X ≥ 1` when `Y ≥ 1`: the nearest lattice point `z` has `|x - z| ≤ √d ≤ d`. -/
theorem one_le_latticeSupScale (hd : 1 ≤ d) {Y : LatticeIndex d → ℝ}
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)))
    (hY : ∀ z, 1 ≤ Y z) (x : Vec d) : 1 ≤ latticeSupScale Y x := by
  have h1 := le_ciSup (bddAbove_supTerm_of_origin h x) (latticeRound x)
  have h2 := euclideanNorm_sub_latticeRound_le x
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hd'
  have hs2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt d ≤ d := by nlinarith
  have h4 : (2 * d : ℝ) ≤ 2 * d * Y (latticeRound x) := by
    have := hY (latticeRound x)
    nlinarith
  unfold latticeSupScale
  linarith

end Deterministic

/-! ## The dyadic bound -/

section Dyadic

theorem two_pow_mul_div_rpow_eq {a r α : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (k : ℕ) :
    (2 : ℝ) ^ k * r * (a / ((2 : ℝ) ^ k * r)) ^ (α + 1) =
      r ^ (-α) * a ^ (α + 1) * ((2 : ℝ) ^ (-α)) ^ k := by
  have hb : 0 < (2 : ℝ) ^ k * r := by positivity
  have e1 : ((2 : ℝ) ^ k) ^ (-α) = ((2 : ℝ) ^ (-α)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hbα : 0 < ((2 : ℝ) ^ k * r) ^ α := Real.rpow_pos_of_pos hb α
  rw [Real.div_rpow ha hb.le, Real.rpow_add_one hb.ne']
  calc (2 : ℝ) ^ k * r * (a ^ (α + 1) / (((2 : ℝ) ^ k * r) ^ α * ((2 : ℝ) ^ k * r)))
      = a ^ (α + 1) * (((2 : ℝ) ^ k * r) ^ α)⁻¹ := by field_simp
    _ = a ^ (α + 1) * ((2 : ℝ) ^ k * r) ^ (-α) := by rw [Real.rpow_neg hb.le]
    _ = r ^ (-α) * a ^ (α + 1) * ((2 : ℝ) ^ (-α)) ^ k := by
        rw [Real.mul_rpow (by positivity) hr.le, e1]
        ring

/-- **The dyadic bound** of Remark 8.14: for `a ≥ 0`, `r > 0` and `α > 0`,
`(a - r)₊ ≤ ∑_k 2^k r 1{a > 2^k r} ≤ ∑_k 2^k r (a/(2^k r))^{α+1}`
`= (1 - 2^{-α})^{-1} r^{-α} a^{α+1}`.
The indicator is `1` exactly for `k < N`, where `N` is the first `n` with `a ≤ 2^n r`. -/
theorem max_sub_le_dyadic {a r α : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hα : 0 < α) :
    max (a - r) 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * r ^ (-α) * a ^ (α + 1) := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hρ1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hD : 0 < (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_pos.mpr (by linarith)
  have hR : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * r ^ (-α) * a ^ (α + 1) := by positivity
  rcases le_or_gt a r with har | har
  · rw [max_eq_right (by linarith)]
    exact hR
  rw [max_eq_left (by linarith)]
  have hex : ∃ n : ℕ, a ≤ (2 : ℝ) ^ n * r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rw [div_lt_iff₀ hr] at hn; linarith⟩
  classical
  set N := Nat.find hex with hN
  have haN : a ≤ (2 : ℝ) ^ N * r := Nat.find_spec hex
  have hlt : ∀ k < N, (2 : ℝ) ^ k * r < a := fun k hk => not_le.mp (Nat.find_min hex hk)
  have hgeom : ∑ k ∈ Finset.range N, (2 : ℝ) ^ k = (2 : ℝ) ^ N - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have hsumm : Summable fun k : ℕ => r ^ (-α) * a ^ (α + 1) * ((2 : ℝ) ^ (-α)) ^ k :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  calc a - r ≤ ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * r := by
        rw [← Finset.sum_mul, hgeom]
        linarith
    _ ≤ ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * r * (a / ((2 : ℝ) ^ k * r)) ^ (α + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hb : 0 < (2 : ℝ) ^ k * r := by positivity
        have h1 : 1 ≤ a / ((2 : ℝ) ^ k * r) := by
          rw [le_div_iff₀ hb]
          linarith [hlt k (Finset.mem_range.mp hk)]
        have h2 : 1 ≤ (a / ((2 : ℝ) ^ k * r)) ^ (α + 1) := Real.one_le_rpow h1 (by linarith)
        nlinarith
    _ = ∑ k ∈ Finset.range N, r ^ (-α) * a ^ (α + 1) * ((2 : ℝ) ^ (-α)) ^ k :=
        Finset.sum_congr rfl fun k _ => two_pow_mul_div_rpow_eq hr ha k
    _ ≤ ∑' k, r ^ (-α) * a ^ (α + 1) * ((2 : ℝ) ^ (-α)) ^ k :=
        hsumm.sum_le_tsum _ fun k _ => by positivity
    _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * r ^ (-α) * a ^ (α + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
        ring

/-- The weighted term of Remark 8.14: for `c, y ≥ 0`, `r ≥ 0` and `α > 0`,
`(1 + r)^α (c y - r)₊ ≤ max (3^α (1 - 2^{-α})^{-1} c^{α+1} y^{α+1}) ((3/2)^α c y)`.
For `r ≥ 1/2` this is the dyadic bound with `1 + r ≤ 3r`; for `r < 1/2` it is `(c y - r)₊ ≤ c y`. -/
theorem one_add_rpow_mul_max_le {c y r α : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hα : 0 < α) :
    (1 + r) ^ α * max (c * y - r) 0 ≤
      max (3 ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ * c ^ (α + 1) * y ^ (α + 1))
        ((3 / 2) ^ α * c * y) := by
  have hcy : 0 ≤ c * y := mul_nonneg hc hy
  rcases le_or_gt (1 / 2) r with hr2 | hr2
  · refine le_trans ?_ (le_max_left _ _)
    have hr0 : 0 < r := by linarith
    have h1 : (1 + r) ^ α ≤ 3 ^ α * r ^ α := by
      rw [← Real.mul_rpow (by norm_num) hr]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hα.le
    have h2 := max_sub_le_dyadic hcy hr0 hα
    have hrα : r ^ α * r ^ (-α) = 1 := by
      rw [← Real.rpow_add hr0]
      simp
    rw [Real.mul_rpow hc hy] at h2
    calc (1 + r) ^ α * max (c * y - r) 0
        ≤ (3 ^ α * r ^ α) *
            ((1 - (2 : ℝ) ^ (-α))⁻¹ * r ^ (-α) * (c ^ (α + 1) * y ^ (α + 1))) :=
          mul_le_mul h1 h2 (le_max_right _ _) (by positivity)
      _ = 3 ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ * c ^ (α + 1) * y ^ (α + 1) * (r ^ α * r ^ (-α)) := by
          ring
      _ = _ := by rw [hrα, mul_one]
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : (1 + r) ^ α ≤ (3 / 2) ^ α :=
      Real.rpow_le_rpow (by linarith) (by linarith) hα.le
    have h2 : max (c * y - r) 0 ≤ c * y := max_le (by linarith) hcy
    calc (1 + r) ^ α * max (c * y - r) 0 ≤ (3 / 2) ^ α * (c * y) :=
          mul_le_mul h1 h2 (le_max_right _ _) (by positivity)
      _ = _ := by ring

end Dyadic

/-! ## The lattice weights `(1 + |x - z|)^{-2d}` -/

section Weights

/-- The one-dimensional sum `∑_{n ∈ ℤ} (1 + |n|)^{-2}`. -/
def latticeDecaySum : ℝ := ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹

theorem summable_latticeDecay : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ => ((1 + |((n : ℤ) : ℝ)|) ^ 2)⁻¹ := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine h.congr fun n => ?_
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (by positivity), add_comm]
  refine Summable.of_nat_of_neg hnat (hnat.congr fun n => ?_)
  simp only [Int.cast_neg, abs_neg]

/-- The weight `(1 + |x - z|)^{-2d}`. -/
def latticeDecayWeight (x : Vec d) (z : LatticeIndex d) : ℝ :=
  ((1 + euclideanNorm (x - latticeShift z)) ^ (2 * d))⁻¹

theorem latticeDecayWeight_pos (x : Vec d) (z : LatticeIndex d) : 0 < latticeDecayWeight x z := by
  unfold latticeDecayWeight
  have := euclideanNorm_nonneg (x - latticeShift z)
  positivity

theorem hasSum_latticeDecay_prod (z₀ : LatticeIndex d) :
    HasSum (fun z : LatticeIndex d => ∏ i, ((1 + |((z i - z₀ i : ℤ) : ℝ)|) ^ 2)⁻¹)
      (latticeDecaySum ^ d) := by
  have h := hasSum_prod_pi_int (fun i (n : ℤ) => ((1 + |((n - z₀ i : ℤ) : ℝ)|) ^ 2)⁻¹)
    (fun _ => latticeDecaySum) (fun i n => by positivity) (fun i => ?_)
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  · have := (Equiv.subRight (z₀ i)).hasSum_iff.mpr summable_latticeDecay.hasSum
    exact this

theorem latticeDecayWeight_le (x : Vec d) (z : LatticeIndex d) :
    latticeDecayWeight x z ≤ (1 + Real.sqrt d) ^ (2 * d) *
      ∏ i, ((1 + |((z i - latticeRound x i : ℤ) : ℝ)|) ^ 2)⁻¹ := by
  set z₀ := latticeRound x
  set r := euclideanNorm (x - latticeShift z)
  set u := euclideanNorm (latticeShift z - latticeShift z₀)
  have hr : 0 ≤ r := euclideanNorm_nonneg _
  have hu : u ≤ r + Real.sqrt d := by
    have h1 := euclideanNorm_add_le (latticeShift z - x) (x - latticeShift z₀)
    rw [sub_add_sub_cancel, euclideanNorm_sub_symm (latticeShift z) x] at h1
    linarith [euclideanNorm_sub_latticeRound_le x]
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := euclideanNorm_nonneg _
  have hcoord : ∀ i, |((z i - z₀ i : ℤ) : ℝ)| ≤ u := by
    intro i
    have := abs_apply_le_euclideanNorm (latticeShift z - latticeShift z₀) i
    simpa [latticeShift] using this
  have hprod : ∏ i, (1 + |((z i - z₀ i : ℤ) : ℝ)|) ^ 2 ≤ (1 + u) ^ (2 * d) := by
    calc ∏ i, (1 + |((z i - z₀ i : ℤ) : ℝ)|) ^ 2 ≤ ∏ _i : Fin d, (1 + u) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => pow_le_pow_left₀ (by positivity) (by linarith [hcoord i]) 2)
      _ = (1 + u) ^ (2 * d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hu1 : 1 + u ≤ (1 + Real.sqrt d) * (1 + r) := by nlinarith
  have hpos : 0 < ∏ i, (1 + |((z i - z₀ i : ℤ) : ℝ)|) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib]
  unfold latticeDecayWeight
  have h3 : ∏ i, (1 + |((z i - z₀ i : ℤ) : ℝ)|) ^ 2 ≤
      (1 + Real.sqrt d) ^ (2 * d) * (1 + r) ^ (2 * d) := by
    rw [← mul_pow]
    exact hprod.trans (pow_le_pow_left₀ (by positivity) hu1 _)
  have h4 : 0 < (1 + Real.sqrt d) ^ (2 * d) := by positivity
  have h5 : 0 < (1 + r) ^ (2 * d) := by positivity
  rw [le_mul_inv_iff₀ hpos]
  calc ((1 + r) ^ (2 * d))⁻¹ * ∏ i, (1 + |((z i - z₀ i : ℤ) : ℝ)|) ^ 2
      ≤ ((1 + r) ^ (2 * d))⁻¹ * ((1 + Real.sqrt d) ^ (2 * d) * (1 + r) ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + Real.sqrt d) ^ (2 * d) := by field_simp

/-- The bound, uniform in `x`, of the sum of the weights. -/
def latticeDecayBound (d : ℕ) : ℝ := (1 + Real.sqrt d) ^ (2 * d) * latticeDecaySum ^ d

theorem summable_latticeDecayWeight (x : Vec d) : Summable (latticeDecayWeight x) :=
  ((hasSum_latticeDecay_prod (latticeRound x)).summable.mul_left _).of_nonneg_of_le
    (fun z => (latticeDecayWeight_pos x z).le) (latticeDecayWeight_le x)

theorem tsum_latticeDecayWeight_le (x : Vec d) :
    ∑' z, latticeDecayWeight x z ≤ latticeDecayBound d := by
  have h := hasSum_latticeDecay_prod (latticeRound x)
  calc ∑' z, latticeDecayWeight x z ≤ ∑' z : LatticeIndex d, (1 + Real.sqrt d) ^ (2 * d) *
        ∏ i, ((1 + |((z i - latticeRound x i : ℤ) : ℝ)|) ^ 2)⁻¹ :=
        (summable_latticeDecayWeight x).tsum_le_tsum (latticeDecayWeight_le x)
          (h.summable.mul_left _)
    _ = latticeDecayBound d := by rw [tsum_mul_left, h.tsum_eq]; rfl

end Weights

/-! ## The stochastic bound -/

section Stochastic

/-- The exponent `q = 4dσ/(d - σ)` of the `ℓ^q` bound (erratum 8.5-b). -/
def remark814Exponent (d : ℕ) (σ : ℝ) : ℝ := 4 * d * σ / (d - σ)

/-- The exponent `α = (d - σ)/(2σ)` of the weight; `α q = 2d`. -/
def remark814Weight (d : ℕ) (σ : ℝ) : ℝ := (d - σ) / (2 * σ)

/-- The scale of `(1 + |x - z|)^α (2dY(z) - |x - z|)₊ ≤ O_σ(·)`. -/
def remark814TermScale (d : ℕ) (σ C₀ : ℝ) : ℝ :=
  (2 : ℝ) ^ σ⁻¹ * max
    (3 ^ remark814Weight d σ * (1 - (2 : ℝ) ^ (-remark814Weight d σ))⁻¹ *
        (2 * (d : ℝ)) ^ (remark814Weight d σ + 1) * C₀ ^ (remark814Weight d σ + 1))
    ((3 / 2) ^ remark814Weight d σ * (2 * (d : ℝ)) * ((2 * Real.exp 1 - 1) ^ σ⁻¹ * C₀))

/-- The constant `C(σ, d, C₀)` of Remark 8.14. -/
def remark814Constant (d : ℕ) (σ C₀ : ℝ) : ℝ :=
  (averageConstant (σ / remark814Exponent d σ) *
    (remark814TermScale d σ C₀ ^ remark814Exponent d σ * latticeDecayBound d)) ^
      (remark814Exponent d σ)⁻¹

theorem remark814TermScale_pos {σ C₀ : ℝ} (hσ : 0 < σ) (hσd : σ < d) (hC₀ : 0 < C₀) :
    0 < remark814TermScale d σ C₀ := by
  unfold remark814TermScale
  refine mul_pos (by positivity) (lt_max_of_lt_right ?_)
  have : (0 : ℝ) < d := lt_trans hσ hσd
  have he : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  positivity

theorem latticeDecaySum_pos : 0 < latticeDecaySum :=
  summable_latticeDecay.tsum_pos (fun n => by positivity) 0 (by norm_num)

theorem latticeDecayBound_pos (d : ℕ) : 0 < latticeDecayBound d := by
  unfold latticeDecayBound
  have := latticeDecaySum_pos
  positivity

theorem remark814Constant_pos {σ C₀ : ℝ} (hσ : 0 < σ) (hσd : σ < d) (hC₀ : 0 < C₀) :
    0 < remark814Constant d σ C₀ := by
  unfold remark814Constant
  have hA0 : 0 < averageConstant (σ / remark814Exponent d σ) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  exact Real.rpow_pos_of_pos (mul_pos hA0 (mul_pos
    (Real.rpow_pos_of_pos (remark814TermScale_pos hσ hσd hC₀) _) (latticeDecayBound_pos d))) _

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

/-- Step 1 of Remark 8.14: `(1 + |x - z|)^{(d-σ)/(2σ)} (2dY(z) - |x - z|)₊ ≤ O_σ(C)`. -/
theorem osBound_supWeightTerm [IsProbabilityMeasure Pr] {σ C₀ : ℝ} (hσ : 0 < σ) (hσd : σ < d)
    {Y : Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) (hY : OsBound Pr Y ((σ + d) / 2) C₀) (r : ℝ)
    (hr : 0 ≤ r) :
    OsBound Pr (fun ω => (1 + r) ^ remark814Weight d σ * max (2 * d * Y ω - r) 0) σ
      (remark814TermScale d σ C₀) := by
  set α := remark814Weight d σ with hαdef
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  have ht : (σ + d) / 2 / (α + 1) = σ := by
    have hσ0 : σ ≠ 0 := hσ.ne'
    have h1 : remark814Weight d σ + 1 = (σ + d) / (2 * σ) := by
      rw [remark814Weight]
      field_simp
      ring
    have h2 : σ + (d : ℝ) ≠ 0 := by linarith
    rw [hαdef, h1]
    field_simp
  have hYt := hY.rpow hY0 (show 0 < α + 1 by linarith)
  rw [ht] at hYt
  have hcA : 0 < 3 ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 * (d : ℝ)) ^ (α + 1) := by
    have hρ1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hdpos : (0 : ℝ) < 2 * d := by
      have : (0 : ℝ) < d := lt_trans hσ hσd
      linarith
    have : 0 < (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_pos.mpr (by linarith)
    positivity
  have hcB : 0 < (3 / 2) ^ α * (2 * (d : ℝ)) := by
    have : (0 : ℝ) < d := lt_trans hσ hσd
    positivity
  have hA := hYt.const_mul hcA
  have hB := (hY.mono_exponent hσ (by linarith)).const_mul hcB
  have hmax := osBound_max hA hB
  refine (hmax.mono_scale (le_of_eq ?_)).of_le ?_ fun ω => ?_
  · simp only [remark814TermScale, ← hαdef, mul_assoc]
  · exact measurable_const.mul (((hY.1.const_mul _).sub_const _).max measurable_const)
  · have := one_add_rpow_mul_max_le hd0 (hY0 ω) hr hα
    exact this

/-- The term `(2dY(z) - |x - z|)₊` of the supremum. -/
def supPosTerm (Y : LatticeIndex d → ℝ) (x : Vec d) (z : LatticeIndex d) : ℝ :=
  max (2 * d * Y z - euclideanNorm (x - latticeShift z)) 0

theorem supPosTerm_nonneg (Y : LatticeIndex d → ℝ) (x : Vec d) (z : LatticeIndex d) :
    0 ≤ supPosTerm Y x z :=
  le_max_right _ _

/-- **Remark 8.14, steps 2 and 3**: almost surely every term of the supremum defining `X(x)` is at
most `(∑_z (2dY(z) - |x - z|)₊^q)^{1/q}`, and this random variable is `≤ O_σ(C)`. -/
theorem remark814_key (hd : 1 ≤ d) [IsProbabilityMeasure Pr] {σ C₀ : ℝ} (hσ : 0 < σ)
    (hσd : σ < d) (hC₀ : 0 < C₀) {Y : Ω → LatticeIndex d → ℝ} (hY0 : ∀ ω z, 0 ≤ Y ω z)
    (hY : ∀ z, OsBound Pr (fun ω => Y ω z) ((σ + d) / 2) C₀) (x : Vec d) :
    (∀ᵐ ω ∂Pr, ∀ z, 2 * d * Y ω z - euclideanNorm (x - latticeShift z) ≤
        (∑' w, supPosTerm (Y ω) x w ^ remark814Exponent d σ) ^ (remark814Exponent d σ)⁻¹) ∧
      OsBound Pr (fun ω => (∑' w, supPosTerm (Y ω) x w ^ remark814Exponent d σ) ^
        (remark814Exponent d σ)⁻¹) σ (remark814Constant d σ C₀) := by
  set q := remark814Exponent d σ with hqdef
  set α := remark814Weight d σ with hαdef
  have hdpos : (0 : ℝ) < d := lt_trans hσ hσd
  have hq : 0 < q := div_pos (by positivity) (by linarith)
  have hαq : α * q = ((2 * d : ℕ) : ℝ) := by
    rw [hαdef, hqdef, remark814Weight, remark814Exponent]
    have : (d : ℝ) - σ ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  set Cw := remark814TermScale d σ C₀ with hCw
  -- the weighted terms
  have hW : ∀ z, OsBound Pr (fun ω => (1 + euclideanNorm (x - latticeShift z)) ^ α *
      supPosTerm (Y ω) x z) σ Cw := fun z =>
    osBound_supWeightTerm hσ hσd (fun ω => hY0 ω z) (hY z) _ (euclideanNorm_nonneg _)
  have hW0 : ∀ z ω, 0 ≤ (1 + euclideanNorm (x - latticeShift z)) ^ α * supPosTerm (Y ω) x z :=
    fun z ω => mul_nonneg (by have := euclideanNorm_nonneg (x - latticeShift z); positivity)
      (supPosTerm_nonneg _ _ _)
  -- the terms of the series: `(2dY - r)₊^q = (1 + r)^{-2d} [(1 + r)^α (2dY - r)₊]^q`
  have hT : ∀ z, OsBound Pr (fun ω => supPosTerm (Y ω) x z ^ q) (σ / q)
      (Cw ^ q * latticeDecayWeight x z) := by
    intro z
    have h1 := ((hW z).rpow (hW0 z) hq).const_mul (latticeDecayWeight_pos x z)
    refine (h1.mono_scale (le_of_eq (mul_comm _ _))).of_le
      ((((((hY z).1.const_mul _).sub_const _).max measurable_const).pow_const q)) fun ω => ?_
    refine le_of_eq ?_
    have hr0 : 0 < 1 + euclideanNorm (x - latticeShift z) := by
      have := euclideanNorm_nonneg (x - latticeShift z)
      linarith
    rw [Real.mul_rpow (Real.rpow_nonneg hr0.le _) (supPosTerm_nonneg _ _ _), ← Real.rpow_mul hr0.le,
      hαq, Real.rpow_natCast, latticeDecayWeight, ← mul_assoc, inv_mul_cancel₀ (by positivity),
      one_mul]
  -- Lemma A.4 for the series, through an enumeration of `ℤ^d`
  haveI : Infinite (LatticeIndex d) := Pi.infinite_of_exists_right (⟨0, hd⟩ : Fin d)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ LatticeIndex d) := nonempty_equiv_of_countable.map Equiv.symm
  have hθ : Summable fun n => Cw ^ q * latticeDecayWeight x (e n) :=
    (e.summable_iff.mpr (summable_latticeDecayWeight x)).mul_left _
  obtain ⟨hsum, hS⟩ := osBound_tsum_nat (Q := Pr)
    (X := fun n ω => supPosTerm (Y ω) x (e n) ^ q)
    (θ := fun n => Cw ^ q * latticeDecayWeight x (e n))
    (fun n ω => Real.rpow_nonneg (supPosTerm_nonneg _ _ _) _) hθ (fun n => hT (e n))
  have hθtsum : ∑' n, Cw ^ q * latticeDecayWeight x (e n) ≤ Cw ^ q * latticeDecayBound d := by
    rw [tsum_mul_left, e.tsum_eq (latticeDecayWeight x)]
    exact mul_le_mul_of_nonneg_left (tsum_latticeDecayWeight_le x)
      (Real.rpow_nonneg (remark814TermScale_pos hσ hσd hC₀).le _)
  have hA0 : 0 < averageConstant (σ / q) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hS' : OsBound Pr (fun ω => ∑' w, supPosTerm (Y ω) x w ^ q) (σ / q)
      (averageConstant (σ / q) * (Cw ^ q * latticeDecayBound d)) := by
    have h := hS.mono_scale (mul_le_mul_of_nonneg_left hθtsum hA0.le)
    convert h using 2 with ω
    exact (e.tsum_eq fun w => supPosTerm (Y ω) x w ^ q).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hsum] with ω hω z
    have hω' : Summable fun w => supPosTerm (Y ω) x w ^ q :=
      e.summable_iff.mp hω
    have h1 : supPosTerm (Y ω) x z ^ q ≤ ∑' w, supPosTerm (Y ω) x w ^ q :=
      hω'.le_tsum z fun j _ => Real.rpow_nonneg (supPosTerm_nonneg _ _ _) _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (supPosTerm_nonneg _ _ _) _) h1
      (inv_nonneg.mpr hq.le)
    rw [Real.rpow_rpow_inv (supPosTerm_nonneg _ _ _) hq.ne'] at h2
    exact (le_max_left _ _).trans h2
  · have h := hS'.rpow (fun ω => tsum_nonneg fun w => Real.rpow_nonneg (supPosTerm_nonneg _ _ _) _)
      (inv_pos.mpr hq)
    rwa [show σ / q / q⁻¹ = σ by field_simp] at h

end Stochastic

/-- **Remark 8.14.** -/
theorem remark_8_14 : remark_8_14_statement := by
  intro d σ C₀ hd hσ hσd hC₀
  refine ⟨remark814Constant d σ C₀, ?_, ?_⟩
  · exact remark814Constant_pos hσ (by exact_mod_cast hσd) hC₀
  intro Ω _ Pr _ Y hY0 hY
  have hmeas : ∀ x, Measurable fun ω => latticeSupScale (Y ω) x := fun x =>
    Measurable.iSup fun z => ((hY z).1.const_mul _).sub_const _
  refine ⟨?_, fun x => ?_, fun ω x x' => abs_latticeSupScale_sub_le _ x x',
    fun ω h z => le_latticeSupScale_latticeShift h z,
    fun ω h hY1 x => one_le_latticeSupScale hd h hY1 x⟩
  · obtain ⟨h0, -⟩ := remark814_key hd hσ hσd hC₀ hY0 hY 0
    filter_upwards [h0] with ω hω
    refine ⟨(∑' w, supPosTerm (Y ω) 0 w ^ remark814Exponent d σ) ^
      (remark814Exponent d σ)⁻¹, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa only [zero_sub, euclideanNorm_neg_vec] using hω z
  · obtain ⟨h0, hO⟩ := remark814_key hd hσ hσd hC₀ hY0 hY x
    have h := hO.of_le_ae (hmeas x) (by
      filter_upwards [h0] with ω hω
      exact ciSup_le hω)
    exact ⟨h.1.aemeasurable, h.2⟩

end QSH
