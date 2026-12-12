import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate
import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectors
import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements

/-!
# Lemma 9.9 from Theorem 8.20, Lemma 3.17 and Proposition 6.2 (pieces)

Armstrong–Kuusi–Mourrat, Lemma 9.9, (9.39)-(9.40), AKM.txt 22415-22427; printed proof AKM.txt
22430-22566. Pieces of the proof; the assembly `lemma_9_9_of` is in
`Ch09/Sec01/Lemma99Assembly.lean`.

This file holds pieces of `lemma_9_9_of`:
* `Lemma99Of.Statement`: the conclusion of `lemma_9_9_statement` for one `d` and `Λ`;
* `Lemma99Of.statement_one`: the case `Λ = 1`. Every coefficient field is the identity
  (`coefficientField_one_eq`) and `ā = Id` (`homogenizedMatrix_eq_one`), so the integrand of
  (9.40) vanishes and the scale `Y ≡ 1` works, with no Green input;
* `Lemma99Of.reachSup` and `Lemma99Of.le_reachSup_of_lipschitz`: the reach envelope (F1) of the
  scale of Theorem 8.20 and its deterministic property: the scale at every point `z′` is at most a
  constant times `max(reachSup(x), (|z′ − x| + √d)^{1/2})`;
* `Lemma99Of.osBound_reachSup`: the stochastic bound (9.39) of the reach envelope, by the union
  bound over the lattice points of the reach and a lattice sum uniform in the centre;
* the scale `X_σ` of Lemma 3.17 and Proposition 6.2 at every centre is
  `Lemma99Scale.exists_scale_X_sigma` (`Ch09/Sec01/Lemma99Scale.lean`), in the lattice-supremum
  form of Remark 8.14 (ruling L99-Q, Q2, difference of form).

The case `Λ > 1` follows the printed proof with the gap erratum L99-step2 (the reach envelope (F1)
in the scale of Lemma 9.9 and the cover (F2) in Step 2); see the report of card c68b.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

namespace Lemma99Of

variable {d : ℕ}

/-- The conclusion of `lemma_9_9_statement` for one dimension `d` and ellipticity ratio `Λ`. -/
def Statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ σ ∈ Ioo (0 : ℝ) d, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∃ Y : Vec d → CoefficientField d Λ → ℝ, (∀ x a, 0 ≤ Y x a) ∧
        (∀ x : Vec d, OsBound P (Y x) σ C) ∧
        ∀ᵐ a ∂P, ∀ (x y : Vec d) (t s : ℝ),
          max 1 (Y y a ^ 2) ≤ t → max 1 (Y x a ^ 2) ≤ s →
          t ≤ s →
          |∫ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z))| ≤
            C * t ^ (-(δ * (d - σ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))

theorem lemma_9_9_statement_of_forall (h : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → Statement d Λ) :
    lemma_9_9_statement :=
  h

/-- **Lemma 9.9 for `Λ = 1`**: `a = Id = ā`, so the left side of (9.40) is `0`; `Y ≡ 1`. No book
step: the book does not treat `Λ = 1` (Theorem 8.20 assumes `1 < Λ`); as Bridge B5 (ruling
lc-team-c, 9 Dec). -/
theorem statement_one : Statement d 1 := by
  refine ⟨1, one_pos, fun σ hσ α _ => ⟨1 / Real.log 2 ^ σ⁻¹, fun P g G DxG DyG hD => ?_⟩⟩
  have : IsProbabilityMeasure P := hD.law.1
  have hl : 0 < Real.log 2 ^ σ⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ =>
    osBound_of_le_const measurable_const hσ.1 one_pos (Eventually.of_forall fun _ => le_rfl), ?_⟩
  refine Eventually.of_forall fun a x y t s ht hs _ => ?_
  have ht1 : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
  have hs1 : 0 < s := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hs)
  have h0 : ∀ z, a z - homogenizedMatrix P = 0 := fun z => by
    rw [Lemma918Bridges.homogenizedMatrix_eq_one hD.law]
    exact sub_eq_zero.2 (Lemma918Bridges.coefficientField_one_eq a z)
  have hint : (∫ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
      (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z))) = 0 := by
    simp only [h0, Matrix.zero_mulVec]
    simp [dot]
  rw [hint, abs_zero]
  have hC : 0 ≤ 1 / Real.log 2 ^ σ⁻¹ := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg ht1.le _))
    (Real.rpow_nonneg hs1.le _)) (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le

/-! ## The reach envelope (F1) of erratum L99-step2 -/

/-- **The reach envelope** of a scale `Z` at `x` (fill (F1) of erratum L99-step2):
`sup {Z(k) : k ∈ ℤᵈ, |k − x| ≤ Z(k)²}`, the lattice points outside the reach contributing `1`. -/
def reachSup (Z : Vec d → ℝ) (x : Vec d) : ℝ :=
  ⨆ k : LatticeIndex d,
    if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ^ 2 then Z (latticeShift k) else 1

/-- In-cell doubling: if `Z ≥ 1` and `Z^{1/(1+θ)}` is 1-Lipschitz, then
`Z(z′) ≤ (1 + √d)^{1+θ} Z(k)` for the nearest lattice point `k` of `z′`. -/
theorem le_latticeRound_of_lipschitz {Z : Vec d → ℝ} {θ : ℝ} (hθ : 0 < θ) (hZ1 : ∀ x, 1 ≤ Z x)
    (hZL : ∀ x x', |Z x ^ (1 / (1 + θ)) - Z x' ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x'))
    (z : Vec d) :
    Z z ≤ (1 + Real.sqrt d) ^ (1 + θ) * Z (latticeShift (latticeRound z)) := by
  set k := latticeShift (latticeRound z)
  set q := 1 / (1 + θ) with hq
  have hθ1 : 0 < 1 + θ := by linarith
  have hk1 : 1 ≤ Z k ^ q := Real.one_le_rpow (hZ1 k) (by positivity)
  have h1 : Z z ^ q ≤ (1 + Real.sqrt d) * Z k ^ q := by
    have hL := (abs_le.1 (hZL z k)).2
    have hn := euclideanNorm_sub_latticeRound_le z
    have hs := Real.sqrt_nonneg (d : ℝ)
    nlinarith
  have hpow : ∀ w : ℝ, 0 ≤ w → (w ^ q) ^ (1 + θ) = w := fun w hw => by
    rw [← Real.rpow_mul hw, hq, one_div, inv_mul_cancel₀ hθ1.ne', Real.rpow_one]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hZ1 z]) q) h1 hθ1.le
  rw [hpow _ (by linarith [hZ1 z]), Real.mul_rpow (by positivity)
    (Real.rpow_nonneg (by linarith [hZ1 k]) q), hpow _ (by linarith [hZ1 k])] at h2
  exact h2

/-- **The property of the reach envelope** used by Step 2 (fill (F2) of erratum L99-step2): if
`Z ≥ 1`, `Z^{1/(1+θ)}` is 1-Lipschitz and the reach envelope at `x` is finite, then for every `z′`,
`Z(z′) ≤ (1 + √d)^{1+θ} max(reachSup Z x, (|z′ − x| + √d)^{1/2})`. -/
theorem le_reachSup_of_lipschitz {Z : Vec d → ℝ} {θ : ℝ} (hθ : 0 < θ) (hZ1 : ∀ x, 1 ≤ Z x)
    (hZL : ∀ x x', |Z x ^ (1 / (1 + θ)) - Z x' ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x'))
    {x : Vec d} (hb : BddAbove (Set.range fun k : LatticeIndex d =>
      if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ^ 2 then Z (latticeShift k)
        else 1))
    (z : Vec d) :
    Z z ≤ (1 + Real.sqrt d) ^ (1 + θ) *
      max (reachSup Z x) (Real.sqrt (euclideanNorm (z - x) + Real.sqrt d)) := by
  have hc : 0 ≤ (1 + Real.sqrt d) ^ (1 + θ) := by positivity
  refine (le_latticeRound_of_lipschitz hθ hZ1 hZL z).trans (mul_le_mul_of_nonneg_left ?_ hc)
  set k := latticeRound z
  by_cases hk : euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ^ 2
  · refine le_max_of_le_left ?_
    have := le_ciSup hb k
    simp only [hk, ↓reduceIte] at this
    exact this
  · refine le_max_of_le_right ?_
    rw [not_le] at hk
    have hZ0 : 0 ≤ Z (latticeShift k) := by linarith [hZ1 (latticeShift k)]
    rw [show Z (latticeShift k) = Real.sqrt (Z (latticeShift k) ^ 2) from
      (Real.sqrt_sq hZ0).symm]
    refine Real.sqrt_le_sqrt ?_
    have h := euclideanNorm_add_le (x - z) (z - latticeShift k)
    rw [sub_add_sub_cancel] at h
    have hn := euclideanNorm_sub_latticeRound_le z
    have hsym : euclideanNorm (x - z) = euclideanNorm (z - x) := euclideanNorm_sub_comm x z
    linarith

/-! ## The stochastic bound (9.39) of the reach envelope

The union bound of fill (F1): `{reachSup Z x ≥ λ} ⊆ ⋃_k {Z(k) ≥ max(λ/2, |x − k|^{1/2})}`, the tail
of each `Z(k)`, and a lattice sum bounded uniformly in the centre `x`. -/

/-- The one-dimensional weight `(1 + |m|)⁻²` is summable over `ℤ`. -/
theorem summable_inv_one_add_abs_sq : Summable (fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  have h2 := Real.summable_abs_int_rpow (b := 2) one_lt_two
  have hs : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(2 : ℝ)) + if m = 0 then 1 else 0) :=
    h2.add (summable_of_ne_finset_zero (s := {0}) fun m hm => by
      rw [Finset.mem_singleton] at hm
      simp only [hm, ↓reduceIte])
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs
  by_cases hm : m = 0
  · subst hm
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (by norm_num)]
    norm_num
  · simp only [hm, ↓reduceIte, add_zero]
    have hpos : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
    rw [Real.rpow_neg hpos.le, Real.rpow_two]
    exact inv_anti₀ (pow_pos hpos 2) (by nlinarith)

/-- The weight at a real centre `a` is at most four times the weight centred at `⌊a⌋`. -/
theorem inv_one_add_abs_sub_sq_le (a : ℝ) (n : ℤ) :
    ((1 + |a - n|) ^ 2)⁻¹ ≤ 4 * ((1 + |((n - ⌊a⌋ : ℤ) : ℝ)|) ^ 2)⁻¹ := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h : 1 + |((n - ⌊a⌋ : ℤ) : ℝ)| ≤ 2 * (1 + |a - n|) := by
    have htri := abs_sub_le (n : ℝ) a (⌊a⌋ : ℝ)
    rw [abs_sub_comm (n : ℝ) a, abs_of_nonneg (sub_nonneg.2 h1)] at htri
    push_cast
    have := abs_nonneg (a - n)
    linarith
  have hp : 0 < 1 + |a - n| := by positivity
  calc ((1 + |a - n|) ^ 2)⁻¹ = 4 * ((2 * (1 + |a - n|)) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc]
        norm_num
    _ ≤ 4 * ((1 + |((n - ⌊a⌋ : ℤ) : ℝ)|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) h 2)) (by norm_num)

/-- The constant of the one-dimensional lattice sum. -/
def latticeWeightBound : ℝ := 4 * ∑' m : ℤ, ((1 + |(m : ℝ)|) ^ 2)⁻¹

theorem latticeWeightBound_nonneg : 0 ≤ latticeWeightBound :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

/-- The one-dimensional lattice sum, uniformly in the centre `a`. -/
theorem sum_inv_one_add_abs_sub_sq_le (a : ℝ) (T : Finset ℤ) :
    ∑ n ∈ T, ((1 + |a - n|) ^ 2)⁻¹ ≤ latticeWeightBound := by
  calc ∑ n ∈ T, ((1 + |a - n|) ^ 2)⁻¹
      ≤ ∑ n ∈ T, 4 * ((1 + |((n - ⌊a⌋ : ℤ) : ℝ)|) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun n _ => inv_one_add_abs_sub_sq_le a n
    _ = 4 * ∑ m ∈ T.map (Equiv.subRight ⌊a⌋).toEmbedding, ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ latticeWeightBound :=
        mul_le_mul_of_nonneg_left (summable_inv_one_add_abs_sq.sum_le_tsum _
          (fun _ _ => by positivity)) (by norm_num)

/-- The `d`-dimensional lattice sum of the product weights, uniformly in the centre `x`. -/
theorem sum_prod_inv_one_add_abs_sub_sq_le (x : Vec d) (s : Finset (LatticeIndex d)) :
    ∑ k ∈ s, ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹ ≤ latticeWeightBound ^ d := by
  set T : Finset ℤ := s.biUnion fun k => Finset.univ.image k
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin d => T := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩
  calc ∑ k ∈ s, ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹
      ≤ ∑ k ∈ Fintype.piFinset fun _ : Fin d => T, ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ i, ∑ n ∈ T, ((1 + |x i - n|) ^ 2)⁻¹ :=
        Finset.sum_prod_piFinset T fun i n => ((1 + |x i - n|) ^ 2)⁻¹
    _ ≤ ∏ _i : Fin d, latticeWeightBound :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          fun i _ => sum_inv_one_add_abs_sub_sq_le (x i) T
    _ = latticeWeightBound ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The radial weight is below the product weight: `(1 + |y|)^{-2d} ≤ ∏ᵢ (1 + |yᵢ|)^{-2}`. -/
theorem inv_one_add_norm_pow_le_prod (y : Vec d) :
    ((1 + euclideanNorm y) ^ (2 * d))⁻¹ ≤ ∏ i, ((1 + |y i|) ^ 2)⁻¹ := by
  have hr0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  calc ((1 + euclideanNorm y) ^ (2 * d))⁻¹ = ∏ _i : Fin d, ((1 + euclideanNorm y) ^ 2)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
        exact (inv_pow _ _).symm
    _ ≤ ∏ i, ((1 + |y i|) ^ 2)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
            (by linarith [abs_apply_le_euclideanNorm y i]) 2)

/-- A stretched exponential beats every polynomial: `exp(−c r^β) (1 + r)^{2d} ≤ M`. -/
theorem exp_neg_mul_rpow_mul_le {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 ≤ r → Real.exp (-(c * r ^ β)) * (1 + r) ^ (2 * d) ≤ M := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 * d : ℝ) ≤ N * β := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((2 * d : ℝ) / β)
    exact ⟨N, by rwa [div_le_iff₀ hβ] at hN⟩
  refine ⟨4 ^ d * max 1 (N.factorial / c ^ N), mul_pos (by positivity) (lt_max_of_lt_left one_pos),
    fun r hr => ?_⟩
  have h4 : (1 + r) ^ (2 * d) ≤ 4 ^ d * max 1 r ^ (2 * d) := by
    rw [show (4 : ℝ) ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith [le_max_left 1 r, le_max_right 1 r]) _
  rcases le_or_gt r 1 with h1 | h1
  · rw [max_eq_left h1, one_pow, mul_one] at h4
    calc Real.exp (-(c * r ^ β)) * (1 + r) ^ (2 * d) ≤ 1 * 4 ^ d := by
          refine mul_le_mul ?_ h4 (by positivity) zero_le_one
          rw [Real.exp_le_one_iff, neg_nonpos]
          positivity
      _ ≤ 4 ^ d * max 1 (N.factorial / c ^ N) := by
          rw [one_mul]
          exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  · rw [max_eq_right h1.le] at h4
    have hrb : 0 < r ^ β := Real.rpow_pos_of_pos (by linarith) _
    have hv0 : 0 < c * r ^ β := mul_pos hc hrb
    have hrN : r ^ (2 * d) ≤ (r ^ β) ^ N := by
      rw [← Real.rpow_natCast (r ^ β), ← Real.rpow_mul hr, ← Real.rpow_natCast r]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by push_cast; linarith)
    have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have he : Real.exp (-(c * r ^ β)) ≤ N.factorial / (c * r ^ β) ^ N := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hv0 N)]
      have hf := (div_le_iff₀ hfac).1 (Real.pow_div_factorial_le_exp _ hv0.le N)
      calc (Real.exp (c * r ^ β))⁻¹ * (c * r ^ β) ^ N
          ≤ (Real.exp (c * r ^ β))⁻¹ * (Real.exp (c * r ^ β) * N.factorial) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
        _ = N.factorial := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    calc Real.exp (-(c * r ^ β)) * (1 + r) ^ (2 * d)
        ≤ N.factorial / (c * r ^ β) ^ N * (4 ^ d * (r ^ β) ^ N) :=
          mul_le_mul he (h4.trans (mul_le_mul_of_nonneg_left hrN (by positivity)))
            (by positivity) (by positivity)
      _ = 4 ^ d * (N.factorial / c ^ N) := by
          rw [mul_pow]
          field_simp
      _ ≤ 4 ^ d * max 1 (N.factorial / c ^ N) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- **The union bound of the reach envelope** (fill (F1) of erratum L99-step2): if every
`Z(z) ≤ O_{σ₈}(C₀)`, there is `A ≥ 2` (depending on `σ₈, C₀, d`) with
`P[⋃_k {Z(k) > tA/2, |x − k| ≤ Z(k)²}] ≤ exp(−t^{σ₈})` for `t ≥ 1`, by the tails of the `Z(k)`
and a lattice sum bounded uniformly in the centre `x`. -/
theorem reach_tail {Ω : Type*} [MeasurableSpace Ω] {σ₈ C₀ : ℝ} (hσ₈ : 0 < σ₈)
    (hC₀ : 0 < C₀) (d : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Vec d → Ω → ℝ),
      (∀ z, OsBound P (Z z) σ₈ C₀) → ∀ (x : Vec d) (t : ℝ), 1 ≤ t →
      P (⋃ k : LatticeIndex d, {ω | t * A / 2 < Z (latticeShift k) ω ∧
        euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ω ^ 2}) ≤
        ENNReal.ofReal (Real.exp (-(t ^ σ₈))) := by
  set c : ℝ := (C₀ ^ σ₈)⁻¹ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨M₁, hM₁, hM₁r⟩ := exp_neg_mul_rpow_mul_le hc0 (half_pos hσ₈) d
  have hK := latticeWeightBound_nonneg
  set M : ℝ := 2 * M₁ * latticeWeightBound ^ d + 1 with hM
  have hM0 : 0 < M := by
    rw [hM]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg zero_le_two hM₁.le) (pow_nonneg hK d))
      one_pos
  set L : ℝ := 1 + |Real.log M| with hL
  set A : ℝ := max 2 (2 * C₀ * (2 * L) ^ σ₈⁻¹) with hA
  have hA2 : 2 ≤ A := le_max_left _ _
  have hAmax : 2 * C₀ * (2 * L) ^ σ₈⁻¹ ≤ A := le_max_right _ _
  have hL0 : 0 ≤ 2 * L := by rw [hL]; positivity
  refine ⟨A, hA2, fun P _ Z hZ x t ht => ?_⟩
  set lam : ℝ := t * A with hlam
  have hlam2 : 2 ≤ lam := by nlinarith
  set a : ℝ := (lam / (2 * C₀)) ^ σ₈ with ha
  set E : LatticeIndex d → Set Ω := fun k => {ω | lam / 2 < Z (latticeShift k) ω ∧
    euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ω ^ 2} with hE
  set w : LatticeIndex d → ℝ := fun k =>
    (2 * Real.exp (-(a / 2)) * M₁) * ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹ with hw
  have hw0 : 0 ≤ w := fun k => by simp only [hw, Pi.zero_apply]; positivity
  have hEk : ∀ k, P.real (E k) ≤ w k := by
    intro k
    set r := euclideanNorm (x - latticeShift k) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    set m := max (lam / 2) (Real.sqrt r) with hm
    have hm0 : 0 ≤ m / C₀ := div_nonneg ((by linarith : (0 : ℝ) ≤ lam / 2).trans
      (le_max_left _ _)) hC₀.le
    have hsub' : E k ⊆ {ω | C₀ * (m / C₀) ≤ Z (latticeShift k) ω} := by
      intro ω hω
      simp only [hE, mem_ofPred_eq] at hω
      obtain ⟨h1, h2⟩ := hω
      have hZ0 : 0 ≤ Z (latticeShift k) ω := by linarith
      rw [mem_ofPred_eq, mul_div_cancel₀ _ hC₀.ne']
      exact max_le h1.le ((Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq hZ0).le)
    have hexp : -((m / C₀) ^ σ₈) ≤ -(a / 2) + -(c * r ^ (σ₈ / 2)) := by
      have h1 : a ≤ (m / C₀) ^ σ₈ := by
        rw [ha, show lam / (2 * C₀) = lam / 2 / C₀ by ring]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (le_max_left _ _) hC₀.le) hσ₈.le
      have h2 : c * r ^ (σ₈ / 2) = (Real.sqrt r / C₀) ^ σ₈ / 2 := by
        rw [Real.div_rpow (Real.sqrt_nonneg _) hC₀.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hr0,
          show (1 / 2 : ℝ) * σ₈ = σ₈ / 2 by ring, hc]
        ring
      have h3 : (Real.sqrt r / C₀) ^ σ₈ ≤ (m / C₀) ^ σ₈ :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (le_max_right _ _) hC₀.le) hσ₈.le
      linarith
    have hpoly : Real.exp (-(c * r ^ (σ₈ / 2))) ≤ M₁ * ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹ := by
      have h := hM₁r r hr0
      have hp : 0 < (1 + r) ^ (2 * d) := by positivity
      have hprod : ((1 + r) ^ (2 * d))⁻¹ ≤ ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹ :=
        inv_one_add_norm_pow_le_prod (x - latticeShift k)
      calc Real.exp (-(c * r ^ (σ₈ / 2))) ≤ M₁ * ((1 + r) ^ (2 * d))⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hp]
            exact h
        _ ≤ M₁ * ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hprod hM₁.le
    calc P.real (E k) ≤ P.real {ω | C₀ * (m / C₀) ≤ Z (latticeShift k) ω} :=
          measureReal_mono hsub'
      _ ≤ 2 * Real.exp (-((m / C₀) ^ σ₈)) := (hZ _).measureReal_ge_le hm0
      _ ≤ 2 * (Real.exp (-(a / 2)) * Real.exp (-(c * r ^ (σ₈ / 2)))) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by norm_num)
      _ ≤ 2 * (Real.exp (-(a / 2)) * (M₁ * ∏ i, ((1 + |x i - k i|) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by positivity))
            (by norm_num)
      _ = w k := by
          simp only [hw]
          ring
  set B : ℝ := 2 * Real.exp (-(a / 2)) * M₁ * latticeWeightBound ^ d with hB
  have hfin : ∀ s : Finset (LatticeIndex d), ∑ k ∈ s, w k ≤ B := by
    intro s
    simp only [hw, hB]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_prod_inv_one_add_abs_sub_sq_le x s) (by positivity)
  have hsum : Summable w := summable_of_sum_le hw0 hfin
  have htsum : ∑' k, w k ≤ B := Real.tsum_le_of_sum_le hw0 hfin
  have hfinal : B ≤ Real.exp (-(t ^ σ₈)) := by
    have ht1 : 1 ≤ t ^ σ₈ := Real.one_le_rpow ht hσ₈.le
    have hAC : 2 * L ≤ (A / (2 * C₀)) ^ σ₈ := by
      calc 2 * L = ((2 * L) ^ σ₈⁻¹) ^ σ₈ := (Real.rpow_inv_rpow hL0 hσ₈.ne').symm
        _ ≤ (A / (2 * C₀)) ^ σ₈ := by
            refine Real.rpow_le_rpow (Real.rpow_nonneg hL0 _) ?_ hσ₈.le
            rw [le_div_iff₀ (by positivity)]
            linarith [hAmax]
    have hat : t ^ σ₈ * (2 * L) ≤ a := by
      rw [ha, hlam, show t * A / (2 * C₀) = t * (A / (2 * C₀)) by ring,
        Real.mul_rpow (by linarith) (div_nonneg (by linarith) (by positivity))]
      exact mul_le_mul_of_nonneg_left hAC (by linarith)
    have hlog : Real.log M ≤ t ^ σ₈ * |Real.log M| := by
      have := le_abs_self (Real.log M)
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (abs_nonneg (Real.log M))]
    calc B ≤ M * Real.exp (-(a / 2)) := by
          rw [hB, hM]
          have := Real.exp_pos (-(a / 2))
          nlinarith [pow_nonneg hK d]
      _ = Real.exp (Real.log M - a / 2) := by
          rw [Real.exp_sub, Real.exp_log hM0, Real.exp_neg]
          ring
      _ ≤ Real.exp (-(t ^ σ₈)) := by
          refine Real.exp_le_exp.2 ?_
          rw [hL] at hat
          nlinarith
  calc P (⋃ k, E k) ≤ ∑' k, P (E k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (w k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [← ofReal_measureReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (hEk k)
    _ = ENNReal.ofReal (∑' k, w k) := (ENNReal.ofReal_tsum_of_nonneg hw0 hsum).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ σ₈))) :=
        ENNReal.ofReal_le_ofReal (htsum.trans hfinal)

/-- **The stochastic bound of the reach envelope** ((9.39) for the envelope of fill (F1) of
erratum L99-step2): if every `Z(z) ≤ O_{σ₈}(C₀)` and `σ ≤ σ₈`, then
`reachSup Z x ≤ O_σ(C')` for every `x`, with `C'` depending only on `(σ, σ₈, C₀, d)`. The proof is
the union bound over the lattice points of the reach,
`P[reachSup Z x ≥ λ] ≤ Σ_k P[Z(k) ≥ max(λ/2, |x − k|^{1/2})]` (`reach_tail`). -/
theorem osBound_reachSup {Ω : Type*} [MeasurableSpace Ω] {σ σ₈ C₀ : ℝ} (hσ : 0 < σ)
    (hσσ : σ ≤ σ₈) (hC₀ : 0 < C₀) (d : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Vec d → Ω → ℝ),
      (∀ z, OsBound P (Z z) σ₈ C₀) →
      ∀ x : Vec d, OsBound P (fun ω => reachSup (fun z => Z z ω) x) σ C' := by
  have hσ₈ : 0 < σ₈ := hσ.trans_le hσσ
  obtain ⟨A, hA2, hT⟩ := reach_tail (Ω := Ω) hσ₈ hC₀ d
  refine ⟨8 ^ σ⁻¹ * A, mul_pos (by positivity) (by linarith), fun P _ Z hZ x => ?_⟩
  have hZm : ∀ z, Measurable (Z z) := fun z => (hZ z).1
  refine osBound_of_tail ?_ hσ hσσ (by linarith) fun t ht => ?_
  · simp only [reachSup]
    exact Measurable.iSup fun k => Measurable.ite
      (measurableSet_le measurable_const ((hZm _).pow_const 2)) (hZm _) measurable_const
  have htA : 2 ≤ t * A := by nlinarith
  refine le_trans (measure_mono fun ω hω => ?_) (hT P Z hZ x t ht)
  rw [mem_ofPred_eq] at hω
  have hlt : t * A / 2 < ⨆ k : LatticeIndex d,
      if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ω ^ 2 then
        Z (latticeShift k) ω else 1 := by
    have : t * A / 2 < reachSup (fun z => Z z ω) x := by linarith
    exact this
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
  refine mem_iUnion.2 ⟨k, ?_⟩
  rw [mem_ofPred_eq]
  split_ifs at hk with h
  · exact ⟨hk, h⟩
  · linarith

/-- **The reach envelope is almost surely finite** at a fixed centre `x`: the union bound
`reach_tail` at every level. -/
theorem ae_bddAbove_reach {Ω : Type*} [MeasurableSpace Ω] {σ₈ C₀ : ℝ} (hσ₈ : 0 < σ₈)
    (hC₀ : 0 < C₀) (P : Measure Ω) [IsProbabilityMeasure P] (Z : Vec d → Ω → ℝ)
    (hZ : ∀ z, OsBound P (Z z) σ₈ C₀) (x : Vec d) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun k : LatticeIndex d =>
      if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ω ^ 2 then Z (latticeShift k) ω
        else 1) := by
  obtain ⟨A, hA2, hT⟩ := reach_tail (Ω := Ω) hσ₈ hC₀ d
  have hle : ∀ t : ℝ, 1 ≤ t → P {ω | ¬ BddAbove (Set.range fun k : LatticeIndex d =>
      if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ω ^ 2 then Z (latticeShift k) ω
        else 1)} ≤ ENNReal.ofReal (Real.exp (-(t ^ σ₈))) := by
    intro t ht
    have htA : 2 ≤ t * A := by nlinarith
    refine le_trans (measure_mono fun ω hω => ?_) (hT P Z hZ x t ht)
    rw [mem_ofPred_eq, not_bddAbove_iff] at hω
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hω (t * A / 2)
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [mem_ofPred_eq]
    dsimp only at hk
    split_ifs at hk with h
    · exact ⟨hk, h⟩
    · linarith
  rw [ae_iff]
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-(t ^ σ₈)))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hσ₈))
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩))

/-- **The reach envelope is almost surely finite at every centre**: by in-cell doubling, the reach
at `x` lies in the `(1 + √d)`-inflated reach at the nearest lattice point, and `ae_bddAbove_reach`
for `√(1 + √d) Z` at the countably many lattice points. -/
theorem ae_forall_bddAbove_reach {Ω : Type*} [MeasurableSpace Ω] {σ₈ C₀ : ℝ} (hσ₈ : 0 < σ₈)
    (hC₀ : 0 < C₀) (P : Measure Ω) [IsProbabilityMeasure P] (Z : Vec d → Ω → ℝ)
    (hZ : ∀ z, OsBound P (Z z) σ₈ C₀) (hZ1 : ∀ z ω, 1 ≤ Z z ω) :
    ∀ᵐ ω ∂P, ∀ x : Vec d, BddAbove (Set.range fun k : LatticeIndex d =>
      if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ω ^ 2 then Z (latticeShift k) ω
        else 1) := by
  set c : ℝ := 1 + Real.sqrt d with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 (by linarith)
  have hZ' : ∀ z, OsBound P (fun ω => Real.sqrt c * Z z ω) σ₈ (Real.sqrt c * C₀) :=
    fun z => (hZ z).const_mul hsc
  have hall := ae_all_iff.2 fun x₀ : LatticeIndex d =>
    ae_bddAbove_reach hσ₈ (mul_pos hsc hC₀) P (fun z ω => Real.sqrt c * Z z ω) hZ' (latticeShift x₀)
  filter_upwards [hall] with ω hω x
  set x₀ := latticeRound x
  obtain ⟨B, hB⟩ := hω x₀
  refine ⟨max 1 (B / Real.sqrt c), ?_⟩
  rintro _ ⟨k, rfl⟩
  simp only
  split_ifs with h
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ hsc, mul_comm]
    have hk := hB ⟨k, rfl⟩
    have hZk := hZ1 (latticeShift k) ω
    have hin : euclideanNorm (latticeShift x₀ - latticeShift k) ≤
        (Real.sqrt c * Z (latticeShift k) ω) ^ 2 := by
      have h1 := euclideanNorm_add_le (latticeShift x₀ - x) (x - latticeShift k)
      rw [sub_add_sub_cancel] at h1
      have h2 := euclideanNorm_sub_latticeRound_le x
      rw [euclideanNorm_sub_comm] at h2
      rw [mul_pow, Real.sq_sqrt (by linarith), hc]
      have h3 : 1 ≤ Z (latticeShift k) ω ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    simp only [hin, ↓reduceIte] at hk
    exact hk
  · exact le_max_left _ _

/-! ## The scale of Lemma 9.9 (fill (F1) of erratum L99-step2)

`Y(x) = max(1, X(x), c · reachSup Y₈ x)`, with `X` the stationary extension of the scales of
Lemma 3.17 and Proposition 6.2 (AKM.txt 22430-22434; in the lattice-supremum form of Remark 8.14,
`Lemma99Scale.exists_scale_X_sigma`) and `Y₈` the scale of Theorem 8.20 at
`σ₈ = (σ + d)/2`. The book's `Y_σ = max(X_σ, Y₈)`; the reach envelope replaces `Y₈` (fill (F1)). -/

/-- **The scale of Lemma 9.9**: `max(1, X(x), c · reachSup Z x)`.

ROUTE DEVIATION (erratum L99-step2): printed justification of (9.43) incomplete: (8.71) needs
Y(z′) ⩽ r ⩽ √t/2 at all centres; fill by the reach envelope (F1) in 9.9's own Y and the cover (F2).
-/
def scale (X Z : Vec d → ℝ) (c : ℝ) (x : Vec d) : ℝ :=
  max 1 (max (X x) (c * reachSup Z x))

theorem one_le_scale (X Z : Vec d → ℝ) (c : ℝ) (x : Vec d) : 1 ≤ scale X Z c x :=
  le_max_left _ _

/-- **The stochastic bound of the scale** (9.39): `max` of `O_σ` bounds, with `osBound_reachSup`
for the envelope (`σ ≤ σ₈`). -/
theorem osBound_scale {Ω : Type*} [MeasurableSpace Ω] {σ σ₈ C₀ C₁ c : ℝ} (hσ : 0 < σ)
    (hσσ : σ ≤ σ₈) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hc : 0 < c) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] (X Z : Vec d → Ω → ℝ),
      (∀ z, OsBound P (Z z) σ₈ C₀) → (∀ x, OsBound P (X x) σ C₁) →
      ∀ x : Vec d, OsBound P (fun ω => scale (fun z => X z ω) (fun z => Z z ω) c x) σ C := by
  obtain ⟨C', hC', h⟩ := osBound_reachSup (Ω := Ω) hσ hσσ hC₀ d
  refine ⟨(2 : ℝ) ^ σ⁻¹ * max (1 / Real.log 2 ^ σ⁻¹) ((2 : ℝ) ^ σ⁻¹ * max C₁ (c * C')),
    mul_pos (by positivity) (lt_max_of_lt_right (mul_pos (by positivity)
      (lt_max_of_lt_left hC₁))), fun P _ X Z hZ hX x => ?_⟩
  exact osBound_max (osBound_of_le_const measurable_const hσ one_pos
    (Eventually.of_forall fun _ => le_rfl)) (osBound_max (hX x) ((h P Z hZ x).const_mul hc))

/-! ## Data alignment: Theorem 8.20 for the data of Section 9.1 -/

/-- **Theorem 8.20 for the data of Section 9.1** (`IsSemigroupDecayData`): the hypotheses of
`theorem_8_20_statement` hold for `Pg := G`, `DPg := DxG`. The data are homogenization data with
continuous potentials (`homogenizationDataExists_continuous`). The semigroup property is
`green_semigroup_integrable`. The bound (8.47) holds with a constant function `CA` from Proposition
E.1, chosen before the law (`green_gaussian_bound`). -/
theorem theorem_8_20_semigroupData {Λ : ℝ} (h820 : theorem_8_20_statement)
    (hE1 : propositionE1_statement d Λ) (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
    ∃ C₀ θ : ℝ, 0 < C₀ ∧ 0 < θ ∧ ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
    ∃ S : HomogenizationData P, HasContinuousPotentials S ∧
    ∃ Y : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
    (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound P (Y y) σ C₀) ∧
    (∀ y a, 1 ≤ Y y a) ∧
    (∀ a (x x' : Vec d), |Y x a ^ (1 / (1 + θ)) - Y x' a ^ (1 / (1 + θ))| ≤ euclideanNorm
        (x - x')) ∧
    ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂P,
      ∀ (x y : Vec d) (t : ℝ), 0 < t →
        (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
        (Y y a ≤ Real.sqrt t →
          |greenTwoScaleExpansion (homogenizedMatrix P)
              (fun e => (S.corrector e).potential a) t x y - G a t x y| +
            |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y)) ∧
        (Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r → r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DxG a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix P)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DxG a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix P)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) ∧
        (min (Y x a) (Y y a) ≤ Real.sqrt t →
          |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))
 := by
  obtain ⟨δ, hδ, h⟩ := h820 d Λ hd hΛ
  obtain ⟨CA, hCA⟩ := Lemma918Bridges.green_gaussian_bound hE1
  refine ⟨δ, hδ, fun σ hσ hσd => ?_⟩
  obtain ⟨C₀, θ, hC₀, hθ, h'⟩ := h σ hσ hσd
  obtain ⟨C, hC, h''⟩ := h' CA
  refine ⟨C₀, θ, hC₀, hθ, C, hC, fun P g G DxG DyG hD => ?_⟩
  obtain ⟨S, hS⟩ := homogenizationDataExists_continuous d hd Λ hΛ P hD.law
  refine ⟨S, hS, h'' P hD.law S G DxG DyG (fun e => (hS e).2) hD.green hD.sliceGradX
    (fun a => Lemma918Bridges.green_semigroup_integrable (by omega) a (hD.green a)) ?_⟩
  intro a α hα hα' t ht x y
  exact hCA a (G a) (DxG a) (DyG a) (hD.green a) α hα hα' t ht x y

/-! ## The property of the scale used by Step 2 (fill (F2)) -/

/-- **The reach property of the scale**, almost surely at every pair of points: if `Z ≥ 1`,
`Z^{1/(1+θ)}` is 1-Lipschitz and `Z(z) ≤ O_{σ₈}(C₀)`, then with `c₁ = (1 + √d)^{1+θ}`,
`Z(z) ≤ max(Y(x)/2, c₁ (|z − x| + √d)^{1/2})` for `Y = scale X Z (2c₁)`. The proof uses
`le_reachSup_of_lipschitz` and the almost sure finiteness `ae_forall_bddAbove_reach`. -/
theorem ae_le_scale_reach {Ω : Type*} [MeasurableSpace Ω] {σ₈ C₀ θ : ℝ} (hσ₈ : 0 < σ₈)
    (hC₀ : 0 < C₀) (hθ : 0 < θ) (P : Measure Ω) [IsProbabilityMeasure P] (Z X : Vec d → Ω → ℝ)
    (hZ : ∀ z, OsBound P (Z z) σ₈ C₀) (hZ1 : ∀ z ω, 1 ≤ Z z ω)
    (hZL : ∀ ω (x x' : Vec d),
      |Z x ω ^ (1 / (1 + θ)) - Z x' ω ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x')) :
    ∀ᵐ ω ∂P, ∀ x z : Vec d, Z z ω ≤
      max (scale (fun w => X w ω) (fun w => Z w ω) (2 * (1 + Real.sqrt d) ^ (1 + θ)) x / 2)
        ((1 + Real.sqrt d) ^ (1 + θ) * Real.sqrt (euclideanNorm (z - x) + Real.sqrt d)) := by
  filter_upwards [ae_forall_bddAbove_reach hσ₈ hC₀ P Z hZ hZ1] with ω hω x z
  have hc₁0 : 0 ≤ (1 + Real.sqrt d) ^ (1 + θ) := by positivity
  have h := le_reachSup_of_lipschitz hθ (fun w => hZ1 w ω) (hZL ω) (hω x) z
  rw [mul_max_of_nonneg _ _ hc₁0] at h
  refine h.trans (max_le_max ?_ le_rfl)
  have : 2 * (1 + Real.sqrt d) ^ (1 + θ) * reachSup (fun w => Z w ω) x ≤
      scale (fun w => X w ω) (fun w => Z w ω) (2 * (1 + Real.sqrt d) ^ (1 + θ)) x :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-! ## Step 1: where `t ≤ s` enters (statement repair L99-ts)

After integration by parts, the middle term `ā∇(φ̃_k ∂_kP̄(t))·∇P̄(s)` of Step 1 is
`∫ φ̃_k ∂_kP̄(t, · − y) ∂_sP̄(s, x − ·)`, weighted by `t^{-1/2} s^{-1}`. The print bounds every term
by `t^{-1} s^{-1/2}` (AKM.txt 22516-22520), and this is the first place where it uses `t ≤ s`. The
second is the passage from (9.42) to (9.40), which bounds the factor `((t+s)/s)^{d/4}` of (9.42)
(AKM.txt 22545-22562) by `2^{d/4}`, again for `t ≤ s`. -/

/-- `t^{-1/2} s^{-1} ≤ t^{-1} s^{-1/2}` for `0 < t ≤ s`. -/
theorem middleTerm_weight_le {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 : ℝ)) ≤ t ^ (-(1 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < s := ht.trans_le hts
  have h1 : t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 : ℝ)) =
      (t ^ (-(1 : ℝ)) * s ^ (-(1 / 2 : ℝ))) * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by
    rw [show t ^ (-(1 / 2 : ℝ)) = t ^ (-(1 : ℝ)) * t ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_add ht]; norm_num,
      show s ^ (-(1 : ℝ)) = s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) by
        rw [← Real.rpow_add hs]; norm_num]
    ring
  rw [h1]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact Real.rpow_le_rpow ht.le hts (by norm_num)

/-! ## Step 1: the decomposition of `(a − ā)∇ₓH` (AKM.txt 22486-22510) -/

/-- **The algebra of Step 1**: for matrices `A`, `Ā`, coefficients `p_k`, `q_k` and vectors `D_k`,
`H_k`, `(A − Ā)(p + Σ_k (p_k D_k + q_k H_k))`
`= Σ_k p_k (A(e_k + D_k) − Āe_k) − Ā Σ_k (p_k D_k + q_k H_k) + Σ_k q_k A H_k`.
With `p_k = ∂_kP̄(t, z − y)`, `D_k = ∇φ_{e_k}(z)`, `q_k = φ̃_k` and `H_k = ∇∂_kP̄(t, z − y)`, this
is the book's display,
`(a − ā)∇ₓH = Σ_k (a(e_k + ∇φ_k) − āe_k)∂_kP̄ − ā∇(φ̃_k ∂_kP̄) + Σ_k φ̃_k a∇∂_kP̄`. The flux part is
`∇·S_{e_k}` by (6.6). -/
theorem step1_algebra (A Ab : Mat d) (p q : Fin d → ℝ) (D Hk : Fin d → Vec d) :
    (A - Ab).mulVec ((p : Vec d) + ∑ k, (p k • D k + q k • Hk k)) =
      ∑ k, p k • (A.mulVec (unitVector k + D k) - Ab.mulVec (unitVector k)) -
        Ab.mulVec (∑ k, (p k • D k + q k • Hk k)) + ∑ k, q k • A.mulVec (Hk k) := by
  have hp : (p : Vec d) = ∑ k, p k • unitVector k := by
    ext i
    simp [unitVector, Pi.single_apply]
  conv_lhs => rw [hp]
  simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_sub,
    smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← hp]
  abel

/-- **The decomposition of `(a − ā)∇ₓH`** (AKM.txt 22486-22510), for the gradient
`greenTwoScaleExpansionGrad` of the two-scale expansion (8.68). -/
theorem step1_decomposition (A : Mat d) (Ab : Mat d) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (t : ℝ) (z y : Vec d) :
    (A - Ab).mulVec (greenTwoScaleExpansionGrad Ab φ Dφ t z y) =
      ∑ k : Fin d, coordinateDerivative k (homogenizedHeatKernel Ab t) (z - y) •
          (A.mulVec (unitVector k + Dφ (unitVector k) z) - Ab.mulVec (unitVector k)) -
        Ab.mulVec (∑ k : Fin d,
          (coordinateDerivative k (homogenizedHeatKernel Ab t) (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y) •
              gradient (coordinateDerivative k (homogenizedHeatKernel Ab t)) (z - y))) +
        ∑ k : Fin d, (φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y) •
          A.mulVec (gradient (coordinateDerivative k (homogenizedHeatKernel Ab t)) (z - y)) :=
  step1_algebra A Ab (fun k => coordinateDerivative k (homogenizedHeatKernel Ab t) (z - y))
    (fun k => φ (unitVector k) z - heatKernelConvolution t (φ (unitVector k)) y)
    (fun k => Dφ (unitVector k) z)
    (fun k => gradient (coordinateDerivative k (homogenizedHeatKernel Ab t)) (z - y))

end Lemma99Of

end QSH
