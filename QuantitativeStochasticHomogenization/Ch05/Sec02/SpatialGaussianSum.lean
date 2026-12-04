import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition

/-!
# Gaussian sums on a scaled lattice

Bounds for shifted Gaussian weights on a lattice with mesh at most one.
-/

namespace QSH

/-- A shifted one-dimensional Gaussian weight on a lattice of mesh `δ`. -/
noncomputable def scaledShiftedGaussian (b δ : ℝ) (m : ℤ) : ℝ :=
  Real.exp (-b * (max (δ * |(m : ℝ)| - 1) 0) ^ 2)

theorem scaledShiftedGaussian_le_geometric {b δ : ℝ} (hb : 0 < b)
    (m : ℤ) :
    scaledShiftedGaussian b δ m ≤
      Real.exp (3 * b) * Real.exp (-(2 * b * δ)) ^ m.natAbs := by
  unfold scaledShiftedGaussian
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm : (m.natAbs : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hm]
  have h0 : δ * |(m : ℝ)| - 1 ≤ max (δ * |(m : ℝ)| - 1) 0 := le_max_left _ _
  have h1 : 2 * max (δ * |(m : ℝ)| - 1) 0 - 1 ≤
      (max (δ * |(m : ℝ)| - 1) 0) ^ 2 := by
    nlinarith [sq_nonneg (max (δ * |(m : ℝ)| - 1) 0 - 1)]
  nlinarith [mul_nonneg hb.le (show 0 ≤ (max (δ * |(m : ℝ)| - 1) 0) ^ 2 -
    2 * (δ * |(m : ℝ)| - 1) + 1 by linarith)]

theorem summable_scaledShiftedGaussian {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    Summable (scaledShiftedGaussian b δ) := by
  have hq0 : 0 ≤ Real.exp (-(2 * b * δ)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(2 * b * δ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeo := (summable_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (3 * b))
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeo
    simpa using scaledShiftedGaussian_le_geometric hb (n : ℤ)
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (hgeo.comp_injective (add_left_injective 1))
    have h := scaledShiftedGaussian_le_geometric (δ := δ) hb (-((n : ℤ) + 1))
    simp only [Function.comp_apply]
    convert h using 3; omega

/-- The one-dimensional sum is bounded uniformly by a constant times the inverse mesh. -/
theorem tsum_scaledShiftedGaussian_le {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    (∑' m : ℤ, scaledShiftedGaussian b δ m) ≤
      (2 * Real.exp (3 * b) / (2 * b * Real.exp (-(2 * b)))) * δ⁻¹ := by
  let q := Real.exp (-(2 * b * δ))
  let A := Real.exp (3 * b)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hgeo : Summable (fun n : ℕ => A * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hpbound : ∀ n : ℕ, scaledShiftedGaussian b δ n ≤ A * q ^ n := by
    intro n
    simpa [A, q] using scaledShiftedGaussian_le_geometric hb (n : ℤ)
  have hnbound : ∀ n : ℕ, scaledShiftedGaussian b δ (-((n : ℤ) + 1)) ≤ A * q ^ n := by
    intro n
    calc
      _ ≤ A * q ^ (n + 1) := by
        have h := scaledShiftedGaussian_le_geometric (δ := δ) hb (-((n : ℤ) + 1))
        dsimp [A, q]
        convert h using 3; omega
      _ ≤ A * q ^ n := by
        apply mul_le_mul_of_nonneg_left _ hA
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hq0 _) hq1.le
  have hp : Summable (fun n : ℕ => scaledShiftedGaussian b δ n) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hpbound hgeo
  have hn : Summable (fun n : ℕ => scaledShiftedGaussian b δ (-((n : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hnbound hgeo
  have hseries : (∑' m : ℤ, scaledShiftedGaussian b δ m) ≤ 2 * A * (1 - q)⁻¹ := by
    rw [tsum_of_nat_of_neg_add_one hp hn]
    have hp' := hp.tsum_le_tsum hpbound hgeo
    have hn' := hn.tsum_le_tsum hnbound hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at hp' hn'
    linarith
  have hqexp : Real.exp (-(2 * b)) ≤ q := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp : (2 * b * δ + 1) * q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * b * δ)) hq0
    dsimp [q] at h ⊢
    rw [← Real.exp_add] at h
    norm_num at h
    exact h
  have hden : 2 * b * δ * Real.exp (-(2 * b)) ≤ 1 - q := by
    have h := mul_le_mul_of_nonneg_left hqexp (show 0 ≤ 2 * b * δ by positivity)
    nlinarith
  have hdenpos : 0 < 2 * b * δ * Real.exp (-(2 * b)) := by positivity
  have hinv : (1 - q)⁻¹ ≤ (2 * b * δ * Real.exp (-(2 * b)))⁻¹ :=
    (inv_le_inv₀ (by linarith : 0 < 1 - q) hdenpos).2 hden
  calc
    _ ≤ 2 * A * (1 - q)⁻¹ := hseries
    _ ≤ 2 * A * (2 * b * δ * Real.exp (-(2 * b)))⁻¹ := by
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by
      dsimp [A]
      field_simp

/-- The sup-norm Gaussian is bounded by a product of one-dimensional weights. -/
theorem spatialGaussian_le_prod {d : ℕ} (hd : 0 < d) {b δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (k : LatticeIndex d) :
    Real.exp (-b * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2) ≤
      ∏ i : Fin d, scaledShiftedGaussian (b / d) δ (k i) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : 0 ≤ b / d := (div_pos hb hd').le
  have hcoord (i : Fin d) : δ * |(k i : ℝ)| ≤ ‖δ • latticeShift k‖ := by
    have h := norm_le_pi_norm (δ • latticeShift k) i
    simpa only [Pi.smul_apply, latticeShift, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hδ] using h
  have hsq (i : Fin d) :
      (max (δ * |(k i : ℝ)| - 1) 0) ^ 2 ≤
        (max (‖δ • latticeShift k‖ - 1) 0) ^ 2 := by
    apply pow_le_pow_left₀ (le_max_right _ _) _ 2
    exact max_le_max (sub_le_sub_right (hcoord i) _) le_rfl
  have hsum : (∑ i : Fin d, (max (δ * |(k i : ℝ)| - 1) 0) ^ 2) ≤
      d * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, (max (‖δ • latticeShift k‖ - 1) 0) ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i
      _ = _ := by simp
  simp only [scaledShiftedGaussian, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum hb'
  have heq : b / d * d = b := div_mul_cancel₀ _ (ne_of_gt hd')
  nlinarith

/-- The total Gaussian mass on a scaled lattice is controlled by the inverse mesh volume. -/
theorem summable_spatialGaussian_and_tsum_le {d : ℕ} (hd : 0 < d) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Summable (fun k : LatticeIndex d =>
      Real.exp (-b * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2)) ∧
    (∑' k : LatticeIndex d, Real.exp (-b * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2)) ≤
      (2 * Real.exp (3 * (b / d)) / (2 * (b / d) * Real.exp (-(2 * (b / d))))) ^ d *
        δ⁻¹ ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : 0 < b / d := div_pos hb hd'
  let f := scaledShiftedGaussian (b / d) δ
  let C := 2 * Real.exp (3 * (b / d)) / (2 * (b / d) * Real.exp (-(2 * (b / d))))
  have hf : Summable f := summable_scaledShiftedGaussian hb' hδ
  have hbox (N : ℕ) :
      ∑ k ∈ latticeBox d N, Real.exp (-b * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2) ≤
        (C * δ⁻¹) ^ d := by
    calc
      _ ≤ ∑ k ∈ latticeBox d N, ∏ i, f (k i) := by
        exact Finset.sum_le_sum fun k _ => spatialGaussian_le_prod hd hb hδ k
      _ = (∑ m ∈ Finset.Icc (-(N : ℤ)) N, f m) ^ d := by
        unfold latticeBox
        rw [Finset.sum_prod_piFinset (Finset.Icc (-(N : ℤ)) N) (fun _ m => f m)]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (C * δ⁻¹) ^ d := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_ d
        calc
          _ ≤ ∑' m, f m := hf.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
          _ ≤ C * δ⁻¹ := tsum_scaledShiftedGaussian_le hb' hδ hδ₁
  have hfinite (s : Finset (LatticeIndex d)) :
      ∑ k ∈ s, Real.exp (-b * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2) ≤
        (C * δ⁻¹) ^ d := by
    let N := s.sup fun k => Finset.univ.sup fun i => (k i).natAbs
    have hsub : s ⊆ latticeBox d N := by
      intro k hk
      apply mem_latticeBox.mpr
      intro i
      have hki : (k i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (k j).natAbs) :=
        Finset.le_sup (f := fun j : Fin d => (k j).natAbs) (Finset.mem_univ i)
      have hkn : Finset.univ.sup (fun j : Fin d => (k j).natAbs) ≤ N :=
        Finset.le_sup (f := fun k => Finset.univ.sup fun j => (k j).natAbs) hk
      have hcast : ((k i).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hki.trans hkn
      simpa only [Int.natCast_natAbs] using hcast
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans
      (hbox N)
  constructor
  · exact summable_of_sum_le (fun _ => (Real.exp_pos _).le) hfinite
  · have h := Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) hfinite
    simpa [C, mul_pow] using h

end QSH
