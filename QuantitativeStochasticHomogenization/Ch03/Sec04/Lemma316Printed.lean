import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38DimensionInduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearCoefficients
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStepReduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIteration
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Translate
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma

/-!
# Lemma 3.16 by the printed route: the first-order correctors from Theorem 3.8

Armstrong–Kuusi–Mourrat, proof of Lemma 3.16, AKM 6939-6969: "According to Theorem 3.8, to every
`u ∈ A_1`, there corresponds a unique—up to additive constants—element of `Ā_1`. Conversely, every
`p ∈ Ā_1` is associated to an element of `A_1` which is again unique up to additive constants.
Therefore there exists a canonical bijection between `∇A_1` and `∇Ā_1`. Identifying the latter with
`ℝ^d`, we obtain an isomorphism `ξ ↦ (ξ + ∇φ_ξ)` from `ℝ^d` to `∇A_1`, where the potential field
`ξ + ∇φ_ξ` is uniquely determined, P-a.s., by membership in `∇A_1` and the condition
`lim sup_{R→∞} R^{-1} ‖φ_ξ‖_{L̲²(B_R)} = 0`."

Here `IsSlopeCorrected a ξ u` says `u ∈ A_1` and `φ_ξ := u - ℓ_ξ` (`ℓ_ξ(x) = ξ·x`) satisfies
`R^{-1} ‖φ_ξ‖_{L̲²(B_R)} → 0`.

* S1, (i)_1: every `u ∈ A_1` is `ℓ_ξ + φ_ξ` for some `ξ` (`isSlopeCorrected_of_degreeRel`,
  `ae_exists_isSlopeCorrected`).
* S2, (ii)_1: every slope `ξ` is reached (`ae_exists_isSlopeCorrected_of_slope`).
* S3, uniqueness: two such `u` for the same `ξ` differ by a constant, by (i)_0
  (`IsSlopeCorrected.ae_eq_add_const`); and the slope of `u` is unique
  (`IsSlopeCorrected.slope_unique`).
* S4, stationarity: `x ↦ u(z + x)` is a corrector of slope `ξ` for `T_z a`
  (`IsSlopeCorrected.comp_add`, the triangle inequality), so by the uniqueness for `T_z a` the
  corrector of `T_z a` is `u(z + ·)` up to a constant, P-a.s., for every `z ∈ ℤ^d`
  (`ae_isSlopeCorrected_translate_eq`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The affine functions with a sublinear corrector -/

/-- `u ∈ A_1` and `φ_ξ = u - ℓ_ξ` is sublinear: `R^{-1} ‖φ_ξ‖_{L̲²(B_R)} → 0`. -/
def IsSlopeCorrected (a : CoefficientField d Λ) (ξ : Vec d) (u : Vec d → ℝ) : Prop :=
  u ∈ solutionGrowthSpace a 1 ∧
    Tendsto (fun r : ℝ => r⁻¹ * scalarRms volume (ball 0 r) (fun x => u x - dot ξ x)) atTop (𝓝 0)

private theorem tendsto_inv_mul_const (c : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ * c) atTop (𝓝 0) := by
  simpa using tendsto_inv_atTop_zero.mul_const c

/-- A nonnegative function bounded eventually by `r⁻¹ (A r + B r)` with both parts tending to `0`
tends to `0`. -/
private theorem tendsto_zero_of_le_inv_mul_add {f A B : ℝ → ℝ}
    (hA : Tendsto (fun r : ℝ => r⁻¹ * A r) atTop (𝓝 0))
    (hB : Tendsto (fun r : ℝ => r⁻¹ * B r) atTop (𝓝 0))
    (h0 : ∀ᶠ r in atTop, 0 ≤ f r) (hle : ∀ᶠ r in atTop, f r ≤ r⁻¹ * A r + r⁻¹ * B r) :
    Tendsto f atTop (𝓝 0) := by
  have h := hA.add hB
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h h0 hle

private theorem memLp_of_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpace a k) {r : ℝ} (hr : 0 < r) :
    MemLp u 2 (volume.restrict (ball 0 r)) :=
  (hu.1 r hr).1

/-- The value of a polynomial of degree at most one: `P(x) = P(0) + P₁(x)`. -/
private theorem eval_eq_coeff_zero_add {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ 1)
    (x : Vec d) :
    MvPolynomial.eval x P = P.coeff 0 +
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent 1 P) := by
  rw [eval_eq_sum_homogeneousComponent hP x, Finset.sum_range_succ, Finset.sum_range_one,
    MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_C]

/-- **S1**, the step from (i)_1: if `u ↦ q` (`DegreeRel`, the polynomial `p ∈ Ā_1` of (i)_1 with
degree-one part `q`) and `q = ℓ_ξ`, then `u - ℓ_ξ` is sublinear: `u - ℓ_ξ = (u - p) + p(0)`. -/
theorem isSlopeCorrected_of_degreeRel {a : CoefficientField d Λ} {A : Mat d} {u : Vec d → ℝ}
    {q : MvPolynomial (Fin d) ℝ} (hu : DegreeRel a A 1 u q) {ξ : Vec d}
    (hq : ∀ x, MvPolynomial.eval x q = dot ξ x) : IsSlopeCorrected a ξ u := by
  obtain ⟨hu, P, hP, hPq, hPt⟩ := hu
  refine ⟨hu, ?_⟩
  have hPd := totalDegree_le_of_mem_harmonicPolySpace hP
  have hPh := (mem_harmonicPolys_iff A hPd).mpr hP
  set c := P.coeff 0
  have heq : ∀ x, u x - dot ξ x = (u x - MvPolynomial.eval x P) + c := by
    intro x
    rw [eval_eq_coeff_zero_add hPd x, hPq, hq x]
    ring
  simp only [pow_one] at hPt
  refine tendsto_zero_of_le_inv_mul_add hPt (tendsto_inv_mul_const |c|) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.mpr hr) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have hm : MemLp (fun x => u x - MvPolynomial.eval x P) 2 (volume.restrict (ball 0 r)) :=
      (memLp_of_mem_solutionGrowthSpace hu hr).sub (hPh.2 r hr).1
    have hc : MemLp (fun _ : Vec d => c) 2 (volume.restrict (ball (0 : Vec d) r)) := by
      have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
        isFiniteMeasure_restrict.2 (volume_ball_zero_lt_top r).ne
      exact memLp_const c
    have h := scalarRms_add_le hm hc
    rw [scalarRms_const_ball hr] at h
    simp only [heq]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)

private theorem memLp_sub_dot {a : CoefficientField d Λ} {ξ : Vec d} {u : Vec d → ℝ}
    (hu : u ∈ solutionGrowthSpace a 1) {r : ℝ} (hr : 0 < r) :
    MemLp (fun x => u x - dot ξ x) 2 (volume.restrict (ball 0 r)) :=
  (memLp_of_mem_solutionGrowthSpace hu hr).sub (memLp_dot_ball ξ r)

/-- **S3, the difference of two correctors for the same slope** lies in `A_0`: it solves the
equation, and `‖u - v‖ ≤ ‖u - ℓ_ξ‖ + ‖v - ℓ_ξ‖` (the triangle inequality) is sublinear. -/
theorem IsSlopeCorrected.sub_mem_zero {a : CoefficientField d Λ} {ξ : Vec d} {u v : Vec d → ℝ}
    (hu : IsSlopeCorrected a ξ u) (hv : IsSlopeCorrected a ξ v) :
    (fun x => u x - v x) ∈ solutionGrowthSpace a 0 := by
  have hw : (fun x => u x - v x) ∈ solutionGrowthSpace a 1 := by
    have h := add_mem_solutionGrowthSpace hu.1 (smul_mem_solutionGrowthSpace (-1) hv.1)
    convert h using 2 with x
    simp [sub_eq_add_neg]
  refine ⟨hw.1, ?_⟩
  simp only [zero_add, pow_one]
  refine tendsto_zero_of_le_inv_mul_add hu.2 hv.2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.mpr hr) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := scalarRms_sub_le (memLp_sub_dot (ξ := ξ) hu.1 hr) (memLp_sub_dot (ξ := ξ) hv.1 hr)
    have e : (fun x => (u x - dot ξ x) - (v x - dot ξ x)) = fun x => u x - v x :=
      funext fun x => by ring
    rw [e] at h
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)

/-- A polynomial of degree `0` is the constant `P(0)`. -/
private theorem eval_eq_coeff_zero_of_totalDegree_le_zero {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ 0) (x : Vec d) : MvPolynomial.eval x P = P.coeff 0 := by
  rw [eval_eq_sum_homogeneousComponent hP x, Finset.sum_range_one,
    MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_C]

/-- **S3, uniqueness up to additive constants**: given (i)_0 (every element of `A_0` is almost
everywhere an element of `Ā_0`, a constant), two correctors for the same slope differ by a
constant. -/
theorem IsSlopeCorrected.ae_eq_add_const {a : CoefficientField d Λ} {A : Mat d}
    (h0 : ∀ w ∈ solutionGrowthSpace a 0, ∃ p ∈ harmonicPolys A 0,
      ∀ᵐ x ∂(volume : Measure (Vec d)), w x = p x)
    {ξ : Vec d} {u v : Vec d → ℝ} (hu : IsSlopeCorrected a ξ u) (hv : IsSlopeCorrected a ξ v) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), u x = v x + c := by
  obtain ⟨p, ⟨⟨P, hP, hpP⟩, -⟩, hw⟩ := h0 _ (hu.sub_mem_zero hv)
  refine ⟨P.coeff 0, ?_⟩
  filter_upwards [hw] with x hx
  rw [hpP, eval_eq_coeff_zero_of_totalDegree_le_zero hP] at hx
  linarith

/-- **The slope is unique**: if `u - ℓ_ξ` and `u - ℓ_η` are both sublinear, then `ξ = η`, since
`‖ℓ_{ξ-η}‖_{L̲²(B_r)} = r ‖ℓ_{ξ-η}‖_{L̲²(B_1)}`. -/
theorem IsSlopeCorrected.slope_unique {a : CoefficientField d Λ} {ξ η : Vec d} {u : Vec d → ℝ}
    (hξ : IsSlopeCorrected a ξ u) (hη : IsSlopeCorrected a η u) : ξ = η := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_le_scalarRms_dot (d := d)
  set v := ξ - η
  -- `r⁻¹ ‖ℓ_v‖_{L̲²(B_r)} → 0`
  have ht : Tendsto (fun r : ℝ => r⁻¹ * scalarRms volume (ball 0 r) (fun x => dot v x)) atTop
      (𝓝 0) := by
    refine tendsto_zero_of_le_inv_mul_add hη.2 hξ.2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with r hr
      exact mul_nonneg (inv_nonneg.mpr hr) (scalarRms_nonneg _ _)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have h := scalarRms_sub_le (memLp_sub_dot (ξ := η) hη.1 hr)
        (memLp_sub_dot (ξ := ξ) hξ.1 hr)
      have e : (fun x => (u x - dot η x) - (u x - dot ξ x)) = fun x => dot v x :=
        funext fun x => by simp only [v, dot_sub_left]; ring
      rw [e] at h
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
  -- it is constant in `r`
  have hc : ∀ᶠ r in atTop, r⁻¹ * scalarRms volume (ball 0 r) (fun x => dot v x) =
      scalarRms volume (ball (0 : Vec d) 1) (fun x => dot v x) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [scalarRms_dot_ball v hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have h1 : scalarRms volume (ball (0 : Vec d) 1) (fun x => dot v x) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hc.mono fun r hr => hr.symm)) ht
  have hv := hKv v
  rw [h1, mul_zero] at hv
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hv)

/-! ## S1 and S2 almost surely -/

/-- **S1**, (i)_1 of Theorem 3.8: almost surely, every `u ∈ A_1` is `ℓ_ξ + φ_ξ` with `φ_ξ`
sublinear, for some slope `ξ` (the degree-one part of its polynomial in `Ā_1`). -/
theorem ae_exists_isSlopeCorrected (hd : 2 ≤ d) (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a 1, ∃ ξ : Vec d, IsSlopeCorrected a ξ u := by
  filter_upwards [ae_exists_degreeRel hd hΛ P hP 1] with a ha u hu
  obtain ⟨q, hq⟩ := ha u hu
  obtain ⟨Q, -, hQq, -⟩ := hq.2
  obtain ⟨ξ, hξ⟩ := exists_dot_eq_homogeneousComponent_one Q
  exact ⟨ξ, isSlopeCorrected_of_degreeRel hq fun x => by rw [← hQq, hξ x]⟩

/-- `ℓ_ξ` as a polynomial of `Ā_1`. -/
private theorem sum_C_mul_X_mem_harmonicPolySpace (A : Mat d) (ξ : Vec d) :
    (∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ∈
      harmonicPolySpace A 1 := by
  refine (mem_harmonicPolys_iff A (totalDegree_sum_C_mul_X_le ξ)).mp ?_
  have e : (fun x => MvPolynomial.eval x
      (∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i : MvPolynomial (Fin d) ℝ)) =
      fun x => dot ξ x := funext fun x => eval_sum_C_mul_X ξ x
  rw [e]
  exact dot_mem_harmonicPolys A ξ

/-- **S2**, (ii)_1 of Theorem 3.8: almost surely, every slope `ξ` has a corrector: there is
`u ∈ A_1` with `u - ℓ_ξ` sublinear. -/
theorem ae_exists_isSlopeCorrected_of_slope (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ ξ : Vec d, ∃ u, IsSlopeCorrected a ξ u := by
  filter_upwards [ae_degreeRel_surjective hd hΛ P hP 1] with a ha ξ
  set Q : MvPolynomial (Fin d) ℝ := ∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i
  obtain ⟨u, hu⟩ := ha Q (sum_C_mul_X_mem_harmonicPolySpace _ ξ)
  refine ⟨u, isSlopeCorrected_of_degreeRel hu fun x => ?_⟩
  have h := eval_eq_coeff_zero_add (totalDegree_sum_C_mul_X_le ξ) x
  have h0 : Q.coeff 0 = 0 := by
    simp [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X]
  rw [eval_sum_C_mul_X, h0, zero_add] at h
  exact h.symm

/-! ## S4: stationarity -/

/-- **S4, the shifted corrector**: if `u` is a corrector of slope `ξ` for `a`, then `x ↦ u(z + x)`
is one for `T_z a`: it lies in `A_1(T_z a)`, and `u(z + x) - ξ·x = (u - ℓ_ξ)(z + x) + ξ·z` is
sublinear by the triangle inequality and `B_r(z) ⊆ B_{r+|z|}`. -/
theorem IsSlopeCorrected.comp_add {a : CoefficientField d Λ} {ξ : Vec d} {u : Vec d → ℝ}
    (hu : IsSlopeCorrected a ξ u) (z : Vec d) :
    IsSlopeCorrected (translate z a) ξ (fun x => u (z + x)) := by
  refine ⟨comp_add_mem_solutionGrowthSpace hu.1 z, ?_⟩
  set c := euclideanNorm z with hc
  have hc0 : 0 ≤ c := euclideanNorm_nonneg z
  set f : Vec d → ℝ := fun x => u x - dot ξ x with hf
  set b := dot ξ z
  have hshift : Tendsto (fun r : ℝ => (r + c)⁻¹ * scalarRms volume (ball 0 (r + c)) f) atTop
      (𝓝 0) := hu.2.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have hlim := (hshift.const_mul (Real.sqrt (2 ^ d) * 2)).add (tendsto_inv_mul_const |b|)
  rw [mul_zero, zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.mpr hr) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_ge_atTop (max c 1)] with r hr
    have hr1 : 1 ≤ r := (le_max_right c 1).trans hr
    have hrc : c ≤ r := (le_max_left c 1).trans hr
    have hr0 : 0 < r := by linarith
    -- the shifted function is `(f + b)(z + ·)`
    have e1 : scalarRms volume (ball 0 r) (fun x => u (z + x) - dot ξ x) =
        scalarRms volume (ball z r) (fun x => f x + b) := by
      rw [← scalarRms_translate_ball z r (fun x => f x + b)]
      congr 1
      funext x
      simp only [hf, b, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    have hsub : ball z r ⊆ ball (0 : Vec d) (r + c) := fun y hy => by
      have hy' : euclideanNorm (y - z) < r := hy
      show euclideanNorm (y - 0) < r + c
      have := euclideanNorm_add_le (y - z) z
      rw [sub_add_cancel] at this
      rw [sub_zero]
      linarith
    have hfm : MemLp f 2 (volume.restrict (ball (0 : Vec d) (r + c))) :=
      memLp_sub_dot hu.1 (by linarith)
    have hfz : MemLp f 2 (volume.restrict (ball z r)) :=
      hfm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbz : MemLp (fun _ : Vec d => b) 2 (volume.restrict (ball z r)) := by
      have : IsFiniteMeasure (volume.restrict (ball z r)) :=
        isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (volume_ball_zero_lt_top (r + c)).ne
          (measure_mono hsub))
      exact memLp_const b
    have h1 := scalarRms_add_le hfz hbz
    have hb : scalarRms volume (ball z r) (fun _ => b) = |b| := by
      rw [← scalarRms_translate_ball z r (fun _ => b)]
      exact scalarRms_const_ball hr0 b
    rw [hb] at h1
    have h2 := scalarRms_ball_le_of_subset hr0 hsub hfm
    -- `((r + c)/r)^d ≤ 2^d`
    have hratio : Real.sqrt ((r + c) ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) := by
      refine Real.sqrt_le_sqrt ?_
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [div_le_iff₀ hr0]
      linarith
    have hinv : r⁻¹ ≤ 2 * (r + c)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hr0]
      field_simp
      linarith
    have hS := scalarRms_nonneg (ball (0 : Vec d) (r + c)) f
    rw [e1]
    calc r⁻¹ * scalarRms volume (ball z r) (fun x => f x + b)
        ≤ r⁻¹ * (Real.sqrt (2 ^ d) * scalarRms volume (ball 0 (r + c)) f + |b|) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (add_le_add (h2.trans ?_) le_rfl))
            (inv_nonneg.mpr hr0.le)
          exact mul_le_mul_of_nonneg_right hratio hS
      _ = Real.sqrt (2 ^ d) * (r⁻¹ * scalarRms volume (ball 0 (r + c)) f) + r⁻¹ * |b| := by
          ring
      _ ≤ Real.sqrt (2 ^ d) * (2 * ((r + c)⁻¹ * scalarRms volume (ball 0 (r + c)) f)) +
            r⁻¹ * |b| := by
          have h3 : r⁻¹ * scalarRms volume (ball 0 (r + c)) f ≤
              2 * ((r + c)⁻¹ * scalarRms volume (ball 0 (r + c)) f) := by
            calc r⁻¹ * scalarRms volume (ball 0 (r + c)) f
                ≤ (2 * (r + c)⁻¹) * scalarRms volume (ball 0 (r + c)) f :=
                  mul_le_mul_of_nonneg_right hinv hS
              _ = _ := by ring
          linarith [mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (2 ^ d))]
      _ = Real.sqrt (2 ^ d) * 2 * ((r + c)⁻¹ * scalarRms volume (ball 0 (r + c)) f) +
            r⁻¹ * |b| := by ring

/-- **S4, stationarity, following the printed proof**: for every `z ∈ ℤ^d`, P-a.s., the corrector
of slope `ξ` for the shifted field `T_z a` is `u(z + ·)` up to an additive constant, where `u` is the
corrector of slope `ξ` for `a`: `u(z + ·)` is a corrector for `T_z a` (`IsSlopeCorrected.comp_add`),
and the corrector is unique up to constants by (i)_0 for `T_z a`, which holds P-a.s. since `T_z`
preserves `P`. In other words `∇φ_ξ(x + z, a) = ∇φ_ξ(x, T_z a)`. -/
theorem ae_isSlopeCorrected_translate_eq (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∀ (ξ : Vec d) (u u' : Vec d → ℝ), IsSlopeCorrected a ξ u →
      IsSlopeCorrected (translate (latticeShift z) a) ξ u' →
      ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)), u' x = u (latticeShift z + x) + c := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, -, h0⟩ := theorem_3_8_zero hd hΛ one_pos hs
  obtain ⟨X, -, -, hX⟩ := h0 P hP
  have hT : MeasurePreserving (translate (latticeShift z)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hX] with a ha ξ u u' hu hu'
  exact hu'.ae_eq_add_const ha.1 (hu.comp_add (latticeShift z))

end QSH
