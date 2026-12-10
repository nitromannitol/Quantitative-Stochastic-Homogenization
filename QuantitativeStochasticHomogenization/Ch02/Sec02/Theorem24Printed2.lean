import QuantitativeStochasticHomogenization.Ch02.Sec02.Theorem24Printed

/-!
# Theorem 2.4 by the printed proof: Steps 3 and 4

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, the proof of Theorem 2.4 (AKM 4806-4819), after Steps 1 and 2
(`Theorem24Printed.lean`).

* Step 3 (AKM 4806-4815): (2.64), Lemma 2.7 and (2.65) `(a + b)^{1/2} ≤ a^{1/2} + ½ a^{-1/2} b`
  (`sqrt_add_le_sqrt_add_div`) give
  `|a(□_n) - ā| + |a*(□_n) - ā| ≤ C 3^{-mα/2} + O₁(C 3^{mα/2 - d(n-m)})`
  (`estimate_step_3`). Lemma 2.7 is used in its form without bounds on the matrix
  (`frobeniusNorm_sub_add_le_of_dualityDefect_le`); the supremum over `B₁` of the nonnegative
  quadratic form `p ↦ J(□_n, p, ā p)` is at most `2^d Σᵢ J(□_n, eᵢ, ā eᵢ) = 2^d · 4 Σᵢ J(□_n, eᵢ/2,
  ā eᵢ/2)` (fill), and (2.64) is applied at the points `eᵢ/2 ∈ B₁`.
* Step 4 (AKM 4817-4819): `m` is the closest integer to `(d - s) n / (d + α/2)`, and `α` is
  shrunk to `α / (2d + α)` (`theorem_2_4_printed`, with the statement of `theorem_2_4`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary facts -/

/-- (2.65): `(a + b)^{1/2} ≤ a^{1/2} + ½ a^{-1/2} b` for `a > 0`, `b ≥ 0` (fill: the proof). -/
theorem sqrt_add_le_sqrt_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + b / (2 * Real.sqrt a) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h0 : 0 ≤ Real.sqrt a + b / (2 * Real.sqrt a) := by positivity
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs' : Real.sqrt a ≠ 0 := hs.ne'
  have e2 : 2 * Real.sqrt a * (b / (2 * Real.sqrt a)) = b := by field_simp
  have key : a + b ≤ (Real.sqrt a + b / (2 * Real.sqrt a)) ^ 2 := by
    nlinarith [sq_nonneg (b / (2 * Real.sqrt a))]
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + b / (2 * Real.sqrt a)) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = Real.sqrt a + b / (2 * Real.sqrt a) := Real.sqrt_sq h0

/-- `X ≤ O_s(θ)` gives `X₊ ≤ O_s(θ)`. -/
theorem OsBound.max_zero_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun ω => max (X ω) 0) s θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  have e : ∀ ω, max (max (X ω) 0) 0 = max (X ω) 0 := fun ω => max_eq_left (le_max_right _ _)
  exact ⟨hm.max measurable_const, hs, hθ, by simpa only [e] using hint⟩

/-! ## Step 3 -/

/-- `J(□_n, eᵢ/2, ā eᵢ/2)`. -/
def halfBasisDefect (P : Measure (CoefficientField d Λ)) (n : ℕ) (i : Fin d)
    (a : CoefficientField d Λ) : ℝ :=
  dualityDefect a (triadicCube d n) ((1 / 2 : ℝ) • unitVector i)
    ((homogenizedMatrix P).mulVec ((1 / 2 : ℝ) • unitVector i))

/-- Lemma 2.7 with the supremum over `B₁` bounded by the values at the `eᵢ` (fill):
`|a(□_n) - ā| + |a*(□_n) - ā| ≤ L (2^d · 4 Σᵢ J(□_n, eᵢ/2, ā eᵢ/2))^{1/2}`,
`L = 3 d² (32 Λ)^{1/2}`. -/
theorem frobeniusNorm_le_sqrt_halfBasisDefect [NeZero d] (P : Measure (CoefficientField d Λ))
    (n : ℕ) (a : CoefficientField d Λ) :
    frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
        frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) ≤
      3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) *
        Real.sqrt (2 ^ d * 4 * ∑ i, halfBasisDefect P n i a) := by
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  have hJe : ∀ i : Fin d, dualityDefect a (triadicCube d n) (unitVector i)
      ((homogenizedMatrix P).mulVec (unitVector i)) = 4 * halfBasisDefect P n i a := fun i => by
    have e := dualityDefect_smul_smul a hUo hUb hUc hne (2 : ℝ) ((1 / 2 : ℝ) • unitVector i)
      ((homogenizedMatrix P).mulVec ((1 / 2 : ℝ) • unitVector i))
    rw [← Matrix.mulVec_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul] at e
    rw [e, halfBasisDefect]
    norm_num
  have hsum : 2 ^ d * ∑ i, dualityDefect a (triadicCube d n) (unitVector i)
      ((homogenizedMatrix P).mulVec (unitVector i)) =
        2 ^ d * 4 * ∑ i, halfBasisDefect P n i a := by
    simp only [hJe, ← Finset.mul_sum]
    ring
  have hZ0 : 0 ≤ 2 ^ d * ∑ i, dualityDefect a (triadicCube d n) (unitVector i)
      ((homogenizedMatrix P).mulVec (unitVector i)) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => dualityDefect_nonneg_all a hUo hUb hUc hne _ _)
  have h := frobeniusNorm_sub_add_le_of_dualityDefect_le a hUo hUb hUc hne
    (homogenizedMatrix P)
    (Real.sqrt_nonneg (2 ^ d * ∑ i, dualityDefect a (triadicCube d n) (unitVector i)
      ((homogenizedMatrix P).mulVec (unitVector i)))) fun p hp => by
      rw [Real.sq_sqrt hZ0]
      exact quadratic_le_two_pow_sum
        (f := fun x => dualityDefect a (triadicCube d n) x ((homogenizedMatrix P).mulVec x))
        (fun x => dualityDefect_nonneg_all a hUo hUb hUc hne _ _)
        (fun x y => dualityDefect_mulVec_parallelogram a hUo hUb hUc hne
          (homogenizedMatrix P) x y)
        (fun t x => by
          simp only [Matrix.mulVec_smul]
          exact dualityDefect_smul_smul a hUo hUb hUc hne t x _)
        (euclideanSq_le_one_of_mem_originBall hp)
  rw [hsum] at h
  exact h

/-- **Step 3 of the proof of Theorem 2.4** (AKM 4806-4815): there are `α ∈ (0, ½]` and
`c₀, c₁ > 0` such that, for every law satisfying (0.10)-(0.11) and `m ≤ n`,
`|a(□_n) - ā| + |a*(□_n) - ā| ≤ c₀ 3^{-mα/2} + O₁(c₁ 3^{mα/2} 3^{-d(n-m)})`. From (2.64) at
`eᵢ/2`, `Σᵢ J(□_n, eᵢ/2, ā eᵢ/2) ≤ d A + Σᵢ (J(□_n, eᵢ/2, ā eᵢ/2) - A)₊` with
`A = 2 (C + 1) 3^{-mα}`, and (2.65) with `a = 2^d · 4 d A`. -/
theorem estimate_step_3 (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α c₀ c₁ : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < c₁ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ m n : ℕ, m ≤ n →
        OsBound P (fun a =>
          frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
            c₀ * (3 : ℝ) ^ (-((m : ℝ) * α / 2))) 1
          (c₁ * (3 : ℝ) ^ ((m : ℝ) * α / 2) / (3 : ℝ) ^ ((n - m) * d)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨α, C₂, hα, hα2, hC₂, h64⟩ := estimate_2_64 hd hΛ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set L : ℝ := 3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) with hL
  have hL0 : 0 < L :=
    mul_pos (mul_pos (by norm_num) (pow_pos hd0 2)) (Real.sqrt_pos.mpr (by linarith))
  set B : ℝ := 2 ^ d * 4 with hB
  have hB0 : 0 < B := mul_pos (pow_pos two_pos d) (by norm_num)
  set A₀ : ℝ := 2 * (C₂ + 1) with hA₀
  have hA₀0 : 0 < A₀ := mul_pos two_pos (by linarith)
  set κ : ℝ := Real.sqrt (B * d * A₀) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr (mul_pos (mul_pos hB0 hd0) hA₀0)
  set K : ℝ := cubeDefectBound d Λ
  have hK0 : 0 < K := cubeDefectBound_pos d Λ
  have hcoef : 0 < L * B / (2 * κ) := div_pos (mul_pos hL0 hB0) (mul_pos two_pos hκ0)
  refine ⟨α, L * κ, L * B / (2 * κ) * d * (2 * 3 ^ d * K), hα, hα2, mul_pos hL0 hκ0,
    mul_pos (mul_pos hcoef hd0) (mul_pos (mul_pos two_pos (pow_pos (by norm_num) d)) hK0),
    fun P hP m n hmn => ?_⟩
  have := hP.1
  have hΛ0 := zero_le_of_lawHypotheses hP
  set t : ℝ := (3 : ℝ) ^ (-((m : ℝ) * α / 2)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have htt : t * t = (3 : ℝ) ^ (-((m : ℝ) * α)) := by
    rw [ht, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have htinv : t⁻¹ = (3 : ℝ) ^ ((m : ℝ) * α / 2) := by
    rw [ht, Real.rpow_neg (by norm_num), inv_inv]
  set A : ℝ := A₀ * (t * t) with hA
  have hA0 : 0 < A := mul_pos hA₀0 (mul_pos ht0 ht0)
  set θ : ℝ := 2 * 3 ^ d * K / 3 ^ ((n - m) * d) with hθ
  -- the positive parts `(J(□_n, eᵢ/2, ā eᵢ/2) - A)₊`
  have hY : ∀ i : Fin d,
      OsBound P (fun a => max (halfBasisDefect P n i a - A) 0) 1 θ := fun i => by
    have h := h64 P hP _ (propIter_half_unitVector_mem i) m n hmn
    have hle : 2 * (C₂ * (3 : ℝ) ^ (-((m : ℝ) * α))) ≤ A := by
      rw [hA, hA₀, htt]
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-((m : ℝ) * α))
      nlinarith
    have h' : OsBound P (fun a => halfBasisDefect P n i a - A) 1 θ :=
      h.of_le ((measurable_dualityDefect (volume_triadicCube_ne_zero d n)
        (volume_triadicCube_ne_top d n) hΛ0 _ _).sub_const _) fun a => by
          unfold halfBasisDefect
          linarith
    exact h'.max_zero_of
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.pos_of_neZero d⟩, Finset.mem_univ _⟩
  have hsumY := osBound_finset_sum Finset.univ hne le_rfl fun i _ => hY i
  have hc : 0 < L * B / (2 * κ) * t⁻¹ := mul_pos hcoef (inv_pos.mpr ht0)
  have hb := hsumY.const_mul hc
  -- the pathwise inequality
  have hpt : ∀ a : CoefficientField d Λ,
      frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
          frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
          L * κ * t ≤
        L * B / (2 * κ) * t⁻¹ * ∑ i ∈ Finset.univ, max (halfBasisDefect P n i a - A) 0 :=
    fun a => by
    set b : ℝ := ∑ i ∈ Finset.univ, max (halfBasisDefect P n i a - A) 0 with hbdef
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => le_max_right _ _
    have hF := frobeniusNorm_le_sqrt_halfBasisDefect P n a
    have hS : 2 ^ d * 4 * ∑ i, halfBasisDefect P n i a ≤ B * d * A + B * b := by
      have h1 : ∑ i, halfBasisDefect P n i a ≤
          ∑ i : Fin d, (A + max (halfBasisDefect P n i a - A) 0) :=
        Finset.sum_le_sum fun i _ => by
          have := le_max_left (halfBasisDefect P n i a - A) 0
          linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hB0.le
      rw [hB] at h2 ⊢
      rw [← hbdef] at h2
      nlinarith
    have hsq : Real.sqrt (B * d * A) = κ * t := by
      have e0 : B * d * A = (B * d * A₀) * (t * t) := by rw [hA]; ring
      rw [e0, Real.sqrt_mul (mul_pos (mul_pos hB0 hd0) hA₀0).le, Real.sqrt_mul_self ht0.le, hκ]
    have h65 := sqrt_add_le_sqrt_add_div (mul_pos (mul_pos hB0 hd0) hA0)
      (mul_nonneg hB0.le hb0)
    rw [hsq] at h65
    have h3 : Real.sqrt (2 ^ d * 4 * ∑ i, halfBasisDefect P n i a) ≤
        κ * t + B * b / (2 * (κ * t)) :=
      (Real.sqrt_le_sqrt hS).trans h65
    have h4 := mul_le_mul_of_nonneg_left h3 hL0.le
    have e : L * (κ * t + B * b / (2 * (κ * t))) =
        L * κ * t + L * B / (2 * κ) * t⁻¹ * b := by
      ring
    rw [← hL] at hF
    linarith
  have hmeas : Measurable fun a : CoefficientField d Λ =>
      frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
        frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
        L * κ * t :=
    ((measurable_frobeniusNorm_coarseMatrix_sub hΛ0 (volume_triadicCube_ne_top d n) _).add
      (measurable_frobeniusNorm_coarseDualMatrix_sub hΛ0 (volume_triadicCube_ne_zero d n)
        (volume_triadicCube_ne_top d n) _)).sub_const _
  have hscale : L * B / (2 * κ) * t⁻¹ * ∑ _i ∈ (Finset.univ : Finset (Fin d)), θ =
      L * B / (2 * κ) * d * (2 * 3 ^ d * K) * (3 : ℝ) ^ ((m : ℝ) * α / 2) /
        (3 : ℝ) ^ ((n - m) * d) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htinv, hθ]
    ring
  rw [hscale] at hb
  exact hb.of_le hmeas fun a => hpt a

/-! ## Step 4 and Theorem 2.4 -/

/-- **Theorem 2.4 by the printed proof** (AKM 4795-4819), with the statement of `theorem_2_4`:
Steps 1-3 (`estimate_step_3`), then, for `s ∈ (0, d)`, `m` the closest integer to
`(d - s) n / (d + α/2)` and `α` shrunk to `α / (2d + α)` (AKM 4817-4819). -/
theorem theorem_2_4_printed (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        OsBound P (fun a =>
          frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s))) := by
  obtain ⟨α, c₀, c₁, hα, hα2, hc₀, hc₁, h3⟩ := estimate_step_3 hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2dα : 0 < 2 * (d : ℝ) + α := by linarith
  refine ⟨α / (2 * d + α), div_pos hα h2dα, ?_, fun s hs hsd => ?_⟩
  · rw [div_le_iff₀ h2dα]
    linarith
  have hpos : 0 < (d : ℝ) + α / 2 := by linarith
  set C : ℝ := max (c₀ * (3 : ℝ) ^ (α / 4)) (c₁ * (3 : ℝ) ^ (((d : ℝ) + α / 2) / 2))
  have hC₀ : c₀ * (3 : ℝ) ^ (α / 4) ≤ C := le_max_left _ _
  have hC₁ : c₁ * (3 : ℝ) ^ (((d : ℝ) + α / 2) / 2) ≤ C := le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) _)) hC₀
  refine ⟨C, hC0, fun P hP n => ?_⟩
  -- the closest integer `m` to `x = (d - s) n / (d + α/2)`
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x : ℝ := (n : ℝ) * ((d : ℝ) - s) / ((d : ℝ) + α / 2) with hxdef
  have hx : x * ((d : ℝ) + α / 2) = (n : ℝ) * ((d : ℝ) - s) := by
    rw [hxdef, div_mul_cancel₀ _ hpos.ne']
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hn0 (by linarith)) hpos.le
  have hxn : x ≤ n := by
    rw [hxdef, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ s + α / 2)]
  have hr := abs_le.mp (abs_sub_round x)
  have hr0 : 0 ≤ round x := by
    have h1 : (-1 : ℝ) < (round x : ℝ) := by linarith [hr.2]
    have h2 : (-1 : ℤ) < round x := by exact_mod_cast h1
    omega
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = (round x).toNat := ⟨_, rfl⟩
  have hmz : (m : ℤ) = round x := by rw [hmdef]; exact Int.toNat_of_nonneg hr0
  have hmx : (m : ℝ) = (round x : ℝ) := by
    rw [← hmz, Int.cast_natCast]
  have hm_lo : x - 1 / 2 ≤ m := by rw [hmx]; linarith [hr.2]
  have hm_hi : (m : ℝ) ≤ x + 1 / 2 := by rw [hmx]; linarith [hr.1]
  have hmn : m ≤ n := by
    have h1 : (m : ℝ) < n + 1 := by linarith
    have h2 : m < n + 1 := by exact_mod_cast h1
    omega
  have hb := h3 P hP m n hmn
  -- the exponents
  have hα' : (n : ℝ) * (α / (2 * d + α)) * ((d : ℝ) - s) = x * α / 2 := by
    have e : (d : ℝ) + α / 2 = (2 * d + α) / 2 := by ring
    rw [hxdef, e, div_div_eq_mul_div]
    ring
  have h1 : c₀ * (3 : ℝ) ^ (-((m : ℝ) * α / 2)) ≤
      C * (3 : ℝ) ^ (-((n : ℝ) * (α / (2 * d + α)) * ((d : ℝ) - s))) := by
    rw [hα']
    have e : (3 : ℝ) ^ (-((m : ℝ) * α / 2)) ≤ (3 : ℝ) ^ (α / 4) * (3 : ℝ) ^ (-(x * α / 2)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith [mul_le_mul_of_nonneg_right hm_lo hα.le]
    have h3p : 0 ≤ (3 : ℝ) ^ (-(x * α / 2)) := Real.rpow_nonneg (by norm_num) _
    calc c₀ * (3 : ℝ) ^ (-((m : ℝ) * α / 2))
        ≤ c₀ * ((3 : ℝ) ^ (α / 4) * (3 : ℝ) ^ (-(x * α / 2))) :=
          mul_le_mul_of_nonneg_left e hc₀.le
      _ = c₀ * (3 : ℝ) ^ (α / 4) * (3 : ℝ) ^ (-(x * α / 2)) := by ring
      _ ≤ C * (3 : ℝ) ^ (-(x * α / 2)) := mul_le_mul_of_nonneg_right hC₀ h3p
  have h2 : c₁ * (3 : ℝ) ^ ((m : ℝ) * α / 2) / (3 : ℝ) ^ ((n - m) * d) ≤
      C * (3 : ℝ) ^ (-((n : ℝ) * s)) := by
    have e1 : (3 : ℝ) ^ ((n - m) * d) = (3 : ℝ) ^ (((n : ℝ) - m) * d) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hmn]
    rw [e1, mul_div_assoc, ← Real.rpow_sub (by norm_num)]
    have e : (3 : ℝ) ^ ((m : ℝ) * α / 2 - ((n : ℝ) - m) * d) ≤
        (3 : ℝ) ^ (((d : ℝ) + α / 2) / 2) * (3 : ℝ) ^ (-((n : ℝ) * s)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith [mul_le_mul_of_nonneg_right hm_hi hpos.le]
    have h3p : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * s)) := Real.rpow_nonneg (by norm_num) _
    calc c₁ * (3 : ℝ) ^ ((m : ℝ) * α / 2 - ((n : ℝ) - m) * d)
        ≤ c₁ * ((3 : ℝ) ^ (((d : ℝ) + α / 2) / 2) * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
          mul_le_mul_of_nonneg_left e hc₁.le
      _ = c₁ * (3 : ℝ) ^ (((d : ℝ) + α / 2) / 2) * (3 : ℝ) ^ (-((n : ℝ) * s)) := by ring
      _ ≤ C * (3 : ℝ) ^ (-((n : ℝ) * s)) := mul_le_mul_of_nonneg_right hC₁ h3p
  have : NeZero d := ⟨by omega⟩
  have hΛ0 := zero_le_of_lawHypotheses hP
  refine (hb.mono_scale h2).of_le ?_ fun a => ?_
  · exact ((measurable_frobeniusNorm_coarseMatrix_sub hΛ0
      (volume_triadicCube_ne_top d n) _).add
      (measurable_frobeniusNorm_coarseDualMatrix_sub hΛ0 (volume_triadicCube_ne_zero d n)
        (volume_triadicCube_ne_top d n) _)).sub_const _
  · linarith

end QSH
