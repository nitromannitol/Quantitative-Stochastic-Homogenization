import QuantitativeStochasticHomogenization.AppB.LemmaB19FaceIBP

/-!
# Lemma B.19, step P5: Fourier coefficients of reflected functions

The coefficients on the cell `□̃ = (-1, 1)^d` of a reflection with parities `p` of a function
`g ∈ L²(□)`, `□ = (0, 1)^d`, are integrals over `□` against products of cosines (even
coordinates) and sines (odd coordinates) (`cellCoeff_parityRefl`):

  `ĝ̃(k) = ∫_□ g(y) ∏_i t_i(y_i)`, `t_i(s) = cos(π k_i s)` or `-i sin(π k_i s)`.

This is the sum over the `2^d` copies `σ_ε □` of the characters
`∑_ε (sign) e^{-iπ k·σ_ε y} = ∏_i (e^{-iπ k_i y_i} ± e^{iπ k_i y_i})` (`sum_flip_cellExp`).
Changing variables by `σ_ε` changes the frequency `k` into `σ_ε k` (`cellCoeff_comp_flip`).
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace QSH.LemmaB19

variable {d : ℕ}

/-- The factor `cos(π n t)` (`b = false`) or `-i sin(π n t)` (`b = true`). -/
def trigFactor (b : Bool) (n : ℤ) (t : ℝ) : ℂ :=
  if b then -Complex.I * (Real.sin (Real.pi * n * t) : ℂ) else (Real.cos (Real.pi * n * t) : ℂ)

private theorem cellExp_two_eq_prod (k : Fin d → ℤ) (x : Vec d) :
    cellExp 2 k x = ∏ i, Complex.exp (-(Real.pi * Complex.I) * (((k i : ℝ) * x i : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum]
  unfold cellExp
  congr 1
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_bool_factor (b : Bool) (n : ℤ) (t : ℝ) :
    (((if b = true ∧ false = true then -1 else 1 : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I) *
          (((n : ℝ) * ((if false = true then -1 else 1) * t) : ℝ) : ℂ)) +
      ((if b = true ∧ true = true then -1 else 1 : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I) *
          (((n : ℝ) * ((if true = true then -1 else 1) * t) : ℝ) : ℂ))) =
      2 * trigFactor b n t := by
  set θ : ℂ := ((Real.pi * n * t : ℝ) : ℂ) with hθ
  have e1 : -(Real.pi * Complex.I) * (((n : ℝ) * ((if false = true then -1 else 1) * t) : ℝ) : ℂ) =
      -θ * Complex.I := by
    rw [hθ]
    simp only [Bool.false_eq_true, ite_false]
    push_cast
    ring
  have e2 : -(Real.pi * Complex.I) * (((n : ℝ) * ((if true = true then -1 else 1) * t) : ℝ) : ℂ) =
      θ * Complex.I := by
    rw [hθ]
    simp only [ite_true]
    push_cast
    ring
  rw [e1, e2, show ((if b = true ∧ false = true then -1 else 1 : ℝ)) = 1 by simp,
    show ((if b = true ∧ true = true then -1 else 1 : ℝ)) = if b = true then -1 else 1 by simp]
  unfold trigFactor
  cases b
  · simp only [Bool.false_eq_true, ite_false, Complex.ofReal_one, one_mul, Complex.ofReal_cos,
      ← hθ, Complex.cos]
    ring
  · simp only [ite_true, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul,
      Complex.ofReal_sin, ← hθ, Complex.sin]
    linear_combination (Complex.exp (-θ * Complex.I) - Complex.exp (θ * Complex.I)) *
      Complex.I_sq

/-- **The sum of the characters over the reflected copies.** -/
private theorem sum_flip_cellExp (p : Fin d → Bool) (k : Fin d → ℤ) (y : Vec d) :
    ∑ ε : Fin d → Bool, (paritySign p ε : ℂ) * cellExp 2 k (flip ε y) =
      2 ^ d * ∏ i, trigFactor (p i) (k i) (y i) := by
  have e : ∀ ε : Fin d → Bool, (paritySign p ε : ℂ) * cellExp 2 k (flip ε y) =
      ∏ i, (((if p i = true ∧ ε i = true then -1 else 1 : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * Complex.I) *
          (((k i : ℝ) * ((if ε i = true then -1 else 1) * y i) : ℝ) : ℂ))) := by
    intro ε
    rw [paritySign, Complex.ofReal_prod, cellExp_two_eq_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun ε _ => e ε]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (((if p i = true ∧ b = true then -1 else 1 : ℝ) : ℂ) *
      Complex.exp (-(Real.pi * Complex.I) *
        (((k i : ℝ) * ((if b = true then -1 else 1) * y i) : ℝ) : ℂ))))]
  rw [Finset.prod_congr rfl fun i _ => (Fintype.sum_bool _).trans
    ((add_comm _ _).trans (sum_bool_factor (p i) (k i) (y i))),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Coefficients of a reflection with parities.** -/
theorem cellCoeff_parityRefl (p : Fin d → Bool) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (unitCube d))) (k : Fin d → ℤ) :
    cellCoeff 2 (fun x => (parityRefl p g x : ℂ)) k =
      ∫ y in unitCube d, (g y : ℂ) * ∏ i, trigFactor (p i) (k i) (y i) := by
  have := isFiniteMeasure_restrict_cube_zero (d := d) 2
  have hGi : Integrable (fun x => (parityRefl p g x : ℂ)) (volume.restrict (reflCell d)) :=
    ((memLp_parityRefl p hg).integrable one_le_two).ofReal
  have hI := integrable_cellExp_mul hGi k
  rw [cellCoeff_eq, measureReal_restrict_reflCell, cellInt, integral_cell_eq_sum hI]
  have e : ∀ ε : Fin d → Bool,
      ∫ y in unitCube d, cellExp 2 k (flip ε y) * (parityRefl p g (flip ε y) : ℂ) =
        ∫ y in unitCube d, ((paritySign p ε : ℂ) * cellExp 2 k (flip ε y)) * (g y : ℂ) := by
    intro ε
    refine integral_congr_ae ?_
    filter_upwards [parityRefl_flip_ae p ε g] with y hy
    rw [hy]
    push_cast
    ring
  have hIε : ∀ ε : Fin d → Bool, Integrable
      (fun y => ((paritySign p ε : ℂ) * cellExp 2 k (flip ε y)) * (g y : ℂ))
      (volume.restrict (unitCube d)) := fun ε =>
    (integrable_cell_iff.1 hI ε).congr (by
      filter_upwards [parityRefl_flip_ae p ε g] with y hy
      rw [hy]
      push_cast
      ring)
  rw [Finset.sum_congr rfl fun ε _ => e ε, ← integral_finsetSum _ fun ε _ => hIε ε]
  simp only [← Finset.sum_mul, sum_flip_cellExp]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-! ## Reflected frequencies -/

/-- The reflected frequency `σ_ε k`. -/
def flipFreq (ε : Fin d → Bool) (k : Fin d → ℤ) : Fin d → ℤ := fun i => if ε i then -k i else k i

private theorem flipFreq_cast (ε : Fin d → Bool) (k : Fin d → ℤ) (i : Fin d) :
    ((flipFreq ε k i : ℤ) : ℝ) = flipSign ε i * k i := by
  unfold flipFreq flipSign
  split_ifs <;> push_cast <;> ring

/-- The frequencies of `σ_ε k` are those of `k` with the signs of `σ_ε`. -/
theorem cellFreq_flipFreq (ε : Fin d → Bool) (k : Fin d → ℤ) (l : Fin d) :
    cellFreq 2 (flipFreq ε k) l = flipSign ε l * cellFreq 2 k l := by
  unfold cellFreq
  rw [flipFreq_cast]
  ring

/-- `|ξ_{σ_ε k}|² = |ξ_k|²`. -/
theorem cellSq_flipFreq (ε : Fin d → Bool) (k : Fin d → ℤ) : cellSq (flipFreq ε k) = cellSq k := by
  unfold cellSq
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cellFreq_flipFreq]
  linear_combination (cellFreq 2 k l ^ 2) * flipSign_mul_self ε l

private theorem cellExp_flip (ε : Fin d → Bool) (k : Fin d → ℤ) (x : Vec d) :
    cellExp 2 (flipFreq ε k) (flip ε x) = cellExp 2 k x := by
  have h : (∑ i, ((flipFreq ε k i : ℤ) : ℝ) * flip ε x i) = ∑ i, (k i : ℝ) * x i :=
    Finset.sum_congr rfl fun i _ => by
      rw [flipFreq_cast, flip]
      linear_combination ((k i : ℝ) * x i) * flipSign_mul_self ε i
  unfold cellExp
  rw [h]

private theorem preimage_flip_reflCell (ε : Fin d → Bool) : flip ε ⁻¹' reflCell d = reflCell d := by
  ext x
  simp only [Set.mem_preimage, mem_reflCell, abs_flip_apply]

/-- The reflection `σ_ε` preserves the Lebesgue measure on `□̃ = (-1, 1)^d`. -/
theorem measurePreserving_flip_reflCell (ε : Fin d → Bool) :
    MeasurePreserving (flip ε) (volume.restrict (reflCell d)) (volume.restrict (reflCell d)) := by
  have h := (measurePreserving_flip (d := d) ε).restrict_preimage_emb
    (measurableEmbedding_flip ε) (reflCell d)
  rwa [preimage_flip_reflCell] at h

/-- **Change of variables by `σ_ε` in the coefficients.** -/
theorem cellCoeff_comp_flip (ε : Fin d → Bool) (g : Vec d → ℂ) (k : Fin d → ℤ) :
    cellCoeff 2 (fun x => g (flip ε x)) k = cellCoeff 2 g (flipFreq ε k) := by
  rw [cellCoeff_eq, cellCoeff_eq]
  congr 1
  unfold cellInt
  rw [← (measurePreserving_flip_reflCell ε).integral_comp (measurableEmbedding_flip ε)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only
    rw [flip_flip, ← cellExp_flip ε k (flip ε x), flip_flip])

/-- The Fourier coefficients on `□̃` are linear under multiplication by a constant. -/
theorem cellCoeff_const_mul (c : ℂ) (g : Vec d → ℂ) (k : Fin d → ℤ) :
    cellCoeff 2 (fun x => c * g x) k = c * cellCoeff 2 g k := by
  rw [cellCoeff_eq, cellCoeff_eq, cellInt, cellInt, mul_smul_comm, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

end QSH.LemmaB19
