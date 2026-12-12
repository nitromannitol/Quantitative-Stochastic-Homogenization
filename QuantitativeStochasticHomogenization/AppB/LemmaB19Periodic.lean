import QuantitativeStochasticHomogenization.AppB.LemmaB19Orthants
import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicDualNorm

/-!
# Lemma B.19, steps P3-P4: the periodic solution and its `H²` estimate

Armstrong–Kuusi–Mourrat, Appendix B, proof of Lemma B.19 (AKM 28610-28630). On the periodic cell
`□̃ = (-1, 1)^d` let `w̃` be the `□̃`-periodic mean-zero solution of `-Δw̃ = f̃`; then
`w̃ ∈ H²_per(□̃)` and `∫_□̃ |∇²w̃|² ⩽ ∫_□̃ f̃²`.

Filled gap (AKM 28620-28630, the printed testing of `-Δ∂_j w̃ = ∂_j f̃` with `∂_j w̃` presupposes
`∂_j w̃ ∈ H¹`): the testing identity is written in Fourier coefficients on the cell, which also
gives the existence of `w̃` (P3). With `ξ_k = π k` (the frequencies of the cell of side `2`,
`cellFreq 2`) and `F(k)` the coefficients of `f̃` (`F(0) = 0` since `∫ f̃ = 0`), the
coefficients of `w̃`, `∂_l w̃`, `∂_j ∂_l w̃` are

  `ŵ(k) = F(k) / |ξ_k|²`,  `(i ξ_l) ŵ(k)`,  `(i ξ_j)(i ξ_l) ŵ(k)`;

they are square summable with Hermitian symmetry, so they are the coefficients of real `L²(□̃)`
functions (`exists_real_memLp_cellCoeff_eq`), and the multiplier relations give
`w̃ ∈ H²(□̃)` (`H1_of_cellCoeff_multiplier`, twice). Parseval (`hasSum_average_mul`) gives
`∑_{l,j} ∫_□̃ |∂_j ∂_l w̃|² = ∑_k |ξ_k|⁴ |ŵ(k)|² = ∑_k |F(k)|² = ∫_□̃ f̃²`, the summed testing
identity `∑_j ∫ |∇∂_j w̃|² = ∫ f̃ (-Δ w̃)` in coefficients. With `∫_□̃ f̃² = 2^d ∫_□ f²` this is
`periodicSolution_exists`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace QSH.LemmaB19

variable {d : ℕ}

/-- `|ξ_k|²` for the cell of side `2`. -/
def cellSq (k : Fin d → ℤ) : ℝ := ∑ l, cellFreq 2 k l ^ 2

private theorem cellSq_nonneg (k : Fin d → ℤ) : 0 ≤ cellSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `|ξ_k|² ≥ 1` for `k ≠ 0`. -/
theorem one_le_cellSq {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ cellSq k := by
  unfold cellSq
  rw [sum_cellFreq_sq]
  have h1 := one_le_sum_sq_int hk
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 / 2 ^ 2 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.pi_gt_three]
  nlinarith

private theorem cellSq_neg (k : Fin d → ℤ) : cellSq (-k) = cellSq k := by
  unfold cellSq
  simp only [cellFreq_neg, neg_sq]

private theorem sq_cellFreq_le_cellSq (k : Fin d → ℤ) (l : Fin d) : cellFreq 2 k l ^ 2 ≤ cellSq k :=
  Finset.single_le_sum (f := fun l => cellFreq 2 k l ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ l)

/-- The coefficients `ŵ(k) = c(k) / |ξ_k|²` (zero at `k = 0`). -/
def solCoeff (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ := c k / (cellSq k : ℂ)

/-- The coefficients `(i ξ_l) ŵ(k)` of `∂_l w̃`. -/
def gradSolCoeff (c : (Fin d → ℤ) → ℂ) (l : Fin d) (k : Fin d → ℤ) : ℂ :=
  Complex.I * (cellFreq 2 k l : ℂ) * solCoeff c k

/-- The coefficients `(i ξ_j)(i ξ_l) ŵ(k)` of `∂_j ∂_l w̃`. -/
private def hessSolCoeff (c : (Fin d → ℤ) → ℂ) (l j : Fin d) (k : Fin d → ℤ) : ℂ :=
  Complex.I * (cellFreq 2 k j : ℂ) * gradSolCoeff c l k

section Bounds

variable {c : (Fin d → ℤ) → ℂ}

private theorem sq_cellSq_mul_normSq_solCoeff (hc0 : c 0 = 0) (k : Fin d → ℤ) :
    cellSq k ^ 2 * ‖solCoeff c k‖ ^ 2 = ‖c k‖ ^ 2 := by
  by_cases hk : k = 0
  · subst hk
    simp [solCoeff, hc0]
  · have hS := one_le_cellSq hk
    rw [solCoeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cellSq_nonneg k),
      div_pow]
    field_simp

private theorem normSq_solCoeff_facts (hc0 : c 0 = 0) (k : Fin d → ℤ) :
    ‖solCoeff c k‖ ^ 2 ≤ ‖c k‖ ^ 2 ∧ cellSq k * ‖solCoeff c k‖ ^ 2 ≤ ‖c k‖ ^ 2 := by
  have e := sq_cellSq_mul_normSq_solCoeff hc0 k
  have ha : 0 ≤ ‖solCoeff c k‖ ^ 2 := sq_nonneg _
  by_cases hk : k = 0
  · subst hk
    simp [solCoeff, hc0]
  · have hS := one_le_cellSq hk
    have hS2 : 1 ≤ cellSq k ^ 2 := one_le_pow₀ hS
    have hS3 : cellSq k ≤ cellSq k ^ 2 := by nlinarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hS2 ha]
    · nlinarith [mul_le_mul_of_nonneg_right hS3 ha]

private theorem normSq_gradSolCoeff (l : Fin d) (k : Fin d → ℤ) :
    ‖gradSolCoeff c l k‖ ^ 2 = cellFreq 2 k l ^ 2 * ‖solCoeff c k‖ ^ 2 := by
  rw [gradSolCoeff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

private theorem normSq_hessSolCoeff (l j : Fin d) (k : Fin d → ℤ) :
    ‖hessSolCoeff c l j k‖ ^ 2 =
      cellFreq 2 k j ^ 2 * (cellFreq 2 k l ^ 2 * ‖solCoeff c k‖ ^ 2) := by
  rw [hessSolCoeff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, normSq_gradSolCoeff]

private theorem summable_solCoeff (hc0 : c 0 = 0) (hc : Summable fun k => ‖c k‖ ^ 2) :
    Summable fun k => ‖solCoeff c k‖ ^ 2 :=
  hc.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => (normSq_solCoeff_facts hc0 k).1

private theorem summable_gradSolCoeff (hc0 : c 0 = 0) (hc : Summable fun k => ‖c k‖ ^ 2)
    (l : Fin d) :
    Summable fun k => ‖gradSolCoeff c l k‖ ^ 2 :=
  hc.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
    rw [normSq_gradSolCoeff]
    exact (mul_le_mul_of_nonneg_right (sq_cellFreq_le_cellSq k l) (sq_nonneg _)).trans
      (normSq_solCoeff_facts hc0 k).2

private theorem summable_hessSolCoeff (hc0 : c 0 = 0) (hc : Summable fun k => ‖c k‖ ^ 2)
    (l j : Fin d) :
    Summable fun k => ‖hessSolCoeff c l j k‖ ^ 2 :=
  hc.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
    rw [normSq_hessSolCoeff, ← sq_cellSq_mul_normSq_solCoeff hc0 k, ← mul_assoc,
      pow_two (cellSq k)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (sq_cellFreq_le_cellSq k j)
      (sq_cellFreq_le_cellSq k l) (sq_nonneg _) (cellSq_nonneg k)) (sq_nonneg _)

/-- `∑_{l,j} |ξ_j ξ_l ŵ(k)|² = |c(k)|²`. -/
private theorem sum_normSq_hessSolCoeff (hc0 : c 0 = 0) (k : Fin d → ℤ) :
    ∑ l, ∑ j, ‖hessSolCoeff c l j k‖ ^ 2 = ‖c k‖ ^ 2 := by
  simp only [normSq_hessSolCoeff]
  rw [← sq_cellSq_mul_normSq_solCoeff hc0 k, cellSq, pow_two (∑ l, _), Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem solCoeff_neg (hsym : ∀ k, c (-k) = conj (c k)) (k : Fin d → ℤ) :
    solCoeff c (-k) = conj (solCoeff c k) := by
  rw [solCoeff, solCoeff, hsym, cellSq_neg, map_div₀, Complex.conj_ofReal]

private theorem gradSolCoeff_neg (hsym : ∀ k, c (-k) = conj (c k)) (l : Fin d) (k : Fin d → ℤ) :
    gradSolCoeff c l (-k) = conj (gradSolCoeff c l k) := by
  rw [gradSolCoeff, gradSolCoeff, solCoeff_neg hsym, cellFreq_neg, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private theorem hessSolCoeff_neg (hsym : ∀ k, c (-k) = conj (c k)) (l j : Fin d) (k : Fin d → ℤ) :
    hessSolCoeff c l j (-k) = conj (hessSolCoeff c l j k) := by
  rw [hessSolCoeff, hessSolCoeff, gradSolCoeff_neg hsym, cellFreq_neg, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

end Bounds

/-- The Lebesgue measure on `□` is finite. -/
instance isFiniteMeasure_restrict_unitCube : IsFiniteMeasure (volume.restrict (unitCube d)) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (volume_cube_zero_lt_top (d := d) 2).ne
    (measure_mono fun y hy => mem_reflCell.2 fun i => by
      have := (mem_unitCube.1 hy) i
      rw [abs_lt]
      constructor <;> linarith))

/-- The even reflection `f̃` of `f`. -/
abbrev evenRefl (f : Vec d → ℝ) : Vec d → ℝ := parityRefl (fun _ => false) f

/-- `□ ⊆ □̃`. -/
theorem unitCube_subset_reflCell : unitCube d ⊆ reflCell d := fun y hy =>
  mem_reflCell.2 fun i => by
    have := (mem_unitCube.1 hy) i
    rw [abs_lt]
    constructor <;> linarith

/-- `|□̃| = 2^d`. -/
theorem measureReal_restrict_reflCell :
    (volume.restrict (reflCell d)).real Set.univ = 2 ^ d := by
  rw [measureReal_restrict_apply_univ]
  exact volume_real_cube_zero (by norm_num)

/-- `⨍_□̃ g = 2^{-d} ∫_□̃ g`. -/
theorem average_reflCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Vec d → E) :
    ⨍ x in reflCell d, g x = ((2 : ℝ) ^ d)⁻¹ • ∫ x in reflCell d, g x := by
  rw [average_eq, measureReal_restrict_reflCell]

/-- The coefficients of `f̃` of a mean-zero `f`: square summable, Hermitian, zero at `k = 0`. -/
theorem evenRefl_coeff_facts {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (unitCube d)))
    (h0 : ∫ y in unitCube d, f y = 0) :
    MemLp (fun x => (evenRefl f x : ℂ)) 2 (volume.restrict (reflCell d)) ∧
      cellCoeff 2 (fun x => (evenRefl f x : ℂ)) 0 = 0 ∧
      Summable (fun k => ‖cellCoeff 2 (fun x => (evenRefl f x : ℂ)) k‖ ^ 2) ∧
      ∀ k, cellCoeff 2 (fun x => (evenRefl f x : ℂ)) (-k) =
        conj (cellCoeff 2 (fun x => (evenRefl f x : ℂ)) k) := by
  have hm : MemLp (fun x => (evenRefl f x : ℂ)) 2 (volume.restrict (reflCell d)) :=
    (memLp_parityRefl _ hf).ofReal
  refine ⟨hm, ?_, summable_sq_norm_cellCoeff (by norm_num) hm, fun k => ?_⟩
  · rw [cellCoeff_ofReal_zero, average_reflCell, integral_cell_parityRefl_even
      (hf.integrable one_le_two), h0, mul_zero, smul_zero, Complex.ofReal_zero]
  · have h := cellCoeff_conj (R := 2) (fun x => (evenRefl f x : ℂ)) k
    simp only [Complex.conj_ofReal] at h
    rw [h, Complex.conj_conj]

/-- **The periodic solution (P3-P4).** For `f ∈ L²(□)` with `∫_□ f = 0` there are real
functions `w̃`, `v_l = ∂_l w̃`, `h_{l j} = ∂_j ∂_l w̃` with `w̃ ∈ H²(□̃)`,
`∫_□ ∑_{l,j} h_{lj}² ⩽ ∫_□̃ ∑_{l,j} h_{lj}² = ∫_□̃ f̃² = 2^d ∫_□ f²`, and the coefficients of
`v_l` are `(i ξ_l) F(k) / |ξ_k|²` with `F` the coefficients of `f̃`. -/
theorem periodicSolution_exists {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (unitCube d)))
    (h0 : ∫ y in unitCube d, f y = 0) :
    ∃ (w : Vec d → ℝ) (v : Vec d → Vec d) (h : Fin d → Vec d → Vec d),
      IsW2p (reflCell d) 2 w v h ∧
      (∫ x in unitCube d, ∑ l, ∑ j, h l x j ^ 2) ≤ 2 ^ d * ∫ y in unitCube d, f y ^ 2 ∧
      ∀ l k, cellCoeff 2 (fun x => (v x l : ℂ)) k =
        gradSolCoeff (cellCoeff 2 fun x => (evenRefl f x : ℂ)) l k := by
  obtain ⟨hm, hc0, hc, hsym⟩ := evenRefl_coeff_facts hf h0
  set c := cellCoeff 2 fun x => (evenRefl f x : ℂ) with hcdef
  have h2 : (0 : ℝ) < 2 := by norm_num
  obtain ⟨w, hw, hwc⟩ := exists_real_memLp_cellCoeff_eq h2 (solCoeff c)
    (summable_solCoeff hc0 hc) (solCoeff_neg hsym)
  choose v hv hvc using fun l => exists_real_memLp_cellCoeff_eq h2 (gradSolCoeff c l)
    (summable_gradSolCoeff hc0 hc l) (gradSolCoeff_neg hsym l)
  choose h hh hhc using fun l j => exists_real_memLp_cellCoeff_eq h2 (hessSolCoeff c l j)
    (summable_hessSolCoeff hc0 hc l j) (hessSolCoeff_neg hsym l j)
  have hW1 : IsW1p (reflCell d) 2 w (fun x l => v l x) :=
    H1_of_cellCoeff_multiplier h2 hw hv fun l k => by
      rw [hvc, hwc, gradSolCoeff, two_pi_I_div_eq]
  have hW2 : ∀ l, IsW1p (reflCell d) 2 (fun x => v l x) (fun x j => h l j x) := fun l =>
    H1_of_cellCoeff_multiplier h2 (hv l) (hh l) fun j k => by
      rw [hhc, hvc, hessSolCoeff, two_pi_I_div_eq]
  refine ⟨w, fun x l => v l x, fun l x j => h l j x, ⟨hW1, hW2⟩, ?_, fun l k => hvc l k⟩
  -- Parseval for the second derivatives and for `f̃`
  have hP : ∀ l j, HasSum (fun k => ‖hessSolCoeff c l j k‖ ^ 2)
      (⨍ x in reflCell d, h l j x * h l j x) := fun l j => by
    have hs := hasSum_average_mul (f := fun x => h l j x) (g := fun x => h l j x) h2
      (hh l j).ofReal (hh l j).ofReal
    simp only [hhc, conj_mul_self_eq] at hs
    exact Complex.hasSum_ofReal.1 hs
  have hPf : HasSum (fun k => ‖c k‖ ^ 2) (⨍ x in reflCell d, evenRefl f x * evenRefl f x) := by
    have hs := hasSum_average_mul h2 hm hm
    simp only [← hcdef, conj_mul_self_eq] at hs
    exact Complex.hasSum_ofReal.1 hs
  have hsum := hasSum_sum fun l (_ : l ∈ Finset.univ) =>
    hasSum_sum fun j (_ : j ∈ Finset.univ) => hP l j
  simp only [sum_normSq_hessSolCoeff hc0] at hsum
  have heq := hsum.unique hPf
  have hint : ∀ l j, Integrable (fun x => h l j x ^ 2) (volume.restrict (reflCell d)) :=
    fun l j => (hh l j).integrable_sq
  have hcell : ∫ x in reflCell d, ∑ l, ∑ j, h l j x ^ 2 = 2 ^ d * ∫ y in unitCube d, f y ^ 2 := by
    have e1 : ∫ x in reflCell d, ∑ l, ∑ j, h l j x ^ 2 =
        2 ^ d * ∑ l, ∑ j, ⨍ x in reflCell d, h l j x * h l j x := by
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => hint l j]
      simp only [integral_finsetSum _ fun j _ => hint _ j, Finset.mul_sum, average_reflCell,
        smul_eq_mul, ← sq]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e1, heq, average_reflCell, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    rw [integral_cell_parityRefl_mul (fun _ => false) hf hf]
    simp only [sq]
  rw [← hcell]
  refine setIntegral_mono_set (integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun j _ => hint l j)
    (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Filter.Eventually.of_forall unitCube_subset_reflCell)

end QSH.LemmaB19
