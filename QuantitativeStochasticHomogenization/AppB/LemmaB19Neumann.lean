import QuantitativeStochasticHomogenization.AppB.LemmaB19Coefficients

/-!
# Lemma B.19, step P5: the restriction of `w̃` solves the Neumann problem

Armstrong–Kuusi–Mourrat, Appendix B, proof of Lemma B.19 (AKM 28634-28646): "we check that the
restriction of `w̃` to `□` solves the Neumann problem (B.15). It only remains to check that the
boundary condition holds, and for this we argue by symmetry."

ROUTE DEVIATION (form, forced; qa-363): the printed normal-trace argument (AKM 28637-28646: the
trace `v ↦ ∂_ν v` is continuous `H²_per(□̃) → L²(∂□)`, `w̃` is approximated in `H²_per` by smooth
functions with the same symmetries, whose normal derivatives vanish) is replaced by the same
symmetry argument in the weak form of (B.15) of the approved statement (`∫_□ ∇w·∇φ = ∫_□ f φ` for
every `φ ∈ H¹(□)`), since the library has no `H²` normal trace on cubes: for `φ ∈ H¹(□)` the
even reflection `φ̃` is tested in the periodic equation, and the reflection symmetries of `w̃`
(`∂_l w̃` odd in `x_l`, even in the other coordinates) turn both sides into `2^d` times the
integrals over `□` (`neumann_weak_form_unitCube`).

* Filled gap (the coefficient formula of a periodic `H¹` function without compact support in the
  cell; `cellCoeff_weakGradient` covers functions vanishing near the boundary of the cell): the
  coefficients of the odd reflection `G_l` of `∂_l φ` are `(i ξ_l)` times those of `φ̃`
  (`cellCoeff_reflected_gradient`), by the integration by parts on `□` against
  `ψ = sin(π k_l y_l) ∏_{i ≠ l} cos(π k_i y_i)`, which vanishes on the two faces `y_l ∈ {0, 1}`
  (`integral_unitCube_mul_coordinateDerivative`).
* Filled gap (the `H¹_per` membership of `φ̃`): by the multiplier theorem this coefficient
  formula says that `φ̃ ∈ H¹(□̃)` with gradient `(G_l)_l` (`isW1p_evenRefl`).
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace QSH.LemmaB19

variable {d : ℕ}

/-! ## The test `ψ_{k,l}` -/

/-- The factors `sin(π k_l t)` (`i = l`) and `cos(π k_i t)` (`i ≠ l`). -/
private def faceTestFactor (k : Fin d → ℤ) (l i : Fin d) (t : ℝ) : ℝ :=
  if i = l then Real.sin (Real.pi * k i * t) else Real.cos (Real.pi * k i * t)

/-- `ψ_{k,l}(y) = sin(π k_l y_l) ∏_{i ≠ l} cos(π k_i y_i)`. -/
private def faceTest (k : Fin d → ℤ) (l : Fin d) : Vec d → ℝ := prodFun (faceTestFactor k l)

/-- `∏_i cos(π k_i y_i)`. -/
private def cosProd (k : Fin d → ℤ) (y : Vec d) : ℝ := ∏ i, Real.cos (Real.pi * k i * y i)

private theorem contDiff_faceTestFactor (k : Fin d → ℤ) (l i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (faceTestFactor k l i) := by
  unfold faceTestFactor
  by_cases h : i = l
  · simp only [h, ite_true]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · simp only [h, ite_false]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_faceTest (k : Fin d → ℤ) (l : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (faceTest k l) := by
  show ContDiff ℝ _ fun y : Vec d => ∏ i, faceTestFactor k l i (y i)
  exact contDiff_prod fun i _ => (contDiff_faceTestFactor k l i).comp (contDiff_apply ℝ ℝ i)

private theorem coordinateDerivative_faceTest (k : Fin d → ℤ) (l : Fin d) (y : Vec d) :
    coordinateDerivative l (faceTest k l) y = Real.pi * k l * cosProd k y := by
  rw [faceTest, coordinateDerivative_prodFun
    (fun i => (contDiff_faceTestFactor k l i).differentiable (by simp)), prodFun, cosProd]
  have e : ∀ i, Function.update (faceTestFactor k l) l (deriv (faceTestFactor k l l)) i (y i) =
      (if i = l then Real.pi * k l else 1) * Real.cos (Real.pi * k i * y i) := by
    intro i
    by_cases h : i = l
    · subst h
      rw [Function.update_self, ite_eq_left rfl]
      have hd : HasDerivAt (faceTestFactor k i i)
          (Real.cos (Real.pi * k i * y i) * (Real.pi * k i)) (y i) := by
        have := ((hasDerivAt_id (y i)).const_mul (Real.pi * k i)).sin
        simp only [id, mul_one] at this
        have hf : faceTestFactor k i i = fun t => Real.sin (Real.pi * k i * t) := by
          funext t
          simp [faceTestFactor]
        rw [hf]
        exact this
      rw [hd.deriv]
      ring
    · rw [Function.update_of_ne h, ite_eq_right h, one_mul, faceTestFactor, ite_eq_right h]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

private theorem abs_faceTest_le_abs_sin (k : Fin d → ℤ) (l : Fin d) (y : Vec d) :
    |faceTest k l y| ≤ |Real.sin (Real.pi * k l * y l)| := by
  have h := abs_prod_le_abs_of_abs_le_one (fun i => faceTestFactor k l i (y i)) l fun i hi => by
    simp only [faceTestFactor, ite_eq_right hi]
    exact Real.abs_cos_le_one _
  have e : faceTestFactor k l l (y l) = Real.sin (Real.pi * k l * y l) := by simp [faceTestFactor]
  rw [e] at h
  exact h

private theorem abs_sin_pi_mul_le_left (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    |Real.sin (Real.pi * n * t)| ≤ Real.pi * |(n : ℝ)| * t := by
  refine Real.abs_sin_le_abs.trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg ht]

private theorem abs_sin_pi_mul_le_right (n : ℤ) {t : ℝ} (ht : t ≤ 1) :
    |Real.sin (Real.pi * n * t)| ≤ Real.pi * |(n : ℝ)| * (1 - t) := by
  have e : Real.pi * n * t = n * Real.pi - Real.pi * n * (1 - t) := by ring
  rw [e, Real.sin_int_mul_pi_sub, abs_neg, abs_mul, abs_neg_one_zpow, one_mul]
  refine Real.abs_sin_le_abs.trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (show (0 : ℝ) ≤ 1 - t by linarith)]

private theorem abs_cosProd_le_one (k : Fin d → ℤ) (y : Vec d) : |cosProd k y| ≤ 1 := by
  rw [cosProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _

/-- `∫_□ ∂_l φ ψ_{k,l} = -π k_l ∫_□ φ ∏ cos(π k_i y_i)`. -/
private theorem integral_grad_mul_faceTest {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hφ : IsW1p (unitCube d) 2 φ Dφ) (k : Fin d → ℤ) (l : Fin d) :
    ∫ y in unitCube d, Dφ y l * faceTest k l y =
      -(Real.pi * k l * ∫ y in unitCube d, φ y * cosProd k y) := by
  have h := integral_unitCube_mul_coordinateDerivative hφ (contDiff_faceTest k l) l
    (L := Real.pi * |(k l : ℝ)|) (B := 1 + Real.pi * |(k l : ℝ)|)
    (fun y => (abs_faceTest_le_abs_sin k l y).trans ((Real.abs_sin_le_one _).trans
      (by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg (k l : ℝ))])))
    (fun y => by
      rw [coordinateDerivative_faceTest, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [abs_cosProd_le_one k y, abs_nonneg (cosProd k y),
        mul_nonneg Real.pi_pos.le (abs_nonneg (k l : ℝ))])
    (fun y hy => (abs_faceTest_le_abs_sin k l y).trans
      (abs_sin_pi_mul_le_left _ (mem_unitCube.1 hy l).1.le))
    (fun y hy => (abs_faceTest_le_abs_sin k l y).trans
      (abs_sin_pi_mul_le_right _ (mem_unitCube.1 hy l).2.le))
  simp only [coordinateDerivative_faceTest] at h
  have h2 : ∫ y in unitCube d, φ y * (Real.pi * k l * cosProd k y) =
      Real.pi * k l * ∫ y in unitCube d, φ y * cosProd k y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  linarith

/-! ## Coefficients of the reflections of `φ` and `∂_l φ` -/

private theorem prod_trigFactor_even (k : Fin d → ℤ) (y : Vec d) :
    ∏ i, trigFactor false (k i) (y i) = (cosProd k y : ℂ) := by
  simp only [trigFactor, Bool.false_eq_true, ite_false, cosProd, Complex.ofReal_prod]

private theorem prod_trigFactor_odd (k : Fin d → ℤ) (l : Fin d) (y : Vec d) :
    ∏ i, trigFactor (decide (i = l)) (k i) (y i) = -Complex.I * (faceTest k l y : ℂ) := by
  have e : ∀ i, trigFactor (decide (i = l)) (k i) (y i) =
      (if i = l then -Complex.I else 1) * ((faceTestFactor k l i (y i) : ℝ) : ℂ) := by
    intro i
    by_cases h : i = l <;> simp [trigFactor, faceTestFactor, h]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ← Complex.ofReal_prod]
  simp [faceTest, prodFun]

/-- The odd reflection in `x_l` of `∂_l φ`. -/
abbrev reflectedGrad (Dφ : Vec d → Vec d) (l : Fin d) : Vec d → ℝ :=
  parityRefl (fun i => decide (i = l)) fun y => Dφ y l

/-- **Filled gap: the coefficient formula** `Ĝ_l(k) = (i ξ_l) φ̃̂(k)`. -/
theorem cellCoeff_reflected_gradient {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hφ : IsW1p (unitCube d) 2 φ Dφ) (l : Fin d) (k : Fin d → ℤ) :
    cellCoeff 2 (fun x => (reflectedGrad Dφ l x : ℂ)) k =
      Complex.I * cellFreq 2 k l * cellCoeff 2 (fun x => (evenRefl φ x : ℂ)) k := by
  rw [cellCoeff_parityRefl _ (hφ.2.1.eval l) k, cellCoeff_parityRefl _ hφ.1 k]
  simp only [prod_trigFactor_odd, prod_trigFactor_even]
  have h := integral_grad_mul_faceTest hφ k l
  have e1 : ∫ y in unitCube d, (Dφ y l : ℂ) * (-Complex.I * (faceTest k l y : ℂ)) =
      -Complex.I * ((∫ y in unitCube d, Dφ y l * faceTest k l y : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by push_cast; ring)
  have e2 : ∫ y in unitCube d, (φ y : ℂ) * (cosProd k y : ℂ) =
      ((∫ y in unitCube d, φ y * cosProd k y : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by push_cast; ring)
  rw [e1, e2, h, cellFreq]
  push_cast
  ring

/-- **Filled gap: `φ̃ ∈ H¹_per`**: the even reflection of `φ ∈ H¹(□)` is in `H¹(□̃)` with
gradient the reflections `G_l` of `∂_l φ`. -/
theorem isW1p_evenRefl {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} (hφ : IsW1p (unitCube d) 2 φ Dφ) :
    IsW1p (reflCell d) 2 (evenRefl φ) (fun x l => reflectedGrad Dφ l x) :=
  H1_of_cellCoeff_multiplier (by norm_num) (memLp_parityRefl _ hφ.1)
    (fun l => memLp_parityRefl _ (hφ.2.1.eval l)) fun l k => by
      rw [cellCoeff_reflected_gradient hφ l k, two_pi_I_div_eq]

/-! ## The symmetries of `∂_l w̃` -/

private theorem evenRefl_flip (f : Vec d → ℝ) (ε : Fin d → Bool) (x : Vec d) :
    evenRefl f (flip ε x) = evenRefl f x := by
  simp only [evenRefl, parityRefl, Bool.false_eq_true, false_and, ite_false,
    Finset.prod_const_one, one_mul, abs_flip_apply]

private theorem cellCoeff_evenRefl_flipFreq (f : Vec d → ℝ) (ε : Fin d → Bool) (k : Fin d → ℤ) :
    cellCoeff 2 (fun x => (evenRefl f x : ℂ)) (flipFreq ε k) =
      cellCoeff 2 (fun x => (evenRefl f x : ℂ)) k := by
  rw [← cellCoeff_comp_flip ε (fun x => (evenRefl f x : ℂ))]
  simp only [evenRefl_flip]

private theorem gradSolCoeff_flipFreq {c : (Fin d → ℤ) → ℂ} (hc : ∀ ε k, c (flipFreq ε k) = c k)
    (ε : Fin d → Bool) (l : Fin d) (k : Fin d → ℤ) :
    gradSolCoeff c l (flipFreq ε k) = flipSign ε l * gradSolCoeff c l k := by
  rw [gradSolCoeff, gradSolCoeff, solCoeff, solCoeff, hc, cellSq_flipFreq, cellFreq_flipFreq]
  push_cast
  ring

/-- An `L²(□̃)` function whose coefficients satisfy `û(σ_ε k) = s û(k)` satisfies
`u ∘ σ_ε = s u` almost everywhere in `□`. -/
private theorem flip_ae_eq_of_cellCoeff {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (reflCell d)))
    (ε : Fin d → Bool) (s : ℝ)
    (hc : ∀ k, cellCoeff 2 (fun x => (u x : ℂ)) (flipFreq ε k) =
      s * cellCoeff 2 (fun x => (u x : ℂ)) k) :
    (fun y => u (flip ε y)) =ᵐ[volume.restrict (unitCube d)] fun y => s * u y := by
  have h1 : MemLp (fun x => (u (flip ε x) : ℂ)) 2 (volume.restrict (reflCell d)) :=
    (hu.comp_measurePreserving (measurePreserving_flip_reflCell ε)).ofReal
  have h2 : MemLp (fun x => ((s * u x : ℝ) : ℂ)) 2 (volume.restrict (reflCell d)) :=
    (hu.const_mul s).ofReal
  have hae := ae_eq_of_cellCoeff_eq (by norm_num) h1 h2 fun k => by
    rw [cellCoeff_comp_flip ε (fun x => (u x : ℂ)), hc]
    push_cast
    rw [cellCoeff_const_mul]
  have hQ := ae_restrict_of_ae_restrict_of_subset unitCube_subset_reflCell hae
  filter_upwards [hQ] with y hy
  exact Complex.ofReal_injective hy

private theorem paritySign_odd (l : Fin d) (ε : Fin d → Bool) :
    paritySign (fun i => decide (i = l)) ε = flipSign ε l := by
  rw [paritySign, Finset.prod_eq_single l]
  · simp [flipSign]
  · intro i _ hi
    simp [hi]
  · simp

private theorem solCoeff_mul_cellSq {c : (Fin d → ℤ) → ℂ} (hc0 : c 0 = 0) (k : Fin d → ℤ) :
    (cellSq k : ℂ) * solCoeff c k = c k := by
  by_cases hk : k = 0
  · subst hk
    simp [solCoeff, hc0]
  · have hS : (cellSq k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [one_le_cellSq hk])
    rw [solCoeff, mul_div_cancel₀ _ hS]

/-- ROUTE DEVIATION (form, forced; qa-363): the printed normal-trace argument (AKM 28637-28646)
is replaced by testing the periodic equation with the even reflection `φ̃` of `φ` and the
orthant symmetries of `∂_l w̃` (see the module docstring and DEVIATIONS.md, F-B.19-P5).

**The Neumann problem in weak form (P5).** If `v_l ∈ L²(□̃)` has the coefficients
`(i ξ_l) F(k)/|ξ_k|²` of `∂_l w̃` (`F` the coefficients of `f̃`, `∫_□ f = 0`), then
`∫_□ v·∇φ = ∫_□ f φ` for every `φ ∈ H¹(□)`. -/
theorem neumann_weak_form_unitCube {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (unitCube d)))
    (h0 : ∫ y in unitCube d, f y = 0) {v : Vec d → Vec d}
    (hv : ∀ l, MemLp (fun x => v x l) 2 (volume.restrict (reflCell d)))
    (hvc : ∀ l k, cellCoeff 2 (fun x => (v x l : ℂ)) k =
      gradSolCoeff (cellCoeff 2 fun x => (evenRefl f x : ℂ)) l k)
    {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} (hφ : IsW1p (unitCube d) 2 φ Dφ) :
    ∫ y in unitCube d, dot (v y) (Dφ y) = ∫ y in unitCube d, f y * φ y := by
  obtain ⟨hm, hc0, -, -⟩ := evenRefl_coeff_facts hf h0
  set F := cellCoeff 2 fun x => (evenRefl f x : ℂ) with hFdef
  set Φ := cellCoeff 2 fun x => (evenRefl φ x : ℂ) with hΦdef
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hDφ : ∀ l, MemLp (fun y => Dφ y l) 2 (volume.restrict (unitCube d)) :=
    fun l => hφ.2.1.eval l
  -- Parseval, summed over `l`
  have hP : ∀ l, HasSum (fun k => conj (gradSolCoeff F l k) * (Complex.I * cellFreq 2 k l * Φ k))
      ((⨍ x in reflCell d, v x l * reflectedGrad Dφ l x : ℝ) : ℂ) := by
    intro l
    have h := hasSum_average_mul (f := fun x => v x l) (g := reflectedGrad Dφ l) h2 (hv l).ofReal
      (memLp_parityRefl _ (hDφ l)).ofReal
    simpa only [hvc, cellCoeff_reflected_gradient hφ] using h
  have hPf : HasSum (fun k => conj (F k) * Φ k)
      ((⨍ x in reflCell d, evenRefl f x * evenRefl φ x : ℝ) : ℂ) :=
    hasSum_average_mul (f := evenRefl f) (g := evenRefl φ) h2 hm (memLp_parityRefl _ hφ.1).ofReal
  have hpt : ∀ k, ∑ l, conj (gradSolCoeff F l k) * (Complex.I * cellFreq 2 k l * Φ k) =
      conj (F k) * Φ k := by
    intro k
    rw [← solCoeff_mul_cellSq hc0 k, map_mul, Complex.conj_ofReal, cellSq]
    simp only [gradSolCoeff, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by
      linear_combination (-((cellFreq 2 k l : ℂ) ^ 2 * conj (solCoeff F k) * Φ k)) *
        Complex.I_sq
  have hsum := hasSum_sum fun l (_ : l ∈ Finset.univ) => hP l
  simp only [hpt] at hsum
  have heq := Complex.ofReal_injective ((hsum.unique hPf).trans rfl |>.symm.trans
    (Complex.ofReal_sum _ _).symm).symm
  -- the averages over `□̃` as integrals over `□`
  have hvsym : ∀ l ε, (fun y => v (flip ε y) l) =ᵐ[volume.restrict (unitCube d)]
      fun y => flipSign ε l * v y l := fun l ε =>
    flip_ae_eq_of_cellCoeff (hv l) ε (flipSign ε l) fun k => by
      rw [hvc, hvc, gradSolCoeff_flipFreq (cellCoeff_evenRefl_flipFreq f)]
  have hvQ : ∀ l, MemLp (fun x => v x l) 2 (volume.restrict (unitCube d)) := fun l =>
    (hv l).mono_measure (Measure.restrict_mono unitCube_subset_reflCell le_rfl)
  have hvG : ∀ l, ⨍ x in reflCell d, v x l * reflectedGrad Dφ l x =
      ∫ y in unitCube d, v y l * Dφ y l := by
    intro l
    have hint := integral_cell_of_flip_ae_eq (H := fun x => v x l * reflectedGrad Dφ l x)
      (G := fun y => v y l * Dφ y l) ((hvQ l).integrable_mul (hDφ l)) fun ε => by
        filter_upwards [hvsym l ε, parityRefl_flip_ae (fun i => decide (i = l)) ε
          (fun y => Dφ y l)] with y h1 h2
        have h2' : reflectedGrad Dφ l (flip ε y) =
            paritySign (fun i => decide (i = l)) ε * Dφ y l := h2
        rw [h1, h2', paritySign_odd]
        linear_combination (v y l * Dφ y l) * flipSign_mul_self ε l
    rw [average_reflCell, smul_eq_mul, hint, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  have hfφ : ⨍ x in reflCell d, evenRefl f x * evenRefl φ x = ∫ y in unitCube d, f y * φ y := by
    rw [average_reflCell, smul_eq_mul, integral_cell_parityRefl_mul _ hf hφ.1, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  simp only [dot]
  rw [integral_finsetSum (f := fun l y => v y l * Dφ y l) _
    fun l _ => (hvQ l).integrable_mul (hDφ l), ← hfφ, ← heq]
  exact Finset.sum_congr rfl fun l _ => (hvG l).symm

end QSH.LemmaB19
