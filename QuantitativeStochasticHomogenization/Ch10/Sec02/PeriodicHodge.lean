import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicMultipliers

/-!
# The periodic Helmholtz-Hodge decomposition on a cell

For a vector field `F` with components in `L²` of the cell `□_R = (-R/2, R/2)^d`, extended
periodically, the mean-zero scalar potential `h` and the skew matrix potential `T` are built on
the Fourier side:
`ĥ(k) = -i (ξ·F̂)/|ξ|²`, `T̂_ij(k) = -i (ξ_j F̂_i - ξ_i F̂_j)/|ξ|²`, with `ξ = 2π k / R`, and
`ĥ(0) = T̂(0) = 0`. Then `F = ∇h + ∇·T + (F)_□` almost everywhere, the weak form of `Δh = ∇·F`
holds against compactly supported test functions, and `h`, `T`, `(F)_□` are bounded by the
normalized periodic dual norm of `F`, with a dimension-free constant.

The periodic dual norm is
`periodicNegNormSq R f = R² ∑_k |f̂(k)|² / (1 + 4π²|k|²)`.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace QSH

variable {d : ℕ} {R : ℝ}

/-! ## The periodic dual norm -/

/-- The squared normalized periodic dual norm of a scalar function on the cell. -/
def periodicNegNormSq (R : ℝ) (F : Vec d → ℝ) : ℝ :=
  R ^ 2 * ∑' k : Fin d → ℤ, ‖cellCoeff R (fun x => (F x : ℂ)) k‖ ^ 2 /
    (1 + 4 * Real.pi ^ 2 * ∑ i, ((k i : ℝ)) ^ 2)

/-- The periodic dual norm of a vector field: the sum over the components. -/
def periodicNegNorm (R : ℝ) (F : Vec d → Vec d) : ℝ :=
  ∑ j, Real.sqrt (periodicNegNormSq R (fun x => F x j))

/-- The constant of the bounds of the periodic decomposition. -/
def periodicHodgeConst : ℝ := Real.sqrt ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2))

/-- The weight `1 + 4π²|k|²` of the periodic dual norm. -/
def periodicWeight (k : Fin d → ℤ) : ℝ := 1 + 4 * Real.pi ^ 2 * ∑ i, ((k i : ℝ)) ^ 2

/-- The `j`-th Fourier coefficient of the component `j` of a vector field. -/
def cellCoeffComp (R : ℝ) (F : Vec d → Vec d) (j : Fin d) (k : Fin d → ℤ) : ℂ :=
  cellCoeff R (fun x => ((F x j : ℝ) : ℂ)) k

theorem periodicNegNormSq_eq (R : ℝ) (F : Vec d → ℝ) :
    periodicNegNormSq R F = R ^ 2 * ∑' k : Fin d → ℤ,
      ‖cellCoeff R (fun x => (F x : ℂ)) k‖ ^ 2 / periodicWeight k := rfl

theorem periodicNegNorm_eq (R : ℝ) (F : Vec d → Vec d) :
    periodicNegNorm R F = ∑ j, Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ,
      ‖cellCoeffComp R F j k‖ ^ 2 / periodicWeight k) := rfl

theorem periodicWeight_pos (k : Fin d → ℤ) : 0 < periodicWeight k := by
  unfold periodicWeight
  positivity

theorem one_le_periodicWeight (k : Fin d → ℤ) : 1 ≤ periodicWeight k := by
  unfold periodicWeight
  have : 0 ≤ 4 * Real.pi ^ 2 * ∑ i, ((k i : ℝ)) ^ 2 := by positivity
  linarith

theorem periodicWeight_zero : periodicWeight (0 : Fin d → ℤ) = 1 := by
  simp [periodicWeight]

/-! ## Facts on the cell -/

theorem zero_mem_cube_zero (hR : 0 < R) : (0 : Vec d) ∈ cube (0 : Vec d) R := by
  intro i
  simp only [Pi.zero_apply, sub_self, abs_zero]
  linarith

theorem volume_cube_zero_ne_zero (hR : 0 < R) :
    (volume : Measure (Vec d)) (cube (0 : Vec d) R) ≠ 0 :=
  ((isOpen_cube_zero (d := d) R).measure_pos volume ⟨0, zero_mem_cube_zero hR⟩).ne'

theorem isFiniteMeasure_restrict_cube_zero (R : ℝ) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
  isFiniteMeasure_restrict.mpr (volume_cube_zero_lt_top (d := d) R).ne

theorem measureReal_cube_zero_pos (hR : 0 < R) :
    0 < ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real Set.univ := by
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (volume_cube_zero_ne_zero hR) (volume_cube_zero_lt_top (d := d) R).ne

/-! ## The frequencies -/

theorem cellFreq_neg (k : Fin d → ℤ) (l : Fin d) : cellFreq R (-k) l = -cellFreq R k l := by
  unfold cellFreq
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

theorem cellFreq_zero (l : Fin d) : cellFreq R (0 : Fin d → ℤ) l = 0 := by
  simp [cellFreq]

theorem two_pi_I_div_eq (k : Fin d → ℤ) (l : Fin d) :
    (2 * Real.pi * Complex.I * (k l : ℂ) / R) = Complex.I * (cellFreq R k l : ℂ) := by
  unfold cellFreq
  push_cast
  ring

theorem sum_cellFreq_sq (k : Fin d → ℤ) :
    ∑ l, cellFreq R k l ^ 2 = 4 * Real.pi ^ 2 / R ^ 2 * ∑ l, ((k l : ℝ)) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold cellFreq
  ring

theorem one_le_sum_sq_int {k : Fin d → ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ∑ l, ((k l : ℝ)) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hi' : k i ≠ 0 := hi
  have h1 : (1 : ℝ) ≤ ((k i : ℝ)) ^ 2 := by
    have h2 : (1 : ℤ) ≤ (k i) ^ 2 := by
      nlinarith [sq_abs (k i), Int.one_le_abs hi']
    exact_mod_cast h2
  exact h1.trans (Finset.single_le_sum (f := fun l => ((k l : ℝ)) ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ i))

theorem sum_cellFreq_sq_pos (hR : 0 < R) {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < ∑ l, cellFreq R k l ^ 2 := by
  rw [sum_cellFreq_sq]
  have h1 := one_le_sum_sq_int hk
  exact mul_pos (by positivity) (by linarith)

/-! ## Coefficients: constants, linearity, Parseval -/

theorem cellCoeff_zero_eq_average (f : Vec d → ℂ) :
    cellCoeff R f 0 = ⨍ x in cube (0 : Vec d) R, f x ∂volume := by
  simp [cellCoeff]

theorem cellCoeff_ofReal_zero (f : Vec d → ℝ) :
    cellCoeff R (fun x => (f x : ℂ)) 0 = ((⨍ x in cube (0 : Vec d) R, f x : ℝ) : ℂ) := by
  rw [cellCoeff_zero_eq_average]
  exact average_ofReal _ _

theorem cellCoeff_const (hR : 0 < R) (c : ℂ) (k : Fin d → ℤ) :
    cellCoeff R (fun _ => c) k = if k = 0 then c else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl, cellCoeff_zero_eq_average]
    exact setAverage_const (volume_cube_zero_ne_zero hR)
      (volume_cube_zero_lt_top (d := d) R).ne c
  · rw [ite_eq_right hk]
    have hmeas : AEStronglyMeasurable (fun _ : Vec d => c)
        ((volume : Measure (Vec d)).restrict (cube 0 R)) := aestronglyMeasurable_const
    rw [← mFourierCoeff_comp_cellMap hR hmeas k]
    have key := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) k 0
    simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
      ← UnitAddTorus.mFourier_add, zero_add, ite_eq_right hk] at key
    unfold UnitAddTorus.mFourierCoeff
    simp only [integral_smul_const, key, zero_smul]

theorem cellCoeff_zero_fun (k : Fin d → ℤ) : cellCoeff R (fun _ => (0 : ℂ)) k = 0 := by
  simp [cellCoeff]

theorem integrable_cellExp_mul {f : Vec d → ℂ}
    (hf : Integrable f ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (k : Fin d → ℤ) :
    Integrable (fun x => cellExp R k x * f x)
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := by
  refine hf.bdd_mul (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · have : Continuous fun x : Vec d => cellExp R k x := by
      unfold cellExp
      fun_prop
    exact this.aestronglyMeasurable
  · have e : cellExp R k x = Complex.exp
        (((-(2 * Real.pi * ((∑ i, (k i : ℝ) * x i) / R)) : ℝ) : ℂ) * Complex.I) := by
      unfold cellExp
      congr 1
      push_cast
      ring
    exact le_of_eq (by rw [e, Complex.norm_exp_ofReal_mul_I])

theorem cellCoeff_add {f g : Vec d → ℂ}
    (hf : Integrable f ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hg : Integrable g ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (k : Fin d → ℤ) :
    cellCoeff R (fun x => f x + g x) k = cellCoeff R f k + cellCoeff R g k := by
  simp only [cellCoeff_eq]
  have : cellInt R (fun x => f x + g x) k = cellInt R f k + cellInt R g k := by
    unfold cellInt
    simp only [mul_add]
    exact integral_add (integrable_cellExp_mul hf k) (integrable_cellExp_mul hg k)
  rw [this, smul_add]

theorem cellCoeff_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) (k : Fin d → ℤ) :
    cellCoeff R (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, cellCoeff R (f i) k := by
  simp only [cellCoeff_eq]
  have : cellInt R (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, cellInt R (f i) k := by
    unfold cellInt
    simp only [Finset.mul_sum]
    exact integral_finsetSum s fun i hi => integrable_cellExp_mul (hf i hi) k
  rw [this, Finset.smul_sum]

theorem cellCoeff_neg (f : Vec d → ℂ) (k : Fin d → ℤ) :
    cellCoeff R (fun x => -f x) k = -cellCoeff R f k := by
  simp only [cellCoeff_eq, cellInt, mul_neg, integral_neg, smul_neg]

theorem cellCoeff_decomp (hR : 0 < R) {a : Vec d → ℝ} {b : Fin d → Vec d → ℝ} (c : ℝ)
    (ha : MemLp (fun x => (a x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hb : ∀ j, MemLp (fun x => (b j x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) (k : Fin d → ℤ) :
    cellCoeff R (fun x => ((a x + ∑ j, b j x + c : ℝ) : ℂ)) k =
      cellCoeff R (fun x => (a x : ℂ)) k + ∑ j, cellCoeff R (fun x => (b j x : ℂ)) k +
        (if k = 0 then (c : ℂ) else 0) := by
  have := isFiniteMeasure_restrict_cube_zero (d := d) R
  have e : (fun x => ((a x + ∑ j, b j x + c : ℝ) : ℂ)) =
      fun x => ((a x : ℂ) + ∑ j, (b j x : ℂ)) + (c : ℂ) := by
    funext x
    simp
  have hfa : Integrable (fun x => (a x : ℂ))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := ha.integrable one_le_two
  have hbint : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x => (b j x : ℂ))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    fun j _ => (hb j).integrable one_le_two
  have hsum : Integrable (fun x => ∑ j, (b j x : ℂ))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    integrable_finsetSum _ hbint
  have hfs : Integrable (fun x => (a x : ℂ) + ∑ j, (b j x : ℂ))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := hfa.add hsum
  have hc : Integrable (fun _ : Vec d => (c : ℂ))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := integrable_const _
  rw [e, cellCoeff_add hfs hc, cellCoeff_add hfa hsum, cellCoeff_sum _ hbint,
    cellCoeff_const hR]

theorem conj_mul_self_eq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  norm_cast

theorem summable_sq_norm_cellCoeff (hR : 0 < R) {f : Vec d → ℂ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    Summable fun k => ‖cellCoeff R f k‖ ^ 2 := by
  have h := (cellCoeff_parseval hR hf hf).summable
  simp only [conj_mul_self_eq] at h
  exact Complex.summable_ofReal.1 h

theorem hasSum_average_mul (hR : 0 < R) {f g : Vec d → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hg : MemLp (fun x => (g x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    HasSum (fun k => conj (cellCoeff R (fun x => (f x : ℂ)) k) *
        cellCoeff R (fun x => (g x : ℂ)) k)
      ((⨍ x in cube (0 : Vec d) R, f x * g x : ℝ) : ℂ) := by
  have h := cellCoeff_parseval hR hf hg
  have v : ⨍ x in cube (0 : Vec d) R, conj ((f x : ℝ) : ℂ) * ((g x : ℝ) : ℂ) =
      ((⨍ x in cube (0 : Vec d) R, f x * g x : ℝ) : ℂ) := by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact average_ofReal _ _
  rwa [v] at h

theorem average_sq_eq_tsum (hR : 0 < R) {f : Vec d → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    ⨍ x in cube (0 : Vec d) R, f x ^ 2 = ∑' k, ‖cellCoeff R (fun x => (f x : ℂ)) k‖ ^ 2 := by
  have h := hasSum_average_mul hR hf hf
  simp only [conj_mul_self_eq] at h
  have h3 := Complex.hasSum_ofReal.1 h
  rw [h3.tsum_eq]
  simp only [sq]

theorem memLp_real_of_ofReal {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 μ) : MemLp f 2 μ := by
  simpa using hf.re

theorem exists_real_memLp_cellCoeff_eq (hR : 0 < R) (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun k => ‖c k‖ ^ 2) (hsym : ∀ k, c (-k) = conj (c k)) :
    ∃ f : Vec d → ℝ, MemLp f 2 ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) ∧
      ∀ k, cellCoeff R (fun x => (f x : ℂ)) k = c k := by
  obtain ⟨f, hf, hfc⟩ := exists_real_cellCoeff_eq hR c hc hsym
  exact ⟨f, memLp_real_of_ofReal hf, hfc⟩

/-! ## The Hodge symbols -/

/-- The scalar potential symbol `-i (ξ·ŵ)/|ξ|²`, zero at the frequency zero. -/
def hodgeSym (R : ℝ) (w : Fin d → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  if k = 0 then 0 else
    -Complex.I * (∑ j, (cellFreq R k j : ℂ) * w j k) / ((∑ j, cellFreq R k j ^ 2 : ℝ) : ℂ)

/-- The skew potential symbol `-i (ξ_j ŵ_i - ξ_i ŵ_j)/|ξ|²`, zero at the frequency zero. -/
def skewSym (R : ℝ) (w : Fin d → (Fin d → ℤ) → ℂ) (i j : Fin d) (k : Fin d → ℤ) : ℂ :=
  if k = 0 then 0 else
    -Complex.I * ((cellFreq R k j : ℂ) * w i k - (cellFreq R k i : ℂ) * w j k) /
      ((∑ l, cellFreq R k l ^ 2 : ℝ) : ℂ)

/-- The symbol of the `l`-th partial derivative: multiplication by `i ξ_l`. -/
def gradCoeff (R : ℝ) (u : (Fin d → ℤ) → ℂ) (l : Fin d) (k : Fin d → ℤ) : ℂ :=
  Complex.I * (cellFreq R k l : ℂ) * u k

/-- The Hodge symbols add up: for `ξ ≠ 0` and `w`, the gradient part `i ξ ĥ`, with
`ĥ = -i (ξ·w)/|ξ|²`, and the divergence of the skew part, `Σ_j i ξ_j T̂_ij`, with
`T̂_ij = -i (ξ_j w_i - ξ_i w_j)/|ξ|²`, recover `w`. -/
theorem hodge_symbol_decomposition (ξ : Fin d → ℝ) (hξ : ∑ j, ξ j ^ 2 ≠ 0)
    (w : Fin d → ℂ) (i : Fin d) :
    Complex.I * ξ i * (-Complex.I * (∑ j, (ξ j : ℂ) * w j) / (∑ j, ξ j ^ 2 : ℝ)) +
      ∑ j, Complex.I * ξ j *
        (-Complex.I * ((ξ j : ℂ) * w i - (ξ i : ℂ) * w j) / (∑ j, ξ j ^ 2 : ℝ)) = w i := by
  have hs : ((∑ j, ξ j ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hξ
  have hsum : ((∑ j, ξ j ^ 2 : ℝ) : ℂ) = ∑ j, (ξ j : ℂ) ^ 2 := by push_cast; rfl
  have e1 : ∀ j, Complex.I * ξ j *
      (-Complex.I * ((ξ j : ℂ) * w i - (ξ i : ℂ) * w j) / (∑ j, ξ j ^ 2 : ℝ)) =
      ((ξ j : ℂ) ^ 2 * w i - ξ i * ((ξ j : ℂ) * w j)) / (∑ j, ξ j ^ 2 : ℝ) := by
    intro j
    linear_combination
      (-((ξ j : ℂ) * ((ξ j : ℂ) * w i - (ξ i : ℂ) * w j)) / (∑ j, ξ j ^ 2 : ℝ)) *
        Complex.I_mul_I
  rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← hsum]
  field_simp
  have := Complex.I_mul_I
  linear_combination (-(ξ i : ℂ) * ∑ j, (ξ j : ℂ) * w j) * this

theorem hodge_reconstruct (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (i : Fin d) :
    gradCoeff R (hodgeSym R w) i k + ∑ j, gradCoeff R (skewSym R w i j) j k = w i k := by
  have hs : ∑ j, cellFreq R k j ^ 2 ≠ 0 := (sum_cellFreq_sq_pos hR hk).ne'
  simp only [gradCoeff, hodgeSym, skewSym, ite_eq_right hk]
  exact hodge_symbol_decomposition (cellFreq R k) hs (fun j => w j k) i

theorem hodgeSym_zero (w : Fin d → (Fin d → ℤ) → ℂ) : hodgeSym R w 0 = 0 := by
  simp [hodgeSym]

theorem skewSym_zero (w : Fin d → (Fin d → ℤ) → ℂ) (i j : Fin d) : skewSym R w i j 0 = 0 := by
  simp [skewSym]

theorem skewSym_self (w : Fin d → (Fin d → ℤ) → ℂ) (i : Fin d) (k : Fin d → ℤ) :
    skewSym R w i i k = 0 := by
  simp [skewSym]

theorem skewSym_swap (w : Fin d → (Fin d → ℤ) → ℂ) (i j : Fin d) (k : Fin d → ℤ) :
    skewSym R w j i k = -skewSym R w i j k := by
  by_cases hk : k = 0
  · simp [skewSym, hk]
  · simp only [skewSym, ite_eq_right hk]
    ring

theorem hodgeSym_neg (w : Fin d → (Fin d → ℤ) → ℂ) (hw : ∀ j k, w j (-k) = conj (w j k))
    (k : Fin d → ℤ) : hodgeSym R w (-k) = conj (hodgeSym R w k) := by
  by_cases hk : k = 0
  · subst hk
    simp [hodgeSym]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    have hsum : ∑ j, (cellFreq R (-k) j : ℂ) * w j (-k) =
        -conj (∑ j, (cellFreq R k j : ℂ) * w j k) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cellFreq_neg, hw, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    have hs : ∑ j, cellFreq R (-k) j ^ 2 = ∑ j, cellFreq R k j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [cellFreq_neg, neg_sq]
    simp only [hodgeSym, ite_eq_right hk', ite_eq_right hk]
    rw [hsum, hs]
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring

theorem skewSym_neg (w : Fin d → (Fin d → ℤ) → ℂ) (hw : ∀ j k, w j (-k) = conj (w j k))
    (i j : Fin d) (k : Fin d → ℤ) : skewSym R w i j (-k) = conj (skewSym R w i j k) := by
  by_cases hk : k = 0
  · subst hk
    simp [skewSym]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    have hN : (cellFreq R (-k) j : ℂ) * w i (-k) - (cellFreq R (-k) i : ℂ) * w j (-k) =
        -conj ((cellFreq R k j : ℂ) * w i k - (cellFreq R k i : ℂ) * w j k) := by
      simp only [cellFreq_neg, hw, map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    have hs : ∑ l, cellFreq R (-k) l ^ 2 = ∑ l, cellFreq R k l ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [cellFreq_neg, neg_sq]
    simp only [skewSym, ite_eq_right hk', ite_eq_right hk]
    rw [hN, hs]
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring

theorem gradCoeff_neg (u : (Fin d → ℤ) → ℂ) (hu : ∀ k, u (-k) = conj (u k)) (l : Fin d)
    (k : Fin d → ℤ) : gradCoeff R u l (-k) = conj (gradCoeff R u l k) := by
  simp only [gradCoeff, cellFreq_neg, hu, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

/-! ## Bounds of the symbols -/

theorem norm_sq_div_mul_le {N : ℂ} {s B : ℝ} (hs : 0 < s) (hN : ‖N‖ ^ 2 ≤ B * s) :
    ‖-Complex.I * N / (s : ℂ)‖ ^ 2 * s ≤ B := by
  have h1 : ‖-Complex.I * N / (s : ℂ)‖ = ‖N‖ / s := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  rw [h1, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hs 2)]
  nlinarith [mul_le_mul_of_nonneg_right hN hs.le]

theorem norm_sq_sum_mul_le (u : Fin d → ℝ) (w : Fin d → ℂ) :
    ‖∑ j, (u j : ℂ) * w j‖ ^ 2 ≤ (∑ j, ‖w j‖ ^ 2) * ∑ j, u j ^ 2 := by
  have h1 : ‖∑ j, (u j : ℂ) * w j‖ ≤ ∑ j, |u j| * ‖w j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |u j|) (fun j => ‖w j‖)
  simp only [sq_abs] at h2
  calc ‖∑ j, (u j : ℂ) * w j‖ ^ 2 ≤ (∑ j, |u j| * ‖w j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, ‖w j‖ ^ 2) * ∑ j, u j ^ 2 := by
        linarith [h2, mul_comm (∑ j, ‖w j‖ ^ 2) (∑ j, u j ^ 2)]

theorem norm_sq_skew_le (ξ : Fin d → ℝ) (w : Fin d → ℂ) (i j : Fin d) :
    ‖(ξ j : ℂ) * w i - (ξ i : ℂ) * w j‖ ^ 2 ≤ (∑ l, ‖w l‖ ^ 2) * ∑ l, ξ l ^ 2 := by
  by_cases hij : i = j
  · subst hij
    rw [sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _)
      (Finset.sum_nonneg fun l _ => sq_nonneg _)
  · have h1 : ‖(ξ j : ℂ) * w i - (ξ i : ℂ) * w j‖ ≤ |ξ j| * ‖w i‖ + |ξ i| * ‖w j‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have h2 : (|ξ j| * ‖w i‖ + |ξ i| * ‖w j‖) ^ 2 ≤
        (|ξ j| ^ 2 + |ξ i| ^ 2) * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) := by
      nlinarith [sq_nonneg (|ξ j| * ‖w j‖ - |ξ i| * ‖w i‖)]
    simp only [sq_abs] at h2
    have h3 : ξ j ^ 2 + ξ i ^ 2 ≤ ∑ l, ξ l ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => ξ l ^ 2)
        (Finset.subset_univ {j, i}) (fun l _ _ => sq_nonneg _)
      rwa [Finset.sum_pair (Ne.symm hij)] at this
    have h4 : ‖w i‖ ^ 2 + ‖w j‖ ^ 2 ≤ ∑ l, ‖w l‖ ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => ‖w l‖ ^ 2)
        (Finset.subset_univ {i, j}) (fun l _ _ => sq_nonneg _)
      rwa [Finset.sum_pair hij] at this
    calc ‖(ξ j : ℂ) * w i - (ξ i : ℂ) * w j‖ ^ 2
        ≤ (|ξ j| * ‖w i‖ + |ξ i| * ‖w j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (ξ j ^ 2 + ξ i ^ 2) * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) := h2
      _ ≤ (∑ l, ξ l ^ 2) * ∑ l, ‖w l‖ ^ 2 :=
        mul_le_mul h3 h4 (by positivity) (Finset.sum_nonneg fun l _ => sq_nonneg _)
      _ = (∑ l, ‖w l‖ ^ 2) * ∑ l, ξ l ^ 2 := mul_comm _ _

theorem hodgeSym_bound (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    ‖hodgeSym R w k‖ ^ 2 * ∑ l, cellFreq R k l ^ 2 ≤ ∑ j, ‖w j k‖ ^ 2 := by
  by_cases hk : k = 0
  · rw [hk, hodgeSym_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · have hs := sum_cellFreq_sq_pos hR hk
    rw [hodgeSym, ite_eq_right hk]
    exact norm_sq_div_mul_le hs (norm_sq_sum_mul_le (cellFreq R k) (fun j => w j k))

theorem skewSym_bound (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ) (i j : Fin d)
    (k : Fin d → ℤ) :
    ‖skewSym R w i j k‖ ^ 2 * ∑ l, cellFreq R k l ^ 2 ≤ ∑ l, ‖w l k‖ ^ 2 := by
  by_cases hk : k = 0
  · rw [hk, skewSym_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · have hs := sum_cellFreq_sq_pos hR hk
    rw [skewSym, ite_eq_right hk]
    exact norm_sq_div_mul_le hs (norm_sq_skew_le (cellFreq R k) (fun l => w l k) i j)

theorem sq_norm_le_weighted (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ)
    {u : ℂ} (hu0 : k = 0 → u = 0)
    (h : ‖u‖ ^ 2 * ∑ l, cellFreq R k l ^ 2 ≤ ∑ j, ‖w j k‖ ^ 2) :
    ‖u‖ ^ 2 ≤ (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) * R ^ 2 *
      ∑ j, ‖w j k‖ ^ 2 / periodicWeight k := by
  have hπ : 0 < 4 * Real.pi ^ 2 := by positivity
  by_cases hk : k = 0
  · rw [hu0 hk, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (periodicWeight_pos k).le)
  · rw [← Finset.sum_div, periodicWeight]
    have hm1 := one_le_sum_sq_int hk
    have hB0 : 0 ≤ ∑ j, ‖w j k‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hq0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    rw [sum_cellFreq_sq] at h
    have hc : (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) * (4 * Real.pi ^ 2) =
        1 + 4 * Real.pi ^ 2 := div_mul_cancel₀ _ hπ.ne'
    have hc0 : 0 ≤ (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) := by positivity
    have key : 4 * Real.pi ^ 2 / R ^ 2 * R ^ 2 = 4 * Real.pi ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne')
    generalize (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) = c at hc hc0 ⊢
    generalize ∑ i, ((k i : ℝ)) ^ 2 = m at hm1 h ⊢
    generalize ∑ j, ‖w j k‖ ^ 2 = B at hB0 h ⊢
    generalize ‖u‖ ^ 2 = q at hq0 h ⊢
    have hW : 0 < 1 + 4 * Real.pi ^ 2 * m := by
      have : 0 < 4 * Real.pi ^ 2 * m := mul_pos hπ (by linarith)
      linarith
    have e1 : q * (4 * Real.pi ^ 2 * m) ≤ B * R ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg R)
      have h2 : q * (4 * Real.pi ^ 2 / R ^ 2 * m) * R ^ 2 = q * (4 * Real.pi ^ 2 * m) := by
        calc q * (4 * Real.pi ^ 2 / R ^ 2 * m) * R ^ 2
            = q * m * (4 * Real.pi ^ 2 / R ^ 2 * R ^ 2) := by ring
          _ = q * (4 * Real.pi ^ 2 * m) := by rw [key]; ring
      linarith
    have e2 : q * (1 + 4 * Real.pi ^ 2 * m) ≤ c * (B * R ^ 2) := by
      have a1 : c * (q * (4 * Real.pi ^ 2 * m)) ≤ c * (B * R ^ 2) :=
        mul_le_mul_of_nonneg_left e1 hc0
      have a2 : c * (q * (4 * Real.pi ^ 2 * m)) = (1 + 4 * Real.pi ^ 2) * (q * m) := by
        calc c * (q * (4 * Real.pi ^ 2 * m)) = (c * (4 * Real.pi ^ 2)) * (q * m) := by ring
          _ = _ := by rw [hc]
      nlinarith [mul_le_mul_of_nonneg_left hm1 hq0]
    rw [mul_div_assoc', le_div_iff₀ hW]
    nlinarith [e2]

theorem summable_sq_norm_of_bound (hR : 0 < R) {w : Fin d → (Fin d → ℤ) → ℂ}
    (hw : ∀ j, Summable fun k => ‖w j k‖ ^ 2) {u : (Fin d → ℤ) → ℂ}
    (hu0 : ∀ k, k = 0 → u k = 0)
    (hb : ∀ k, ‖u k‖ ^ 2 * ∑ l, cellFreq R k l ^ 2 ≤ ∑ j, ‖w j k‖ ^ 2) :
    Summable fun k => ‖u k‖ ^ 2 := by
  have hB : Summable fun k => ∑ j, ‖w j k‖ ^ 2 := summable_sum fun j _ => hw j
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (hB.mul_left ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) * R ^ 2))
  refine (sq_norm_le_weighted hR w k (hu0 k) (hb k)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun j _ => div_le_self (sq_nonneg _) (one_le_periodicWeight k)

theorem summable_gradCoeff {w : Fin d → (Fin d → ℤ) → ℂ}
    (hw : ∀ j, Summable fun k => ‖w j k‖ ^ 2) {u : (Fin d → ℤ) → ℂ}
    (hb : ∀ k, ‖u k‖ ^ 2 * ∑ l, cellFreq R k l ^ 2 ≤ ∑ j, ‖w j k‖ ^ 2) (l : Fin d) :
    Summable fun k => ‖gradCoeff R u l k‖ ^ 2 := by
  have hB : Summable fun k => ∑ j, ‖w j k‖ ^ 2 := summable_sum fun j _ => hw j
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hB
  have e : ‖gradCoeff R u l k‖ ^ 2 = cellFreq R k l ^ 2 * ‖u k‖ ^ 2 := by
    unfold gradCoeff
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hle : cellFreq R k l ^ 2 ≤ ∑ l', cellFreq R k l' ^ 2 :=
    Finset.single_le_sum (f := fun l' => cellFreq R k l' ^ 2) (fun l' _ => sq_nonneg _)
      (Finset.mem_univ l)
  rw [e]
  calc cellFreq R k l ^ 2 * ‖u k‖ ^ 2 ≤ (∑ l', cellFreq R k l' ^ 2) * ‖u k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = ‖u k‖ ^ 2 * ∑ l', cellFreq R k l' ^ 2 := mul_comm _ _
    _ ≤ ∑ j, ‖w j k‖ ^ 2 := hb k

theorem sqrt_tsum_sq_le (w : Fin d → (Fin d → ℤ) → ℂ)
    (hw : ∀ j, Summable fun k => ‖w j k‖ ^ 2) {u : (Fin d → ℤ) → ℂ}
    (hu : Summable fun k => ‖u k‖ ^ 2)
    (hb : ∀ k, ‖u k‖ ^ 2 ≤ (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) * R ^ 2 *
      ∑ j, ‖w j k‖ ^ 2 / periodicWeight k) :
    Real.sqrt (∑' k, ‖u k‖ ^ 2) ≤ periodicHodgeConst *
      ∑ j, Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) := by
  unfold periodicHodgeConst
  have hj : ∀ j, Summable fun k : Fin d → ℤ => ‖w j k‖ ^ 2 / periodicWeight k := by
    intro j
    refine Summable.of_nonneg_of_le
      (fun k => div_nonneg (sq_nonneg _) (periodicWeight_pos k).le) (fun k => ?_) (hw j)
    exact div_le_self (sq_nonneg _) (one_le_periodicWeight k)
  have hS : Summable fun k : Fin d → ℤ => ∑ j, ‖w j k‖ ^ 2 / periodicWeight k :=
    summable_sum fun j _ => hj j
  have hc0 : 0 ≤ (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) := by positivity
  have h1 : ∑' k, ‖u k‖ ^ 2 ≤ ∑' k : Fin d → ℤ, (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) *
      R ^ 2 * ∑ j, ‖w j k‖ ^ 2 / periodicWeight k :=
    hu.tsum_le_tsum hb (hS.mul_left _)
  have h2 : ∑' k : Fin d → ℤ, (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) * R ^ 2 *
      ∑ j, ‖w j k‖ ^ 2 / periodicWeight k =
      (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) *
        ∑ j, R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k := by
    rw [hS.tsum_mul_left, Summable.tsum_finsetSum fun j _ => hj j]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hN0 : ∀ j, 0 ≤ R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k :=
    fun j => mul_nonneg (sq_nonneg R)
      (tsum_nonneg fun k => div_nonneg (sq_nonneg _) (periodicWeight_pos k).le)
  have hsum2 : Real.sqrt (∑ j, R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) ≤
      ∑ j, Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) := by
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)]
    calc ∑ j, R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k
        = ∑ j, (Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k)) ^ 2 :=
          Finset.sum_congr rfl fun j _ => (Real.sq_sqrt (hN0 j)).symm
      _ ≤ (∑ j, Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => Real.sqrt_nonneg _
  calc Real.sqrt (∑' k, ‖u k‖ ^ 2)
      ≤ Real.sqrt ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) *
          ∑ j, R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) :=
        Real.sqrt_le_sqrt (h1.trans h2.le)
    _ = Real.sqrt ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2)) *
          Real.sqrt (∑ j, R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) :=
        Real.sqrt_mul hc0 _
    _ ≤ Real.sqrt ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2)) *
          ∑ j, Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) :=
        mul_le_mul_of_nonneg_left hsum2 (Real.sqrt_nonneg _)

theorem scalarRms_le_of_coeff (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ)
    (hw : ∀ j, Summable fun k => ‖w j k‖ ^ 2) {f : Vec d → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    {u : (Fin d → ℤ) → ℂ} (hfu : ∀ k, cellCoeff R (fun x => (f x : ℂ)) k = u k)
    (hb : ∀ k, ‖u k‖ ^ 2 ≤ (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) * R ^ 2 *
      ∑ j, ‖w j k‖ ^ 2 / periodicWeight k) :
    scalarRms volume (cube (0 : Vec d) R) f ≤ periodicHodgeConst *
      ∑ j, Real.sqrt (R ^ 2 * ∑' k : Fin d → ℤ, ‖w j k‖ ^ 2 / periodicWeight k) := by
  have hfC : MemLp (fun x => (f x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := hf.ofReal
  have hsq : Summable fun k => ‖cellCoeff R (fun x => (f x : ℂ)) k‖ ^ 2 :=
    summable_sq_norm_cellCoeff hR hfC
  simp only [hfu] at hsq
  have h := sqrt_tsum_sq_le w hw hsq hb
  unfold scalarRms
  rw [average_sq_eq_tsum hR hfC]
  simpa only [hfu] using h

theorem abs_average_le_sqrt_periodicNegNormSq (hR : 0 < R) {f : Vec d → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    |⨍ x in cube (0 : Vec d) R, f x| ≤ R⁻¹ * Real.sqrt (periodicNegNormSq R f) := by
  have hsum := summable_sq_norm_cellCoeff hR hf
  have hS : Summable fun k : Fin d → ℤ =>
      ‖cellCoeff R (fun x => (f x : ℂ)) k‖ ^ 2 / periodicWeight k := by
    refine Summable.of_nonneg_of_le
      (fun k => div_nonneg (sq_nonneg _) (periodicWeight_pos k).le) (fun k => ?_) hsum
    exact div_le_self (sq_nonneg _) (one_le_periodicWeight k)
  have h0 := hS.le_tsum 0 (fun k _ => div_nonneg (sq_nonneg _) (periodicWeight_pos k).le)
  rw [periodicWeight_zero, div_one] at h0
  have hz : |⨍ x in cube (0 : Vec d) R, f x| = ‖cellCoeff R (fun x => (f x : ℂ)) 0‖ := by
    rw [cellCoeff_ofReal_zero, Complex.norm_real, Real.norm_eq_abs]
  rw [hz, periodicNegNormSq_eq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le,
    ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  calc ‖cellCoeff R (fun x => (f x : ℂ)) 0‖
      = |‖cellCoeff R (fun x => (f x : ℂ)) 0‖| := (abs_of_nonneg (norm_nonneg _)).symm
    _ ≤ _ := Real.abs_le_sqrt h0

/-! ## Skew families built from the upper triangle -/

/-- The skew family with entries `U i j` above the diagonal, `-U j i` below, and `0` on it. -/
def skewOfUpper (U : Fin d → Fin d → Vec d → ℝ) (i j : Fin d) (x : Vec d) : ℝ :=
  if i < j then U i j x else if j < i then -U j i x else 0

theorem skewOfUpper_skew (U : Fin d → Fin d → Vec d → ℝ) (i j : Fin d) (x : Vec d) :
    skewOfUpper U i j x = -skewOfUpper U j i x := by
  rcases lt_trichotomy i j with h | h | h
  · simp [skewOfUpper, h, not_lt.2 h.le]
  · subst h
    simp [skewOfUpper]
  · simp [skewOfUpper, h, not_lt.2 h.le]

theorem skewOfUpper_cases (U : Fin d → Fin d → Vec d → ℝ) (i j : Fin d) :
    (∀ x, skewOfUpper U i j x = U i j x) ∨ (i = j ∧ ∀ x, skewOfUpper U i j x = 0) ∨
      (∀ x, skewOfUpper U i j x = -U j i x) := by
  rcases lt_trichotomy i j with h | h | h
  · exact Or.inl fun x => by simp [skewOfUpper, h]
  · subst h
    exact Or.inr (Or.inl ⟨rfl, fun x => by simp [skewOfUpper]⟩)
  · exact Or.inr (Or.inr fun x => by simp [skewOfUpper, h, not_lt.2 h.le])

theorem memLp_skewOfUpper {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {U : Fin d → Fin d → Vec d → ℝ} (hU : ∀ i j, MemLp (U i j) 2 μ) (i j : Fin d) :
    MemLp (skewOfUpper U i j) 2 μ := by
  rcases skewOfUpper_cases U i j with h | ⟨_, h⟩ | h
  · rw [funext h]
    exact hU i j
  · rw [funext h]
    exact memLp_const 0
  · rw [funext h]
    exact (hU j i).neg

theorem cellCoeff_skewOfUpper {U : Fin d → Fin d → Vec d → ℝ}
    {c : Fin d → Fin d → (Fin d → ℤ) → ℂ}
    (hU : ∀ i j k, cellCoeff R (fun x => (U i j x : ℂ)) k = c i j k)
    (hskew : ∀ i j k, c j i k = -c i j k) (hdiag : ∀ i k, c i i k = 0) (i j : Fin d)
    (k : Fin d → ℤ) :
    cellCoeff R (fun x => (skewOfUpper U i j x : ℂ)) k = c i j k := by
  rcases skewOfUpper_cases U i j with h | ⟨hij, h⟩ | h
  · have e : (fun x => (skewOfUpper U i j x : ℂ)) = fun x => (U i j x : ℂ) :=
      funext fun x => by rw [h x]
    rw [e]
    exact hU i j k
  · have e : (fun x => (skewOfUpper U i j x : ℂ)) = fun _ => (0 : ℂ) :=
      funext fun x => by rw [h x, Complex.ofReal_zero]
    have hc : c i j k = 0 := by
      rw [← hij]
      exact hdiag i k
    rw [e, cellCoeff_zero_fun, hc]
  · have e : (fun x => (skewOfUpper U i j x : ℂ)) = fun x => -((U j i x : ℝ) : ℂ) :=
      funext fun x => by rw [h x, Complex.ofReal_neg]
    rw [e, cellCoeff_neg, hU j i k, hskew i j k, neg_neg]

/-! ## Construction of the potentials -/

theorem exists_hodge_coefficients (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ)
    (hw : ∀ j, Summable fun k => ‖w j k‖ ^ 2) (hsym : ∀ j k, w j (-k) = conj (w j k)) :
    ∃ (h : Vec d → ℝ) (gh : Vec d → Vec d) (T : Fin d → Fin d → Vec d → ℝ)
      (gT : Fin d → Fin d → Vec d → Vec d),
      H1 (cube (0 : Vec d) R) h gh ∧ (∀ i j, H1 (cube (0 : Vec d) R) (T i j) (gT i j)) ∧
      (∀ i j x, T i j x = -T j i x) ∧
      (∀ k, cellCoeff R (fun x => (h x : ℂ)) k = hodgeSym R w k) ∧
      (∀ i j k, cellCoeff R (fun x => (T i j x : ℂ)) k = skewSym R w i j k) ∧
      (∀ l k, cellCoeff R (fun x => (gh x l : ℂ)) k = gradCoeff R (hodgeSym R w) l k) ∧
      (∀ i j l k, cellCoeff R (fun x => (gT i j x l : ℂ)) k =
        gradCoeff R (skewSym R w i j) l k) := by
  have := isFiniteMeasure_restrict_cube_zero (d := d) R
  have hb0 := hodgeSym_bound hR w
  have hbT := skewSym_bound hR w
  have h0sum : Summable fun k => ‖hodgeSym R w k‖ ^ 2 :=
    summable_sq_norm_of_bound hR hw (fun k hk => by subst hk; exact hodgeSym_zero w) hb0
  obtain ⟨h, hhm, hhc⟩ := exists_real_memLp_cellCoeff_eq hR (hodgeSym R w) h0sum
    (hodgeSym_neg w hsym)
  choose ghf hghm hghc using fun l => exists_real_memLp_cellCoeff_eq hR
    (gradCoeff R (hodgeSym R w) l) (summable_gradCoeff hw hb0 l)
    (gradCoeff_neg (R := R) _ (hodgeSym_neg w hsym) l)
  choose T0 hT0m hT0c using fun i j => exists_real_memLp_cellCoeff_eq hR (skewSym R w i j)
    (summable_sq_norm_of_bound hR hw (fun k hk => by subst hk; exact skewSym_zero w i j)
      (hbT i j))
    (skewSym_neg w hsym i j)
  choose gTf hgTm hgTc using fun i j l => exists_real_memLp_cellCoeff_eq hR
    (gradCoeff R (skewSym R w i j) l) (summable_gradCoeff hw (hbT i j) l)
    (gradCoeff_neg (R := R) _ (skewSym_neg w hsym i j) l)
  have hTc : ∀ i j k, cellCoeff R (fun x => (skewOfUpper T0 i j x : ℂ)) k = skewSym R w i j k :=
    fun i j k => cellCoeff_skewOfUpper hT0c (skewSym_swap w) (skewSym_self w) i j k
  have hTm : ∀ i j, MemLp (skewOfUpper T0 i j) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    memLp_skewOfUpper hT0m
  refine ⟨h, fun x l => ghf l x, skewOfUpper T0, fun i j x l => gTf i j l x, ?_, ?_,
    skewOfUpper_skew T0, hhc, hTc, hghc, hgTc⟩
  · refine H1_of_cellCoeff_multiplier hR hhm (fun l => hghm l) (fun l k => ?_)
    rw [hghc l k, hhc k, gradCoeff, two_pi_I_div_eq]
  · intro i j
    refine H1_of_cellCoeff_multiplier hR (hTm i j) (fun l => hgTm i j l) (fun l k => ?_)
    rw [hgTc i j l k, hTc i j k, gradCoeff, two_pi_I_div_eq]

/-! ## The identity (10.30) -/

theorem ae_eq_decomposition (hR : 0 < R) {F : Vec d → Vec d}
    (hF : ∀ j, MemLp (fun x => F x j) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    {gh : Vec d → Vec d} {gT : Fin d → Fin d → Vec d → Vec d}
    (hgh : ∀ l, MemLp (fun x => gh x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hgT : ∀ i j l, MemLp (fun x => gT i j x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hch : ∀ l k, cellCoeff R (fun x => (gh x l : ℂ)) k =
      gradCoeff R (hodgeSym R (cellCoeffComp R F)) l k)
    (hcT : ∀ i j l k, cellCoeff R (fun x => (gT i j x l : ℂ)) k =
      gradCoeff R (skewSym R (cellCoeffComp R F) i j) l k) (i : Fin d) :
    ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)),
      F x i = gh x i + ∑ j, gT i j x j + ⨍ y in cube (0 : Vec d) R, F y i := by
  have := isFiniteMeasure_restrict_cube_zero (d := d) R
  have hmem : MemLp (fun x => ((gh x i + ∑ j, gT i j x j + ⨍ y in cube (0 : Vec d) R, F y i : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := by
    refine MemLp.ofReal ?_
    exact ((hgh i).add (memLp_finsetSum _ fun j _ => hgT i j j)).add (memLp_const _)
  have hFi : MemLp (fun x => ((F x i : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := (hF i).ofReal
  have hae := ae_eq_of_cellCoeff_eq hR hFi hmem (fun k => ?_)
  · filter_upwards [hae] with x hx
    exact Complex.ofReal_injective hx
  · have hsum : ∑ j, cellCoeff R (fun x => ((gT i j x j : ℝ) : ℂ)) k =
        ∑ j, gradCoeff R (skewSym R (cellCoeffComp R F) i j) j k :=
      Finset.sum_congr rfl fun j _ => hcT i j j k
    have hghC : MemLp (fun x => (gh x i : ℂ)) 2
        ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := (hgh i).ofReal
    have hgTC : ∀ j, MemLp (fun x => (gT i j x j : ℂ)) 2
        ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun j => (hgT i j j).ofReal
    rw [cellCoeff_decomp (a := fun x => gh x i) (b := fun j x => gT i j x j) hR
      (⨍ y in cube (0 : Vec d) R, F y i) hghC hgTC k, hch i k, hsum]
    by_cases hk : k = 0
    · subst hk
      rw [cellCoeff_ofReal_zero]
      simp [gradCoeff, cellFreq_zero]
    · rw [ite_eq_right hk, add_zero]
      exact (hodge_reconstruct hR (cellCoeffComp R F) hk i).symm

/-! ## The weak form (10.28) -/

theorem integral_dot_gradient_eq (hR : 0 < R) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (cube (0 : Vec d) R) ψ) {G H : Vec d → Vec d}
    (hG : ∀ l, MemLp (fun x => G x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hH : ∀ l, MemLp (fun x => H x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hcoef : ∀ k, ∑ l, conj (Complex.I * (cellFreq R k l : ℂ) *
        cellCoeff R (fun x => (ψ x : ℂ)) k) * cellCoeff R (fun x => (G x l : ℂ)) k =
      ∑ l, conj (Complex.I * (cellFreq R k l : ℂ) * cellCoeff R (fun x => (ψ x : ℂ)) k) *
        cellCoeff R (fun x => (H x l : ℂ)) k) :
    ∫ x in cube (0 : Vec d) R, dot (G x) (gradient ψ x) =
      ∫ x in cube (0 : Vec d) R, dot (H x) (gradient ψ x) := by
  have := isFiniteMeasure_restrict_cube_zero (d := d) R
  have hψ1 := hasWeakGradient_of_contDiff_hasCompactSupport hψ
  have hψl : ∀ l, MemLp (fun x => gradient ψ x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun l => hψ1.2.1.eval l
  have hψc : ∀ l k, cellCoeff R (fun x => ((gradient ψ x l : ℝ) : ℂ)) k =
      Complex.I * (cellFreq R k l : ℂ) * cellCoeff R (fun x => (ψ x : ℂ)) k := by
    intro l k
    rw [← two_pi_I_div_eq]
    exact cellCoeff_weakGradient hψ1 (K := tsupport ψ) hψ.2.1 hψ.2.2
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) l k
  have hP : ∀ A : Vec d → Vec d, (∀ l, MemLp (fun x => A x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) →
      HasSum (fun k => ∑ l, conj (cellCoeff R (fun x => ((gradient ψ x l : ℝ) : ℂ)) k) *
          cellCoeff R (fun x => ((A x l : ℝ) : ℂ)) k)
        (∑ l, ((⨍ x in cube (0 : Vec d) R, gradient ψ x l * A x l : ℝ) : ℂ)) :=
    fun A hA => hasSum_sum fun l _ => hasSum_average_mul hR (hψl l).ofReal (hA l).ofReal
  have e : (fun k => ∑ l, conj (cellCoeff R (fun x => ((gradient ψ x l : ℝ) : ℂ)) k) *
        cellCoeff R (fun x => ((G x l : ℝ) : ℂ)) k) =
      fun k => ∑ l, conj (cellCoeff R (fun x => ((gradient ψ x l : ℝ) : ℂ)) k) *
        cellCoeff R (fun x => ((H x l : ℝ) : ℂ)) k := by
    funext k
    simp only [hψc]
    exact hcoef k
  have hP2 := hP H hH
  rw [← e] at hP2
  have huniq := (hP G hG).unique hP2
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at huniq
  have hreal := Complex.ofReal_injective huniq
  have hint : ∀ A : Vec d → Vec d, (∀ l, MemLp (fun x => A x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) →
      ∫ x in cube (0 : Vec d) R, dot (A x) (gradient ψ x) =
        ∑ l, ∫ x in cube (0 : Vec d) R, gradient ψ x l * A x l := by
    intro A hA
    have e' : ∀ x, dot (A x) (gradient ψ x) = ∑ l, gradient ψ x l * A x l := fun x => by
      unfold dot
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp only [e']
    exact integral_finsetSum _ fun l _ => (hψl l).integrable_mul (hA l)
  rw [hint G hG, hint H hH]
  simp only [average_eq, smul_eq_mul, ← Finset.mul_sum] at hreal
  exact mul_left_cancel₀ (inv_ne_zero (measureReal_cube_zero_pos hR).ne') hreal

theorem sum_conj_grad_eq (hR : 0 < R) (w : Fin d → (Fin d → ℤ) → ℂ) (p : ℂ)
    (k : Fin d → ℤ) :
    ∑ l, conj (Complex.I * (cellFreq R k l : ℂ) * p) *
        (Complex.I * (cellFreq R k l : ℂ) * hodgeSym R w k) =
      ∑ l, conj (Complex.I * (cellFreq R k l : ℂ) * p) * w l k := by
  by_cases hk : k = 0
  · subst hk
    simp [cellFreq_zero]
  · have hs := sum_cellFreq_sq_pos hR hk
    have hsC : ((∑ l, cellFreq R k l ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have t1 : ∀ l, conj (Complex.I * (cellFreq R k l : ℂ) * p) *
        (Complex.I * (cellFreq R k l : ℂ) * hodgeSym R w k) =
        (cellFreq R k l : ℂ) ^ 2 * (conj p * hodgeSym R w k) := by
      intro l
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination
        (-((cellFreq R k l : ℂ) ^ 2 * conj p * hodgeSym R w k)) * Complex.I_mul_I
    have t2 : ∀ l, conj (Complex.I * (cellFreq R k l : ℂ) * p) * w l k =
        -Complex.I * conj p * ((cellFreq R k l : ℂ) * w l k) := by
      intro l
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hh : hodgeSym R w k * ((∑ l, cellFreq R k l ^ 2 : ℝ) : ℂ) =
        -Complex.I * ∑ j, (cellFreq R k j : ℂ) * w j k := by
      simp only [hodgeSym, ite_eq_right hk]
      exact div_mul_cancel₀ _ hsC
    have hss : ∑ l, (cellFreq R k l : ℂ) ^ 2 = ((∑ l, cellFreq R k l ^ 2 : ℝ) : ℂ) := by
      norm_cast
    rw [Finset.sum_congr rfl fun l _ => t1 l, Finset.sum_congr rfl fun l _ => t2 l,
      ← Finset.sum_mul, ← Finset.mul_sum, hss]
    linear_combination (conj p) * hh

/-! ## The periodic decomposition -/

/-- **The periodic Helmholtz-Hodge decomposition on the cell `□_R`.** For `F` with components in
`L²(□_R)` there are a scalar `h` and a skew matrix `T`, both in `H¹(□_R)` with mean-zero
coefficients, such that `F = ∇h + ∇·T + (F)_{□_R}` almost everywhere, `∇h` is the weak
`F`-projection against compactly supported test functions, and `h`, `T` and the mean of `F` are
bounded by the periodic dual norm of `F`. -/
theorem periodicHodge (hR : 0 < R) {F : Vec d → Vec d}
    (hF : ∀ j, MemLp (fun x => F x j) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    ∃ (h : Vec d → ℝ) (gh : Vec d → Vec d) (T : Fin d → Fin d → Vec d → ℝ)
      (gT : Fin d → Fin d → Vec d → Vec d),
      H1 (cube (0 : Vec d) R) h gh ∧ (∀ i j, H1 (cube (0 : Vec d) R) (T i j) (gT i j)) ∧
      (∀ i j x, T i j x = -T j i x) ∧
      (∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)), ∀ i,
        F x i = gh x i + ∑ j, gT i j x j + ⨍ y in cube (0 : Vec d) R, F y i) ∧
      (∀ ψ : Vec d → ℝ, IsSpatialTest (cube (0 : Vec d) R) ψ →
        ∫ x in cube (0 : Vec d) R, dot (gh x) (gradient ψ x) =
          ∫ x in cube (0 : Vec d) R, dot (F x) (gradient ψ x)) ∧
      ⨍ x in cube (0 : Vec d) R, h x = 0 ∧
      scalarRms volume (cube (0 : Vec d) R) h ≤ periodicHodgeConst * periodicNegNorm R F ∧
      (∀ i j, scalarRms volume (cube (0 : Vec d) R) (T i j) ≤
        periodicHodgeConst * periodicNegNorm R F) ∧
      (∀ i, |⨍ y in cube (0 : Vec d) R, F y i| ≤ R⁻¹ * periodicNegNorm R F) := by
  have := isFiniteMeasure_restrict_cube_zero (d := d) R
  have hFc : ∀ j, MemLp (fun x => ((F x j : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun j => (hF j).ofReal
  have hw : ∀ j, Summable fun k => ‖cellCoeffComp R F j k‖ ^ 2 :=
    fun j => summable_sq_norm_cellCoeff hR (hFc j)
  have hsym : ∀ j k, cellCoeffComp R F j (-k) = conj (cellCoeffComp R F j k) := by
    intro j k
    have h := cellCoeff_conj (R := R) (fun x => ((F x j : ℝ) : ℂ)) (-k)
    simp only [Complex.conj_ofReal, neg_neg] at h
    exact h
  obtain ⟨h, gh, T, gT, hh1, hT1, hskew, hch0, hcT0, hgh, hgT⟩ :=
    exists_hodge_coefficients hR (cellCoeffComp R F) hw hsym
  have hghm : ∀ l, MemLp (fun x => gh x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun l => hh1.2.1.eval l
  have hgTm : ∀ i j l, MemLp (fun x => gT i j x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    fun i j l => (hT1 i j).2.1.eval l
  refine ⟨h, gh, T, gT, hh1, hT1, hskew, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ae_all_iff.2 fun i => ae_eq_decomposition hR hF hghm hgTm hgh hgT i
  · intro ψ hψ
    refine integral_dot_gradient_eq hR hψ hghm hF (fun k => ?_)
    simp only [hgh, gradCoeff]
    exact sum_conj_grad_eq hR (cellCoeffComp R F) _ k
  · have h0 := hch0 0
    rw [cellCoeff_ofReal_zero, hodgeSym_zero] at h0
    exact Complex.ofReal_eq_zero.1 h0
  · rw [periodicNegNorm_eq]
    refine scalarRms_le_of_coeff hR (cellCoeffComp R F) hw hh1.1 hch0 (fun k => ?_)
    exact sq_norm_le_weighted hR _ k (fun hk => by subst hk; exact hodgeSym_zero _)
      (hodgeSym_bound hR _ k)
  · intro i j
    rw [periodicNegNorm_eq]
    refine scalarRms_le_of_coeff hR (cellCoeffComp R F) hw (hT1 i j).1 (hcT0 i j) (fun k => ?_)
    exact sq_norm_le_weighted hR _ k (fun hk => by subst hk; exact skewSym_zero _ i j)
      (skewSym_bound hR _ i j k)
  · intro i
    have hfi := abs_average_le_sqrt_periodicNegNormSq hR (hFc i)
    refine hfi.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR.le))
    exact Finset.single_le_sum (f := fun j => Real.sqrt (periodicNegNormSq R fun x => F x j))
      (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)


end QSH
