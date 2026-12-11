import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Comparison

/-!
# A Gram matrix of monomials on the hyperplane (erratum E-3.35-q of Lemma 3.35)

The bound on the trace polynomial `τ` of `q ∈ Ā_k` used for the erratum E-3.35-q reads the
coefficients of `τ` off the pairings `∫ θ(|z|²) τ(rz) z^ι dz` with the monomials `z^ι`,
`ι ∈ {0, …, k}^{d−1}`, against the fixed bump `θ(t) = expNegInvGlue(1/2 − t)`. The Gram matrix
`G_{ιι'} = ∫ θ(|z|²) z^ι z^{ι'} dz` is invertible (`gramMatrix_isUnit`: a polynomial vanishing on
a box is zero, `MvPolynomial.funext_set`), so `∑_ι |a_ι| ⩽ C(d, k) max_ι |(G a)_ι|`
(`sum_abs_le_gramConst_mul`). With `a_ι = τ_ι r^{|ι|}`, `∑_ι |a_ι|` bounds `polyWeightedL1 r τ`
(`polyWeightedL1_le_sum_abs_gramCoeff`) and `(G a)_ι = ∫ θ(|z|²) τ(rz) z^ι dz`
(`gramMatrix_mulVec_gramCoeff`).
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

open HalfSpace335

variable {n k : ℕ}

/-! ## The bump -/

/-- The profile `θ(t) = expNegInvGlue(1/2 − t)`: smooth, nonnegative, positive exactly for
`t < 1/2`. -/
def traceBumpProfile (t : ℝ) : ℝ := expNegInvGlue (1 / 2 - t)

theorem traceBumpProfile_nonneg (t : ℝ) : 0 ≤ traceBumpProfile t := expNegInvGlue.nonneg _

theorem traceBumpProfile_pos {t : ℝ} (ht : t < 1 / 2) : 0 < traceBumpProfile t :=
  expNegInvGlue.pos_of_pos (by linarith)

theorem traceBumpProfile_eq_zero {t : ℝ} (ht : 1 / 2 ≤ t) : traceBumpProfile t = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

theorem contDiff_traceBumpProfile {m : ℕ∞} : ContDiff ℝ m traceBumpProfile :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem HalfSpace335.continuous_euclideanSq_gr : Continuous fun z : Vec n => euclideanSq z := by
  unfold euclideanSq dot; fun_prop

theorem HalfSpace335.contDiff_euclideanSq_gr {m : WithTop ℕ∞} :
    ContDiff ℝ m fun z : Vec n => euclideanSq z := by
  unfold euclideanSq dot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

/-- `θ(|z|²)` on the hyperplane. -/
def HalfSpace335.hyperplaneBump (z : Vec n) : ℝ := traceBumpProfile (euclideanSq z)

theorem hyperplaneBump_nonneg (z : Vec n) : 0 ≤ hyperplaneBump z := traceBumpProfile_nonneg _

theorem continuous_hyperplaneBump : Continuous (hyperplaneBump (n := n)) :=
  (contDiff_traceBumpProfile (m := 0)).continuous.comp continuous_euclideanSq_gr

theorem hasCompactSupport_hyperplaneBump : HasCompactSupport (hyperplaneBump (n := n)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec n) 1) fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  obtain ⟨i, hi⟩ : ∃ i, 1 < |z i| := by
    by_contra h
    push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]; exact h i) (not_le.2 hz)
  refine traceBumpProfile_eq_zero ?_
  have h1 := sq_apply_le_euclideanSq z i
  have h2 : 1 < z i ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z i)]
  linarith

/-! ## The Gram matrix -/

/-- The exponents `ι ∈ {0, …, k}^n`. -/
abbrev HalfSpace335.GramIndex (n k : ℕ) := Fin n → Fin (k + 1)

/-- The exponent `ι` as a finitely supported function. -/
private def gramExp (ι : GramIndex n k) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ι j : ℕ)

theorem gramExp_apply (ι : GramIndex n k) (j : Fin n) : gramExp ι j = (ι j : ℕ) := rfl

theorem gramExp_injective : Function.Injective (gramExp (n := n) (k := k)) := by
  intro ι ι' h
  funext j
  exact Fin.ext (by have := DFunLike.congr_fun h j; simpa [gramExp_apply] using this)

/-- The monomial `z^ι`. -/
def HalfSpace335.gramMono (ι : GramIndex n k) (z : Vec n) : ℝ := ∏ j, z j ^ (ι j : ℕ)

theorem continuous_gramMono (ι : GramIndex n k) : Continuous (gramMono ι) := by
  unfold gramMono; fun_prop

theorem eval_monomial_gramExp (ι : GramIndex n k) (c : ℝ) (z : Vec n) :
    eval z (monomial (gramExp ι) c) = c * gramMono ι z := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  rfl

/-- `G_{ιι'} = ∫ θ(|z|²) z^ι z^{ι'} dz`. -/
def HalfSpace335.gramMatrix (n k : ℕ) : Matrix (GramIndex n k) (GramIndex n k) ℝ :=
  fun ι ι' => ∫ z, hyperplaneBump z * gramMono ι z * gramMono ι' z

theorem integrable_hyperplaneBump_mul {f : Vec n → ℝ} (hf : Continuous f) :
    Integrable fun z => hyperplaneBump z * f z :=
  (continuous_hyperplaneBump.mul hf).integrable_of_hasCompactSupport
    (hasCompactSupport_hyperplaneBump.mul_right)

/-- The polynomial `∑_ι c_ι z^ι`. -/
private def gramPoly (c : GramIndex n k → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ ι, monomial (gramExp ι) (c ι)

theorem eval_gramPoly (c : GramIndex n k → ℝ) (z : Vec n) :
    eval z (gramPoly c) = ∑ ι, c ι * gramMono ι z := by
  simp only [gramPoly, map_sum, eval_monomial_gramExp]

theorem coeff_gramPoly (c : GramIndex n k → ℝ) (ι : GramIndex n k) :
    (gramPoly c).coeff (gramExp ι) = c ι := by
  rw [gramPoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single ι]
  · simp
  · intro b _ hb
    exact ite_eq_right_iff.2 fun h => absurd (gramExp_injective h) hb
  · simp

theorem continuous_eval_gramPoly (c : GramIndex n k → ℝ) :
    Continuous fun z : Vec n => eval z (gramPoly c) :=
  (contDiff_eval_mvPolynomial (gramPoly c) (n := 0)).continuous

theorem gramMatrix_mulVec_apply (c : GramIndex n k → ℝ) (ι : GramIndex n k) :
    (gramMatrix n k).mulVec c ι =
      ∫ z, hyperplaneBump z * gramMono ι z * eval z (gramPoly c) := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix]
  simp only [← integral_mul_const]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [eval_gramPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι' _ => by ring
  · intro ι' _
    have h := integrable_hyperplaneBump_mul ((continuous_gramMono ι).mul (continuous_gramMono ι'))
    exact (h.mul_const (c ι')).congr
      (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)

theorem gramMatrix_isUnit : IsUnit (gramMatrix n k) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ c : GramIndex n k → ℝ, (gramMatrix n k).mulVec c = 0 → c = 0 := by
    intro c hc
    have hP : Continuous fun z : Vec n => eval z (gramPoly c) := continuous_eval_gramPoly c
    -- `∫ θ P² = ∑_ι c_ι (G c)_ι = 0`
    have hint : ∫ z, hyperplaneBump z * eval z (gramPoly c) ^ 2 = 0 := by
      have e : (fun z => hyperplaneBump z * eval z (gramPoly c) ^ 2) = fun z =>
          ∑ ι, c ι * (hyperplaneBump z * gramMono ι z * eval z (gramPoly c)) := funext fun z => by
        have h1 := eval_gramPoly c z
        calc hyperplaneBump z * eval z (gramPoly c) ^ 2
            = hyperplaneBump z * (∑ ι, c ι * gramMono ι z) * eval z (gramPoly c) := by
              rw [← h1]; ring
          _ = _ := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun ι _ => by ring
      rw [e, integral_finsetSum]
      · refine Finset.sum_eq_zero fun ι _ => ?_
        rw [integral_const_mul, ← gramMatrix_mulVec_apply, hc]
        simp
      · intro ι _
        have h := integrable_hyperplaneBump_mul ((continuous_gramMono ι).mul hP)
        exact (h.const_mul (c ι)).congr
          (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have hcont : Continuous fun z => hyperplaneBump z * eval z (gramPoly c) ^ 2 :=
      continuous_hyperplaneBump.mul (hP.pow 2)
    have hnn : 0 ≤ fun z => hyperplaneBump z * eval z (gramPoly c) ^ 2 := fun z =>
      mul_nonneg (hyperplaneBump_nonneg z) (sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg hnn
      (integrable_hyperplaneBump_mul (hP.pow 2))).1 hint
    have hzero : ∀ z, hyperplaneBump z * eval z (gramPoly c) ^ 2 = 0 := fun z =>
      congr_fun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae) z
    -- `P` vanishes on the box `(−1/(n+1), 1/(n+1))^n`, hence `P = 0`
    set δ : ℝ := 1 / (n + 1)
    have hδ : 0 < δ := by positivity
    have hP0 : gramPoly c = 0 := by
      refine funext_set (fun _ => Ioo (-δ) δ) (fun _ => Ioo_infinite (by linarith)) ?_
      intro z hz
      have hsq : euclideanSq z < 1 / 2 := by
        have hb : ∀ j, z j * z j ≤ δ ^ 2 := fun j => by
          have := hz j (mem_univ j)
          rw [mem_Ioo] at this
          nlinarith [this.1, this.2]
        have hsum : euclideanSq z ≤ n * δ ^ 2 := by
          unfold euclideanSq dot
          calc ∑ j, z j * z j ≤ ∑ _j : Fin n, δ ^ 2 := Finset.sum_le_sum fun j _ => hb j
            _ = n * δ ^ 2 := by simp
        have hn : (n : ℝ) * δ ^ 2 ≤ 1 / 4 := by
          simp only [δ]
          rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg ((n : ℝ) - 1)]
        linarith
      have hb := traceBumpProfile_pos hsq
      have h := hzero z
      rw [show hyperplaneBump z = traceBumpProfile (euclideanSq z) from rfl] at h
      have := (mul_eq_zero.1 h).resolve_left hb.ne'
      simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    funext ι
    rw [← coeff_gramPoly c ι, hP0]
    rfl
  intro c₁ c₂ h
  have := hker (c₁ - c₂) (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.1 this

/-- `C(n, k) = ∑_{ι, ι'} |(G⁻¹)_{ιι'}|`. -/
def HalfSpace335.gramConst (n k : ℕ) : ℝ :=
  ∑ ι : GramIndex n k, ∑ ι' : GramIndex n k, |(gramMatrix n k)⁻¹ ι ι'|

theorem gramConst_nonneg (n k : ℕ) : 0 ≤ gramConst n k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `∑_ι |a_ι| ⩽ C(n, k) B` when `|(G a)_ι| ⩽ B` for every `ι`. -/
theorem sum_abs_le_gramConst_mul (a : GramIndex n k → ℝ) {B : ℝ}
    (hB : ∀ ι, |(gramMatrix n k).mulVec a ι| ≤ B) : ∑ ι, |a ι| ≤ gramConst n k * B := by
  have hdet : IsUnit (gramMatrix n k).det := (Matrix.isUnit_iff_isUnit_det _).1 gramMatrix_isUnit
  have ha : a = (gramMatrix n k)⁻¹.mulVec ((gramMatrix n k).mulVec a) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [gramConst, Finset.sum_mul]
  refine Finset.sum_le_sum fun ι _ => ?_
  rw [ha]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ι' _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB ι') (abs_nonneg _)

/-! ## The coefficients of a polynomial of degree `≤ k` -/

/-- `a_ι = τ_ι r^{|ι|}`. -/
def HalfSpace335.gramCoeff (r : ℝ) (τ : MvPolynomial (Fin n) ℝ) (ι : GramIndex n k) : ℝ :=
  τ.coeff (gramExp ι) * r ^ (gramExp ι).degree

theorem support_subset_image_gramExp {τ : MvPolynomial (Fin n) ℝ} (hτ : τ.totalDegree ≤ k) :
    τ.support ⊆ Finset.univ.image (gramExp (n := n) (k := k)) := by
  intro u hu
  have hdeg : u.degree ≤ k := (le_totalDegree hu).trans hτ
  have hle : ∀ j, u j < k + 1 := fun j =>
    Nat.lt_succ_of_le ((Finsupp.le_degree j u).trans hdeg)
  refine Finset.mem_image.2 ⟨fun j => ⟨u j, hle j⟩, Finset.mem_univ _, ?_⟩
  ext j
  rfl

theorem polyWeightedL1_le_sum_abs_gramCoeff {r : ℝ} (hr : 0 ≤ r) {τ : MvPolynomial (Fin n) ℝ}
    (hτ : τ.totalDegree ≤ k) :
    polyWeightedL1 r τ ≤ ∑ ι : GramIndex n k, |gramCoeff r τ ι| := by
  rw [polyWeightedL1_eq_of_subset (support_subset_image_gramExp hτ),
    Finset.sum_image fun ι _ ι' _ h => gramExp_injective h]
  refine le_of_eq (Finset.sum_congr rfl fun ι _ => ?_)
  rw [gramCoeff, abs_mul, abs_of_nonneg (pow_nonneg hr _)]

theorem eval_smul_eq_sum_gramCoeff (r : ℝ) {τ : MvPolynomial (Fin n) ℝ} (hτ : τ.totalDegree ≤ k)
    (z : Vec n) :
    eval (r • z) τ = ∑ ι : GramIndex n k, gramCoeff r τ ι * gramMono ι z := by
  rw [eval_eq, Finset.sum_subset (support_subset_image_gramExp hτ) (fun u _ hu => by
      rw [notMem_support_iff.1 hu, zero_mul]),
    Finset.sum_image fun ι _ ι' _ h => gramExp_injective h]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [gramCoeff, gramMono, mul_assoc]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => by
    rw [Finsupp.notMem_support_iff.1 hx, pow_zero])]
  rfl

/-- `(G a)_ι = ∫ θ(|z|²) z^ι τ(rz) dz` for `a = gramCoeff r τ`. -/
theorem gramMatrix_mulVec_gramCoeff (r : ℝ) {τ : MvPolynomial (Fin n) ℝ} (hτ : τ.totalDegree ≤ k)
    (ι : GramIndex n k) :
    (gramMatrix n k).mulVec (gramCoeff r τ) ι =
      ∫ z, hyperplaneBump z * gramMono ι z * eval (r • z) τ := by
  rw [gramMatrix_mulVec_apply]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [eval_gramPoly, eval_smul_eq_sum_gramCoeff r hτ]

end QSH
