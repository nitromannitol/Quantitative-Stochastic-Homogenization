import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Interior
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma332Large
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalReplacement

/-!
# Pieces for the assembly of Lemma 3.35

The trace on `∂H_e` of a polynomial, half balls `E_s = B_s ∩ H_e` under dilation and the ratio
`‖f‖_{L̲²(E_s)} ⩽ (r/s)^{d/2} ‖f‖_{L̲²(E_r)}`, `H¹` and the equation for `ā`-harmonic polynomials
on `E_r`, and the boundary values of the replacement `v_r` of `u − q` on `B_r ∩ ∂H_e`.
-/

open Set Filter Topology MvPolynomial MeasureTheory
open scoped Pointwise

noncomputable section

namespace QSH

open HalfSpace335

variable {n : ℕ}

/-! ## Traces of polynomials on `∂H_e` -/

/-- Every point of `∂H_e` is `M(y, 0)`. -/
theorem exists_halfSpaceChart_eq {e : Vec (n + 1)} (he : euclideanNorm e = 1) {x : Vec (n + 1)}
    (hx : dot x e = 0) : ∃ y : Fin n → ℝ, halfSpaceChart he (y, 0) = x := by
  obtain ⟨hQt, hQQ, -⟩ := halfSpaceFrame_spec he
  set z := (halfSpaceFrame he).mulVec x with hz
  have hz0 : z 0 = 0 := by rw [hz, halfSpaceFrame_mulVec_zero he, hx]
  refine ⟨Fin.tail z, ?_⟩
  rw [halfSpaceChart, kadlecChartCLM_apply, hQt]
  have e1 : (Fin.insertNth 0 (0 : ℝ) (Fin.tail z) : Vec (n + 1)) = z := by
    rw [Fin.insertNth_zero', ← hz0, Fin.cons_self_tail]
  simp only at e1 ⊢
  rw [e1, hz, mulVec_mulVec_self_of_orth hQQ]

private theorem eval_bind₁_pc {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ)
    (x : τ → ℝ) : eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem totalDegree_bind₁_le_pc {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree ≤ ∑ i ∈ s.support, s i :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (s i) (hf i))
    _ = s.sum fun _ e => e := rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- A polynomial composed with a linear map is a polynomial of no larger degree. -/
theorem exists_linear_pullback (N : Fin (n + 1) → Fin n → ℝ)
    (T : MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ τ : MvPolynomial (Fin n) ℝ, τ.totalDegree ≤ T.totalDegree ∧
      ∀ y, eval y τ = eval (fun i => ∑ j, N i j * y j) T := by
  refine ⟨bind₁ (fun i => ∑ j, MvPolynomial.C (N i j) * X j) T,
    totalDegree_bind₁_le_pc _ (fun i => ?_) T, fun y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · rw [eval_bind₁_pc]
    have hfun : (fun i => eval y (∑ j, MvPolynomial.C (N i j) * X j)) =
        fun i => ∑ j, N i j * y j := by
      funext i
      simp
    rw [hfun]

/-- The trace `τ(y) = T(M(y, 0))` of a polynomial `T` on `∂H_e` is a polynomial of no larger
degree. -/
theorem exists_chartTrace {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    (T : MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ τ : MvPolynomial (Fin n) ℝ, τ.totalDegree ≤ T.totalDegree ∧
      ∀ y, eval y τ = eval (halfSpaceChart he (y, 0)) T := by
  obtain ⟨τ, hτ, hτe⟩ := exists_linear_pullback
    (fun i j => halfSpaceChart he ((Pi.single j (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) i) T
  refine ⟨τ, hτ, fun y => ?_⟩
  have hy : (y, (0 : ℝ)) = ∑ j, y j • ((Pi.single j (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext m
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  have hfun : (fun i => ∑ j, halfSpaceChart he ((Pi.single j (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) i *
      y j) = halfSpaceChart he (y, 0) := by
    rw [hy, map_sum]
    funext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hτe, hfun]

/-! ## Half balls under dilation -/

theorem halfBall_dir_eq_smul {e : Vec (n + 1)} {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ball (0 : Vec (n + 1)) (t * r) ∩ halfSpace e =
      t • (ball (0 : Vec (n + 1)) r ∩ halfSpace e) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have hdot : dot (t⁻¹ • x) e = t⁻¹ * dot x e := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mem_inter_iff, ball, mem_ofPred_eq, sub_zero, halfSpace, hdot]
  rw [euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 ht.le)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, mul_pos (inv_pos.2 ht) h2⟩
    rw [inv_mul_lt_iff₀ ht]; exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [inv_mul_lt_iff₀ ht] at h1; exact h1
    · exact (pos_iff_pos_of_mul_pos h2).1 (inv_pos.2 ht)

theorem measureReal_halfBall_dir_pos {e : Vec (n + 1)} (he : euclideanNorm e = 1) {s : ℝ}
    (hs : 0 < s) : 0 < volume.real (ball (0 : Vec (n + 1)) s ∩ halfSpace e) :=
  ENNReal.toReal_pos (((isOpen_ball 0 s).inter (halfSpace_isOpen e)).measure_pos volume
    ⟨_, smul_mem_ball_halfSpace he hs⟩).ne'
    ((isBounded_ball 0 s).subset inter_subset_left).measure_lt_top.ne

/-- `‖f‖_{L̲²(E_s)} ⩽ (r/s)^{d/2} ‖f‖_{L̲²(E_r)}` for `s ⩽ r`. -/
theorem scalarRms_halfBall_dir_le {e : Vec (n + 1)} (he : euclideanNorm e = 1) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) {f : Vec (n + 1) → ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2) (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) :
    scalarRms volume (ball (0 : Vec (n + 1)) s ∩ halfSpace e) f ≤
      (r / s) ^ (((n + 1 : ℕ) : ℝ) / 2) *
        scalarRms volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) f := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have hsub : ball (0 : Vec (n + 1)) s ∩ halfSpace e ⊆ ball 0 r ∩ halfSpace e :=
    fun x hx => ⟨lt_of_lt_of_le hx.1 hsr, hx.2⟩
  have hrt : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) < ⊤ :=
    ((isBounded_ball 0 r).subset inter_subset_left).measure_lt_top
  refine (scalarRms_le_of_subset hsub hrt (measureReal_halfBall_dir_pos he hs) hf).trans
    (mul_le_mul_of_nonneg_right (le_of_eq ?_) (Real.sqrt_nonneg _))
  have hsr' : s = (s / r) * r := by field_simp
  have hvol : volume.real (ball (0 : Vec (n + 1)) s ∩ halfSpace e) =
      (s / r) ^ (n + 1) * volume.real (ball (0 : Vec (n + 1)) r ∩ halfSpace e) := by
    conv_lhs => rw [hsr', halfBall_dir_eq_smul (div_pos hs hr)]
    rw [Measure.real, Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos (div_pos hs hr) _)]
    rfl
  have hr0 := measureReal_halfBall_dir_pos he hr
  rw [hvol, div_mul_eq_div_div_swap, div_self hr0.ne', one_div, ← inv_pow, inv_div,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hr hs).le]
  congr 1
  ring

/-! ## `ā`-harmonic polynomials on `E_r` -/

theorem HalfSpace335.h1_eval_poly {U : Set (Vec (n + 1))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (q : MvPolynomial (Fin (n + 1)) ℝ) :
    H1 U (fun x => eval x q) (gradient fun x => eval x q) := by
  have hq : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x q) :=
    (PDE.contDiff_eval_mvPolynomial q).of_le (by exact_mod_cast le_top)
  have hc : Continuous fun y => euclideanNorm (gradient (fun x => eval x q) y) :=
    Real.continuous_sqrt.comp (continuous_euclideanSq_gr.comp (continuous_gradient_of_contDiff hq))
  obtain ⟨S, hS⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact Lemma332.h1_of_contDiff hUo hUb hq (S := S) fun y hy => by
    have h := hS y (subset_closure hy)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h

theorem hasWeakDivergence_eval_of_harmonicPolys {A : Mat (n + 1)} {k : ℕ}
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : (fun x => eval x q) ∈ harmonicPolys A k)
    {r : ℝ} (hr : 0 < r) (e : Vec (n + 1)) :
    HasWeakDivergence (ball 0 r ∩ halfSpace e)
      (fun x => A.mulVec (gradient (fun y => eval y q) x)) (fun _ => 0) := by
  obtain ⟨-, gh, -, hgh, hdh⟩ := hq.2 r hr
  have hgq : HasWeakGradient (ball (0 : Vec (n + 1)) r) (fun x => eval x q)
      (gradient fun x => eval x q) :=
    hasWeakGradient_gradient_of_contDiffOn (isOpen_ball 0 r)
      (PDE.contDiff_eval_mvPolynomial q).contDiffOn
  have hae := HasWeakGradient.ae_eq (isOpen_ball 0 r) hgh hgq
  exact (hdh.congr_ae_restrict (isOpen_ball 0 r) ((ae_restrict_iff' (measurableSet_ball _ _)).2
    (by filter_upwards [hae] with x hx hxB; rw [hx hxB]))).mono' inter_subset_left

/-! ## The boundary values of the replacement -/

/-- The gradient of a difference of differentiable functions. -/
theorem HalfSpace335.gradient_sub_of_differentiable {f g : Vec (n + 1) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Vec (n + 1)) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.sub_apply]
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

/-- `H¹₀(E_r)` functions vanish on `B_r ∩ ∂H_e`. -/
theorem vanishesOnFrontierWithin_halfSpace_of_H01 {e : Vec (n + 1)} {r : ℝ}
    {f : Vec (n + 1) → ℝ} {Gf : Vec (n + 1) → Vec (n + 1)}
    (h : H01 (ball 0 r ∩ halfSpace e) f Gf) :
    VanishesOnFrontierWithin (ball 0 r) (halfSpace e) f Gf := by
  have hEo : IsOpen (ball (0 : Vec (n + 1)) r ∩ halfSpace e) :=
    (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  have hEb : Bornology.IsBounded (ball (0 : Vec (n + 1)) r ∩ halfSpace e) :=
    (isBounded_ball 0 r).subset inter_subset_left
  have h1 := H01.vanishesOnFrontierWithin h hEo hEb (isOpen_ball 0 r) (isBounded_ball 0 r)
  have hind : ∀ {β : Type} [Zero β] (F : Vec (n + 1) → β), ∀ x ∈ ball (0 : Vec (n + 1)) r,
      (ball 0 r ∩ halfSpace e).indicator F x = (halfSpace e).indicator F x := by
    intro β _ F x hx
    by_cases hxe : x ∈ halfSpace e
    · rw [indicator_of_mem (show x ∈ ball 0 r ∩ halfSpace e from ⟨hx, hxe⟩),
        indicator_of_mem hxe]
    · rw [indicator_of_notMem (fun h => hxe h.2), indicator_of_notMem hxe]
  exact h1.congr_ae ((ae_restrict_iff' (measurableSet_ball _ _)).2 (Eventually.of_forall
    fun x hx => hind f x hx)) ((ae_restrict_iff' (measurableSet_ball _ _)).2 (Eventually.of_forall
    fun x hx => hind Gf x hx))

/-- **The replacement vanishes on `B_r ∩ ∂H_e`.** With `R = g − T`, `E = R ∘ π_e` and
`q` agreeing with `T` on `∂H_e`: `w = (w − (u − q) + E) + (u − g) + (R − R ∘ π_e) + (T − q)`. -/
theorem vanishesOnFrontierWithin_replacement (hd : 0 < n + 1) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {r : ℝ} {g : Vec (n + 1) → ℝ} (hg : ContDiff ℝ 1 g)
    {T q : MvPolynomial (Fin (n + 1)) ℝ}
    (hTq : ∀ x, dot x e = 0 → eval x T = eval x q)
    {u w : Vec (n + 1) → ℝ} {G Gw : Vec (n + 1) → Vec (n + 1)}
    (hvan : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - g x)
      (fun x => G x - gradient g x))
    (h0 : H01 (ball 0 r ∩ halfSpace e)
      (fun x => w x - (u x - eval x q) + (g (halfSpaceProj e x) - eval (halfSpaceProj e x) T))
      (fun x => Gw x - (G x - gradient (fun y => eval y q) x) +
        gradient (fun y => g (halfSpaceProj e y) - eval (halfSpaceProj e y) T) x)) :
    VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w Gw := by
  have hT : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x T) :=
    (PDE.contDiff_eval_mvPolynomial T).of_le (by exact_mod_cast le_top)
  have hq : ContDiff ℝ 1 (fun x : Vec (n + 1) => eval x q) :=
    (PDE.contDiff_eval_mvPolynomial q).of_le (by exact_mod_cast le_top)
  have hR : ContDiff ℝ 1 (fun x => g x - eval x T) := hg.sub hT
  have P1 := vanishesOnFrontierWithin_halfSpace_of_H01 h0
  have P3 := vanishesOnFrontierWithin_sub_comp_halfSpaceProj hd he hR (ball 0 r)
  have P4 := vanishesOnFrontierWithin_of_eq_zero_on_hyperplane hd he (hT.sub hq)
    (fun x hx => by rw [hTq x hx, sub_self]) (ball 0 r)
  have hsum := hasWeakGradient_add (hasWeakGradient_add (hasWeakGradient_add P1 hvan) P3) P4
  have d1 := hg.differentiable one_ne_zero
  have dT := hT.differentiable one_ne_zero
  have dq := hq.differentiable one_ne_zero
  refine hsum.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · by_cases hx : x ∈ halfSpace e
    · simp only [indicator_of_mem hx]; ring
    · simp only [indicator_of_notMem hx]; ring
  · by_cases hx : x ∈ halfSpace e
    · simp only [indicator_of_mem hx]
      rw [gradient_sub_of_differentiable d1 dT x,
        gradient_sub_of_differentiable dT dq x]
      abel
    · simp only [indicator_of_notMem hx]; abel

end QSH
