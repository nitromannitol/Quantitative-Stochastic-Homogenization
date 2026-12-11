import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Holder
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Core
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch10.Sec04.SymmetricPart

/-!
# Steps 35.3-35.5 of the proof of Lemma 3.35: the extension and the comparison

AKM 7856-7876. With `R = g − T` (`T` the degree-`k` Taylor polynomial of `g` at `0`) the extension
`Ext(R) = R ∘ π_e` (`π_e` the orthogonal projection onto `∂H_e`) satisfies, on `E_r`,
`|Ext(R)| ⩽ H r^{k+γ}/k!` and `|∇Ext(R)| ⩽ H r^{k−1+γ}/(k−1)!` when `[∇^k g]_{C^{0,γ}} ⩽ H` on
`B_r ∩ ∂H_e` (`abs_ext_le`, `euclideanNorm_gradient_ext_le`); the printed bound is
`∑_j r^j ‖∇^j Ext(g)‖_{L^∞(E_r)} ⩽ C r^{k+γ}[∇^k g]`, used only for `j ⩽ 1`.

Then (`exists_comparison`) the `ā`-harmonic `v_r ∈ u − Ext + H¹₀(E_r)` satisfies, by testing,
`∫|∇u − ∇v_r|² ⩽ C ∫|∇Ext|²`, and Poincaré's inequality gives
`∫ (u − v_r)² ⩽ C (‖Ext‖²_∞ + r²‖∇Ext‖²_∞)|E_r|`.
-/

open Set Filter Topology MvPolynomial MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

open HalfSpace335

variable {d : ℕ}

/-! ## The Hölder seminorm as a real bound -/

private theorem euclideanNorm_pos_of_ne_cmp {x y : Vec d} (h : x ≠ y) :
    0 < euclideanNorm (x - y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : |(x - y) i| ≤ euclideanNorm (x - y) := abs_apply_le_euclideanNorm _ i
  have h2 : 0 < |(x - y) i| := abs_pos.2 (by simp only [Pi.sub_apply]; exact sub_ne_zero.2 hi)
  linarith

/-- A finite `iteratedHolderSeminorm k γ S g` bounds the Frobenius differences of the `k`-th
derivatives: `|∇^k g(x) − ∇^k g(y)| ⩽ [∇^k g]_{C^{0,γ}(S)} |x − y|^γ`. -/
theorem frob_sub_le_of_iteratedHolderSeminorm {k : ℕ} {γ : ℝ} {S : Set (Vec d)}
    {g : Vec d → ℝ} (hfin : iteratedHolderSeminorm k γ S g ≠ ⊤) :
    ∀ x ∈ S, ∀ y ∈ S, Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        (iteratedHolderSeminorm k γ S g).toReal * euclideanNorm (x - y) ^ γ := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hpos : 0 < euclideanNorm (x - y) ^ γ :=
    Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne_cmp hxy) _
  have hle : ENNReal.ofReal (Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) /
        euclideanNorm (x - y) ^ γ) ≤ iteratedHolderSeminorm k γ S g := by
    unfold iteratedHolderSeminorm
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, div_le_iff₀ hpos] at hle
  exact hle

/-! ## The extension `Ext(R) = R ∘ π_e` -/

theorem euclideanNorm_halfSpaceProj_le {e : Vec d} (he : euclideanNorm e = 1) (x : Vec d) :
    euclideanNorm (halfSpaceProj e x) ≤ euclideanNorm x := by
  have hee : dot e e = 1 := by
    have h := he
    unfold euclideanNorm at h
    rw [Real.sqrt_eq_one] at h
    exact h
  have h0 := dot_halfSpaceProj he x
  have e1 : halfSpaceProj e x = (1 : ℝ) • x + (-dot x e) • e := by
    rw [halfSpaceProj_apply, one_smul, neg_smul, sub_eq_add_neg]
  have hsq : euclideanSq (halfSpaceProj e x) = euclideanSq x - dot x e ^ 2 := by
    have a1 : euclideanSq (halfSpaceProj e x) = dot (halfSpaceProj e x) (halfSpaceProj e x) := rfl
    have a2 : dot (halfSpaceProj e x) x = dot x x - dot x e * dot e x := by
      rw [e1, dot_add_smul_left]; ring
    have a3 : dot (halfSpaceProj e x) (halfSpaceProj e x) = dot (halfSpaceProj e x) x := by
      have h := dot_add_smul_left x e (halfSpaceProj e x) 1 (-dot x e)
      rw [← e1] at h
      rw [h, dot_comm' e, h0, dot_comm' x]; ring
    rw [a1, a3, a2, dot_comm' e x]
    unfold euclideanSq; ring
  unfold euclideanNorm
  refine Real.sqrt_le_sqrt ?_
  rw [hsq]
  nlinarith [sq_nonneg (dot x e)]

/-- The segment `[0, π_e x]` lies in `B_r ∩ ∂H_e` when `|x| < r`. -/
theorem segment_halfSpaceProj_mem {e : Vec d} (he : euclideanNorm e = 1) {r : ℝ} {x : Vec d}
    (hx : euclideanNorm x < r) :
    ∀ t ∈ Icc (0 : ℝ) 1, t • halfSpaceProj e x ∈ ball 0 r ∩ frontier (halfSpace e) := by
  intro t ht
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [euclideanNorm, euclideanSq, dot] at he
  refine ⟨?_, ?_⟩
  · show euclideanNorm (t • halfSpaceProj e x - 0) < r
    rw [sub_zero]
    have hn : euclideanNorm (t • halfSpaceProj e x) = |t| * euclideanNorm (halfSpaceProj e x) := by
      have h : euclideanSq (t • halfSpaceProj e x) = t ^ 2 * euclideanSq (halfSpaceProj e x) := by
        simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [euclideanNorm, euclideanNorm, h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    rw [hn, abs_of_nonneg ht.1]
    calc t * euclideanNorm (halfSpaceProj e x) ≤ 1 * euclideanNorm (halfSpaceProj e x) :=
          mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
      _ ≤ euclideanNorm x := by rw [one_mul]; exact euclideanNorm_halfSpaceProj_le he x
      _ < r := hx
  · rw [frontier_halfSpace_eq he0]
    show dot (t • halfSpaceProj e x) e = 0
    have e1 : t • halfSpaceProj e x = t • halfSpaceProj e x + (0 : ℝ) • e := by simp
    rw [e1, dot_add_smul_left, dot_halfSpaceProj he]
    ring

private theorem fderiv_apply_eq_dot_gradient_cmp (v : Vec d → ℝ) (x h : Vec d) :
    fderiv ℝ v x h = dot (gradient v x) h := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  unfold dot gradient
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : Pi.single k (h k) = h k • unitVector k := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Step 35.3, values of `Ext`** (AKM 7856-7864): `|R(π_e x)| ⩽ H r^{k+γ}/k!` on `B_r`. -/
theorem HalfSpace335.abs_ext_le {g : Vec d → ℝ} {k : ℕ} (hk : 1 ≤ k) (hg : ContDiff ℝ k g)
    {e : Vec d} (he : euclideanNorm e = 1) {r γ H : ℝ} (hγ : 0 ≤ γ) (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ ball 0 r ∩ frontier (halfSpace e), ∀ y ∈ ball 0 r ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {x : Vec d} (hx : euclideanNorm x < r) :
    |g (halfSpaceProj e x) - eval (halfSpaceProj e x) (PDE.taylorPoly g k)| ≤
      H * r ^ ((k : ℝ) + γ) / (k.factorial : ℝ) := by
  refine (abs_sub_taylorPoly_le hk hg hγ hH0 hH (segment_halfSpaceProj_mem he hx)).trans ?_
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hH0) hfac.le
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
    ((euclideanNorm_halfSpaceProj_le he x).trans hx.le) (by positivity)

/-- **Step 35.3, gradient of `Ext`** (AKM 7856-7864): `|∇(R ∘ π_e)(x)| ⩽ H r^{k−1+γ}/(k−1)!` on
`B_r`. -/
theorem euclideanNorm_gradient_ext_le {g : Vec d → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hg : ContDiff ℝ k g) {e : Vec d} (he : euclideanNorm e = 1) {r γ H : ℝ} (hγ : 0 < γ)
    (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ ball 0 r ∩ frontier (halfSpace e), ∀ y ∈ ball 0 r ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {x : Vec d} (hx : euclideanNorm x < r) :
    euclideanNorm (gradient (fun y => g (halfSpaceProj e y) -
        eval (halfSpaceProj e y) (PDE.taylorPoly g k)) x) ≤
      H * r ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ) := by
  set R : Vec d → ℝ := fun y => g y - eval y (PDE.taylorPoly g k) with hRdef
  have hRd : Differentiable ℝ R :=
    (hg.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).sub fun y =>
      (hasFDerivAt_eval_mvPolynomial _ y).differentiableAt
  have e0 : (fun y => g (halfSpaceProj e y) - eval (halfSpaceProj e y) (PDE.taylorPoly g k)) =
      fun y => R (halfSpaceProj e y) := rfl
  rw [e0, gradient_comp_halfSpaceProj hRd x]
  set y := halfSpaceProj e x
  set v := gradient R y
  have hproj : v - dot v e • e = halfSpaceProj e v := (halfSpaceProj_apply e v).symm
  rw [hproj]
  refine (euclideanNorm_halfSpaceProj_le he v).trans ?_
  have hfac : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set B := H * r ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ)
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hx.le
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg hH0 (Real.rpow_nonneg hr0 _)) hfac.le
  have hseg := segment_halfSpaceProj_mem he hx
  have hy : euclideanNorm y ≤ r := (euclideanNorm_halfSpaceProj_le he x).trans hx.le
  have hexp : 0 ≤ (k : ℝ) - 1 + γ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hD := abs_fderiv_sub_taylorPoly_le hk hg hγ hH0 hH hseg v
  have hD' : |fderiv ℝ R y v| ≤ B * euclideanNorm v := by
    refine hD.trans ?_
    rw [show B * euclideanNorm v = H * r ^ ((k : ℝ) - 1 + γ) * euclideanNorm v /
      ((k - 1).factorial : ℝ) by rw [div_mul_eq_mul_div]]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) hy hexp) hH0)
      (Real.sqrt_nonneg _)) hfac.le
  have hvv : fderiv ℝ R y v = euclideanNorm v ^ 2 := by
    rw [fderiv_apply_eq_dot_gradient_cmp, sq_euclideanNorm]
    rfl
  rw [hvv, abs_of_nonneg (sq_nonneg _)] at hD'
  have hn := Real.sqrt_nonneg (euclideanSq v)
  change euclideanNorm v ≤ B
  rcases (Real.sqrt_nonneg (euclideanSq v)).eq_or_lt with h | h
  · rw [show euclideanNorm v = 0 from h.symm]; exact hB0
  · nlinarith

/-! ## The comparison (AKM 7865-7876) -/

/-- The constant of the comparison step. -/
def HalfSpace335.comparisonConst (d : ℕ) [NeZero d] (Λ : ℝ) : ℝ :=
  2 + 2 * testPoincareConstant d * (2 * (2 * (2 * (1 + Λ ^ 2))) + 2)

/-- **Steps 35.4-35.5** (AKM 7865-7876): on a bounded open `O ⊆ □_r`, for an `ā`-harmonic
`u ∈ H¹(O)` and `E ∈ H¹(O)` with `|E| ⩽ M₀` and `|∇E| ⩽ M₁` on `O`, the `ā`-harmonic
`v_r ∈ u − E + H¹₀(O)` satisfies `∫_O (u − v_r)² ⩽ C (M₀² + r² M₁²) |O|`: testing gives
`∫|∇u − ∇v_r|² ⩽ C ∫|∇E|²` (`Lemma329.flat_comparison` with `δ = 0`), and Poincaré's inequality
(`setIntegral_sq_le_of_H01`) is applied to `v_r − u + E ∈ H¹₀(O)`. -/
theorem HalfSpace335.exists_comparison [NeZero d] {O : Set (Vec d)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) {r : ℝ} (hr : 0 < r) (hOc : O ⊆ cube 0 r) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    {u : Vec d → ℝ} {Gu : Vec d → Vec d} (hu : H1 O u Gu)
    (hdiv : HasWeakDivergence O (fun x => A.mulVec (Gu x)) (fun _ => 0))
    {E : Vec d → ℝ} {GE : Vec d → Vec d} (hE : H1 O E GE) {M₀ M₁ : ℝ}
    (hE0 : ∀ x ∈ O, |E x| ≤ M₀) (hE1 : ∀ x ∈ O, euclideanNorm (GE x) ≤ M₁) :
    ∃ (w : Vec d → ℝ) (Gw : Vec d → Vec d), H1 O w Gw ∧
      HasWeakDivergence O (fun x => A.mulVec (Gw x)) (fun _ => 0) ∧
      H01 O (fun x => w x - u x + E x) (fun x => Gw x - Gu x + GE x) ∧
      ∫ x in O, (u x - w x) ^ 2 ≤
        comparisonConst d Λ * (M₀ ^ 2 + r ^ 2 * M₁ ^ 2) * volume.real O := by
  have hOm : MeasurableSet O := hOo.measurableSet
  have hfin : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.mpr hfin
  set S := symmetricPart A with hSdef
  have hSt : S.transpose = S := symmetricPart_transpose A
  have hSb : HomogenizedMatrixBounds S Λ := fun ξ => by
    rw [hSdef, dot_symmetricPart_mulVec]; exact hA ξ
  have hdivS := (hasWeakDivergence_mulVec_iff_symmetricPart hu.2.2 A).1 hdiv
  have hSn : ∀ ξ, euclideanNorm (S.mulVec ξ) ≤ Λ * euclideanNorm ξ :=
    euclideanNorm_mulVec_le_of_abs_dot_le hSt (by linarith) fun η => by
      rw [abs_of_nonneg ((euclideanSq_nonneg η).trans (hSb η).1)]; exact (hSb η).2
  obtain ⟨w, Gw, hw1, hwdiv, hw0, hwE⟩ := Lemma329.flat_comparison hOo hOb (b := fun _ => S)
    one_pos hΛ (fun _ _ => aestronglyMeasurable_const) (fun _ _ => hSt)
    (fun _ _ ξ => by rw [one_mul]; exact hSb ξ) (fun _ _ ξ => hSn ξ) hΛ hSt hSb le_rfl
    (fun _ _ ξ => by simp [euclideanNorm, euclideanSq, dot]) hu hdivS hE
  have hwdivA := (hasWeakDivergence_mulVec_iff_symmetricPart hw1.2.2 A).2 hwdiv
  refine ⟨w, Gw, hw1, hwdivA, hw0, ?_⟩
  -- the bounds of `E`
  have iE := hE.1.integrable_sq
  have iGE := integrable_euclideanSq_of_memLp hE.2.1
  have hint0 : ∫ x in O, E x ^ 2 ≤ M₀ ^ 2 * volume.real O := by
    have h := setIntegral_mono_on iE (integrable_const (M₀ ^ 2)) hOm fun x hx => by
      have := hE0 x hx
      nlinarith [abs_nonneg (E x), sq_abs (E x)]
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h
  have hint1 : ∫ x in O, euclideanSq (GE x) ≤ M₁ ^ 2 * volume.real O := by
    have h := setIntegral_mono_on iGE (integrable_const (M₁ ^ 2)) hOm fun x hx => by
      have := hE1 x hx
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h
  have hM1 : 0 ≤ M₁ ^ 2 * volume.real O := by positivity
  -- the gradient of `z = w − u + E`
  set C₁ := 2 * (2 * (1 + Λ ^ 2))
  have hwE' : (∫ x in O, euclideanSq (Gw x - Gu x)) ≤ C₁ * ∫ x in O, euclideanSq (GE x) := by
    refine hwE.trans_eq ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_add, div_one, one_pow, C₁]
  have iGz := integrable_euclideanSq_of_memLp hw0.2.1
  have iGwu := integrable_euclideanSq_of_memLp (hw1.2.1.sub hu.2.1)
  have hGz : (∫ x in O, euclideanSq (Gw x - Gu x + GE x)) ≤
      2 * (∫ x in O, euclideanSq (Gw x - Gu x)) + 2 * ∫ x in O, euclideanSq (GE x) :=
    Lemma329.setIntegral_le_two_add iGz iGwu iGE fun x =>
      Lemma329.euclideanSq_add_le_two _ _
  have hP := setIntegral_sq_le_of_H01 0 hr hOc hw0
  have hC1 : 0 ≤ C₁ := by positivity
  have hcP : 0 ≤ testPoincareConstant d := testPoincareConstant_nonneg d
  have hz : ∫ x in O, (w x - u x + E x) ^ 2 ≤
      testPoincareConstant d * r ^ 2 * ((2 * C₁ + 2) * (M₁ ^ 2 * volume.real O)) := by
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hint1 hC1]
  -- `u − w = E − z`
  have iz := hw0.1.integrable_sq
  have iuw := (hu.1.sub hw1.1).integrable_sq
  have hsplit : ∫ x in O, (u x - w x) ^ 2 ≤
      2 * (∫ x in O, E x ^ 2) + 2 * ∫ x in O, (w x - u x + E x) ^ 2 :=
    Lemma329.setIntegral_le_two_add iuw iE iz fun x => by
      nlinarith [sq_nonneg (E x + (w x - u x + E x))]
  have hM0 : 0 ≤ M₀ ^ 2 * volume.real O := by positivity
  calc ∫ x in O, (u x - w x) ^ 2
      ≤ 2 * (M₀ ^ 2 * volume.real O) +
        2 * (testPoincareConstant d * r ^ 2 * ((2 * C₁ + 2) * (M₁ ^ 2 * volume.real O))) := by
        linarith
    _ ≤ comparisonConst d Λ * (M₀ ^ 2 + r ^ 2 * M₁ ^ 2) * volume.real O := by
        unfold comparisonConst
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        have hX : 0 ≤ testPoincareConstant d * (2 * C₁ + 2) := by positivity
        nlinarith [mul_nonneg hX (mul_nonneg hr2 hM1), mul_nonneg hX hM0]

end QSH
