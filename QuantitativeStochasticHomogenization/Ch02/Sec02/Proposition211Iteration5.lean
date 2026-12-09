import QuantitativeStochasticHomogenization.Ch02.Sec02.Proposition211Iteration4
import QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma27
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17

/-!
# The end of the proof of Proposition 2.11: Lemma 2.7 and `â = ā`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, proof of Proposition 2.11, AKM 4781-4787: "In view of Lemma 2.7, we obtain
`|E[a(□_n)] - â| + |E[a*(□_n)] - â| ≤ C 3^{-nα/2}`. Comparing this to Definition 1.2, we see that
`â = ā`. Therefore (2.63) is the same as (2.29)."

* `â` is symmetric with `Id ≤ â ≤ Λ Id`, as the limit of the `ā_n` and (2.42)
  (`propIter_limit_symm_bounds`), so Lemma 2.7 applies to `â`;
* Lemma 2.7 for each coefficient field, with `sup_{p ∈ B₁} J(□_n, p, âp) ≤ 2^d Σᵢ J(□_n, eᵢ, âeᵢ)`
  (a nonnegative quadratic form in `p`), and the expectation with (2.63):
  `E|a(□_n) - â| ≤ C 3^{-nα/2}` (`propIter_estimate_lemma_2_7`);
* Definition 1.2: `E μ(□_n, e) = ½ e·E[a(□_n)]e → μ̄(e) = ½ e·āe`, so `e·âe = e·āe` and `â = ā`
  (`propIter_tendsto_expectedDirichletEnergy`, `propIter_eq_of_dot_eq`);
* (2.29) in the form of `proposition_2_11` (`propIter_estimate_2_29`), with `α` replaced by
  `min α ½`.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Matrices -/

theorem propIter_half_unitVector_mem (j : Fin d) :
    (1 / 2 : ℝ) • unitVector j ∈ originBall d 1 := by
  refine mem_originBall_of_euclideanSq_lt_one ?_
  rw [euclideanSq_smul, euclideanSq_unitVector]
  norm_num

/-- `|p·Np| ≤ d² |N| |p|²` for the Frobenius norm `|N|`. -/
theorem propIter_abs_dot_mulVec_le (N : Mat d) (p : Vec d) :
    |dot p (N.mulVec p)| ≤ (d : ℝ) ^ 2 * (frobeniusNorm N * euclideanSq p) := by
  have hent : ∀ i j, |N i j| ≤ frobeniusNorm N := fun i j => by
    unfold frobeniusNorm frobeniusSq
    refine Real.abs_le_sqrt ?_
    rw [sq]
    calc N i j * N i j ≤ ∑ j', N i j' * N i j' :=
          Finset.single_le_sum (f := fun j' => N i j' * N i j') (fun j' _ => mul_self_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', N i' j' * N i' j' :=
          Finset.single_le_sum (f := fun i' => ∑ j', N i' j' * N i' j')
            (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hpp : ∀ i j, |p i| * |p j| ≤ euclideanSq p := fun i j => by
    have hi := sq_apply_le_euclideanSq' p i
    have hj := sq_apply_le_euclideanSq' p j
    nlinarith [sq_abs (p i), sq_abs (p j), sq_nonneg (|p i| - |p j|)]
  have hF0 : 0 ≤ frobeniusNorm N := Real.sqrt_nonneg _
  have e : dot p (N.mulVec p) = ∑ i, ∑ j, p i * (N i j * p j) := by
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [e]
  calc |∑ i, ∑ j, p i * (N i j * p j)| ≤ ∑ i, |∑ j, p i * (N i j * p j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |p i * (N i j * p j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, frobeniusNorm N * euclideanSq p :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul]
          calc |p i| * (|N i j| * |p j|) = |N i j| * (|p i| * |p j|) := by ring
            _ ≤ frobeniusNorm N * euclideanSq p :=
                mul_le_mul (hent i j) (hpp i j) (by positivity) hF0
    _ = (d : ℝ) ^ 2 * (frobeniusNorm N * euclideanSq p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Two symmetric matrices with the same quadratic form are equal. -/
theorem propIter_eq_of_dot_eq {A B : Mat d} (hA : A.transpose = A) (hB : B.transpose = B)
    (h : ∀ e : Vec d, dot e (A.mulVec e) = dot e (B.mulVec e)) : A = B := by
  have hdot : ∀ x y : Vec d, dot x y = x ⬝ᵥ y := fun _ _ => rfl
  have hdu : ∀ (i : Fin d) (w : Vec d), unitVector i ⬝ᵥ w = w i := fun i w => by
    simp [dotProduct, unitVector, Pi.single_apply]
  ext i j
  have h1 := h (unitVector i + unitVector j)
  have h2 := h (unitVector i)
  have h3 := h (unitVector j)
  simp only [hdot, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hdu,
    mulVec_unitVector_apply_entry] at h1 h2 h3
  have sA := congrFun (congrFun hA i) j
  have sB := congrFun (congrFun hB i) j
  rw [Matrix.transpose_apply] at sA sB
  linarith

/-! ## The limit `â` of the `ā_n` -/

/-- The entries of `M_n` converge to those of `L` if `|L p - M_n p|² ≤ b_n → 0` on `B₁`. -/
theorem propIter_limit_entries {M : ℕ → Mat d} {L : Mat d} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hL : ∀ n : ℕ, ∀ p ∈ originBall d 1, euclideanSq (L.mulVec p - (M n).mulVec p) ≤ b n)
    (i j : Fin d) : Tendsto (fun n => M n i j) atTop (𝓝 (L i j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hb.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 4 by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  show dist (M n i j) (L i j) < ε
  have h2 := hL n _ (propIter_half_unitVector_mem j)
  have hv : L.mulVec ((1 / 2 : ℝ) • unitVector j) - (M n).mulVec ((1 / 2 : ℝ) • unitVector j) =
      (1 / 2 : ℝ) • (L - M n).mulVec (unitVector j) := by
    simp only [Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub]
  rw [hv, euclideanSq_smul] at h2
  have h3 := sq_apply_le_euclideanSq' ((L - M n).mulVec (unitVector j)) i
  rw [mulVec_unitVector_apply_entry, Matrix.sub_apply] at h3
  have h4 := hN n hn
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_lt_of_sq_lt_sq (by linarith) hε.le

/-- The limit of symmetric matrices with `Id ≤ M_n ≤ Λ Id` is symmetric with `Id ≤ L ≤ Λ Id`
(fill: (2.42) passes to the limit `â`, needed to apply Lemma 2.7 to `â`). -/
theorem propIter_limit_symm_bounds {M : ℕ → Mat d} {L : Mat d} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hL : ∀ n : ℕ, ∀ p ∈ originBall d 1, euclideanSq (L.mulVec p - (M n).mulVec p) ≤ b n)
    (hMt : ∀ n, (M n).transpose = M n)
    (hMb : ∀ n (ξ : Vec d), euclideanSq ξ ≤ dot ξ ((M n).mulVec ξ) ∧
      dot ξ ((M n).mulVec ξ) ≤ Λ * euclideanSq ξ) :
    L.transpose = L ∧ ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (L.mulVec ξ) ∧
      dot ξ (L.mulVec ξ) ≤ Λ * euclideanSq ξ := by
  have hE := propIter_limit_entries hb hL
  refine ⟨?_, fun ξ => ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    refine tendsto_nhds_unique (hE j i) ((hE i j).congr fun n => ?_)
    have h := congrFun (congrFun (hMt n) i) j
    rw [Matrix.transpose_apply] at h
    exact h.symm
  · have hq : Tendsto (fun n => dot ξ ((M n).mulVec ξ)) atTop (𝓝 (dot ξ (L.mulVec ξ))) := by
      simp only [dot, Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun i _ =>
        (tendsto_finsetSum _ fun j _ => (hE i j).mul_const _).const_mul _
    exact ⟨ge_of_tendsto' hq fun n => (hMb n ξ).1, le_of_tendsto' hq fun n => (hMb n ξ).2⟩

/-! ## Lemma 2.7 for `â` -/

/-- **Lemma 2.7 for `â`, in expectation** (AKM 4781-4784): for every `Λ ≥ 1` there are
`α(d, Λ) > 0` and `C(d, Λ) < ∞` such that, for every law satisfying (0.10)–(0.11), the matrix
`â` of (2.63) is symmetric with `Id ≤ â ≤ Λ Id`, satisfies (2.63), and, for every coefficient
field, `|a(□_n) - â| + |a*(□_n) - â| ≤ C (2^d Σᵢ J(□_n, eᵢ, âeᵢ))^{1/2}` (Lemma 2.7, with the
supremum over `B₁` of the nonnegative quadratic form `p ↦ J(□_n, p, âp)` bounded by its values
at the `eᵢ`; fill); hence `E|a(□_n) - â| ≤ C 3^{-nα/2}` (fill: `2tY ≤ Y² + t²` with
`t = 3^{-nα/2}` in place of the square root of the expectation). -/
theorem propIter_estimate_lemma_2_7 [NeZero d] :
    ∀ Λ : ℝ, 1 ≤ Λ → ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ A : Mat d,
        A.transpose = A ∧
        (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧
          dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) ∧
        (∀ n : ℕ, ∀ p ∈ originBall d 1,
          ∫ a, dualityDefect a (triadicCube d n) p (A.mulVec p) ∂P ≤
            C * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
        (∀ (n : ℕ) (a : CoefficientField d Λ),
          frobeniusNorm (coarseMatrix a (triadicCube d n) - A) +
              frobeniusNorm (coarseDualMatrix a (triadicCube d n) - A) ≤
            C * Real.sqrt (2 ^ d * ∑ i, dualityDefect a (triadicCube d n) (unitVector i)
              (A.mulVec (unitVector i)))) ∧
        ∀ n : ℕ, Integrable (fun a => frobeniusNorm (coarseMatrix a (triadicCube d n) - A)) P ∧
          ∫ a, frobeniusNorm (coarseMatrix a (triadicCube d n) - A) ∂P ≤
            C * (3 : ℝ) ^ (-((n : ℝ) * (α / 2))) := by
  intro Λ hΛ
  obtain ⟨α, C63, hα, hC63, h63⟩ := propIter_estimate_2_63 (d := d) Λ hΛ
  obtain ⟨C27, hC27, h27⟩ := lemma_2_7 (d := d) (Λ := Λ)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (C27 ^ 2 * (2 ^ d * ((d : ℝ) * (4 * C63))) + 1) / 2 :=
    ⟨_, rfl⟩
  have hK : 0 ≤ K := by
    rw [hKdef]
    exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)))) zero_le_one) (by norm_num)
  obtain ⟨Cm, hCmdef⟩ : ∃ Cm : ℝ, Cm = max (max C63 C27) K := ⟨_, rfl⟩
  have hC63m : C63 ≤ Cm := by rw [hCmdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hC27m : C27 ≤ Cm := by rw [hCmdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hKm : K ≤ Cm := by rw [hCmdef]; exact le_max_right _ _
  refine ⟨α, Cm, hα, hC63.trans hC63m, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨A, hAn, hJ⟩ := h63 P hP
  -- (2.42) passes to the limit
  have hb : Tendsto (fun n : ℕ => C63 * (3 : ℝ) ^ (-((n : ℝ) * α))) atTop (𝓝 0) := by
    have hρ1 : (3 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      hρ1).const_mul C63
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [three_rpow_neg_nat_mul]
  obtain ⟨hAt, hAb⟩ := propIter_limit_symm_bounds
    (M := fun n => averagedDualMatrix P (triadicCube d n)) hb hAn
    (fun n => (averagedDualMatrix_bounds P (isOpen_triadicCube' n) (isBounded_triadicCube n)
      (convex_triadicCube n) (triadicCube_nonempty n) hΛ).1)
    (fun n ξ => (averagedDualMatrix_bounds P (isOpen_triadicCube' n) (isBounded_triadicCube n)
      (convex_triadicCube n) (triadicCube_nonempty n) hΛ).2 ξ)
  -- Lemma 2.7 for each field, with the supremum bounded by the values at the `eᵢ`
  have hpt : ∀ (n : ℕ) (a : CoefficientField d Λ),
      frobeniusNorm (coarseMatrix a (triadicCube d n) - A) +
          frobeniusNorm (coarseDualMatrix a (triadicCube d n) - A) ≤
        C27 * Real.sqrt (2 ^ d * ∑ i, dualityDefect a (triadicCube d n) (unitVector i)
          (A.mulVec (unitVector i))) := fun n a => by
    have hUo := isOpen_triadicCube' (d := d) n
    have hUb := isBounded_triadicCube (d := d) n
    have hUc := convex_triadicCube (d := d) n
    have hne := triadicCube_nonempty (d := d) n
    obtain ⟨-, h⟩ := h27 A hAt hAb a (triadicCube d n) hUo hUb hUc hne
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC27)
    refine csSup_le ((Set.nonempty_of_mem zero_mem_originBall).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Real.sqrt_le_sqrt (quadratic_le_two_pow_sum
      (f := fun x => dualityDefect a (triadicCube d n) x (A.mulVec x))
      (fun x => dualityDefect_nonneg_all a hUo hUb hUc hne _ _)
      (fun x y => dualityDefect_mulVec_parallelogram a hUo hUb hUc hne A x y)
      (fun t x => by
        simp only [Matrix.mulVec_smul]
        exact dualityDefect_smul_smul a hUo hUb hUc hne t x _)
      (euclideanSq_le_one_of_mem_originBall hp))
  -- `E[J(□_n, eᵢ, âeᵢ)] = 4 E[J(□_n, eᵢ/2, âeᵢ/2)] ≤ 4 C 3^{-nα}` by (2.63)
  have hJe : ∀ (n : ℕ) (i : Fin d),
      ∫ a, dualityDefect a (triadicCube d n) (unitVector i) (A.mulVec (unitVector i)) ∂P ≤
        4 * (C63 * (3 : ℝ) ^ (-((n : ℝ) * α))) := fun n i => by
    have e := integral_dualityDefect_smul (P := P) (isOpen_triadicCube' n)
      (isBounded_triadicCube n) (convex_triadicCube n) (triadicCube_nonempty n) A 2
      ((1 / 2 : ℝ) • unitVector i)
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at e
    rw [e]
    have h1 := hJ n _ (propIter_half_unitVector_mem i)
    calc (2 : ℝ) ^ 2 * ∫ a, dualityDefect a (triadicCube d n) ((1 / 2 : ℝ) • unitVector i)
          (A.mulVec ((1 / 2 : ℝ) • unitVector i)) ∂P ≤
        2 ^ 2 * (C63 * (3 : ℝ) ^ (-((n : ℝ) * α))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * (C63 * (3 : ℝ) ^ (-((n : ℝ) * α))) := by norm_num
  refine ⟨A, hAt, hAb, fun n p hp => (hJ n p hp).trans (mul_le_mul_of_nonneg_right hC63m
    (Real.rpow_nonneg (by norm_num) _)), fun n a => (hpt n a).trans
    (mul_le_mul_of_nonneg_right hC27m (Real.sqrt_nonneg _)), fun n => ?_⟩
  -- the expectation
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (3 : ℝ) ^ (-((n : ℝ) * (α / 2))) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; exact Real.rpow_pos_of_pos (by norm_num) _
  have htt : t * t = (3 : ℝ) ^ (-((n : ℝ) * α)) := by
    rw [htdef, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  obtain ⟨S, hSdef⟩ : ∃ S : CoefficientField d Λ → ℝ, S = fun a => 2 ^ d * ∑ i,
      dualityDefect a (triadicCube d n) (unitVector i) (A.mulVec (unitVector i)) := ⟨_, rfl⟩
  have hJi : ∀ i : Fin d, Integrable (fun a =>
      dualityDefect a (triadicCube d n) (unitVector i) (A.mulVec (unitVector i))) P := fun i =>
    integrable_dualityDefect_all hΛ0 hUo hUb hUc hne _ _
  have hSi : Integrable S P := by
    rw [hSdef]
    exact (integrable_finsetSum _ fun i _ => hJi i).const_mul _
  have hS0 : ∀ a, 0 ≤ S a := fun a => by
    rw [hSdef]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => dualityDefect_nonneg_all a hUo hUb hUc hne _ _)
  set Y : CoefficientField d Λ → ℝ :=
    fun a => frobeniusNorm (coarseMatrix a (triadicCube d n) - A) with hYdef
  have hYm : Measurable Y :=
    measurable_frobeniusNorm_coarseMatrix_sub hΛ0 (volume_triadicCube_ne_top d n) A
  have hY0 : ∀ a, 0 ≤ Y a := fun a => Real.sqrt_nonneg _
  have hY2 : ∀ a, Y a ^ 2 ≤ C27 ^ 2 * S a := fun a => by
    have h1 : Y a ≤ C27 * Real.sqrt (S a) := by
      have h := hpt n a
      have h0 : 0 ≤ frobeniusNorm (coarseDualMatrix a (triadicCube d n) - A) :=
        Real.sqrt_nonneg _
      rw [hSdef]
      show frobeniusNorm (coarseMatrix a (triadicCube d n) - A) ≤ _
      linarith
    calc Y a ^ 2 ≤ (C27 * Real.sqrt (S a)) ^ 2 := pow_le_pow_left₀ (hY0 a) h1 2
      _ = C27 ^ 2 * S a := by rw [mul_pow, Real.sq_sqrt (hS0 a)]
  have hamgm : ∀ (s : ℝ) a, 2 * s * Y a ≤ C27 ^ 2 * S a + s ^ 2 := fun s a => by
    nlinarith [sq_nonneg (Y a - s), hY2 a]
  have hYi : Integrable Y P := by
    refine ((hSi.const_mul (C27 ^ 2)).add (integrable_const 1)).div_const 2 |>.mono'
      hYm.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (hY0 a)]
    have := hamgm 1 a
    show Y a ≤ (C27 ^ 2 * S a + 1) / 2
    linarith
  refine ⟨hYi, ?_⟩
  have hm : ∫ a, 2 * t * Y a ∂P ≤ ∫ a, (C27 ^ 2 * S a + t ^ 2) ∂P :=
    integral_mono (hYi.const_mul (2 * t))
      ((hSi.const_mul (C27 ^ 2)).add (integrable_const (t ^ 2))) fun a => hamgm t a
  rw [integral_const_mul, integral_add (hSi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hm
  have hSI : ∫ a, S a ∂P ≤ 2 ^ d * ((d : ℝ) * (4 * (C63 * (t * t)))) := by
    simp only [hSdef]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hJi i]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i, ∫ a, dualityDefect a (triadicCube d n) (unitVector i)
          (A.mulVec (unitVector i)) ∂P ≤ ∑ _i : Fin d, 4 * (C63 * (t * t)) :=
          Finset.sum_le_sum fun i _ => (hJe n i).trans (le_of_eq (by rw [htt]))
      _ = (d : ℝ) * (4 * (C63 * (t * t))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 := mul_le_mul_of_nonneg_left hSI (sq_nonneg C27)
  have e6 : 2 * t * (K * t) =
      C27 ^ 2 * (2 ^ d * ((d : ℝ) * (4 * (C63 * (t * t))))) + t ^ 2 := by
    rw [hKdef]; ring
  have h6 : 2 * t * ∫ a, Y a ∂P ≤ 2 * t * (K * t) := by linarith
  have h7 := le_of_mul_le_mul_left h6 (mul_pos two_pos ht)
  rw [← htdef]
  exact h7.trans (mul_le_mul_of_nonneg_right hKm ht.le)

/-! ## Definition 1.2 and `â = ā` -/

/-- "Comparing this to Definition 1.2" (AKM 4786): if `E|a(□_n) - A| ≤ c_n → 0`, then
`E μ(□_n, e) = ½ e·E[a(□_n)]e → ½ e·Ae` (fill: `|e·Ne| ≤ d² |N| |e|²`). -/
theorem propIter_tendsto_expectedDirichletEnergy [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) (A : Mat d) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hY : ∀ n : ℕ,
      Integrable (fun a => frobeniusNorm (coarseMatrix a (triadicCube d n) - A)) P ∧
        ∫ a, frobeniusNorm (coarseMatrix a (triadicCube d n) - A) ∂P ≤ c n)
    (e : Vec d) :
    Tendsto (fun n => expectedDirichletEnergy P n e) atTop
      (𝓝 ((1 / 2 : ℝ) * dot e (A.mulVec e))) := by
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * euclideanSq e) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; have := euclideanSq_nonneg e; positivity
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 / 2 : ℝ) * dot e (A.mulVec e) := ⟨_, rfl⟩
  have hpt : ∀ (n : ℕ) (a : CoefficientField d Λ),
      |dirichletEnergy a (triadicCube d n) e - c0| ≤
        K * frobeniusNorm (coarseMatrix a (triadicCube d n) - A) := fun n a => by
    have h := propIter_abs_dot_mulVec_le (coarseMatrix a (triadicCube d n) - A) e
    rw [Matrix.sub_mulVec, dot_sub_right_eq] at h
    rw [dirichletEnergy_eq_coarseMatrix a (volume_triadicCube_ne_zero d n)
      (volume_triadicCube_ne_top d n) hΛ0, hc0, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hK]
    linarith
  have hbd : ∀ n : ℕ, |expectedDirichletEnergy P n e - c0| ≤ K * c n := fun n => by
    obtain ⟨hYi, hYc⟩ := hY n
    have hμ := integrable_dirichletEnergy_triadicCube (P := P) hΛ0 n e
    have h1 : ∫ a, dirichletEnergy a (triadicCube d n) e ∂P ≤
        ∫ a, (c0 + K * frobeniusNorm (coarseMatrix a (triadicCube d n) - A)) ∂P :=
      integral_mono hμ ((integrable_const _).add (hYi.const_mul K)) fun a => by
        have := (abs_le.mp (hpt n a)).2
        dsimp only
        linarith
    have h2 : ∫ a, (c0 - K * frobeniusNorm (coarseMatrix a (triadicCube d n) - A)) ∂P ≤
        ∫ a, dirichletEnergy a (triadicCube d n) e ∂P :=
      integral_mono ((integrable_const _).sub (hYi.const_mul K)) hμ fun a => by
        have := (abs_le.mp (hpt n a)).1
        dsimp only
        linarith
    rw [integral_add (integrable_const _) (hYi.const_mul K), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    rw [integral_sub (integrable_const _) (hYi.const_mul K), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hYc hK0
    unfold expectedDirichletEnergy
    rw [abs_le]
    constructor <;> linarith
  have hlo : Tendsto (fun n => c0 - K * c n) atTop (𝓝 c0) := by
    have h := (hc.const_mul K).const_sub c0
    rwa [mul_zero, sub_zero] at h
  have hhi : Tendsto (fun n => c0 + K * c n) atTop (𝓝 c0) := by
    have h := (hc.const_mul K).const_add c0
    rwa [mul_zero, add_zero] at h
  rw [← hc0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
  · have h := abs_le.mp (hbd n)
    dsimp only
    linarith [h.1]
  · have h := abs_le.mp (hbd n)
    dsimp only
    linarith [h.2]

/-- **The end of the proof of Proposition 2.11** (AKM 4781-4787): for every `Λ ≥ 1` there are
`α(d, Λ) ∈ (0, ½]` and `C(d, Λ) < ∞` such that, for every law satisfying (0.10)–(0.11) and every
`n`, `sup_{p ∈ B₁} E[J(□_n, p, ā p)] ≤ C 3^{-nα}` (2.29), the supremum of a set bounded above of
expectations of integrable variables. By Lemma 2.7, `E|a(□_n) - â| ≤ C 3^{-nα/2}`; compared with
Definition 1.2 (`E μ(□_n, e) → ½ e·āe`), `e·âe = e·āe` for every `e`, so `â = ā` and (2.63) is
(2.29). The exponent is `min α ½` (fill: the statement asks `α ≤ ½`). -/
theorem propIter_estimate_2_29 [NeZero d] :
    ∀ Λ : ℝ, 1 ≤ Λ → ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        (∀ p ∈ originBall d 1, Integrable (fun a =>
          dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p)) P) ∧
        BddAbove (Set.range fun p : originBall d 1 =>
          ∫ a, dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) ∂P) ∧
        ⨆ p : originBall d 1,
            ∫ a, dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) ∂P ≤
          C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  intro Λ hΛ
  obtain ⟨α, C, hα, hC, h⟩ := propIter_estimate_lemma_2_7 (d := d) Λ hΛ
  refine ⟨min α (1 / 2), C, lt_min hα (by norm_num), min_le_right _ _, hC, fun P hP n => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  obtain ⟨A, hAt, -, hJ, -, hY⟩ := h P hP
  -- comparison with Definition 1.2
  have hc : Tendsto (fun n : ℕ => C * (3 : ℝ) ^ (-((n : ℝ) * (α / 2)))) atTop (𝓝 0) := by
    have hρ1 : (3 : ℝ) ^ (-(α / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      hρ1).const_mul C
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [three_rpow_neg_nat_mul]
  have hAeq : A = homogenizedMatrix P := by
    refine propIter_eq_of_dot_eq hAt (homogenizedMatrix_transpose hP hΛ0) fun e => ?_
    have h1 := propIter_tendsto_expectedDirichletEnergy hP hΛ A hc hY e
    have h2 := tendsto_expectedDirichletEnergy hP hΛ0 e
    have h3 := tendsto_nhds_unique h2 h1
    rw [limitDirichletEnergy_eq_homogenizedMatrix hP hΛ0] at h3
    linarith
  rw [← hAeq]
  have hle : ∀ p ∈ originBall d 1, ∫ a, dualityDefect a (triadicCube d n) p (A.mulVec p) ∂P ≤
      C * (3 : ℝ) ^ (-((n : ℝ) * min α (1 / 2))) := fun p hp => by
    refine (hJ n p hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hC)
    have := mul_le_mul_of_nonneg_left (min_le_left α (1 / 2)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  refine ⟨fun p _ => integrable_dualityDefect_all hΛ0 (isOpen_triadicCube' n)
    (isBounded_triadicCube n) (convex_triadicCube n) (triadicCube_nonempty n) p _,
    ⟨C * (3 : ℝ) ^ (-((n : ℝ) * min α (1 / 2))), ?_⟩, ciSup_le fun p => hle p p.2⟩
  rintro _ ⟨p, rfl⟩
  exact hle p p.2

end QSH
