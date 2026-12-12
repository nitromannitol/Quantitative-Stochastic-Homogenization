import QuantitativeStochasticHomogenization.Ch03.Sec05.GrowthIterationHalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec05.Implication346HalfSpaceRandom
import QuantitativeStochasticHomogenization.Ch03.Sec05.Equation350HalfSpace

/-!
# The half balls as a `Family347`, and the data term of (3.146) (plan row H11a1)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), Steps 1–2 of the proof of (3.47) (AKM 6157-6262) on the half balls
`E_r = B_r ∩ H_e`: the inputs of `HalfSpace347.steps_12_347` (GrowthIterationHalfSpace.lean).

* `family347_halfBall`: the half balls are a `Family347` with `D = d/2`
  (`memLp_eval_halfBall`, `scalarRms_halfBall_homogeneousComponent`, `scalarRms_halfBall_dir_le`).
  The (3.27) hypothesis `h27` of `steps_12_347` on `E_r` is
  `scalarRms_homogeneousComponents_halfBall (k + 1)` (its second part).
* `flatness_le_of_3146` and `H50_halfSpace`: the hypothesis `H50` of `steps_12_347` from (3.146)
  at `m = k + 1` (`HalfSpace350.equation_3_50_halfSpace`).

Filled gap (G9: the data term of (3.146)): for `u ∈ A_k(H_e)` with trace `Q` (`deg Q ⩽ k`), the
right side of (3.146) has the data term
`C r^{k+γ} [∇^k Q]_{C^{0,γ}} + C r^{−δ} (‖u − Q(0)‖_{L̲²(E_r)} + r ‖∇_{e⊥} Q‖_{L^∞(B_r ∩ ∂H_e)})`.
The print does not say how Steps 1–2 absorb it. Here: `[∇^k Q]_{C^{0,γ}} = 0`
(`iteratedHolderSeminorm_poly`), `‖u − Q(0)‖ ⩽ ‖u‖ + |Q(0)|`, and for `r ⩾ 1`,
`r |∇Q| ⩽ K_Q r^k` on `B_r` (`euclideanNorm_gradient_poly_le`) and `|Q(0)| ⩽ |Q(0)| r^k`, so the
data term is at most `C r^{−δ} ‖u‖_{L̲²(E_r)} + C K'_Q r^{k−δ}` with
`K'_Q = |Q(0)| + K_Q` (`polyDataConst`). The first part is the term of (3.51); the second is the
extra term `C₆ r^{k−δ}` of `H50` in `steps_12_347`.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace347

open HalfSpace346 (memLp_eval_halfBall)
open HalfSpace338 (scalarRms_const_of)

variable {n : ℕ}

/-- **The half balls `E_r = B_r ∩ H_e` are a `Family347`**, with `D = d/2`. -/
theorem family347_halfBall {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    Family347 (fun r => ball (0 : Vec (n + 1)) r ∩ halfSpace e) (((n + 1 : ℕ) : ℝ) / 2) where
  memLp Q r := (memLp_eval_halfBall Q e r).1
  hom m Q r hr := by
    have h := HalfSpace346.scalarRms_halfBall_homogeneousComponent he m Q hr 1
    simpa only [mul_one] using h
  ratio r t hr hrt f hf := scalarRms_halfBall_dir_le he hr hrt hf.integrable_sq

/-! ## The data term of (3.146) (filled gap G9) -/

/-- The constant `K'_Q = |Q(0)| + ∑_i ∑_s |coeff_s (∂_i Q)|` of the data term (module
docstring). -/
def polyDataConst {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) : ℝ :=
  |eval 0 Q| + ∑ i, ∑ s ∈ (pderiv i Q).support, |(pderiv i Q).coeff s|

theorem polyDataConst_nonneg {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) : 0 ≤ polyDataConst Q :=
  add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- `[∇^k Q]_{C^{0,γ}(S)} = 0` for a polynomial of degree at most `k`. -/
theorem iteratedHolderSeminorm_poly {d k : ℕ} {γ : ℝ} (S : Set (Vec d))
    {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k) :
    iteratedHolderSeminorm k γ S (fun x => eval x Q) = 0 := by
  refine (iteratedHolderSeminorm_sub_poly S (contDiff_eval_mvPolynomial Q) hQ).symm.trans ?_
  simp [iteratedHolderSeminorm]

/-- `|∇Q(x)| ⩽ K_Q r^{k−1}` for `deg Q ⩽ k`, `r ⩾ 1`, `|x| ⩽ r`. -/
theorem euclideanNorm_gradient_poly_le {d k : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hQ : Q.totalDegree ≤ k) {r : ℝ} (hr : 1 ≤ r) {x : Vec d} (hx : euclideanNorm x ≤ r) :
    euclideanNorm (gradient (fun y => eval y Q) x) ≤
      (∑ i, ∑ s ∈ (pderiv i Q).support, |(pderiv i Q).coeff s|) * r ^ (k - 1) := by
  have hg : gradient (fun y => eval y Q) x = fun i => eval x (pderiv i Q) := by
    funext i
    show coordinateDerivative i (fun y => eval y Q) x = _
    rw [coordinateDerivative_eval_mvPolynomial]
  rw [hg, Finset.sum_mul]
  refine (euclideanNorm_le_sum_abs_apply _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hdeg : (pderiv i Q).totalDegree ≤ k - 1 := by
    have h := totalDegree_foldr_pderiv_le [i] Q
    simp only [List.foldr_cons, List.foldr_nil, List.length_singleton] at h
    omega
  exact abs_eval_mvPolynomial_le hdeg hr hx

/-- `‖∇_{e⊥} Q‖_{L^∞(B_r ∩ ∂H_e)} ⩽ K_Q r^{k−1}` for `deg Q ⩽ k`, `r ⩾ 1`. -/
theorem tangentialGradientSup_poly_le {d k : ℕ} {e : Vec d} (he : euclideanNorm e = 1)
    {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) (fun x => eval x Q) ≤
      ENNReal.ofReal ((∑ i, ∑ s ∈ (pderiv i Q).support, |(pderiv i Q).coeff s|) *
        r ^ (k - 1)) :=
  (HalfSpace350.tangentialGradientSup_le he _ _).trans (iSup₂_le fun _ hx =>
    ENNReal.ofReal_le_ofReal (euclideanNorm_gradient_poly_le hQ hr
      (mem_ball_zero_iff'.1 hx.1).le))

/-- **`H50` from (3.146)** (filled gap G9, module docstring): (3.146) at `m = k + 1` for `u` with
trace `Q` of degree at most `k` (`1 ⩽ k`, `r ⩾ 1`) gives
`E_{k+1}(θr) ⩽ ¼ θ^{k+2−δ/2} E_{k+1}(r) + C r^{−δ} ‖u‖_{L̲²(E_r)} + C K'_Q r^{k−δ}`
on `E_r = B_r ∩ H_e`. -/
theorem flatness_le_of_3146 {e : Vec (n + 1)} (he : euclideanNorm e = 1) {A : Mat (n + 1)}
    {k : ℕ} (hk : 1 ≤ k) {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : Q.totalDegree ≤ k)
    {θ C δ γ r : ℝ} (hθ0 : 0 < θ) (hC : 0 ≤ C) (hr : 1 ≤ r) {u : Vec (n + 1) → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    (h : ENNReal.ofReal (familyFlatness A (k + 1) (fun t => ball 0 t ∩ halfSpace e) u
        (θ * r)) ≤
      ENNReal.ofReal (1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
        familyFlatness A (k + 1) (fun t => ball 0 t ∩ halfSpace e) u r) +
      ENNReal.ofReal (C * r ^ ((k : ℝ) + γ)) *
        iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) (fun x => eval x Q) +
      ENNReal.ofReal (C * r ^ (-δ)) *
        (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval 0 Q)) +
          ENNReal.ofReal r *
            tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) (fun x => eval x Q))) :
    familyFlatness A (k + 1) (fun t => ball 0 t ∩ halfSpace e) u (θ * r) ≤
      1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
        familyFlatness A (k + 1) (fun t => ball 0 t ∩ halfSpace e) u r +
      C * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) u +
      C * polyDataConst Q * r ^ ((k : ℝ) - δ) := by
  set F := familyFlatness A (k + 1) (fun t => ball 0 t ∩ halfSpace e) u r with hF
  set K := ∑ i, ∑ s ∈ (pderiv i Q).support, |(pderiv i Q).coeff s| with hK
  set S := scalarRms volume (ball 0 r ∩ halfSpace e) u with hS
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF0 : 0 ≤ F := familyFlatness_nonneg _ _ _ _ _
  have hS0 : 0 ≤ S := scalarRms_nonneg _ _
  have hrδ : 0 ≤ r ^ (-δ) := Real.rpow_nonneg hr0.le _
  have hθn : 0 ≤ θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) := Real.rpow_nonneg hθ0.le _
  rw [iteratedHolderSeminorm_poly _ hQ, mul_zero, add_zero] at h
  -- `‖u − Q(0)‖ ⩽ ‖u‖ + |Q(0)|`
  have hc : MemLp (fun _ => eval 0 Q) 2 (volume.restrict (ball (0 : Vec (n + 1)) r ∩
      halfSpace e)) := by
    have h1 := (memLp_eval_halfBall (MvPolynomial.C (eval 0 Q)) e r).1
    simpa only [eval_C] using h1
  have hv := measureReal_halfBall_dir_pos he hr0
  have hsub : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval 0 Q) ≤
      S + |eval 0 Q| := by
    refine (scalarRms_sub_le hu hc).trans (le_of_eq ?_)
    rw [scalarRms_const_of (fun h0 => hv.ne' (by simp [Measure.real, h0]))
      ((isBounded_ball 0 r).subset inter_subset_left).measure_lt_top.ne]
  have hkey : ENNReal.ofReal (C * r ^ (-δ)) *
      (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - eval 0 Q)) +
        ENNReal.ofReal r *
          tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) (fun x => eval x Q)) ≤
      ENNReal.ofReal (C * r ^ (-δ) * ((S + |eval 0 Q|) + r * (K * r ^ (k - 1)))) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC hrδ),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hr0.le]
    exact mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hsub)
      (mul_le_mul' le_rfl (tangentialGradientSup_poly_le he hQ hr)))
  have h2 := h.trans (add_le_add le_rfl hkey)
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hθn) hF0) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans ?_
  -- `r^{−δ} (|Q(0)| + r K r^{k−1}) ⩽ K'_Q r^{k−δ}`
  have hrk : r * r ^ (k - 1) = r ^ k := by
    rw [← pow_succ']; congr 1; omega
  have hrk1 : 1 ≤ r ^ k := one_le_pow₀ hr
  have hrkδ : r ^ (-δ) * r ^ k = r ^ ((k : ℝ) - δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; ring_nf
  have hQ0 : |eval 0 Q| ≤ |eval 0 Q| * r ^ k := le_mul_of_one_le_right (abs_nonneg _) hrk1
  have e1 : C * r ^ (-δ) * ((S + |eval 0 Q|) + r * (K * r ^ (k - 1))) =
      C * r ^ (-δ) * S + C * r ^ (-δ) * (|eval 0 Q| + K * (r * r ^ (k - 1))) := by ring
  have e2 : C * polyDataConst Q * r ^ ((k : ℝ) - δ) =
      C * r ^ (-δ) * ((|eval 0 Q| + K) * r ^ k) := by
    rw [← hrkδ, polyDataConst, ← hK]; ring
  rw [e1, e2, hrk]
  have h3 : |eval 0 Q| + K * r ^ k ≤ (|eval 0 Q| + K) * r ^ k := by nlinarith
  have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hrδ)
  linarith

/-- **`H50` of `steps_12_347` on half balls above the random scale** (filled gap G9; (3.146) at
`m = k + 1`, `HalfSpace350.equation_3_50_halfSpace` with `γ = 1`): for `u` `a`-harmonic in
every `E_R` with trace `Q` of degree at most `k` on `B_R ∩ ∂H_e`, and every `r ⩾ X`,
`E_{k+1}(θ_k r) ⩽ ¼ θ_k^{k+2−δ/2} E_{k+1}(r) + C_k r^{−δ} ‖u‖_{L̲²(E_r)} + C_k K'_Q r^{k−δ}`. -/
theorem H50_halfSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < (n + 1 : ℕ)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (θ C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ k, 0 < θ k ∧ θ k < 1 / 2 ∧ 0 ≤ C k) ∧
    ∀ e : Vec (n + 1), euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField (n + 1) Λ), LawHypotheses P →
    ∃ X : CoefficientField (n + 1) Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ k : ℕ, 1 ≤ k → ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k →
      ∀ u : Vec (n + 1) → ℝ, (∀ R : ℝ, 0 < R →
        ∃ G : Vec (n + 1) → Vec (n + 1), H1 (ball 0 R ∩ halfSpace e) u G ∧
          HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
            (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - eval x Q)
            (fun x => G x - gradient (fun y => eval y Q) x)) →
      ∀ r : ℝ, X a ≤ r →
        familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) u
            (θ k * r) ≤
          1 / 4 * θ k ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) *
            familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) u r +
          C k * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) u +
          C k * polyDataConst Q * r ^ ((k : ℝ) - δ) := by
  obtain ⟨δ₀, hδ₀, hδ₀1, h350⟩ := HalfSpace350.equation_3_50_halfSpace hd hΛ hs hsd
  refine ⟨δ₀, hδ₀, hδ₀1, fun δ hδ0 hδδ₀ => ?_⟩
  obtain ⟨θ, C, CX, hCX, hθC, h⟩ := h350 δ hδ0 hδδ₀
  refine ⟨fun k => θ k (k + 1), fun k => C k (k + 1), CX, hCX,
    fun k => hθC k (k + 1), fun e he P hP => ?_⟩
  obtain ⟨X, hXos, hX1, hae⟩ := h e he P hP
  refine ⟨X, hXos, hX1, ?_⟩
  filter_upwards [hae] with a ha
  intro k hk Q hQ u hu r hXr
  have hr1 : 1 ≤ r := (hX1 a).trans hXr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  set R := max (2 * X a) r with hR
  have hR0 : 0 < R := lt_of_lt_of_le hr0 (le_max_right _ _)
  obtain ⟨G, hH1, hdiv, hvan⟩ := hu R hR0
  obtain ⟨G', hH1', -, -⟩ := hu r hr0
  have h1 := ha k (k + 1) hk (Nat.le_succ k) 1 one_pos le_rfl R (le_max_left _ _)
    (fun x => eval x Q) (contDiff_eval_mvPolynomial Q) u G hH1 hdiv hvan r hXr
    (le_max_right _ _)
  exact flatness_le_of_3146 he hk hQ (hθC k (k + 1)).1 (hθC k (k + 1)).2.2 hr1 hH1'.1 h1

end HalfSpace347

end QSH
