import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication346Source
import QuantitativeStochasticHomogenization.Ch03.Sec03.Equation352Source
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38UniformScale
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# Lemma 3.9

Armstrong–Kuusi–Mourrat, Section 3.3, Lemma 3.9 (p. 95): for each `s ∈ (0, d)` there are
`δ(s, d, Λ) > 0` and a random variable `X_s ≤ O_s(C)` such that for every `k` and every polynomial
`p` of degree at most `k` there is `u ∈ A_k[p]` with
`‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X_s` (`lemma_3_9`).

The proof is that of (3.46), as the book says: the reduction to homogeneous parts, Step 1 with
(3.52) for the right-hand side `-∇·(ā∇p)` (`equation_3_52_source`) and Step 2 by compactness
(`implication_346_source`), with `(i)_{k-1}` and `(iii)_{k-1}` from Theorem 3.8
(`theorem_3_8_uniform`). The scale and the exponent are those of Theorem 3.8 and (3.52); the scale
`r₀ = X_s ∨ H(k)` with `C(k - 1) H(k)^{-δ} ≤ ½` makes Step 1 contract, and below `H(k)` the
constant is enlarged, as in the proof of Theorem 3.8.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem gradient_add_of_differentiable {f g : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Vec d) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf x) (hg x), _root_.add_apply]

/-- `A[p₁](B_R) + A[p₂](B_R) ⊆ A[p₁ + p₂](B_R)`. -/
theorem IsSourceSolutionBall.add_source {a : CoefficientField d Λ} {A : Mat d}
    {p₁ p₂ u₁ u₂ : Vec d → ℝ} {R : ℝ} (hp₁ : Differentiable ℝ p₁) (hp₂ : Differentiable ℝ p₂)
    (h₁ : IsSourceSolutionBall a A p₁ R u₁) (h₂ : IsSourceSolutionBall a A p₂ R u₂) :
    IsSourceSolutionBall a A (fun x => p₁ x + p₂ x) R (fun x => u₁ x + u₂ x) := by
  obtain ⟨hu1, g1, hg1, hgr1, hd1⟩ := h₁
  obtain ⟨hu2, g2, hg2, hgr2, hd2⟩ := h₂
  refine ⟨hu1.add hu2, fun x => g1 x + g2 x, fun i => (hg1 i).add (hg2 i),
    hasWeakGradient_add hgr1 hgr2, ?_⟩
  have h := hasWeakDivergence_add hd1 hd2
  convert h using 1
  · funext x
    rw [gradient_add_of_differentiable hp₁ hp₂, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  · funext x; simp

theorem solutionGrowthSpaceSource_mono {a : CoefficientField d Λ} {A : Mat d} {k k' : ℕ}
    (hkk : k ≤ k') {p u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpaceSource a A k p) :
    u ∈ solutionGrowthSpaceSource a A k' p := by
  refine ⟨hu.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu.2 ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    refine mul_le_mul_of_nonneg_right ?_ (scalarRms_nonneg _ _)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hr (by omega))

theorem add_mem_solutionGrowthSpaceSource_source {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {p₁ p₂ u₁ u₂ : Vec d → ℝ} (hp₁ : Differentiable ℝ p₁) (hp₂ : Differentiable ℝ p₂)
    (h₁ : u₁ ∈ solutionGrowthSpaceSource a A k p₁) (h₂ : u₂ ∈ solutionGrowthSpaceSource a A k p₂) :
    (fun x => u₁ x + u₂ x) ∈ solutionGrowthSpaceSource a A k (fun x => p₁ x + p₂ x) := by
  refine ⟨fun R hR => (h₁.1 R hR).add_source hp₁ hp₂ (h₂.1 R hR), ?_⟩
  have hup := h₁.2.add h₂.2
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact scalarRms_add_le (h₁.1 r hr).1 (h₂.1 r hr).1

/-- The constant part: a constant `c` is in `A_k[c]`. -/
theorem const_mem_solutionGrowthSpaceSource (a : CoefficientField d Λ) (A : Mat d) (k : ℕ)
    (c : ℝ) : (fun _ => c) ∈ solutionGrowthSpaceSource a A k (fun _ : Vec d => c) := by
  have hgrad0 : gradient (fun _ : Vec d => c) = fun _ => 0 := by
    funext x i; simp [gradient, coordinateDerivative]
  refine ⟨fun R hR => ?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    have hg : HasWeakGradient (ball (0 : Vec d) R) (fun _ => c) (fun _ => 0) :=
      hasWeakGradient_mono (subset_univ _) (hasWeakGradient_const c)
    refine ⟨memLp_const c, fun _ => 0, fun _ => MemLp.zero, hg, ?_⟩
    simpa only [hgrad0, Matrix.mulVec_zero, sub_zero] using
      hasWeakDivergence_zero (ball (0 : Vec d) R)
  · -- `‖c‖_{L̲²(B_r)} ≤ |c|`
    have hb : ∀ r : ℝ, 0 < r → scalarRms volume (ball 0 r) (fun _ : Vec d => c) ≤ |c| := by
      intro r hr
      unfold scalarRms
      rw [setAverage_const (volume_ball_ne_zero' 0 hr) (volume_ball_ne_top' 0 r),
        Real.sqrt_sq_eq_abs]
    have hup : Tendsto (fun r : ℝ => |c| * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul |c|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : 0 < r := by linarith
      calc (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r) (fun _ => c) ≤ r⁻¹ * |c| := by
            refine mul_le_mul (inv_anti₀ hr0 ?_) (hb r hr0) (scalarRms_nonneg _ _)
              (inv_nonneg.2 hr0.le)
            calc r = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ (k + 1) := pow_le_pow_right₀ hr (by omega)
        _ = |c| * r⁻¹ := mul_comm _ _

/-- **From the dyadic radii to every radius**: the estimate on `B_{2^j r₀}` for every `j` gives it
on `B_R` for `R ≥ 1` with `r₀ ≤ H R`, with the constant enlarged by `(2H)^{d/2 + m}`. -/
theorem scalarRms_le_of_dyadic {m : ℕ} {q f : Vec d → ℝ}
    (hq : ∀ t : ℝ, 0 < t → ∀ x, q (t • x) = t ^ m * q x)
    (hfL2 : ∀ r : ℝ, 0 < r → MemLp f 2 (volume.restrict (ball (0 : Vec d) r)))
    {r₀ H K δ : ℝ} (hr₀ : 0 < r₀) (hH : 1 ≤ H) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hdy : ∀ j : ℕ, scalarRms volume (ball 0 (2 ^ j * r₀)) f ≤
      K * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀)) q)
    {R : ℝ} (hR1 : 1 ≤ R) (hRr₀ : r₀ ≤ H * R) :
    scalarRms volume (ball 0 R) f ≤
      Real.sqrt ((2 * H) ^ d) * K * (2 * H) ^ m * R ^ (-δ) * scalarRms volume (ball 0 R) q := by
  have hR0 : 0 < R := by linarith
  classical
  have hex : ∃ j : ℕ, R ≤ 2 ^ j * r₀ := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / r₀) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨j, by rw [div_lt_iff₀ hr₀] at hj; linarith⟩
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  set ρ : ℝ := 2 ^ j * r₀ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hj1 : R ≤ ρ := by rw [hρ, hjdef]; exact Nat.find_spec hex
  have hj2 : ρ ≤ 2 * H * R := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [hρ, h0, pow_zero, one_mul]; nlinarith
    · have h := Nat.find_min hex (show j - 1 < Nat.find hex by rw [← hjdef]; omega)
      push Not at h
      have e : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hρ, e]
      nlinarith
  have hratio : ρ / R ≤ 2 * H := by rw [div_le_iff₀ hR0]; linarith
  have hratio0 : 0 ≤ ρ / R := by positivity
  have h1 := scalarRms_ball_le hR0 hj1 (hfL2 ρ hρ0)
  have h2 : Real.sqrt ((ρ / R) ^ d) ≤ Real.sqrt ((2 * H) ^ d) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ hratio0 hratio d)
  have h3 : ρ ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hj1 (by linarith)
  have h4 : scalarRms volume (ball 0 ρ) q ≤ (2 * H) ^ m * scalarRms volume (ball 0 R) q := by
    have e : ρ = ρ / R * R := by field_simp
    have hρR : 0 < ρ / R := by positivity
    rw [e, scalarRms_ball_homogeneous hq hρR]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio0 hratio m) (scalarRms_nonneg _ _)
  have hq0 := scalarRms_nonneg (d := d) (ball 0 R) q
  have hs := Real.sqrt_nonneg ((2 * H) ^ d)
  calc scalarRms volume (ball 0 R) f
      ≤ Real.sqrt ((ρ / R) ^ d) * scalarRms volume (ball 0 ρ) f := h1
    _ ≤ Real.sqrt ((2 * H) ^ d) *
          (K * R ^ (-δ) * ((2 * H) ^ m * scalarRms volume (ball 0 R) q)) := by
        refine mul_le_mul h2 ((hdy j).trans ?_) (scalarRms_nonneg _ _) hs
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hK) h4 (scalarRms_nonneg _ _)
          (mul_nonneg hK (Real.rpow_nonneg hR0.le _))
    _ = _ := by ring

/-- Sums of elements of `A_k[p_m]` are in `A_k[∑ p_m]`, for polynomials `p_m`. -/
theorem sum_mem_solutionGrowthSpaceSource {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    (s : Finset ℕ) (Qs : ℕ → MvPolynomial (Fin d) ℝ) (U : ℕ → Vec d → ℝ)
    (hU : ∀ m ∈ s, U m ∈ solutionGrowthSpaceSource a A k (fun x => MvPolynomial.eval x (Qs m))) :
    (fun x => ∑ m ∈ s, U m x) ∈
      solutionGrowthSpaceSource a A k (fun x => MvPolynomial.eval x (∑ m ∈ s, Qs m)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_solutionGrowthSpaceSource (d := d) a A k 0
  | insert m s hm ih =>
    have h := add_mem_solutionGrowthSpaceSource_source (differentiable_eval_mvPolynomial (Qs m))
      (differentiable_eval_mvPolynomial (∑ m ∈ s, Qs m)) (hU m (Finset.mem_insert_self m s))
      (ih fun m' hm' => hU m' (Finset.mem_insert_of_mem hm'))
    simpa only [Finset.sum_insert hm, map_add] using h

/-- **Lemma 3.9** (Section 3.3, p. 95): "For each s ∈ (0, d), there exists δ(s, d, Λ) > 0 and a
random variable Xs satisfying (3.39) such that, for every k ∈ ℕ and p ∈ Pk, there exists u ∈ Ak[p]
such that, for every R ⩾ Xs, ‖u − p‖_{L̲²(BR)} ⩽ C R^{−δ} ‖p‖_{L̲²(BR)}", with (3.39)
`X_s ≤ O_s(C(s, d, Λ))`, `P_k` the polynomials of degree at most `k`, and `A_k[p]` as on p. 95.

Readings:
* In `-∇·(a∇u) = -∇·(ā∇p)` and in `A[p](U)` the second coefficient is `ā` (`homogenizedMatrix P`):
  with `a` itself, `A[p] = p + A` and the lemma would be about `A_k`, contrary to its use in
  Corollary 3.10.
* `p ∈ P_k` is a polynomial of degree at most `k` (an `MvPolynomial` of total degree `≤ k`).
* One `δ(s, d, Λ)` and one `X_s = O_s(C(s, d, Λ))` for every `k`, as printed; the constant `C`
  (unqualified in the print) is `C(s, k, d, Λ)`, chosen after `s` and before the law, as `(ii)_k` of
  Theorem 3.8 (`theorem_3_8_uniform`).
* `X_s ≥ 1`, as for Theorem 3.8 in the library.
* The book's `ℕ` starts at `1`; `k = 0` is included here and is trivial: `p` is constant, `u = p`,
  `∇p = 0`, and a constant is `o(r)`. -/
theorem lemma_3_9 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
        ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
        ∃ u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k
            (fun x => MvPolynomial.eval x Q),
          ∀ R : ℝ, X a ≤ R →
            scalarRms volume (ball 0 R) (fun x => u x - MvPolynomial.eval x Q) ≤
              C k * R ^ (-δ) * scalarRms volume (ball 0 R) (fun x => MvPolynomial.eval x Q) := by
  obtain ⟨δ₃, hδ₃0, hδ₃2, C₃, CX₃, hC₃, hCX₃, h38⟩ := theorem_3_8_uniform hd hΛ hs hsd
  obtain ⟨γ, hγ, C52, CX52, hCX52, hC52, h52⟩ := equation_3_52_source hd hΛ hs hsd
  set δ : ℝ := min δ₃ γ with hδdef
  have hδ0 : 0 < δ := lt_min hδ₃0 hγ
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by linarith)
  -- (3.46) with right-hand side for the homogeneous part of degree `m + 1`
  choose K hK h346 using fun m : ℕ => implication_346_source (d := d) (Λ := Λ) (k := m + 1)
    (by omega) hδ0 hδ1 (hC52 (m + 1)) (hC₃ m)
  -- the thresholds `H(m)`: `C₃(m) H(m)^{-δ} ≤ ½`
  set H : ℕ → ℝ := fun m => max 1 ((2 * C₃ m + 1) ^ (1 / δ)) with hHdef
  have hH1 : ∀ m, 1 ≤ H m := fun m => le_max_left _ _
  have hsmall : ∀ m (r₀ : ℝ), H m ≤ r₀ → C₃ m * r₀ ^ (-δ) ≤ 1 / 2 := by
    intro m r₀ hr₀
    have hr₀0 : 0 < r₀ := lt_of_lt_of_le one_pos ((hH1 m).trans hr₀)
    have h1 : 2 * C₃ m + 1 ≤ r₀ ^ δ := by
      have h := (le_max_right 1 ((2 * C₃ m + 1) ^ (1 / δ))).trans hr₀
      have h2 : ((2 * C₃ m + 1) ^ (1 / δ)) ^ δ = 2 * C₃ m + 1 := by
        rw [← Real.rpow_mul (by linarith [hC₃ m]), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      rw [← h2]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hC₃ m]) _) h hδ0.le
    have hpos : 0 < r₀ ^ δ := Real.rpow_pos_of_pos hr₀0 δ
    rw [Real.rpow_neg hr₀0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith [hC₃ m]
  -- the constants
  set Cc : ℕ → ℝ := fun m => Real.sqrt ((2 * H m) ^ d) * K m * (2 * H m) ^ (m + 1) with hCcdef
  have hCc0 : ∀ m, 0 ≤ Cc m := fun m => by
    have := hH1 m; have := hK m; simp only [hCcdef]; positivity
  choose C27 hC27 h27 using fun k : ℕ => scalarRms_homogeneousComponents_zero (d := d) k
  refine ⟨δ, hδ0, fun k => (∑ m ∈ Finset.range k, Cc m) * C27 k, (2 : ℝ) ^ s⁻¹ * max CX₃ CX52,
    fun k => mul_nonneg (Finset.sum_nonneg fun m _ => hCc0 m) (hC27 k),
    by have : 0 < max CX₃ CX52 := lt_max_of_lt_left hCX₃
       positivity, fun P hP => ?_⟩
  obtain ⟨X₃, hX₃, hX₃1, h38ae⟩ := h38 P hP
  obtain ⟨X52, hX52, hX521, h52ae⟩ := h52 P hP
  refine ⟨fun a => max (X₃ a) (X52 a), osBound_max hX₃ hX52,
    fun a => (hX₃1 a).trans (le_max_left _ _), ?_⟩
  filter_upwards [h38ae, h52ae] with a ha38 ha52
  intro k Q hQ
  set Xa : ℝ := max (X₃ a) (X52 a) with hXa
  have hXa1 : 1 ≤ Xa := (hX₃1 a).trans (le_max_left _ _)
  set A := homogenizedMatrix P
  set q : ℕ → Vec d → ℝ := fun m x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)
    with hqdef
  have hqL2 : ∀ m (r : ℝ), 0 < r → MemLp (q m) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    fun m r _ => memLp_eval_ball _ r
  have hqhom : ∀ m (t : ℝ), 0 < t → ∀ x, q m (t • x) = t ^ m * q m x := fun m t _ x =>
    PDE.eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous m Q) t x
  have hqc : ∀ m, Continuous (gradient (q m)) := fun m => continuous_pi fun i => by
    show Continuous fun x => coordinateDerivative i (q m) x
    rw [show q m = fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q) from rfl,
      coordinateDerivative_eval_mvPolynomial]
    exact MvPolynomial.continuous_eval _
  -- the part of degree `m + 1`
  have hpart : ∀ m : ℕ, ∃ u ∈ solutionGrowthSpaceSource a A (m + 1) (q (m + 1)),
      ∀ R : ℝ, Xa ≤ R → scalarRms volume (ball 0 R) (fun x => u x - q (m + 1) x) ≤
        Cc m * R ^ (-δ) * scalarRms volume (ball 0 R) (q (m + 1)) := by
    intro m
    set r₀ : ℝ := max Xa (H m) with hr₀def
    have hr₀1 : 1 ≤ r₀ := hXa1.trans (le_max_left _ _)
    have hr₀0 : 0 < r₀ := by linarith
    have hdeg : (MvPolynomial.homogeneousComponent (m + 1) Q).totalDegree ≤ m + 1 := by
      by_cases h0 : MvPolynomial.homogeneousComponent (m + 1) Q = 0
      · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      · rw [(MvPolynomial.homogeneousComponent_isHomogeneous (m + 1) Q).totalDegree h0]
    obtain ⟨u, hu, hdy⟩ := h346 m hΛ.le a A (q (m + 1)) (hqL2 (m + 1)) (hqc (m + 1))
      (hqhom (m + 1)) r₀ (C₃ m) hr₀0 (hC₃ m) (hsmall m r₀ (le_max_right _ _))
      (fun r hr => by
        have hr1 : 1 ≤ r := hr₀1.trans hr
        obtain ⟨u, hu, hb⟩ := ha52 (m + 1) r ((le_max_right _ _).trans
          ((le_max_left _ _).trans hr)) _ hdeg
        refine ⟨u, hu, hb.trans ?_⟩
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC52 _))
          (scalarRms_nonneg _ _)
        exact Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_right _ _)))
      (fun R hR w hw => by
        obtain ⟨φ, hφ, hb⟩ := (ha38 m).2.2 R ((le_max_left _ _).trans
          ((le_max_left _ _).trans hR)) w hw
        refine ⟨φ, by simpa using hφ, fun r hr hrR => (hb r ((le_max_left _ _).trans
          ((le_max_left _ _).trans hr)) hrR).trans ?_⟩
        have hr0 : 0 < r := by linarith
        have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
        have hx0 : 0 < r / R := div_pos hr0 hR0
        have hx1 : r / R ≤ 1 := (div_le_one hR0).2 hrR
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC₃ m))
          (scalarRms_nonneg _ _)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by push_cast; linarith))
      (fun φ hφ => by
        obtain ⟨p, hp, hb⟩ := (ha38 m).1 φ (by simpa using hφ)
        refine ⟨p, by simpa using hp, fun R hR => (hb R ((le_max_left _ _).trans
          ((le_max_left _ _).trans hR))).trans ?_⟩
        have hR1 : 1 ≤ R := hr₀1.trans hR
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC₃ m))
          (scalarRms_nonneg _ _)
        exact Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (min_le_left _ _)))
    refine ⟨u, hu, fun R hR => ?_⟩
    have hR1 : 1 ≤ R := hXa1.trans hR
    have hr₀H : r₀ ≤ H m * R := by
      rw [hr₀def]
      refine max_le (hR.trans ?_) ?_
      · nlinarith [hH1 m]
      · nlinarith [hH1 m]
    exact scalarRms_le_of_dyadic (hqhom (m + 1))
      (fun r hr => (hu.1 r hr).1.sub (hqL2 _ r hr)) hr₀0 (hH1 m) (hK m) hδ0.le hdy hR1 hr₀H
  choose uc huc hbc using hpart
  -- the sum over the homogeneous parts
  set U : ℕ → Vec d → ℝ := fun m => if m = 0 then q 0 else uc (m - 1) with hUdef
  have hq0 : q 0 = fun _ => Q.coeff 0 := by
    funext x
    simp only [hqdef, MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_C]
  have hU : ∀ m ∈ Finset.range (k + 1), U m ∈ solutionGrowthSpaceSource a A k
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := by
    intro m hm
    have hmk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    by_cases h0 : m = 0
    · subst h0
      have e : (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent 0 Q)) = q 0 := rfl
      simp only [hUdef, ite_true]
      rw [e, hq0]
      exact const_mem_solutionGrowthSpaceSource a A k _
    · simp only [hUdef, h0, ite_false]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact solutionGrowthSpaceSource_mono hmk (huc m')
  have hsum := sum_mem_solutionGrowthSpaceSource (a := a) (A := A) (k := k) (Finset.range (k + 1))
    (fun m => MvPolynomial.homogeneousComponent m Q) U hU
  have hpeq : (fun x => MvPolynomial.eval x (∑ m ∈ Finset.range (k + 1),
      MvPolynomial.homogeneousComponent m Q)) = fun x => MvPolynomial.eval x Q := by
    funext x
    rw [map_sum, ← eval_eq_sum_homogeneousComponent hQ]
  rw [hpeq] at hsum
  refine ⟨_, hsum, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := hXa1.trans hR
  have hR0 : 0 < R := by linarith
  -- each part
  have hpartR : ∀ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 R) (fun x => U m x - q m x) ≤
      (∑ m ∈ Finset.range k, Cc m) * R ^ (-δ) * scalarRms volume (ball 0 R) (q m) := by
    intro m hm
    have hmk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hRδ := Real.rpow_nonneg hR0.le (-δ)
    by_cases h0 : m = 0
    · subst h0
      have e : (fun x => U 0 x - q 0 x) = fun _ => (0 : ℝ) := by
        funext x; simp only [hUdef, ite_true, sub_self]
      rw [e]
      have : scalarRms volume (ball 0 R) (fun _ : Vec d => (0 : ℝ)) = 0 := by
        unfold scalarRms; simp
      rw [this]
      exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun m _ => hCc0 m) hRδ)
        (scalarRms_nonneg _ _)
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hUm : U (m' + 1) = uc m' := by simp only [hUdef, Nat.succ_ne_zero, ite_false]; rfl
      rw [hUm]
      refine (hbc m' R hR).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hRδ) (scalarRms_nonneg _ _)
      exact Finset.single_le_sum (f := Cc) (fun m _ => hCc0 m)
        (Finset.mem_range.2 (by omega))
  have hdiff : (fun x => (∑ m ∈ Finset.range (k + 1), U m x) - MvPolynomial.eval x Q) =
      fun x => ∑ m ∈ Finset.range (k + 1), 1 * (U m x - q m x) := by
    funext x
    rw [eval_eq_sum_homogeneousComponent hQ, ← Finset.sum_sub_distrib]
    simp only [one_mul, hqdef]
  rw [hdiff]
  have hUL2 : ∀ m, MemLp (fun x => U m x - q m x) 2 (volume.restrict (ball (0 : Vec d) R)) := by
    intro m
    by_cases h0 : m = 0
    · subst h0
      simp only [hUdef, ite_true, sub_self]
      exact MemLp.zero
    · simp only [hUdef, h0, ite_false]
      exact ((huc (m - 1)).1 R hR0).1.sub (hqL2 m R hR0)
  refine (scalarRms_finset_sum_le (Finset.range (k + 1)) hUL2 (fun _ => 1)).trans ?_
  simp only [abs_one, one_mul]
  refine (Finset.sum_le_sum hpartR).trans ?_
  rw [← Finset.mul_sum]
  have h27' := (h27 k Q hQ R hR0).2
  calc (∑ m ∈ Finset.range k, Cc m) * R ^ (-δ) *
        ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 R) (q m)
      ≤ (∑ m ∈ Finset.range k, Cc m) * R ^ (-δ) *
          (C27 k * scalarRms volume (ball 0 R) (fun x => MvPolynomial.eval x Q)) :=
        mul_le_mul_of_nonneg_left h27' (mul_nonneg (Finset.sum_nonneg fun m _ => hCc0 m)
          (Real.rpow_nonneg hR0.le _))
    _ = _ := by ring

end QSH
