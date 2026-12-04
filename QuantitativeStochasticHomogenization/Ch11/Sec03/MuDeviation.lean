import QuantitativeStochasticHomogenization.Ch11.Sec03.MuConcentration
import QuantitativeStochasticHomogenization.Ch11.Sec03.MeanConvergence

/-!
# Deviation of `μ(□ₙ, p)` and `μ*(□ₙ, q)` from the effective Lagrangians

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, proof of Theorem 11.4, Step 2. Lemma A.7 is used in its `(1 + δ)` form
(`osBound_triadicCube_sub_one_add_mul_integral`), so that the deterministic part of the upper
bound for `μ(□_{n+m+1}, p) - L̄(p)` is
`(1 + δ) (E μ(□ₙ, p) - L̄(p)) + δ O((K + |p|)²)`, which is at most
`C ((3^{-nα}) + δ) (K + |p|)²` by Step 1 (`exists_integral_mu_muStar_sub_effLagrangian_le`).
The same holds for `μ*(□_{n+m+1}, q) - L̄*(q)`. The lower bounds for `μ - L̄` and
`μ* - L̄*` follow from the nonnegativity of the duality defect `J(□_N, p, q) ≥ 0` and the Fenchel
equality `L̄*(D L̄(p)) = p · D L̄(p) - L̄(p)`, which exchange the two quantities at the points
`q = D L̄(p)` and `p = (D L̄)⁻¹(q)`, whose norms are controlled by `Λ² (|p| + 2K)`.

* `exists_osBound_abs_mu_muStar_sub_effLagrangian`: there are `α ∈ (0, ½]` and `C < ∞` such that
  `|μ(□_{n+m+1}, p) - L̄(p)| ≤ C (3^{-nα} + δ)(K + |p|)² + O_1(C (K + |p|)² δ⁻¹ 3^{-md})`
  and the same for `|μ*(□_{n+m+1}, q) - L̄*(q)|`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The rate of Step 1: `E μ(□ₙ, p) - L̄(p)` and `E μ*(□ₙ, p) - L̄*(p)` lie in
`[0, C (K + |p|)² 3^{-nα}]`. -/
private def MeanRate {Λ K : ℝ} (P : Measure (Lagrangian d Λ K)) (α C : ℝ) : Prop :=
  ∀ (p : Vec d) (n : ℕ),
    (0 ≤ ∫ L, L.mu (triadicCube d n) p ∂P - effLagrangian P p ∧
      ∫ L, L.mu (triadicCube d n) p ∂P - effLagrangian P p ≤
        C * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
    (0 ≤ ∫ L, L.muStar (triadicCube d n) p ∂P - effLagrangianDual P p ∧
      ∫ L, L.muStar (triadicCube d n) p ∂P - effLagrangianDual P p ≤
        C * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)))

/-- If `X - A ≤ Wu` and `-X - A ≤ Wl` pointwise with `Wu`, `Wl` bounded in `O_1`, then
`|X| - A` is bounded in `O_1`. -/
private theorem osBound_abs_sub_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Wu Wl : Ω → ℝ} {A θu θl θ : ℝ} (hX : Measurable X) (hu : OsBound P Wu 1 θu)
    (hl : OsBound P Wl 1 θl) (hXu : ∀ ω, X ω - A ≤ Wu ω) (hXl : ∀ ω, -X ω - A ≤ Wl ω)
    (hθ : 2 * max θu θl ≤ θ) : OsBound P (fun ω => |X ω| - A) 1 θ := by
  have h := osBound_max hu hl
  simp only [inv_one, Real.rpow_one] at h
  refine (h.mono_scale hθ).of_le (hX.abs.sub_const A) fun ω => ?_
  rcases le_total 0 (X ω) with hx | hx
  · rw [abs_of_nonneg hx]
    exact (hXu ω).trans (le_max_left _ _)
  · rw [abs_of_nonpos hx]
    exact (hXl ω).trans (le_max_right _ _)

/-- Elementary constants: the constant `C` dominates every constant used below. -/
private theorem const_aux {Λ C₅ C P₀ : ℝ} (hΛ : 1 ≤ Λ) (hC₅ : 0 ≤ C₅) (hP₀ : 1 ≤ P₀)
    (hC : 2 * P₀ * (2 * C₅ + Λ + 2) ≤ C) :
    2 * C₅ + Λ + 1 ≤ C ∧ (2 * C₅ + 1 / 2) * P₀ ≤ C ∧ 2 * (Λ + 1) ≤ C ∧ P₀ ≤ C ∧ 1 ≤ C ∧
      2 * ((Λ + 1) * P₀) ≤ C ∧ (2 * C₅ + Λ + 1) * P₀ ≤ C := by
  have ha : 0 ≤ P₀ * Λ := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ P₀ * C₅ := mul_nonneg (by linarith) hC₅
  have hY : 0 ≤ (P₀ - 1) * (2 * C₅ + Λ + 2) :=
    mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `|p|² = euclideanSq p`. -/
private theorem euclideanNorm_sq_aux (p : Vec d) : euclideanNorm p ^ 2 = euclideanSq p :=
  Real.sq_sqrt (euclideanSq_nonneg p)

/-- `(Λ/2)|p|² + K|p| + K²/2 ≤ (Λ + 1)(K + |p|)²`. -/
private theorem growth_le {Λ K : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (p : Vec d) :
    Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2 ≤
      (Λ + 1) * (K + euclideanNorm p) ^ 2 := by
  have hn := euclideanNorm_nonneg p
  rw [← euclideanNorm_sq_aux p]
  have h1 : 0 ≤ Λ * euclideanNorm p ^ 2 := by positivity
  have h2 : 0 ≤ Λ * (K * euclideanNorm p) := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ Λ * K ^ 2 := by positivity
  have h4 : 0 ≤ K * euclideanNorm p := by positivity
  nlinarith [sq_nonneg K, sq_nonneg (euclideanNorm p)]

/-- `E μ(□₀, p) ≤ (Λ/2)|p|² + K|p|`. -/
private theorem integral_mu_triadicCube_zero_le [NeZero d] {Λ K : ℝ}
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (p : Vec d) :
    ∫ L, L.mu (triadicCube d 0) p ∂P ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have := hP.1
  calc ∫ L, L.mu (triadicCube d 0) p ∂P
      ≤ ∫ _L, (Λ / 2 * euclideanSq p + K * euclideanNorm p) ∂P :=
        integral_mono (integrable_mu_triadicCube hP 0 p) (integrable_const _)
          fun L => L.mu_le_growth (isBounded_triadicCube 0) (volume_triadicCube_ne_zero d 0) p
    _ = Λ / 2 * euclideanSq p + K * euclideanNorm p := by simp

/-- `E μ*(□₀, q) ≤ (K + |q|)²/2`. -/
private theorem integral_muStar_triadicCube_zero_le [NeZero d] {Λ K : ℝ}
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (q : Vec d) :
    ∫ L, L.muStar (triadicCube d 0) q ∂P ≤ (K + euclideanNorm q) ^ 2 / 2 := by
  have := hP.1
  calc ∫ L, L.muStar (triadicCube d 0) q ∂P
      ≤ ∫ _L, (K + euclideanNorm q) ^ 2 / 2 ∂P :=
        integral_mono (integrable_muStar_triadicCube hP 0 q) (integrable_const _)
          fun L => by
            have h := L.muStar_le_sq_div_two (isBounded_triadicCube 0).measure_lt_top.ne q
            rwa [abs_of_pos (by linarith : 0 < K)] at h
    _ = (K + euclideanNorm q) ^ 2 / 2 := by simp

/-- The deterministic part of the upper bound for `μ(□_N, p) - L̄(p)`. -/
private theorem det_mu [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)} {α C₅ : ℝ}
    (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (hC₅ : 0 ≤ C₅)
    (h : MeanRate P α C₅) (p : Vec d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    (1 + δ) * (∫ L, L.mu (triadicCube d n) p ∂P - effLagrangian P p) +
      δ * (effLagrangian P p + K ^ 2 / 2) ≤
      (2 * C₅ + Λ + 1) * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := h p n
  obtain ⟨⟨h00, -⟩, -⟩ := h p 0
  have hg := integral_mu_triadicCube_zero_le hP p
  have ht : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := Real.rpow_nonneg (by norm_num) _
  have hB2 : 0 ≤ (K + euclideanNorm p) ^ 2 := sq_nonneg _
  have hg2 := growth_le hΛ hK p
  have e1 : (1 + δ) * (∫ L, L.mu (triadicCube d n) p ∂P - effLagrangian P p) ≤
      2 * (C₅ * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hδ1) h0]
  have e2 : δ * (effLagrangian P p + K ^ 2 / 2) ≤
      δ * ((Λ + 1) * (K + euclideanNorm p) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have e3 := mul_nonneg hC₅ (mul_nonneg hδ.le hB2)
  have e4 := mul_nonneg (by linarith : 0 ≤ Λ + 1) (mul_nonneg ht hB2)
  nlinarith

/-- The deterministic part of the upper bound for `μ*(□_N, q) - L̄*(q)`. -/
private theorem det_muStar [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)} {α C₅ : ℝ}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (hC₅ : 0 ≤ C₅)
    (h : MeanRate P α C₅) (q : Vec d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    (1 + δ) * (∫ L, L.muStar (triadicCube d n) q ∂P - effLagrangianDual P q) +
      δ * effLagrangianDual P q ≤
      (2 * C₅ + 1 / 2) * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2 := by
  obtain ⟨-, h0, h1⟩ := h q n
  obtain ⟨-, h00, -⟩ := h q 0
  have hg := integral_muStar_triadicCube_zero_le hK hP q
  have ht : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := Real.rpow_nonneg (by norm_num) _
  have hB2 : 0 ≤ (K + euclideanNorm q) ^ 2 := sq_nonneg _
  have e1 : (1 + δ) * (∫ L, L.muStar (triadicCube d n) q ∂P - effLagrangianDual P q) ≤
      2 * (C₅ * (K + euclideanNorm q) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hδ1) h0]
  have e2 : δ * effLagrangianDual P q ≤ δ * ((K + euclideanNorm q) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have e3 := mul_nonneg hC₅ (mul_nonneg hδ.le hB2)
  have e4 := mul_nonneg ht hB2
  nlinarith

/-- `K + |D L̄(p)| ≤ (3 + 4Λ²)(K + |p|)`. -/
private theorem norm_gradient_le [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    K + euclideanNorm (gradient (effLagrangian P) p) ≤
      (3 + 4 * Λ ^ 2) * (K + euclideanNorm p) := by
  have h := euclideanNorm_gradient_effLagrangian_le hK hP p
  have hn := euclideanNorm_nonneg p
  have h1 : 0 ≤ Λ ^ 2 * euclideanNorm p := by positivity
  have h2 : 0 ≤ Λ ^ 2 * K := by positivity
  nlinarith

/-- `K + |p| ≤ (3 + 4Λ²)(K + |q|)` for `|p| ≤ 2(|q| + 2Λ²K)`. -/
private theorem norm_preimage_le {Λ K : ℝ} (hK : 1 ≤ K) (p q : Vec d)
    (h : euclideanNorm p ≤ 2 * (euclideanNorm q + 2 * Λ ^ 2 * K)) :
    K + euclideanNorm p ≤ (3 + 4 * Λ ^ 2) * (K + euclideanNorm q) := by
  have hn := euclideanNorm_nonneg q
  have h2 : 0 ≤ Λ ^ 2 * K := by positivity
  have h3 : 0 ≤ Λ ^ 2 * euclideanNorm q := by positivity
  nlinarith

/-- The `μ` half of the deviation bound. -/
private theorem osBound_abs_mu_aux [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    {α C₅ C : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (hC₅ : 0 ≤ C₅)
    (hC : 2 * (3 + 4 * Λ ^ 2) ^ 2 * (2 * C₅ + Λ + 2) ≤ C) (h : MeanRate P α C₅) (p : Vec d)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m n : ℕ) :
    OsBound P (fun L => |L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p| -
        C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2) 1
      (C * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d))) := by
  have hM1 : 1 ≤ (3 + 4 * Λ ^ 2) ^ 2 := by nlinarith [sq_nonneg Λ]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := const_aux hΛ hC₅ hM1 hC
  have hD : 0 < δ * (3 : ℝ) ^ (m * d) := by positivity
  have ht : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := Real.rpow_nonneg (by norm_num) _
  have hB2 : 0 ≤ (K + euclideanNorm p) ^ 2 := sq_nonneg _
  have hT : 0 ≤ ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2 :=
    mul_nonneg (by linarith) hB2
  set q := gradient (effLagrangian P) p with hq
  have hW := osBound_mu_triadicCube_sub_le hK hP p hδ hδ1 m n
  have hW' := osBound_muStar_triadicCube_sub_le hK hP q hδ hδ1 m n
  have hdet := det_mu hΛ hK hP hC₅ h p hδ hδ1 n
  have hdet' := det_muStar hK hP hC₅ h q hδ hδ1 n
  have hnq : (K + euclideanNorm q) ^ 2 ≤ (3 + 4 * Λ ^ 2) ^ 2 * (K + euclideanNorm p) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [euclideanNorm_nonneg q]) (norm_gradient_le hK hP p) 2
  have hmeas : Measurable fun L : Lagrangian d Λ K =>
      L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p := by
    have hm := hW.1
    have e : (fun L : Lagrangian d Λ K => L.mu (triadicCube d (n + m + 1)) p -
        effLagrangian P p) = fun L => (L.mu (triadicCube d (n + m + 1)) p -
          (1 + δ) * ∫ L, L.mu (triadicCube d n) p ∂P - δ * (K ^ 2 / 2)) +
        ((1 + δ) * ∫ L, L.mu (triadicCube d n) p ∂P + δ * (K ^ 2 / 2) - effLagrangian P p) := by
      funext L
      ring
    rw [e]
    exact hm.add_const _
  have hA1 : (2 * C₅ + Λ + 1) * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2 ≤
      C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 c1) hT]
  have hA2 : (2 * C₅ + 1 / 2) * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2 ≤
      C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnq
      (mul_nonneg (by linarith : 0 ≤ 2 * C₅ + 1 / 2) (by linarith :
        0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) + δ))
    nlinarith [mul_nonneg (sub_nonneg.2 c2) hT]
  refine osBound_abs_sub_of_le hmeas hW hW' (fun L => ?_) (fun L => ?_) ?_
  · linarith
  · have hdef := L.dualityDefect_triadicCube_nonneg (n + m + 1) p q
    unfold Lagrangian.dualityDefect at hdef
    have hF := effLagrangianDual_gradient_effLagrangian hK hP p
    rw [← hq] at hF
    linarith
  · have hu : (Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2) / (δ * 3 ^ (m * d)) ≤
        C / 2 * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d)) :=
      div_le_div_of_nonneg_right (by nlinarith [growth_le hΛ hK p]) hD.le
    have hl0 : (K + euclideanNorm q) ^ 2 / 2 ≤ C / 2 * (K + euclideanNorm p) ^ 2 := by
      linarith [hnq.trans (mul_le_mul_of_nonneg_right c4 hB2)]
    have hl : (K + euclideanNorm q) ^ 2 / 2 / (δ * 3 ^ (m * d)) ≤
        C / 2 * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d)) :=
      div_le_div_of_nonneg_right hl0 hD.le
    have := max_le hu hl
    calc 2 * max _ _ ≤ 2 * (C / 2 * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d))) := by
          linarith
      _ = C * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d)) := by ring

/-- The `μ*` half of the deviation bound. -/
private theorem osBound_abs_muStar_aux [NeZero d] {Λ K : ℝ} {P : Measure (Lagrangian d Λ K)}
    {α C₅ C : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (hC₅ : 0 ≤ C₅)
    (hC : 2 * (3 + 4 * Λ ^ 2) ^ 2 * (2 * C₅ + Λ + 2) ≤ C) (h : MeanRate P α C₅) (q : Vec d)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m n : ℕ) :
    OsBound P (fun L => |L.muStar (triadicCube d (n + m + 1)) q - effLagrangianDual P q| -
        C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2) 1
      (C * (K + euclideanNorm q) ^ 2 / (δ * 3 ^ (m * d))) := by
  have hM1 : 1 ≤ (3 + 4 * Λ ^ 2) ^ 2 := by nlinarith [sq_nonneg Λ]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := const_aux hΛ hC₅ hM1 hC
  have hD : 0 < δ * (3 : ℝ) ^ (m * d) := by positivity
  have ht : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := Real.rpow_nonneg (by norm_num) _
  have hB2 : 0 ≤ (K + euclideanNorm q) ^ 2 := sq_nonneg _
  have hT : 0 ≤ ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2 :=
    mul_nonneg (by linarith) hB2
  obtain ⟨p, hp, hnorm⟩ := exists_gradient_effLagrangian_eq hK hP q
  have hW' := osBound_muStar_triadicCube_sub_le hK hP q hδ hδ1 m n
  have hW := osBound_mu_triadicCube_sub_le hK hP p hδ hδ1 m n
  have hdet' := det_muStar hK hP hC₅ h q hδ hδ1 n
  have hdet := det_mu hΛ hK hP hC₅ h p hδ hδ1 n
  have hnp : (K + euclideanNorm p) ^ 2 ≤ (3 + 4 * Λ ^ 2) ^ 2 * (K + euclideanNorm q) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [euclideanNorm_nonneg p]) (norm_preimage_le hK p q hnorm) 2
  have hmeas : Measurable fun L : Lagrangian d Λ K =>
      L.muStar (triadicCube d (n + m + 1)) q - effLagrangianDual P q := by
    have hm := hW'.1
    have e : (fun L : Lagrangian d Λ K => L.muStar (triadicCube d (n + m + 1)) q -
        effLagrangianDual P q) = fun L => (L.muStar (triadicCube d (n + m + 1)) q -
          (1 + δ) * ∫ L, L.muStar (triadicCube d n) q ∂P) +
        ((1 + δ) * ∫ L, L.muStar (triadicCube d n) q ∂P - effLagrangianDual P q) := by
      funext L
      ring
    rw [e]
    exact hm.add_const _
  have hA1 : (2 * C₅ + 1 / 2) * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2 ≤
      C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 (by linarith : 2 * C₅ + 1 / 2 ≤ C)) hT]
  have hA2 : (2 * C₅ + Λ + 1) * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2 ≤
      C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm q) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnp
      (mul_nonneg (by linarith : 0 ≤ 2 * C₅ + Λ + 1) (by linarith :
        0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) + δ))
    nlinarith [mul_nonneg (sub_nonneg.2 c7) hT]
  refine osBound_abs_sub_of_le hmeas hW' hW (fun L => ?_) (fun L => ?_) ?_
  · linarith
  · have hdef := L.dualityDefect_triadicCube_nonneg (n + m + 1) p q
    unfold Lagrangian.dualityDefect at hdef
    have hF := effLagrangianDual_gradient_effLagrangian hK hP p
    rw [hp] at hF
    linarith
  · have hu0 : (K + euclideanNorm q) ^ 2 / 2 ≤ C / 2 * (K + euclideanNorm q) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right c5 hB2]
    have hu : (K + euclideanNorm q) ^ 2 / 2 / (δ * 3 ^ (m * d)) ≤
        C / 2 * (K + euclideanNorm q) ^ 2 / (δ * 3 ^ (m * d)) :=
      div_le_div_of_nonneg_right hu0 hD.le
    have hl0 : Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2 ≤
        C / 2 * (K + euclideanNorm q) ^ 2 := by
      have h1 := (growth_le hΛ hK p).trans
        (mul_le_mul_of_nonneg_left hnp (by linarith : 0 ≤ Λ + 1))
      linarith [mul_le_mul_of_nonneg_right c6 hB2]
    have hl : (Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2) / (δ * 3 ^ (m * d)) ≤
        C / 2 * (K + euclideanNorm q) ^ 2 / (δ * 3 ^ (m * d)) :=
      div_le_div_of_nonneg_right hl0 hD.le
    have := max_le hu hl
    calc 2 * max _ _ ≤ 2 * (C / 2 * (K + euclideanNorm q) ^ 2 / (δ * 3 ^ (m * d))) := by
          linarith
      _ = C * (K + euclideanNorm q) ^ 2 / (δ * 3 ^ (m * d)) := by ring

/-- **Deviation of `μ(□ₙ, p)` and `μ*(□ₙ, q)` from `L̄` and `L̄*`** (Theorem 11.4, Step 2): there
are `α ∈ (0, ½]` and `C < ∞`, depending only on `d` and `Λ`, such that for every `K ≥ 1`, law `P`,
`δ ∈ (0, 1]` and `m, n ∈ ℕ`, the variable `|μ(□_{n+m+1}, p) - L̄(p)|` is at most
`C (3^{-nα} + δ)(K + |p|)²` up to an `O_1(C (K + |p|)² δ⁻¹ 3^{-md})` error, and likewise for
`|μ*(□_{n+m+1}, p) - L̄*(p)|`. -/
theorem exists_osBound_abs_mu_muStar_sub_effLagrangian [NeZero d] (Λ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (p : Vec d) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ m n : ℕ,
        OsBound P (fun L => |L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p| -
            C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2) 1
          (C * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d))) ∧
        OsBound P (fun L => |L.muStar (triadicCube d (n + m + 1)) p -
              effLagrangianDual P p| -
            C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) * (K + euclideanNorm p) ^ 2) 1
          (C * (K + euclideanNorm p) ^ 2 / (δ * 3 ^ (m * d))) := by
  obtain ⟨α, C₅, hα, hα2, hC₅, h⟩ := exists_integral_mu_muStar_sub_effLagrangian_le (d := d) Λ
  refine ⟨α, 2 * (3 + 4 * Λ ^ 2) ^ 2 * (2 * C₅ + |Λ| + 2), hα, hα2, by positivity,
    fun K hK P hP p δ hδ hδ1 m n => ?_⟩
  have := hP.1
  obtain ⟨L₀⟩ := nonempty_of_isProbabilityMeasure P
  have hΛ := L₀.one_le_of_pos (Nat.pos_of_neZero d)
  have hC : 2 * (3 + 4 * Λ ^ 2) ^ 2 * (2 * C₅ + Λ + 2) ≤
      2 * (3 + 4 * Λ ^ 2) ^ 2 * (2 * C₅ + |Λ| + 2) := by
    rw [abs_of_pos (by linarith : 0 < Λ)]
  exact ⟨osBound_abs_mu_aux hΛ hK hP hC₅ hC (h K hK P hP) p hδ hδ1 m n,
    osBound_abs_muStar_aux hΛ hK hP hC₅ hC (h K hK P hP) p hδ hδ1 m n⟩

end QSH
