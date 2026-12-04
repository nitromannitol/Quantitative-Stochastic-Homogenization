import QuantitativeStochasticHomogenization.Ch11.Sec03.MuDeviation
import QuantitativeStochasticHomogenization.Ch11.Sec03.LipschitzInSlope
import QuantitativeStochasticHomogenization.Ch11.Sec03.SupOverBall

/-!
# Deviation of `μ` and `μ*` from the effective Lagrangians, uniformly over a ball

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Theorem 11.4, Step 3.

Step 2 bounds `|μ(□_{n+m+1}, p) - L̄(p)|` and `|μ*(□_{n+m+1}, p) - L̄*(p)|` at a single slope
`p`, up to an `O_1` error whose size is `C (K + |p|)² δ⁻¹ 3^{-md}`. To take the supremum over
`p ∈ B_M`, use a grid of spacing `ℓ' = (K + M) ℓ` in `B_M`, as in the book's choice of a mesh
proportional to `K + M`. The four functions `μ(□_N, ·)`, `μ*(□_N, ·)`, `L̄` and `L̄*` are
Lipschitz in the slope with a constant of order `K + M` on the ball `B_{M + √d ℓ'}`, so the
supremum over `B_M` exceeds the maximum over the grid by at most a multiple of
`(K + M) ℓ' = (K + M)² ℓ`. A union bound over the `(2M / ℓ' + 2√d + 3)^d ≤ ((5 + 2√d) / ℓ)^d`
grid points turns the pointwise `O_1` bound into an `O_1` bound for the supremum, with the scale
multiplied by `ℓ^{-d}`.

* `exists_osBound_iSup_abs_mu_muStar_sub`: there are `α ∈ (0, ½]` and `C < ∞` such that
  `sup_{p ∈ B_M} |μ(□_{n+m+1}, p) - L̄(p)| + sup_{q ∈ B_M} |μ*(□_{n+m+1}, q) - L̄*(q)|` is at most
  `C (3^{-nα} + δ + ℓ)(K + M)²` up to an `O_1(C (K + M)² ℓ^{-d} δ⁻¹ 3^{-md})` error.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma euclideanNorm_nonneg_sdev (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

/-- A point of the ball of radius `M + √d (K + M) ℓ` has `K + |p| ≤ (1 + √d)(K + M)`. -/
private lemma add_norm_le_of_mem {K M ℓ : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hℓ1 : ℓ ≤ 1)
    {p : Vec d} (hp : euclideanNorm p ≤ M + Real.sqrt d * ((K + M) * ℓ)) :
    K + euclideanNorm p ≤ (1 + Real.sqrt d) * (K + M) := by
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hT : 0 ≤ K + M := by linarith
  have h1 : (K + M) * ℓ ≤ K + M := mul_le_of_le_one_right hT hℓ1
  have h2 : Real.sqrt d * ((K + M) * ℓ) ≤ Real.sqrt d * (K + M) :=
    mul_le_mul_of_nonneg_left h1 hs
  nlinarith

/-- The covering argument of Step 3 for a random field `X(p)` whose single-slope deviation is
controlled as in Step 2 and which is Lipschitz in `p` with a constant `c₁ (K + |p| + |p'|)`. -/
private theorem osBound_iSup_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Vec d → Ω → ℝ} {K M δ ℓ a c₀ c₁ D : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hδ : 0 < δ) (hD : 0 < D) (ha : 0 ≤ a) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁)
    (hmeas : ∀ p, Measurable (X p))
    (hlip : ∀ ω p p', |X p' ω - X p ω| ≤
      c₁ * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p))
    (hbound : ∀ p, OsBound P (fun ω => X p ω - c₀ * a * (K + euclideanNorm p) ^ 2) 1
      (c₀ * (K + euclideanNorm p) ^ 2 / (δ * D))) :
    OsBound P (fun ω => (⨆ p : originBall d M, X p ω) -
        (c₀ * (1 + Real.sqrt d) ^ 2 * a + 2 * c₁ * (1 + Real.sqrt d) * Real.sqrt d * ℓ) *
          (K + M) ^ 2) 1
      (((5 + 2 * Real.sqrt d) / ℓ) ^ d *
        (c₀ * ((1 + Real.sqrt d) * (K + M)) ^ 2 / (δ * D))) := by
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hT : 0 < K + M := by linarith
  have hℓ' : 0 < (K + M) * ℓ := mul_pos hT hℓ
  have hB : 0 ≤ (1 + Real.sqrt d) * (K + M) := by positivity
  have hcov := osBound_iSup_originBall_sub_of_lipschitz (P := P) (d := d) (X := X) (M := M)
    (A := c₀ * a * ((1 + Real.sqrt d) * (K + M)) ^ 2)
    (θ := c₀ * ((1 + Real.sqrt d) * (K + M)) ^ 2 / (δ * D))
    (Lip := c₁ * (2 * ((1 + Real.sqrt d) * (K + M)))) (ℓ := (K + M) * ℓ) (by linarith) hℓ'
    (by positivity) hmeas ?_ ?_
  · have hΘ : (2 * M / ((K + M) * ℓ) + 2 * Real.sqrt d + 3) ^ d *
        (c₀ * ((1 + Real.sqrt d) * (K + M)) ^ 2 / (δ * D)) ≤
        ((5 + 2 * Real.sqrt d) / ℓ) ^ d *
          (c₀ * ((1 + Real.sqrt d) * (K + M)) ^ 2 / (δ * D)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have e1 : 2 * M / ((K + M) * ℓ) ≤ 2 / ℓ := by
        rw [div_le_div_iff₀ (by positivity) hℓ]
        nlinarith [mul_pos hℓ hT, mul_pos hℓ (by linarith : (0 : ℝ) < K)]
      have e2 : 2 * Real.sqrt d + 3 ≤ (2 * Real.sqrt d + 3) / ℓ := by
        rw [le_div_iff₀ hℓ]
        nlinarith
      have e3 : (5 + 2 * Real.sqrt d) / ℓ = 2 / ℓ + (2 * Real.sqrt d + 3) / ℓ := by
        field_simp; ring
      rw [e3]
      linarith
    have e : (fun ω => (⨆ p : originBall d M, X p ω) -
        (c₀ * (1 + Real.sqrt d) ^ 2 * a + 2 * c₁ * (1 + Real.sqrt d) * Real.sqrt d * ℓ) *
          (K + M) ^ 2) =
        fun ω => (⨆ p : originBall d M, X p ω) - c₀ * a * ((1 + Real.sqrt d) * (K + M)) ^ 2 -
          c₁ * (2 * ((1 + Real.sqrt d) * (K + M))) * Real.sqrt d * ((K + M) * ℓ) := by
      funext ω; ring
    rw [e]
    exact hcov.mono_scale hΘ
  · intro ω p p' hp hp'
    refine (hlip ω p p').trans (mul_le_mul_of_nonneg_right ?_ (euclideanNorm_nonneg_sdev _))
    have h1 := add_norm_le_of_mem hK hM hℓ1 hp
    have h2 := add_norm_le_of_mem hK hM hℓ1 hp'
    refine mul_le_mul_of_nonneg_left ?_ hc₁
    linarith
  · intro p hp
    have hn := add_norm_le_of_mem hK hM hℓ1 hp
    have hn0 : 0 ≤ K + euclideanNorm p := by linarith [euclideanNorm_nonneg_sdev p]
    have hsq : (K + euclideanNorm p) ^ 2 ≤ ((1 + Real.sqrt d) * (K + M)) ^ 2 :=
      pow_le_pow_left₀ hn0 hn 2
    refine ((hbound p).of_le ((hmeas p).sub_const _) fun ω => ?_).mono_scale ?_
    · have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc₀.le ha)
      linarith
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc₀.le)
        (mul_pos hδ hD).le

private lemma abs_abs_sub_abs_le_aux (a b c e : ℝ) :
    abs (|a - b| - |c - e|) ≤ |a - c| + |b - e| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have : a - b - (c - e) = (a - c) - (b - e) := by ring
  rw [this]
  exact abs_sub _ _

/-- **Deviation of `μ(□ₙ, p)` and `μ*(□ₙ, q)` from `L̄` and `L̄*`, uniformly over a ball**
(Theorem 11.4, Step 3): there are `α ∈ (0, ½]` and `C < ∞`, depending only on `d` and `Λ`, such
that for `K, M ≥ 1`, `δ, ℓ ∈ (0, 1]` and `m, n ∈ ℕ`, the sum of
`sup_{p ∈ B_M} |μ(□_{n+m+1}, p) - L̄(p)|` and `sup_{q ∈ B_M} |μ*(□_{n+m+1}, q) - L̄*(q)|` is at
most `C (3^{-nα} + δ + ℓ)(K + M)²` up to an `O_1(C (K + M)² ℓ^{-d} δ⁻¹ 3^{-md})` error. -/
theorem exists_osBound_iSup_abs_mu_muStar_sub [NeZero d] (Λ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ δ ℓ : ℝ, 0 < δ → δ ≤ 1 → 0 < ℓ → ℓ ≤ 1 → ∀ m n : ℕ,
        OsBound P (fun L =>
          (⨆ p : originBall d M, |L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p|) +
            (⨆ q : originBall d M,
              |L.muStar (triadicCube d (n + m + 1)) q - effLagrangianDual P q|) -
            C * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ + ℓ) * (K + M) ^ 2) 1
          (C * (K + M) ^ 2 / (ℓ ^ d * δ * 3 ^ (m * d))) := by
  obtain ⟨α, C₆, hα, hα2, hC₆, h⟩ := exists_osBound_abs_mu_muStar_sub_effLagrangian (d := d) Λ
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 4 * Λ ^ 2 + 2 * |Λ| + 4 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (5 + 2 * Real.sqrt d) ^ d := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_pow₀ (by linarith)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (1 + Real.sqrt d) ^ 2 := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; nlinarith
  have hW' : 1 + Real.sqrt d ≤ W := by rw [hW]; nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = C₆ + 2 * c₁ * Real.sqrt d + 1 := ⟨_, rfl⟩
  have hu0 : 0 ≤ 2 * c₁ * Real.sqrt d := by positivity
  have hQ0 : 0 ≤ Q := by linarith
  have hCu : C₆ ≤ u := by linarith
  have hu1 : 2 * c₁ * Real.sqrt d ≤ u := by linarith
  have hu2 : 0 ≤ u := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hWu : 0 ≤ 2 * W * u := by positivity
  have hQWu : 2 * W * u ≤ 2 * Q * W * u := by
    nlinarith [mul_nonneg (sub_nonneg.2 hQ1) hWu]
  have hCa : 2 * C₆ * W ≤ 2 * Q * W * u := by
    refine le_trans ?_ hQWu
    calc 2 * C₆ * W = 2 * W * C₆ := by ring
      _ ≤ 2 * W * u := mul_le_mul_of_nonneg_left hCu (by positivity)
  have hCl : 4 * c₁ * (1 + Real.sqrt d) * Real.sqrt d ≤ 2 * Q * W * u := by
    refine le_trans ?_ hQWu
    calc 4 * c₁ * (1 + Real.sqrt d) * Real.sqrt d
        = (4 * c₁ * Real.sqrt d) * (1 + Real.sqrt d) := by ring
      _ ≤ (4 * c₁ * Real.sqrt d) * W := mul_le_mul_of_nonneg_left hW' (by positivity)
      _ = 2 * W * (2 * c₁ * Real.sqrt d) := by ring
      _ ≤ 2 * W * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
  have hQp : 0 < Q := by linarith
  have hWp : 0 < W := by linarith
  have hup : 0 < u := by linarith
  refine ⟨α, 2 * Q * W * u, hα, hα2, by positivity, ?_⟩
  intro K hK P hP M hM δ ℓ hδ hδ1 hℓ hℓ1 m n
  have := hP.1
  obtain ⟨L₀⟩ := nonempty_of_isProbabilityMeasure P
  have hΛ := L₀.one_le_of_pos (Nat.pos_of_neZero d)
  have hΛa : |Λ| = Λ := abs_of_pos (by linarith)
  have hKpos : 0 < K := by linarith
  have hD : (0 : ℝ) < 3 ^ (m * d) := by positivity
  have ha0 : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) + δ := by positivity
  have hUo := isOpen_triadicCube (d := d) (n + m + 1)
  have hUb := isBounded_triadicCube (d := d) (n + m + 1)
  have hUc := convex_triadicCube (d := d) (n + m + 1)
  have hUn := triadicCube_nonempty (d := d) (n + m + 1)
  have hU0 := volume_triadicCube_ne_zero d (n + m + 1)
  have hpt := fun p => h K hK P hP p δ hδ hδ1 m n
  have hc₁Λ : 2 * Λ + 3 + 2 * Λ ^ 2 ≤ c₁ := by
    rw [hc₁, hΛa]; nlinarith [sq_nonneg Λ]
  have hc₁Λ' : 4 + 4 * Λ ^ 2 ≤ c₁ := by
    rw [hc₁, hΛa]; nlinarith
  have hmeasμ : ∀ p, Measurable (fun L : Lagrangian d Λ K =>
      |L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p|) := fun p =>
    (((measurable_mu hUo hUb p).mono (lagrangianLocalSigma_le _) le_rfl).sub_const _).abs
  have hmeasν : ∀ p, Measurable (fun L : Lagrangian d Λ K =>
      |L.muStar (triadicCube d (n + m + 1)) p - effLagrangianDual P p|) := fun p =>
    (((measurable_muStar hUo hUb hUc p).mono (lagrangianLocalSigma_le _) le_rfl).sub_const
      _).abs
  have hlipμ : ∀ (L : Lagrangian d Λ K) (p p' : Vec d),
      abs (|L.mu (triadicCube d (n + m + 1)) p' - effLagrangian P p'| -
        |L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p|) ≤
      c₁ * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
    intro L p p'
    have hSN : 0 ≤ (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
      have h1 := euclideanNorm_nonneg_sdev p
      have h2 := euclideanNorm_nonneg_sdev p'
      exact mul_nonneg (by linarith) (euclideanNorm_nonneg_sdev _)
    calc _ ≤ |L.mu (triadicCube d (n + m + 1)) p' - L.mu (triadicCube d (n + m + 1)) p| +
          |effLagrangian P p' - effLagrangian P p| := abs_abs_sub_abs_le_aux _ _ _ _
      _ ≤ (2 * Λ + 3) * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) +
          2 * Λ ^ 2 * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) :=
        add_le_add (L.abs_mu_sub_mu_le hKpos.le hUb hU0 p p')
          (abs_effLagrangian_sub_le hK hP p p')
      _ = (2 * Λ + 3 + 2 * Λ ^ 2) *
          ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) := by ring
      _ ≤ c₁ * ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) :=
        mul_le_mul_of_nonneg_right hc₁Λ hSN
      _ = _ := by ring
  have hlipν : ∀ (L : Lagrangian d Λ K) (p p' : Vec d),
      abs (|L.muStar (triadicCube d (n + m + 1)) p' - effLagrangianDual P p'| -
        |L.muStar (triadicCube d (n + m + 1)) p - effLagrangianDual P p|) ≤
      c₁ * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
    intro L p p'
    have hSN : 0 ≤ (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
      have h1 := euclideanNorm_nonneg_sdev p
      have h2 := euclideanNorm_nonneg_sdev p'
      exact mul_nonneg (by linarith) (euclideanNorm_nonneg_sdev _)
    calc _ ≤ |L.muStar (triadicCube d (n + m + 1)) p' -
            L.muStar (triadicCube d (n + m + 1)) p| +
          |effLagrangianDual P p' - effLagrangianDual P p| := abs_abs_sub_abs_le_aux _ _ _ _
      _ ≤ 2 * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) +
          (2 + 4 * Λ ^ 2) * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) :=
        add_le_add (L.abs_muStar_sub_muStar_le hKpos hUo hUb hUc hUn p p')
          (abs_effLagrangianDual_sub_le hK hP p p')
      _ = (4 + 4 * Λ ^ 2) *
          ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) := by ring
      _ ≤ c₁ * ((K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p)) :=
        mul_le_mul_of_nonneg_right hc₁Λ' hSN
      _ = _ := by ring
  have hμ := osBound_iSup_aux (P := P) (X := fun (p : Vec d) (L : Lagrangian d Λ K) =>
      |L.mu (triadicCube d (n + m + 1)) p - effLagrangian P p|) (K := K) (M := M) (δ := δ)
      (ℓ := ℓ) (a := (3 : ℝ) ^ (-((n : ℝ) * α)) + δ) (c₀ := C₆) (c₁ := c₁)
      (D := 3 ^ (m * d)) hK hM hℓ hℓ1 hδ hD ha0 hC₆ hc₁0 hmeasμ hlipμ fun p => (hpt p).1
  have hν := osBound_iSup_aux (P := P) (X := fun (p : Vec d) (L : Lagrangian d Λ K) =>
      |L.muStar (triadicCube d (n + m + 1)) p - effLagrangianDual P p|) (K := K) (M := M)
      (δ := δ) (ℓ := ℓ) (a := (3 : ℝ) ^ (-((n : ℝ) * α)) + δ) (c₀ := C₆) (c₁ := c₁)
      (D := 3 ^ (m * d)) hK hM hℓ hℓ1 hδ hD ha0 hC₆ hc₁0 hmeasν hlipν fun p => (hpt p).2
  have hsum := osBound_add hμ hν le_rfl
  have m1 := hμ.1.add_const ((C₆ * (1 + Real.sqrt d) ^ 2 * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) +
    2 * c₁ * (1 + Real.sqrt d) * Real.sqrt d * ℓ) * (K + M) ^ 2)
  have m2 := hν.1.add_const ((C₆ * (1 + Real.sqrt d) ^ 2 * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) +
    2 * c₁ * (1 + Real.sqrt d) * Real.sqrt d * ℓ) * (K + M) ^ 2)
  simp only [sub_add_cancel] at m1 m2
  have hT : 0 ≤ (K + M) ^ 2 := sq_nonneg _
  refine (hsum.of_le ((m1.add m2).sub_const _) fun L => ?_).mono_scale ?_
  · have key : 2 * (C₆ * (1 + Real.sqrt d) ^ 2 * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ) +
        2 * c₁ * (1 + Real.sqrt d) * Real.sqrt d * ℓ) ≤
        2 * Q * W * u * ((3 : ℝ) ^ (-((n : ℝ) * α)) + δ + ℓ) := by
      rw [← hW]
      nlinarith [mul_le_mul_of_nonneg_right hCa ha0, mul_le_mul_of_nonneg_right hCl hℓ.le]
    have := mul_le_mul_of_nonneg_right key hT
    simp only [Pi.add_apply]
    linarith
  · have e : ((5 + 2 * Real.sqrt d) / ℓ) ^ d *
        (C₆ * ((1 + Real.sqrt d) * (K + M)) ^ 2 / (δ * 3 ^ (m * d))) +
        ((5 + 2 * Real.sqrt d) / ℓ) ^ d *
        (C₆ * ((1 + Real.sqrt d) * (K + M)) ^ 2 / (δ * 3 ^ (m * d))) =
        2 * Q * W * C₆ * (K + M) ^ 2 / (ℓ ^ d * δ * 3 ^ (m * d)) := by
      rw [div_pow, ← hQ, hW]
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hT
    nlinarith [mul_nonneg (mul_nonneg hQ0 hW0) (sub_nonneg.2 hCu)]

end QSH
