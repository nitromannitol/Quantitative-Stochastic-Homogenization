import QuantitativeStochasticHomogenization.Ch11.Sec04.ScaleDeviation
import QuantitativeStochasticHomogenization.Ch11.Sec04.SubcubeDeviation

/-!
# The bound for the scale `3ⁿ` after taking square roots

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Lemma 11.11, (11.71) and (2.65).

Fix `K ≥ 1`, `M ≥ 1`, `n ≤ m` and write `A = muScaleDeviation P (2(K+M)) m n` for the average of
`sup_{q ∈ B_{2(K+M)}} |μ(z + □ₙ, q) - L̄(q)|` over the subcubes `z + □ₙ ⊆ □ₘ`, plus the same
supremum for `□ₘ`.

* **(11.71) at the radius `2(K+M)` and the exponent `s' = (s+d)/2`.** The average over the
  subcubes is bounded by `C 3^{-nα(d-s')}(K+M)² + O₁(C(K+M)² 3^{-ns'})` (the averaging bound of
  the subcube deviation), and the same bound holds for `□ₘ` with `m` in place of `n`, which is
  weaker since `m ≥ n`. Since `K + 2(K+M) ≤ 3(K+M)`, the radius `2(K+M)` costs a factor `9`.
  The triangle inequality of Lemma A.4 gives `A - a ≤ O₁(θ)` with
  `a = C(K+M)² 3^{-nα(d-s')}` and `θ = C(K+M)² 3^{-ns'}`.
* **The deterministic bound.** `0 ≤ A ≤ C (K+M)²`.
* **The square root, (2.65).** For `A ≥ 0` and `a > 0`, `√A ≤ √a + (A - a)/(2√a)`, since
  `2√a√A ≤ a + A`.
* **The choice `η = (K+M) 3^{-nα(d-s)/8}`.** With `γ = α(d-s)/8` one has `3^{-nα(d-s')} = 3^{-4nγ}`,
  so `√a = √C (K+M) 3^{-2nγ}`. The quantity `R = √A + η + (K+M)√A/η` equals
  `(1 + 3^{nγ})√A + η`; it is at most `C (K+M) 3^{nγ}` deterministically, and
  `R - C(K+M)3^{-nγ} ≤ (1 + 3^{nγ})(A - a)/(2√a)`, so that `R - C(K+M)3^{-nγ}` is
  `O₁(C(K+M) 3^{-nσ})` with `σ = (s+d)/2 - 3α(d-s)/8`.

The main result is `exists_muScaleDeviation_bound`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The elementary inequality (2.65): `√A ≤ √a + (A - a)/(2√a)` for `A ≥ 0` and `a > 0`. -/
private lemma sqrt_le_sqrt_add_div {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    Real.sqrt A ≤ Real.sqrt a + (A - a) / (2 * Real.sqrt a) := by
  have hq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt a)]

/-- The deterministic and stochastic bounds for `R = √A + η + (K+M)√A/η` with
`η = T g⁻¹`, from the bounds `0 ≤ A ≤ C₂ T²` and `A - a ≤ O₁(θ)`, where `a = C₁ T² g⁻⁴`
and `θ = C₁ T² e`. -/
private lemma core_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℝ}
    {T C₁ C₂ C g e a θ : ℝ} (hT : 1 ≤ T) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hg : 1 ≤ g)
    (he : 0 < e) (hC : 2 * Real.sqrt C₁ + 1 ≤ C) (hC' : 2 * Real.sqrt C₂ + 1 ≤ C)
    (ha : a = C₁ * T ^ 2 * (g ^ 4)⁻¹) (hθ : θ = C₁ * T ^ 2 * e)
    (hA0 : ∀ ω, 0 ≤ A ω) (hA2 : ∀ ω, A ω ≤ C₂ * T ^ 2)
    (hA : OsBound P (fun ω => A ω - a) 1 θ) :
    (∀ ω, 0 ≤ Real.sqrt (A ω) + T * g⁻¹ + T * Real.sqrt (A ω) / (T * g⁻¹) ∧
      Real.sqrt (A ω) + T * g⁻¹ + T * Real.sqrt (A ω) / (T * g⁻¹) ≤ C * T * g) ∧
    OsBound P (fun ω => Real.sqrt (A ω) + T * g⁻¹ + T * Real.sqrt (A ω) / (T * g⁻¹) -
      C * T * g⁻¹) 1 (C * T * (g ^ 3 * e)) := by
  have hg0 : 0 < g := by linarith
  have hT0 : 0 < T := by linarith
  have hgi : 0 < g⁻¹ := inv_pos.2 hg0
  obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 < r ∧ C₁ = r ^ 2 :=
    ⟨Real.sqrt C₁, Real.sqrt_pos.2 hC₁, (Real.sq_sqrt hC₁.le).symm⟩
  rw [Real.sqrt_sq hr0.le] at hC
  have hR : ∀ ω, Real.sqrt (A ω) + T * g⁻¹ + T * Real.sqrt (A ω) / (T * g⁻¹) =
      (1 + g) * Real.sqrt (A ω) + T * g⁻¹ := by
    intro ω
    field_simp
    ring
  refine ⟨fun ω => ?_, ?_⟩
  · rw [hR]
    have hS0 : 0 ≤ Real.sqrt (A ω) := Real.sqrt_nonneg _
    have hSle : Real.sqrt (A ω) ≤ Real.sqrt C₂ * T := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hC₂.le]
      exact hA2 ω
    refine ⟨by positivity, ?_⟩
    have h1 : (1 + g) * Real.sqrt (A ω) ≤ (2 * g) * (Real.sqrt C₂ * T) :=
      mul_le_mul (by linarith) hSle hS0 (by positivity)
    have h2 : T * g⁻¹ ≤ T * g :=
      mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hg).trans hg) hT0.le
    have h3 : 0 ≤ (C - 2 * Real.sqrt C₂ - 1) * (T * g) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  · have hq : 0 < r * T * (g ^ 2)⁻¹ := by positivity
    obtain ⟨q, hqdef⟩ : ∃ q, q = r * T * (g ^ 2)⁻¹ := ⟨_, rfl⟩
    rw [← hqdef] at hq
    have haq : a = q ^ 2 := by
      rw [ha, hqdef]
      field_simp
    have hsa : Real.sqrt a = q := by rw [haq]; exact Real.sqrt_sq hq.le
    have hapos : 0 < a := by rw [haq]; positivity
    have hAm : Measurable A := by simpa using hA.1.add_const a
    have hRm : Measurable fun ω => Real.sqrt (A ω) + T * g⁻¹ +
        T * Real.sqrt (A ω) / (T * g⁻¹) - C * T * g⁻¹ :=
      ((hAm.sqrt.add_const _).add ((hAm.sqrt.const_mul T).div_const _)).sub_const _
    have hc : 0 < (1 + g) / (2 * q) := by positivity
    have hcθ : (1 + g) / (2 * q) * θ ≤ C * T * (g ^ 3 * e) := by
      calc (1 + g) / (2 * q) * θ = (1 + g) / 2 * (r * T * e * g ^ 2) := by
            rw [hθ, hqdef]
            field_simp
        _ ≤ g * (r * T * e * g ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r * (T * (g ^ 3 * e)) := by ring
        _ ≤ C * (T * (g ^ 3 * e)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C * T * (g ^ 3 * e) := by ring
    have hqg : (1 + g) * q ≤ 2 * (r * T * g⁻¹) :=
      calc (1 + g) * q ≤ (2 * g) * q := mul_le_mul_of_nonneg_right (by linarith) hq.le
        _ = 2 * (r * T * g⁻¹) := by rw [hqdef]; field_simp
    refine ((hA.const_mul hc).mono_scale hcθ).of_le hRm fun ω => ?_
    rw [hR]
    have h1 := sqrt_le_sqrt_add_div (hA0 ω) hapos
    rw [hsa] at h1
    have h2 : (1 + g) * Real.sqrt (A ω) ≤ (1 + g) * (q + (A ω - a) / (2 * q)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (1 + g) * (q + (A ω - a) / (2 * q)) = (1 + g) * q + (1 + g) / (2 * q) * (A ω - a) :=
      by ring
    have h4 : 0 ≤ (C - 2 * r - 1) * (T * g⁻¹) := mul_nonneg (by linarith) (by positivity)
    nlinarith

/-- Averages of nonnegative terms bounded by `B`. -/
private lemma avg_mem_Icc {r : ℕ} {f : (Fin d → Fin (3 ^ r)) → ℝ} {B : ℝ}
    (h : ∀ z, 0 ≤ f z ∧ f z ≤ B) :
    0 ≤ (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z, f z ∧ (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z, f z ≤ B := by
  have hN : (0 : ℝ) < ((3 : ℝ) ^ r) ^ d := by positivity
  have hcard : (Finset.univ : Finset (Fin d → Fin (3 ^ r))).card = ((3 : ℕ) ^ r) ^ d := by simp
  refine ⟨mul_nonneg (inv_nonneg.2 hN.le) (Finset.sum_nonneg fun z _ => (h z).1), ?_⟩
  have hs : ∑ z, f z ≤ ((3 : ℝ) ^ r) ^ d * B := by
    calc ∑ z, f z ≤ ∑ _z : Fin d → Fin (3 ^ r), B := Finset.sum_le_sum fun z _ => (h z).2
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  rw [inv_mul_le_iff₀ hN]
  exact hs

/-- The subcube of `□ₘ` with `r = 0` is `□ₘ`. -/
private lemma partitionCube_zero_eq (m : ℕ) (z : Fin d → Fin (3 ^ 0)) :
    partitionCube m 0 z = triadicCube d m := by
  ext x
  rw [mem_partitionCube_iff, mem_triadicCube_iff]
  simp

/-- Weakening of an `O₁` bound for `X - c`: a larger centering and a larger scale. -/
private lemma osBound_weaken {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {c c' θ θ' : ℝ} (h : OsBound P (fun ω => X ω - c) 1 θ) (hc : c ≤ c') (hθ : θ ≤ θ') :
    OsBound P (fun ω => X ω - c') 1 θ' := by
  have hX : Measurable X := by simpa using h.1.add_const c
  exact (h.mono_scale hθ).of_le (hX.sub_const _) fun ω => by linarith

/-- Comparison of the constants after the change of radius `T' ≤ 3T`. -/
private lemma const_le {C C₀ T' T u v : ℝ} (hC : 0 < C) (hC₀ : 9 * C ≤ C₀) (hT' : 0 ≤ T')
    (hT'T : T' ≤ 3 * T) (huv : v ≤ u) :
    C * T' ^ 2 * (3 : ℝ) ^ (-u) ≤ C₀ * T ^ 2 * (3 : ℝ) ^ (-v) := by
  have h1 : (3 : ℝ) ^ (-u) ≤ (3 : ℝ) ^ (-v) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg huv)
  have h2 : T' ^ 2 ≤ 9 * T ^ 2 := by
    have := pow_le_pow_left₀ hT' hT'T 2
    nlinarith
  have h3 : C * T' ^ 2 ≤ C₀ * T ^ 2 := by
    have : 0 ≤ T ^ 2 := sq_nonneg T
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  exact mul_le_mul h3 h1 (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (by linarith) (sq_nonneg T))

/-- **The per-scale `O₁` bound after taking square roots** (proof of Lemma 11.11). There is
`α ∈ (0, 1/(4d)]` and, for each `s ∈ (0, d)`, a constant `C` such that, for every `K ≥ 1`, every
law `P` satisfying the standing assumptions, every `M ≥ 1` and all `n ≤ m`, with
`γ = α(d-s)/8`, `σ = (s+d)/2 - 3α(d-s)/8`, `η = (K+M) 3^{-nγ}`, `A` the deviation
`muScaleDeviation P (2(K+M)) m n` and `R = √A + η + (K+M)√A/η`, one has `0 ≤ R ≤ C(K+M) 3^{nγ}`
and `R - C(K+M) 3^{-nγ} ≤ O₁(C(K+M) 3^{-nσ})`. -/
theorem exists_muScaleDeviation_bound [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / (4 * d) ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ m n : ℕ, n ≤ m →
      (∀ L : Lagrangian d Λ K,
        0 ≤ Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) +
            (K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8))) +
            (K + M) * Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) /
              ((K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8)))) ∧
        Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) +
            (K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8))) +
            (K + M) * Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) /
              ((K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8)))) ≤
          C * (K + M) * (3 : ℝ) ^ ((n : ℝ) * (α * ((d : ℝ) - s) / 8))) ∧
      OsBound P (fun L =>
        Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) +
            (K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8))) +
            (K + M) * Real.sqrt (muScaleDeviation P (2 * (K + M)) m n L) /
              ((K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8)))) -
          C * (K + M) * (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8)))) 1
        (C * (K + M) * (3 : ℝ) ^
          (-((n : ℝ) * ((s + d) / 2 - 3 * α * ((d : ℝ) - s) / 8)))) := by
  obtain ⟨α₁, hα₁, -, h1⟩ := exists_osBound_iSup_abs_mu_partitionCube_sub (Λ := Λ) (d := d)
  obtain ⟨α₂, hα₂, -, h2⟩ := exists_osBound_avg_iSup_abs_mu_partitionCube_sub (Λ := Λ) (d := d)
  obtain ⟨Cb, hCb, h3⟩ := exists_iSup_abs_mu_partitionCube_sub_le (Λ := Λ) (d := d)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  refine ⟨min (min α₁ α₂) (1 / (4 * d)), lt_min (lt_min hα₁ hα₂) (by positivity),
    min_le_right _ _, fun s hs0 hsd => ?_⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min (min α₁ α₂) (1 / (4 * d)) := ⟨_, rfl⟩
  rw [← hαdef]
  have hα0 : 0 < α := hαdef ▸ lt_min (lt_min hα₁ hα₂) (by positivity)
  have hαa : α ≤ α₁ := hαdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hαb : α ≤ α₂ := hαdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨s', hs'⟩ : ∃ s' : ℝ, s' = (s + d) / 2 := ⟨_, rfl⟩
  have hs'0 : 0 < s' := by rw [hs']; linarith
  have hs'd : s' < d := by rw [hs']; linarith
  have hτ : 0 ≤ (d : ℝ) - s' := by linarith
  obtain ⟨C₂, hC₂, h1'⟩ := h1 s' hs'0 hs'd
  obtain ⟨C₁, hC₁, h2'⟩ := h2 s' hs'0 hs'd
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 9 * max C₁ C₂ := ⟨_, rfl⟩
  have hC₀1 : 9 * C₁ ≤ C₀ := by have := le_max_left C₁ C₂; rw [hC₀]; linarith
  have hC₀2 : 9 * C₂ ≤ C₀ := by have := le_max_right C₁ C₂; rw [hC₀]; linarith
  have hC₀pos : 0 < C₀ := by linarith
  refine ⟨max (2 * Real.sqrt (2 * C₀) + 1) (2 * Real.sqrt (18 * Cb) + 1), ?_, ?_⟩
  · exact lt_max_of_lt_left (by positivity)
  intro K hK P hP M hM m n hnm
  have := hP.1
  have hT : 2 ≤ K + M := by linarith
  have hM' : 1 ≤ 2 * (K + M) := by linarith
  have hT3 : K + 2 * (K + M) ≤ 3 * (K + M) := by linarith
  have hT0 : 0 ≤ K + 2 * (K + M) := by linarith
  obtain ⟨z₀⟩ : Nonempty (Fin d → Fin (3 ^ 0)) := ⟨fun _ => ⟨0, by norm_num⟩⟩
  -- the two stochastic bounds
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ,
      c₀ = C₀ * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s'))) := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = C₀ * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s')) :=
    ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnm' : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
  have hA1 : OsBound P (fun L => (((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
      (⨆ p : originBall d (2 * (K + M)),
        |L.mu (partitionCube n (m - n) z) p - effLagrangian P p|) - c₀) 1 θ₀ := by
    refine osBound_weaken (h2' K hK P hP (2 * (K + M)) hM' n (m - n)) ?_ ?_
    · rw [hc₀]
      exact const_le hC₁ hC₀1 hT0 hT3
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαb hn0) hτ)
    · rw [hθ₀]
      exact const_le hC₁ hC₀1 hT0 hT3 le_rfl
  have hA2 : OsBound P (fun L => (⨆ p : originBall d (2 * (K + M)),
      |L.mu (triadicCube d m) p - effLagrangian P p|) - c₀) 1 θ₀ := by
    have h := h1' K hK P hP (2 * (K + M)) hM' m 0 z₀
    simp only [partitionCube_zero_eq] at h
    refine osBound_weaken h ?_ ?_
    · rw [hc₀]
      exact const_le hC₂ hC₀2 hT0 hT3
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hnm' hαa hα0.le (Nat.cast_nonneg m)) hτ)
    · rw [hθ₀]
      exact const_le hC₂ hC₀2 hT0 hT3 (mul_le_mul_of_nonneg_right hnm' hs'0.le)
  have hA : OsBound P (fun L => muScaleDeviation P (2 * (K + M)) m n L - (c₀ + c₀)) 1
      (θ₀ + θ₀) := by
    have := osBound_add hA1 hA2 le_rfl
    convert this using 1
    funext L
    unfold muScaleDeviation muDeviation
    ring
  have hsq : (K + 2 * (K + M)) ^ 2 ≤ 9 * (K + M) ^ 2 := by
    have := pow_le_pow_left₀ hT0 hT3 2
    nlinarith
  have hbd : ∀ L : Lagrangian d Λ K,
      0 ≤ muScaleDeviation P (2 * (K + M)) m n L ∧
        muScaleDeviation P (2 * (K + M)) m n L ≤ 18 * Cb * (K + M) ^ 2 := by
    intro L
    obtain ⟨a0, a1⟩ := avg_mem_Icc (fun z => h3 K hK P hP (2 * (K + M)) hM' n (m - n) z L)
    have hm := h3 K hK P hP (2 * (K + M)) hM' m 0 z₀ L
    simp only [partitionCube_zero_eq] at hm
    unfold muScaleDeviation muDeviation
    have := mul_le_mul_of_nonneg_left hsq hCb.le
    constructor <;> nlinarith [hm.1, hm.2]
  have hg0 : 0 ≤ (n : ℝ) * (α * ((d : ℝ) - s) / 8) :=
    mul_nonneg hn0 (by have : 0 ≤ (d : ℝ) - s := by linarith
                       positivity)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (3 : ℝ) ^ ((n : ℝ) * (α * ((d : ℝ) - s) / 8)) := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := hg ▸ Real.one_le_rpow (by norm_num) hg0
  have hη : (3 : ℝ) ^ (-((n : ℝ) * (α * ((d : ℝ) - s) / 8))) = g⁻¹ := by
    rw [hg]
    exact Real.rpow_neg (by norm_num) _
  have hg4 : g ^ 4 = (3 : ℝ) ^ ((n : ℝ) * α * ((d : ℝ) - s')) := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [hs']
    push_cast
    ring
  have hg3 : g ^ 3 * (3 : ℝ) ^ (-((n : ℝ) * s')) =
      (3 : ℝ) ^ (-((n : ℝ) * ((s + d) / 2 - 3 * α * ((d : ℝ) - s) / 8))) := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [hs']
    push_cast
    ring
  have hinv : (g ^ 4)⁻¹ = (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s'))) := by
    rw [hg4, Real.rpow_neg (by norm_num)]
  rw [hη, ← hg3, ← hg]
  exact core_bound (A := fun L => muScaleDeviation P (2 * (K + M)) m n L) (T := K + M)
    (C₁ := 2 * C₀) (C₂ := 18 * Cb) (e := (3 : ℝ) ^ (-((n : ℝ) * s')))
    (by linarith) (by positivity) (by positivity) hg1 (by positivity) (le_max_left _ _)
    (le_max_right _ _) (by rw [hinv, hc₀]; ring) (by rw [hθ₀]; ring)
    (fun L => (hbd L).1) (fun L => (hbd L).2) hA

end QSH
