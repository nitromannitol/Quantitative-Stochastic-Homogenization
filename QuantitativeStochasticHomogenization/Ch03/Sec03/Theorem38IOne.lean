import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIterationHigher

/-!
# Statement `(i)₁` of Theorem 3.8

Armstrong–Kuusi–Mourrat, Theorem 3.8, statement `(i)_k` for `k = 1`, through (3.47): (3.51), `(i)₀`
and `(ii)₁` give, above a random scale `X ≤ O_s(C)` and for almost every coefficient field, for every
`u ∈ A_1` some `p ∈ Ā_1` with `‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X`
(`theorem_3_8_i_one`). Steps 1–3 of the proof of (3.47) (`exists_homogeneous_growth`, `k = 1`)
give `q ∈ Ā_1` homogeneous of degree 1 with `r^{-1} ‖u - q‖_{L̲²(B_r)} → 0`; with `φ_q ∈ A_1`
from `(ii)₁` (Step 4), `u - φ_q ∈ A_0` is a constant by `(i)₀`, and `p = q + c`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Theorem 3.8 `(i)₁` with the exponent of (3.44)**, for `d ≥ 2` and `Λ > 1`: there is
`α(d, Λ) > 0` (that of Proposition 3.2) such that, for every `s ∈ (0, d)`, with
`δ := α(d - s) ∧ ½` (3.44), there is `C` such that, for every law satisfying the assumptions, a
random variable `X ≥ 1` with `X ≤ O_s(C)` satisfies, for almost every coefficient field: for every
`u ∈ A_1` there is `p ∈ Ā_1` with `‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every
`R ≥ X`. -/
theorem theorem_3_8_i_one_exponent (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
            C * R ^ (-min (α * ((d : ℝ) - s)) (1 / 2)) * scalarRms volume (ball 0 R) p := by
  obtain ⟨α, hα, h2all⟩ := theorem_3_8_ii_one_exponent hd hΛ
  refine ⟨α, hα, fun s hs hsd => ?_⟩
  obtain ⟨C₀, hC₀, h380⟩ := theorem_3_8_zero hd hΛ hs hsd
  obtain ⟨C₂, CX₂, hC₂, hCX₂, h2⟩ := h2all s hs hsd
  obtain ⟨δ₂, hδ₂def⟩ : ∃ δ₂ : ℝ, δ₂ = min (α * ((d : ℝ) - s)) (1 / 2) := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by rw [hδ₂def]; exact lt_min (mul_pos hα (by linarith)) (by norm_num)
  rw [← hδ₂def] at h2 ⊢
  obtain ⟨δ₀, hδ₀0, -, h50all⟩ := equation_3_50 hd hΛ hs hsd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈1 / δ₀⌉₊ := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hn' : 1 / δ₀ ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 / (2 * n + 1) := ⟨_, rfl⟩
  have h2n : (0 : ℝ) < 2 * n + 1 := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδ, div_le_iff₀ h2n]
    rw [div_le_iff₀ hδ₀0] at hn'
    nlinarith
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one h2n]; linarith
  obtain ⟨θ, C5, CX5, hCX5, hθC, h50⟩ := h50all δ hδ0 hδδ₀
  obtain ⟨hθ0, hθ1, hC50⟩ := hθC 2
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) 1
  refine ⟨C₂ * C27, (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max C₀ CX₂) CX5,
    mul_nonneg hC₂ hC27, by positivity, fun P hP => ?_⟩
  obtain ⟨X₀, hX₀os, hX₀1, hX₀ae⟩ := h380 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := h2 P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h50 P hP
  refine ⟨fun a => max (max (X₀ a) (X₂ a)) (X₅ a), osBound_max (osBound_max hX₀os hX₂os) hX₅os,
    fun a => le_max_of_le_left (le_max_of_le_left (hX₀1 a)), ?_⟩
  filter_upwards [hX₀ae, hX₂ae, hX₅ae] with a ha0 ha2 ha5
  intro u hu
  obtain ⟨hi0, -, -⟩ := ha0
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (X₀ a) (X₂ a)) (X₅ a) := ⟨_, rfl⟩
  have hX₂r : X₂ a ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_left (le_max_right _ _)
  have hX₅r : X₅ a ≤ r₀ := by rw [hr₀def]; exact le_max_right _ _
  have hr₀1 : 1 ≤ r₀ := (hX₅1 a).trans hX₅r
  have hr₀ : 0 < r₀ := by linarith
  have H50 : ∀ r : ℝ, X₅ a ≤ r → ∀ v, IsSolutionBall a r v →
      harmonicFlatness (homogenizedMatrix P) 2 v (θ 2 * r) ≤
        1 / 4 * θ 2 ^ ((2 : ℝ) + 1 - δ / 2) * harmonicFlatness (homogenizedMatrix P) 2 v r +
          C5 2 * r ^ (-δ) * scalarRms volume (ball 0 r) v := fun r hr v hv => by
    simpa only [Nat.cast_ofNat] using ha5 2 r hr v hv
  have hsol : ∀ R : ℝ, 0 < R → IsSolutionBall a R u := fun R hR =>
    isSolutionBall_of_mem_solutionGrowthSpace hu hR
  have hu2 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * scalarRms volume (ball 0 r) u) atTop (𝓝 0) := hu.2
  have H50' : ∀ r : ℝ, X₅ a ≤ r → ∀ v, IsSolutionBall a r v →
      harmonicFlatness (homogenizedMatrix P) (1 + 1) v (θ 2 * r) ≤
        1 / 4 * θ 2 ^ (((1 + 1 : ℕ) : ℝ) + 1 - δ / 2) *
            harmonicFlatness (homogenizedMatrix P) (1 + 1) v r +
          C5 2 * r ^ (-δ) * scalarRms volume (ball 0 r) v := fun r hr v hv => by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using H50 r hr v hv
  obtain ⟨q, hq, r₁, hr₁r, M, hM, hgrowth⟩ := exists_homogeneous_growth
    (A := homogenizedMatrix P) (k := 1) le_rfl hθ0 (by linarith) hC50.le hδ0 hδ1 (hX₅1 a) hX₅r
    H50' hsol hu2
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₀ hr₁r
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((1 : ℕ) : ℝ) - δ := ⟨_, rfl⟩
  rw [← hσ] at hgrowth
  have hσ0 : 0 ≤ σ := by rw [hσ]; push_cast; linarith
  have hσ1 : σ < 1 := by rw [hσ]; push_cast; linarith
  obtain ⟨φ, hφ, hφb⟩ := ha2 q hq.1
  -- `u - φ ∈ A_0`
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = Real.sqrt ((θ 2)⁻¹ ^ d) * M * θ 2 ^ (-σ) := ⟨_, rfl⟩
  obtain ⟨nv, hnv⟩ : ∃ nv, nv = scalarRms volume (ball (0 : Vec d) 1) q := ⟨_, rfl⟩
  have hqball : ∀ r : ℝ, 0 < r → scalarRms volume (ball 0 r) q = r * nv := fun r hr => by
    have h := scalarRms_ball_homogeneous (k := 1) (q := q)
      (fun t _ x => homogeneousHarmonic_smul hq t x) (r := 1) hr
    rwa [mul_one, pow_one, ← hnv] at h
  have hA0 : (fun x => u x - φ x) ∈ solutionGrowthSpace a 0 := by
    refine ⟨fun R hR => (hsol R hR).sub (isSolutionBall_of_mem_solutionGrowthSpace hφ hR), ?_⟩
    have hlim : Tendsto (fun r : ℝ => K0 * r ^ (-(1 - σ)) + C₂ * nv * r ^ (-δ₂)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - σ)).const_mul K0).add
        ((tendsto_rpow_neg_atTop hδ₂0).const_mul (C₂ * nv))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
    · filter_upwards [eventually_ge_atTop r₁] with r hr
      have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr
      have hr0' : r ≠ 0 := hr0.ne'
      have h1 : scalarRms volume (ball 0 r) (fun x => u x - q x) ≤ K0 * r ^ σ := by
        rw [hK0]
        exact scalarRms_le_of_radii hθ0 (by linarith) hr₁ hσ0 hM
          (fun R hR => (hsol R hR).1.sub (memLp_of_mem_homogeneousHarmonic hq R)) hgrowth hr
      have h2 : scalarRms volume (ball 0 r) (fun x => φ x - q x) ≤ C₂ * nv * r ^ (-δ₂) * r := by
        have h := hφb r (hX₂r.trans (hr₁r.trans hr))
        rw [hqball r hr0] at h
        calc _ ≤ _ := h
          _ = _ := by ring
      have h3 : scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          scalarRms volume (ball 0 r) (fun x => u x - q x) +
            scalarRms volume (ball 0 r) (fun x => φ x - q x) := by
        calc _ = scalarRms volume (ball 0 r)
              (fun x => (u x - q x) - (φ x - q x)) := by
              congr 1
              funext x
              ring
          _ ≤ _ := scalarRms_sub_le (f := fun x => u x - q x) (g := fun x => φ x - q x)
              ((hsol r hr0).1.sub (memLp_of_mem_homogeneousHarmonic hq r))
              ((hφ.1 r hr0).1.sub (memLp_of_mem_homogeneousHarmonic hq r))
      have e1 : r⁻¹ * (K0 * r ^ σ) = K0 * r ^ (-(1 - σ)) := by
        rw [neg_sub, Real.rpow_sub_one hr0.ne']
        field_simp
      have e2 : r⁻¹ * (C₂ * nv * r ^ (-δ₂) * r) = C₂ * nv * r ^ (-δ₂) := by
        field_simp
      simp only [zero_add, pow_one]
      calc r⁻¹ * scalarRms volume (ball 0 r) (fun x => u x - φ x)
          ≤ r⁻¹ * (K0 * r ^ σ + C₂ * nv * r ^ (-δ₂) * r) :=
            mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (inv_nonneg.2 hr0.le)
        _ = _ := by rw [mul_add, e1, e2]
  -- `(i)₀`: `u - φ` is a constant
  obtain ⟨c, ⟨⟨Pc, hPc, hPce⟩, -⟩, hce⟩ := hi0 _ hA0
  have hcconst : ∀ x, c x = Pc.coeff 0 := fun x => by
    rw [hPce x, eval_eq_sum_homogeneousComponent hPc, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_C]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Pc.coeff 0 := ⟨_, rfl⟩
  refine ⟨fun x => q x + c₀, add_mem_harmonicPolys hq.1 (const_mem_harmonicPolys _ 1 c₀),
    fun R hR' => ?_⟩
  have hR : r₀ ≤ R := by rw [hr₀def]; exact hR'
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hae : scalarRms volume (ball 0 R) (fun x => u x - (q x + c₀)) =
      scalarRms volume (ball 0 R) (fun x => φ x - q x) := by
    refine scalarRms_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hce] with x hx
    rw [hcconst, ← hc₀] at hx
    linarith
  -- (3.27) for `p = q + c₀`
  obtain ⟨-, Pq, hPq, hqP⟩ := hq
  have hPqh : Pq.IsHomogeneous 1 := hPq
  have hQ1 : MvPolynomial.homogeneousComponent 1 (Pq + MvPolynomial.C c₀) = Pq := by
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self hPqh,
      MvPolynomial.homogeneousComponent_eq_zero _ _ (by simp), add_zero]
  have hQdeg : (Pq + MvPolynomial.C c₀).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hPqh.totalDegree_le (by simp))
  have hcomp : scalarRms volume (ball 0 R) q ≤
      C27 * scalarRms volume (ball 0 R) (fun x => q x + c₀) := by
    have h := (h27 _ hQdeg R hR0).2
    have hsingle := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 R)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m
        (Pq + MvPolynomial.C c₀))))
      (fun i _ => scalarRms_nonneg _ _) (by simp : 1 ∈ Finset.range (1 + 1))
    beta_reduce at hsingle
    rw [hQ1] at hsingle
    have e1 : (fun x => MvPolynomial.eval x Pq) = q := funext fun x => (hqP x).symm
    have e : (fun x => MvPolynomial.eval x (Pq + MvPolynomial.C c₀)) = fun x => q x + c₀ := by
      funext x
      rw [map_add, MvPolynomial.eval_C, hqP]
    rw [e1] at hsingle
    rw [e] at h
    exact hsingle.trans h
  rw [hae]
  calc scalarRms volume (ball 0 R) (fun x => φ x - q x)
      ≤ C₂ * R ^ (-δ₂) * scalarRms volume (ball 0 R) q :=
        hφb R (hX₂r.trans hR)
    _ ≤ C₂ * R ^ (-δ₂) * (C27 * scalarRms volume (ball 0 R) (fun x => q x + c₀)) :=
        mul_le_mul_of_nonneg_left hcomp (mul_nonneg hC₂ (Real.rpow_nonneg hR0.le _))
    _ = _ := by ring

/-- **Theorem 3.8 `(i)₁`**, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `δ ∈ (0, ½]` and `C`
such that, for every law satisfying the assumptions, a random variable `X ≥ 1` with `X ≤ O_s(C)`
satisfies, for almost every coefficient field: for every `u ∈ A_1` there is `p ∈ Ā_1` with
`‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X`. -/
theorem theorem_3_8_i_one (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
            C * R ^ (-δ) * scalarRms volume (ball 0 R) p := by
  obtain ⟨α, hα, h⟩ := theorem_3_8_i_one_exponent hd hΛ
  exact ⟨min (α * ((d : ℝ) - s)) (1 / 2), lt_min (mul_pos hα (by linarith)) (by norm_num),
    min_le_right _ _, h s hs hsd⟩

end QSH
