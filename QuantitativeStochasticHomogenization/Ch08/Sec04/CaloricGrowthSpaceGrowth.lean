import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricPartsBound

/-!
# Growth of the elements of `A_k(Q_∞)` from `(i)_k` and (3.27)

Armstrong–Kuusi–Mourrat, proof of (3.48) (AKM 6592-6595), with cylinders for Theorem 8.12
(AKM 19812-19814): "The statements (i)_k and (ii)_k imply that every `φ ∈ A_k(ℝ^d)` satisfies, for
every `s ≥ r`, `‖φ‖_{L²(B_s)} ≤ C (s/r)^k ‖φ‖_{L²(B_r)}`."

Filled gap: the print does not write the argument out. Above the scale `r₀`, `(i)_k` gives
`p ∈ Ā_k` with `‖φ - p‖_{L̲²(Q_t)} ≤ C₁ t^{-δ} ‖p‖_{L̲²(Q_t)}`, and `C₁ r₀^{-δ} ≤ 1/2`. So
`‖φ‖_{Q_s} ≤ (3/2) ‖p‖_{Q_s}` and `‖p‖_{Q_r} ≤ 2 ‖φ‖_{Q_r}`. The polynomial grows by (3.27):
`‖p‖_{Q_s} ≤ ∑_{m ≤ k} ‖π_m p‖_{Q_s} = ∑_{m ≤ k} (s/r)^m ‖π_m p‖_{Q_r} ≤ C (s/r)^k ‖p‖_{Q_r}`, where
`π_m p` is the part of parabolic weight `m` (`caloric_equation_3_27`, which comes from the
parabolic (3.7)). Only `(i)_k` is used.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Growth of `A_k(Q_∞)` above `r₀`** (AKM 6592-6595), from `(i)_k` above `r₀` and the
parabolic (3.27), for `r₀ ≤ r ≤ s`: the range used at AKM 6597-6599. -/
theorem caloricGrowthSpace_growth (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (r₀ δ C₁ : ℝ), 0 < r₀ → 0 ≤ δ → 0 ≤ C₁ →
      (∀ φ ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys A k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      ∀ φ ∈ caloricGrowthSpace a k, ∀ r s : ℝ, r₀ ≤ r → r ≤ s →
        scalarRms volume (parabolicCylinder d s) φ ≤
          C * (s / r) ^ k * scalarRms volume (parabolicCylinder d r) φ := by
  obtain ⟨C27, hC27, h27⟩ := caloric_equation_3_27 d hΛ' k
  refine ⟨3 * C27, by positivity, ?_⟩
  intro Λ a A hAs hb r₀ δ C₁ hr₀ hδ hC₁ Hi hsmall φ hφ r s hr hrs
  obtain ⟨p, hp, hpφ⟩ := Hi φ hφ
  have hr0 : 0 < r := lt_of_lt_of_le hr₀ hr
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  -- `(i)_k` with `C₁ t^{-δ} ≤ 1/2`
  have hhalf : ∀ t : ℝ, r₀ ≤ t →
      scalarRms volume (parabolicCylinder d t) (fun z => φ z - p z) ≤
        1 / 2 * scalarRms volume (parabolicCylinder d t) p := by
    intro t ht
    have hsm : C₁ * t ^ (-δ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr₀ ht (by linarith)) hC₁).trans
        hsmall
    exact (hpφ t ht).trans (mul_le_mul_of_nonneg_right hsm (Real.sqrt_nonneg _))
  have htri : ∀ t : ℝ, 0 < t →
      |scalarRms volume (parabolicCylinder d t) φ - scalarRms volume (parabolicCylinder d t) p| ≤
        scalarRms volume (parabolicCylinder d t) (fun z => φ z - p z) := fun t ht =>
    abs_scalarRms_sub_le_gen (hφ.1 t ht).memLp (memLp_parabolicCylinder_of_mem_caloricPolys hp t)
  have hφs : scalarRms volume (parabolicCylinder d s) φ ≤
      3 / 2 * scalarRms volume (parabolicCylinder d s) p := by
    have h1 := (abs_le.1 (htri s hs0)).2
    have h2 := hhalf s (hr.trans hrs)
    linarith
  have hpr : scalarRms volume (parabolicCylinder d r) p ≤
      2 * scalarRms volume (parabolicCylinder d r) φ := by
    have h1 := (abs_le.1 (htri r hr0)).1
    have h2 := hhalf r hr
    linarith
  -- (3.27) and the homogeneity of the parts
  have hp' := hp
  obtain ⟨⟨P, hdeg, hPe⟩, -⟩ := hp
  have hpP : p = evalSpaceTime P := funext hPe
  subst hpP
  have hpart : ∀ m ∈ Finset.range (k + 1),
      scalarRms volume (parabolicCylinder d s) (parabolicPart P m) ≤
        (s / r) ^ k * scalarRms volume (parabolicCylinder d r) (parabolicPart P m) := by
    intro m hm
    have hm' : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hhom := fun (t : ℝ) (ht : 0 < t) =>
      scalarRms_parabolicCylinder_homogeneous (d := d) (f := parabolicPart P m) (m := m)
        (fun l z => parabolicPart_dilate P m l z) ht
    rw [hhom s hs0, hhom r hr0]
    have h1 : (1 : ℝ) ≤ s / r := (one_le_div hr0).2 hrs
    have hX : 0 ≤ scalarRms volume (parabolicCylinder d 1) (parabolicPart P m) :=
      Real.sqrt_nonneg _
    calc s ^ m * scalarRms volume (parabolicCylinder d 1) (parabolicPart P m)
        = (s / r) ^ m * (r ^ m * scalarRms volume (parabolicCylinder d 1) (parabolicPart P m)) := by
          rw [div_pow]; field_simp
      _ ≤ (s / r) ^ k * (r ^ m * scalarRms volume (parabolicCylinder d 1) (parabolicPart P m)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hm') (by positivity)
  have hps : scalarRms volume (parabolicCylinder d s) (evalSpaceTime P) ≤
      C27 * (s / r) ^ k * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := by
    have hs27 := (h27 A hAs hb P hdeg hp' s hs0).1
    have hr27 := (h27 A hAs hb P hdeg hp' r hr0).2
    have hpow : 0 ≤ (s / r) ^ k := by positivity
    calc scalarRms volume (parabolicCylinder d s) (evalSpaceTime P)
        ≤ ∑ m ∈ Finset.range (k + 1),
            scalarRms volume (parabolicCylinder d s) (parabolicPart P m) := hs27
      _ ≤ ∑ m ∈ Finset.range (k + 1),
            (s / r) ^ k * scalarRms volume (parabolicCylinder d r) (parabolicPart P m) :=
          Finset.sum_le_sum hpart
      _ = (s / r) ^ k * ∑ m ∈ Finset.range (k + 1),
            scalarRms volume (parabolicCylinder d r) (parabolicPart P m) := by
          rw [Finset.mul_sum]
      _ ≤ (s / r) ^ k * (C27 * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P)) :=
          mul_le_mul_of_nonneg_left hr27 hpow
      _ = _ := by ring
  have hpow : 0 ≤ (s / r) ^ k := by positivity
  calc scalarRms volume (parabolicCylinder d s) φ
      ≤ 3 / 2 * scalarRms volume (parabolicCylinder d s) (evalSpaceTime P) := hφs
    _ ≤ 3 / 2 * (C27 * (s / r) ^ k *
          scalarRms volume (parabolicCylinder d r) (evalSpaceTime P)) := by linarith
    _ ≤ 3 / 2 * (C27 * (s / r) ^ k * (2 * scalarRms volume (parabolicCylinder d r) φ)) := by
        gcongr
    _ = 3 * C27 * (s / r) ^ k * scalarRms volume (parabolicCylinder d r) φ := by ring

end QSH
