import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Proved

/-!
# Theorem 8.12 with one exponent and one random scale for every `k`

ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 8.12): the printed prefactor
`H^{d/2}` of the proof of Theorem 3.8 (AKM 5984-5988), whose proof Theorem 8.12 repeats with
cylinders (AKM 19812-19814), is too small because the right-hand sides change scale too; with
cylinders `|Q_r| ∝ r^{d+2}`, and the factors are `H^{(d+2)/2+k}` for `(i)_k`, `(ii)_k` and
`H^{(d+2)/2+k+1}` for `(iii)_k`. The constants are `C(s, k, d, Λ)` (erratum qa-145).

Armstrong–Kuusi–Mourrat, Theorem 8.12 (AKM 19785-19814), as printed: one exponent `δ(s, d, Λ)`
and one random scale `X_s ≤ O_s(C(s, d, Λ))` for every `k` (`theorem_8_12`).

The proof is the book's (that of Theorem 3.8 with cylinders, as in `theorem_3_8_uniform`). The
random scale `X_s` is the maximum of the scales of Theorem 8.7 (the base case), of the parabolic
(3.50) (with the exponent `δ`) and of the parabolic (3.52); none depends on `k`. The exponent is
`δ = γ ∧ δ₀`, with `γ` the exponent of (3.52) and `δ₀ ≤ ½` the threshold of (3.50). Above
`r₀ = H(k) ∨ X_s`, (3.43), the implications (3.46)-(3.49) are run by induction on `k` with the
deterministic forms `caloricImplication346_holds`, `caloric_implication_347`,
`caloric_implication_348` and `caloric_implication_349`; the thresholds `H(k)` and the constants
are chosen before the law. Below `H(k)` the constants are enlarged (AKM 5984-5988: "if `X_s ≤ H`,
we may simply enlarge the constant in each statement"): by `H^{(d+2)/2} C_g H^k` for `(i)_k` and
`(ii)_k` (`enlarge_poly_cyl`), and by `H^{(d+2)/2} H^{k+1}` for `(iii)_k`, with `φ = 0` when
`R < H` and the estimate at `r' = H` when `r < H ≤ R` (`enlarge_iii_cyl`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem srms_nonneg_t812 (U : Set (Vec d × ℝ)) (f : Vec d × ℝ → ℝ) :
    0 ≤ scalarRms volume U f :=
  Real.sqrt_nonneg _

/-- `(i)_k` for one coefficient field above a deterministic radius `r₀`. -/
private def CI (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys A k, ∀ R : ℝ, r₀ ≤ R →
    scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
      C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- `(ii)_k` for one coefficient field above a deterministic radius `r₀`. -/
private def CII (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ p ∈ caloricPolys A k, ∃ u ∈ caloricGrowthSpace a k, ∀ R : ℝ, r₀ ≤ R →
    scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
      C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- `(iii')_k`, (3.45) with cylinders, for one coefficient field above a deterministic radius. -/
private def CIIIp (a : CoefficientField d Λ) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
    ∀ r : ℝ, r₀ ≤ r → r ≤ R → scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
      C * (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (parabolicCylinder d R) u

/-- `(iii)_k`, (8.38), for one coefficient field above a deterministic radius `r₀`. -/
private def CIII (a : CoefficientField d Λ) (k : ℕ) (r₀ C : ℝ) : Prop :=
  ∀ R : ℝ, r₀ ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
    ∀ r : ℝ, r₀ ≤ r → r ≤ R → scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
      C * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u

private theorem ci_mono {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {r₀ r₁ C C' δ : ℝ}
    (h : CI a A k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') : CI a A k r₁ C' δ := by
  intro u hu
  obtain ⟨p, hp, hb⟩ := h u hu
  exact ⟨p, hp, fun R hR => (hb R (hr.trans hR)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)) (srms_nonneg_t812 _ _))⟩

private theorem cii_mono {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {r₀ r₁ C C' δ : ℝ}
    (h : CII a A k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') : CII a A k r₁ C' δ := by
  intro p hp
  obtain ⟨u, hu, hb⟩ := h p hp
  exact ⟨u, hu, fun R hR => (hb R (hr.trans hR)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)) (srms_nonneg_t812 _ _))⟩

private theorem ciiip_mono {a : CoefficientField d Λ} {k : ℕ} {r₀ r₁ C C' δ : ℝ}
    (h : CIIIp a k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') : CIIIp a k r₁ C' δ := by
  intro R hR u hu
  obtain ⟨φ, hφ, hb⟩ := h R (hr.trans hR) u hu
  exact ⟨φ, hφ, fun r hr' hrR => (hb r (hr.trans hr') hrR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    (srms_nonneg_t812 _ _))⟩

private theorem ciii_mono {a : CoefficientField d Λ} {k : ℕ} {r₀ C C' : ℝ}
    (h : CIII a k r₀ C) (h0 : 0 ≤ r₀) (hC : C ≤ C') : CIII a k r₀ C' := by
  intro R hR u hu
  obtain ⟨φ, hφ, hb⟩ := h R hR u hu
  exact ⟨φ, hφ, fun r hr hrR => (hb r hr hrR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    (srms_nonneg_t812 _ _))⟩

/-- The base case above `X ≥ X₀`, from the deterministic base case `caloric_base_zero_above`
(Theorem 8.7 at the radius `X₀`). -/
private theorem level_zero_cyl {a : CoefficientField d Λ} (A : Mat d) {X₀ X C δ : ℝ}
    (hX₀ : 1 ≤ X₀) (hX : X₀ ≤ X) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h824 : ParabolicLipschitzEstimateFrom a X₀ C) :
    CI a A 0 X (C * (1 + 3 * Real.sqrt (2 ^ (d + 2)))) δ ∧
      CII a A 0 X (C * (1 + 3 * Real.sqrt (2 ^ (d + 2)))) δ ∧
      CIIIp a 0 X (C * (1 + 3 * Real.sqrt (2 ^ (d + 2)))) δ := by
  obtain ⟨h1, h2, h3⟩ := caloric_base_zero_above (lt_of_lt_of_le one_pos hX₀) hC h824 A hδ
  have h0 : 0 ≤ X₀ := by linarith
  exact ⟨ci_mono h1 h0 hX le_rfl, cii_mono h2 h0 hX le_rfl, ciiip_mono h3 h0 hX le_rfl⟩

/-- ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 8.12): the printed prefactor
`H^{d/2}` (AKM 5984-5988) is too small because the right-hand sides change scale too; with
cylinders the factors are `H^{(d+2)/2+k}` for `(i)` and `(ii)` and `H^{(d+2)/2+k+1}` for `(iii)`.

**Enlarging the constant below `H`, for `(i)_k` and `(ii)_k`**, with cylinders: an estimate
`‖u - p‖_{L̲²(Q_R)} ≤ C R^{-δ} ‖p‖_{L̲²(Q_R)}` for `R ≥ X ∨ H` holds for `R ≥ X ≥ 1` with the
constant `C (1 + H^{(d+2)/2} C_g H^k)`, `C_g` the constant of `caloricPolys_scalarRms_growth`. -/
private theorem enlarge_poly_cyl {k : ℕ} {u p : Vec d × ℝ → ℝ} {X H C δ Cg : ℝ}
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hCg : 0 ≤ Cg)
    (hgrow : ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t →
      scalarRms volume (parabolicCylinder d (t * ρ)) p ≤
        Cg * t ^ k * scalarRms volume (parabolicCylinder d ρ) p)
    (hu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (parabolicCylinder d R)))
    (hpm : ∀ R : ℝ, MemLp p 2 (volume.restrict (parabolicCylinder d R)))
    (hb : ∀ R : ℝ, max X H ≤ R →
      scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
        C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) (R : ℝ) (hR : X ≤ R) :
    scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
      C * (1 + Real.sqrt (H ^ (d + 2)) * Cg * H ^ k) * R ^ (-δ) *
        scalarRms volume (parabolicCylinder d R) p := by
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hRδ : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR0.le _
  have hp0 := srms_nonneg_t812 (d := d) (parabolicCylinder d R) p
  have hK : 0 ≤ Real.sqrt (H ^ (d + 2)) * Cg * H ^ k :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCg) (pow_nonneg hH0.le _)
  have hM : 0 ≤ C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p :=
    mul_nonneg (mul_nonneg hC hRδ) hp0
  by_cases hRH : max X H ≤ R
  · refine (hb R hRH).trans ?_
    have : C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p ≤
        (1 + Real.sqrt (H ^ (d + 2)) * Cg * H ^ k) *
          (C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) :=
      le_mul_of_one_le_left hM (by linarith)
    exact this.trans (le_of_eq (by ring))
  · push Not at hRH
    have hRH' : R < H := by
      rcases lt_max_iff.1 hRH with h | h
      · linarith
      · exact h
    have hmaxH : max X H = H := max_eq_right (by linarith)
    have hmem : MemLp (fun z => u z - p z) 2 (volume.restrict (parabolicCylinder d H)) :=
      (hu H hH0).sub (hpm H)
    have h1 := scalarRms_parabolicCylinder_le hR0 hRH'.le hmem
    have h2 := hb H (by rw [hmaxH])
    have hHR1 : 1 ≤ H / R := by rw [le_div_iff₀ hR0]; linarith
    have h3 : scalarRms volume (parabolicCylinder d H) p ≤
        Cg * (H / R) ^ k * scalarRms volume (parabolicCylinder d R) p := by
      have h := hgrow (H / R) R hR0 hHR1
      rwa [div_mul_cancel₀ _ hR0.ne'] at h
    have hHR : H / R ≤ H := div_le_self hH0.le hR1
    have hHR0 : 0 ≤ H / R := by positivity
    have hsq : Real.sqrt ((H / R) ^ (d + 2)) ≤ Real.sqrt (H ^ (d + 2)) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hHR0 hHR _)
    have hpk : (H / R) ^ k ≤ H ^ k := pow_le_pow_left₀ hHR0 hHR k
    have hHδ : H ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hRH'.le (by linarith)
    calc scalarRms volume (parabolicCylinder d R) (fun z => u z - p z)
        ≤ Real.sqrt ((H / R) ^ (d + 2)) *
            (C * H ^ (-δ) * scalarRms volume (parabolicCylinder d H) p) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt (H ^ (d + 2)) * (C * R ^ (-δ) *
            (Cg * H ^ k * scalarRms volume (parabolicCylinder d R) p)) := by
          refine mul_le_mul hsq (mul_le_mul (mul_le_mul_of_nonneg_left hHδ hC) (h3.trans ?_)
            (srms_nonneg_t812 _ _) (mul_nonneg hC hRδ)) (mul_nonneg (mul_nonneg hC
              (Real.rpow_nonneg hH0.le _)) (srms_nonneg_t812 _ _)) (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hCg) hp0
      _ = Real.sqrt (H ^ (d + 2)) * Cg * H ^ k *
            (C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) := by ring
      _ ≤ (1 + Real.sqrt (H ^ (d + 2)) * Cg * H ^ k) *
            (C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) :=
          mul_le_mul_of_nonneg_right (by linarith) hM
      _ = _ := by ring

/-- ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 8.12): the printed prefactor
`H^{d/2}` (AKM 5984-5988) is too small because the right-hand sides change scale too; with
cylinders the factors are `H^{(d+2)/2+k}` for `(i)` and `(ii)` and `H^{(d+2)/2+k+1}` for `(iii)`.

**Enlarging the constant below `H`, for `(iii)_k`**, with cylinders: `(iii)_k` above `X ∨ H` gives
`(iii)_k` above `X ≥ 1` with the constant `(C + 1) H^{(d+2)/2} H^{k+1}`: `φ = 0` when `R < H`, and
the estimate at `r' = H` when `r < H ≤ R`. -/
private theorem enlarge_iii_cyl {a : CoefficientField d Λ} {k : ℕ} {X H C : ℝ} (hX : 1 ≤ X)
    (hH : 1 ≤ H) (hC : 0 ≤ C) (h : CIII a k (max X H) C) :
    CIII a k X ((C + 1) * Real.sqrt (H ^ (d + 2)) * H ^ (k + 1)) := by
  intro R hR u hu
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hsH : 1 ≤ Real.sqrt (H ^ (d + 2)) := Real.one_le_sqrt.2 (one_le_pow₀ hH)
  have hHk : 1 ≤ H ^ (k + 1) := one_le_pow₀ hH
  have hu0 := srms_nonneg_t812 (d := d) (parabolicCylinder d R) u
  by_cases hRH : H ≤ R
  · obtain ⟨φ, hφ, hb⟩ := h R (max_le hR hRH) u hu
    refine ⟨φ, hφ, fun r hr hrR => ?_⟩
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 < r := by linarith
    have hrR0 : 0 ≤ (r / R) ^ (k + 1) := by positivity
    by_cases hrH : max X H ≤ r
    · refine (hb r hrH hrR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hrR0) hu0)
      calc C ≤ (C + 1) * 1 * 1 := by linarith
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsH (by linarith)) hHk zero_le_one
            (by positivity)
    · push Not at hrH
      have hrH' : r < H := by
        rcases lt_max_iff.1 hrH with h' | h'
        · linarith
        · exact h'
      have hmaxH : max X H = H := max_eq_right (by linarith)
      have hmem : MemLp (fun z => u z - φ z) 2 (volume.restrict (parabolicCylinder d H)) :=
        (hu.mono hH0.le hRH).memLp.sub (hφ.1 H hH0).memLp
      have h1 := scalarRms_parabolicCylinder_le hr0 hrH'.le hmem
      have h2 := hb H (by rw [hmaxH]) hRH
      have hHR : (H / R) ^ (k + 1) ≤ H ^ (k + 1) * (r / R) ^ (k + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hR0]
        nlinarith
      have hsq : Real.sqrt ((H / r) ^ (d + 2)) ≤ Real.sqrt (H ^ (d + 2)) :=
        Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (div_le_self hH0.le hr1) _)
      have hN : 0 ≤ Real.sqrt (H ^ (d + 2)) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
          scalarRms volume (parabolicCylinder d R) u := by positivity
      calc scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z)
          ≤ Real.sqrt ((H / r) ^ (d + 2)) *
              (C * (H / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt (H ^ (d + 2)) * (C * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (parabolicCylinder d R) u) :=
            mul_le_mul hsq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHR hC) hu0)
              (mul_nonneg (mul_nonneg hC (by positivity)) hu0) (Real.sqrt_nonneg _)
        _ = C * (Real.sqrt (H ^ (d + 2)) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (parabolicCylinder d R) u) := by ring
        _ ≤ (C + 1) * (Real.sqrt (H ^ (d + 2)) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (parabolicCylinder d R) u) := mul_le_mul_of_nonneg_right
                (by linarith) hN
        _ = _ := by ring
  · push Not at hRH
    refine ⟨fun _ => 0, zero_mem_caloricGrowthSpace a k, fun r hr hrR => ?_⟩
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 < r := by linarith
    simp only [sub_zero]
    have hsq : Real.sqrt ((R / r) ^ (d + 2)) ≤ Real.sqrt (H ^ (d + 2)) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity)
        ((div_le_self hR0.le hr1).trans hRH.le) _)
    have hone : 1 ≤ H ^ (k + 1) * (r / R) ^ (k + 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [mul_div_assoc', le_div_iff₀ hR0]
      nlinarith
    calc scalarRms volume (parabolicCylinder d r) u
        ≤ Real.sqrt ((R / r) ^ (d + 2)) * scalarRms volume (parabolicCylinder d R) u :=
          scalarRms_parabolicCylinder_le hr0 hrR hu.memLp
      _ ≤ Real.sqrt (H ^ (d + 2)) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
            scalarRms volume (parabolicCylinder d R) u := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          calc Real.sqrt ((R / r) ^ (d + 2)) ≤ Real.sqrt (H ^ (d + 2)) * 1 := by
                rw [mul_one]; exact hsq
            _ ≤ _ := mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg _)
      _ ≤ (C + 1) * (Real.sqrt (H ^ (d + 2)) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
            scalarRms volume (parabolicCylinder d R) u) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring

/-- The conclusions of Theorem 8.7 (the base case), of the parabolic (3.50) (with the exponent
`δ`) and of the parabolic (3.52) (with the exponent `γ`) for one coefficient field `a` above `X`,
with `A` the homogenized matrix. -/
private def G812 (C₀ δ γ : ℝ) (θ C5 C52 : ℕ → ℝ) (a : CoefficientField d Λ) (A : Mat d)
    (X : ℝ) : Prop :=
  (A.transpose = A ∧ HomogenizedMatrixBounds A Λ) ∧
  (CI a A 0 X C₀ δ ∧ CII a A 0 X C₀ δ ∧ CIIIp a 0 X C₀ δ) ∧
  (∀ (k : ℕ) (r : ℝ), X ≤ r → ∀ v, IsCaloricCylinder a r v →
    caloricFlatness A k v (θ k * r) ≤
      1 / 4 * θ k ^ ((k : ℝ) + 1 - δ / 2) * caloricFlatness A k v r +
        C5 k * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v) ∧
  (∀ (k : ℕ) (r : ℝ), X ≤ r → ∀ q ∈ caloricPolys A k, ∃ u, IsCaloricCylinder a r u ∧
    scalarRms volume (parabolicCylinder d r) (fun z => u z - q z) ≤
      C52 k * r ^ (-γ) * scalarRms volume (parabolicCylinder d r) q)

/-- `(i)_k`, `(ii)_k` and `(iii')_k` above `r₀ = X ∨ H(k)`, (3.43), by induction on `k`, with the
deterministic implications (3.46)-(3.48); `H(k)` and the constant are chosen before the law. -/
private theorem key_t812 (hd0 : 0 < d) (hΛ : 1 < Λ) {C₀ δ γ : ℝ} {θ C5 C52 : ℕ → ℝ}
    (hC₀ : 0 ≤ C₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδγ : δ ≤ γ)
    (hθC : ∀ k, 0 < θ k ∧ θ k < 1 / 2 ∧ 0 < C5 k) (hC52 : ∀ k, 0 ≤ C52 k) (k : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d)
      (X : ℝ), 1 ≤ X → G812 C₀ δ γ θ C5 C52 a A X →
      CI a A k (max X H) C δ ∧ CII a A k (max X H) C δ ∧ CIIIp a k (max X H) C δ := by
  induction k with
  | zero =>
    refine ⟨1, C₀, le_rfl, hC₀, fun a A X hX hg => ?_⟩
    unfold G812 at hg
    rw [max_eq_left hX]
    exact hg.2.1
  | succ k ih =>
    obtain ⟨H, C, hH, hC, ih⟩ := ih
    -- the constants of (3.46)
    obtain ⟨Cii, H46, hCii, hH46, h346⟩ := caloricImplication346_holds hd0 hΛ.le
      (k := k + 1) (by omega) δ (C52 (k + 1)) C C C hδ0 hδ1 (hC52 _) hC hC hC
    -- the constants of (3.47), with the conditions (3.55) and (3.59)
    obtain ⟨Cp, hCp, C₂₇, hC₂₇, h347⟩ := caloric_implication_347 d hΛ.le (k + 1) (by omega)
    obtain ⟨hθ0, hθ1, hC50⟩ := hθC (k + 1 + 1)
    have htδ : 0 < 1 - θ (k + 1 + 1) ^ δ :=
      sub_pos.2 (Real.rpow_lt_one hθ0.le (by linarith) hδ0)
    obtain ⟨H₁, hH₁, hS₁⟩ := exists_scale_rpow_le
      (C5 (k + 1 + 1) * (θ (k + 1 + 1) ^ (k + 1 + 1))⁻¹) (by norm_num : (0 : ℝ) < 1 / 4) hδ0
    obtain ⟨H₂, hH₂, hS₂⟩ := exists_scale_rpow_le
      (caloric360Constant d (k + 1) Cp (θ (k + 1 + 1)) (C5 (k + 1 + 1)) /
        (1 - θ (k + 1 + 1) ^ δ)) (by norm_num : (0 : ℝ) < 1 / 2) hδ0
    obtain ⟨CI', hCI'⟩ : ∃ CI' : ℝ, CI' = Cii * C₂₇ + C * (1 + C₂₇) := ⟨_, rfl⟩
    have hCI0 : 0 ≤ CI' := by rw [hCI']; positivity
    -- the constants of (3.48), with the conditions (3.72)
    obtain ⟨Cg, hCg, h348⟩ := caloric_implication_348 d hΛ.le (k + 1)
    obtain ⟨hθ'0, hθ'1, -⟩ := hθC (k + 1)
    have hβ : 0 < θ (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) := Real.rpow_pos_of_pos hθ'0 _
    obtain ⟨H₃, hH₃, hS₃⟩ := exists_scale_rpow_le (C5 (k + 1))
      (by positivity : 0 < 1 / 8 * θ (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) hδ0
    obtain ⟨H₄, hH₄, hS₄⟩ := exists_scale_rpow_le
      (Cii * (Real.sqrt ((1 / θ (k + 1)) ^ (d + 2)) + 1))
      (by positivity : 0 < 1 / 2 * θ (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) hδ0
    obtain ⟨H₅, hH₅, hS₅⟩ := exists_scale_rpow_le CI' (by norm_num : (0 : ℝ) < 1 / 2) hδ0
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = caloric348Constant d (θ (k + 1))
        (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) (1 - δ / 2) Cg := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD]; exact caloric348Constant_nonneg hθ'0 (by linarith) hCg _
    obtain ⟨Hn, hHn⟩ : ∃ Hn : ℝ,
        Hn = max (max H H46) (max (max H₁ H₂) (max H₃ (max H₄ H₅))) := ⟨_, rfl⟩
    have hHHn : H ≤ Hn := by rw [hHn]; exact le_max_of_le_left (le_max_left _ _)
    refine ⟨Hn, max (max Cii CI') D, hH.trans hHHn, le_max_of_le_right hD0,
      fun a A X hX hg => ?_⟩
    obtain ⟨hI, hII, hIII⟩ := ih a A X hX hg
    unfold G812 at hg
    obtain ⟨⟨hAs, hbA⟩, -, h50a, h52a⟩ := hg
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = max X Hn := ⟨_, rfl⟩
    rw [← hr₀]
    have hXr : X ≤ r₀ := by rw [hr₀]; exact le_max_left _ _
    have hHnr : Hn ≤ r₀ := by rw [hr₀]; exact le_max_right _ _
    have hr₀1 : 1 ≤ r₀ := hX.trans hXr
    have hr₀0 : 0 < r₀ := by linarith
    have hmr : max X H ≤ r₀ := max_le hXr (hHHn.trans hHnr)
    have hH46r : H46 ≤ r₀ :=
      le_trans (by rw [hHn]; exact le_max_of_le_left (le_max_right _ _)) hHnr
    have hH₁r : H₁ ≤ r₀ := le_trans (by
      rw [hHn]; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) hHnr
    have hH₂r : H₂ ≤ r₀ := le_trans (by
      rw [hHn]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) hHnr
    have hH₃r : H₃ ≤ r₀ := le_trans (by
      rw [hHn]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hHnr
    have hH₄r : H₄ ≤ r₀ := le_trans (by
      rw [hHn]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      hHnr
    have hH₅r : H₅ ≤ r₀ := le_trans (by
      rw [hHn]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
      hHnr
    have hm0 : 0 ≤ max X H := by linarith [le_max_left X H]
    have hI' := ci_mono hI hm0 hmr le_rfl
    have hII' := cii_mono hII hm0 hmr le_rfl
    have hIII' := ciiip_mono hIII hm0 hmr le_rfl
    -- (3.46): `(ii)_{k+1}`
    have hII1 : CII a A (k + 1) r₀ Cii δ := h346 a A hAs hbA r₀ hH46r
      (fun r hr q hq => by
        obtain ⟨u, hu, hb⟩ := h52a (k + 1) r (hXr.trans hr) q hq
        exact ⟨u, hu, hb.trans (mul_le_mul_of_nonneg_right
          (mul_rpow_neg_le_of_le (hC52 _) (hr₀1.trans hr) hδγ) (srms_nonneg_t812 _ _))⟩)
      hI' hII' hIII'
    -- (3.47): `(i)_{k+1}`
    have h359 : caloric360Constant d (k + 1) Cp (θ (k + 1 + 1)) (C5 (k + 1 + 1)) *
        (r₀ ^ (-δ) / (1 - θ (k + 1 + 1) ^ δ)) ≤ 1 / 2 := by
      have h := hS₂ r₀ hH₂r
      calc caloric360Constant d (k + 1) Cp (θ (k + 1 + 1)) (C5 (k + 1 + 1)) *
            (r₀ ^ (-δ) / (1 - θ (k + 1 + 1) ^ δ))
          = caloric360Constant d (k + 1) Cp (θ (k + 1 + 1)) (C5 (k + 1 + 1)) /
            (1 - θ (k + 1 + 1) ^ δ) * r₀ ^ (-δ) := by ring
        _ ≤ 1 / 2 := h
    have hI1 : CI a A (k + 1) r₀ CI' δ := by
      rw [hCI']
      exact h347 a A hAs hbA (θ (k + 1 + 1)) (C5 (k + 1 + 1)) δ r₀ C Cii hθ0 (by linarith)
        hC50.le hδ0 hδ1 hr₀0 hC hCii
        (fun r hr v hv => by
          have h := h50a (k + 1 + 1) r (hXr.trans hr) v hv
          exact_mod_cast h)
        (hS₁ r₀ hH₁r) h359 hI' hII1
    -- (3.48): `(iii')_{k+1}`
    have hIII1 : CIIIp a (k + 1) r₀ D δ := by
      rw [hD]
      exact h348 a A hAs hbA r₀ (θ (k + 1)) δ (C5 (k + 1)) CI' Cii hr₀0 hθ'0 (by linarith)
        hδ0 hδ1.le hCI0 hCii (fun r hr v hv => h50a (k + 1) r (hXr.trans hr) v hv) hI1 hII1
        (hS₃ r₀ hH₃r) ((le_of_eq (by ring)).trans (hS₄ r₀ hH₄r)) (hS₅ r₀ hH₅r)
    exact ⟨ci_mono hI1 hr₀0.le le_rfl (le_max_of_le_left (le_max_right _ _)),
      cii_mono hII1 hr₀0.le le_rfl (le_max_of_le_left (le_max_left _ _)),
      ciiip_mono hIII1 hr₀0.le le_rfl (le_max_right _ _)⟩

/-- (3.49): `(iii)_k` above `X ∨ H'(k)`, from level `k + 1` of `key_t812`. -/
private theorem key3_t812 (hd0 : 0 < d) (hΛ : 1 < Λ) {C₀ δ γ : ℝ} {θ C5 C52 : ℕ → ℝ}
    (hC₀ : 0 ≤ C₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδγ : δ ≤ γ)
    (hθC : ∀ k, 0 < θ k ∧ θ k < 1 / 2 ∧ 0 < C5 k) (hC52 : ∀ k, 0 ≤ C52 k) (k : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d)
      (X : ℝ), 1 ≤ X → G812 C₀ δ γ θ C5 C52 a A X → CIII a k (max X H) C := by
  obtain ⟨H, C, hH, hC, hk⟩ := key_t812 hd0 hΛ hC₀ hδ0 hδ1 hδγ hθC hC52 (k + 1)
  obtain ⟨H₆, hH₆, hS₆⟩ := exists_scale_rpow_le C (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  obtain ⟨C₂₇, hC₂₇, h349⟩ := caloric_implication_349 d hΛ.le k
  refine ⟨max H H₆, C + 2 * (1 + C) * C₂₇ * (1 + C), le_max_of_le_left hH, by positivity,
    fun a A X hX hg => ?_⟩
  obtain ⟨hI, hII, hIII⟩ := hk a A X hX hg
  unfold G812 at hg
  obtain ⟨⟨hAs, hbA⟩, -⟩ := hg
  have hm : max X H ≤ max X (max H H₆) := max_le_max le_rfl (le_max_left _ _)
  have hm0 : 0 ≤ max X H := by linarith [le_max_left X H]
  have hr1 : 1 ≤ max X (max H H₆) := hX.trans (le_max_left _ _)
  intro R hR u hu
  exact h349 a A hAs hbA (max X (max H H₆)) δ C C C hr1 hδ0 (by linarith) hC hC hC
    (hS₆ _ ((le_max_right H H₆).trans (le_max_right _ _)))
    (ciiip_mono hIII hm0 hm le_rfl) (ci_mono hI hm0 hm le_rfl) (cii_mono hII hm0 hm le_rfl)
    R hR u hu

/-- **Theorem 8.12 with one exponent and one random scale** (AKM 19785-19814), the printed form
`theorem_8_12_statement` (erratum qa-145: the constants depend on `s`): for `d ≥ 2`, `Λ > 1` and
`s ∈ (0, d)` there are `δ(s, d, Λ) ∈ (0, ½]`, constants `C(s, k, d, Λ)` for every `k` and
`C(s, d, Λ)`, all chosen before the law, and, for every law satisfying the assumptions, one random
scale `X_s ≥ 1` with `X_s ≤ O_s(C(s, d, Λ))` such that, almost surely, `(i)_k`, `(ii)_k` and
`(iii)_k` hold above `X_s` for every `k`. -/
theorem theorem_8_12 {s : ℝ} : theorem_8_12_statement d Λ s := by
  intro hd hΛ hs hsd
  have hd0 : 0 < d := by omega
  -- Theorem 8.7, the base case
  obtain ⟨C₀', hC₀', h87⟩ :=
    theorem_8_7_of_theorem_8_3_only theorem_8_3_random d Λ hd hΛ s hs hsd
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = C₀' * (1 + 3 * Real.sqrt (2 ^ (d + 2))) := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; positivity
  -- the parabolic (3.50)
  have hCA : section_8_3_caloric_approximation_statement :=
    section_8_3_caloric_approximation_of theorem_8_3_random interior_parabolic_meyers
      (cauchy_dirichlet_existence_of_field
        (cauchy_dirichlet_existence_field_of_zero_source cauchy_dirichlet_zero_source_field))
  obtain ⟨δ₀, hδ₀0, hδ₀2, h50all⟩ :=
    parabolicEquation350_of_caloric_approximation hCA hd hΛ hs hsd
  -- the parabolic (3.52)
  obtain ⟨γ, hγ, C52, CX52, hCX52, hC52, h352⟩ :=
    parabolicEquation352_of_theorem_8_3 theorem_8_3_random cauchy_dirichlet_zero_source_field
      hd hΛ hs hsd
  -- the exponent `δ = γ ∧ δ₀`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min γ δ₀ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min hγ hδ₀0
  have hδγ : δ ≤ γ := by rw [hδdef]; exact min_le_left _ _
  have hδδ₀ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_right _ _
  have hδ2 : δ ≤ 1 / 2 := hδδ₀.trans hδ₀2
  have hδ1 : δ < 1 := by linarith
  obtain ⟨θ, C5, CX5, hCX5, hθC, h50⟩ := h50all δ hδ0 hδδ₀
  -- the constants, before the law, enlarged below `H(k)`
  choose H C hH hC hkey using key_t812 hd0 hΛ hC₀ hδ0 hδ1 hδγ hθC hC52
  choose H3 C3 hH3 hC3 hkey3 using key3_t812 hd0 hΛ hC₀ hδ0 hδ1 hδγ hθC hC52
  choose Cgr hCgr hgrow using fun k : ℕ => caloricPolys_scalarRms_growth d hΛ.le k
  have hE3 : ∀ k, 0 ≤ (C3 k + 1) * Real.sqrt (H3 k ^ (d + 2)) * H3 k ^ (k + 1) := fun k =>
    mul_nonneg (mul_nonneg (by linarith [hC3 k]) (Real.sqrt_nonneg _))
      (pow_nonneg (by linarith [hH3 k]) _)
  refine ⟨δ, hδ0, hδ2, fun k => max (C k * (1 + Real.sqrt (H k ^ (d + 2)) * Cgr k * H k ^ k))
      ((C3 k + 1) * Real.sqrt (H3 k ^ (d + 2)) * H3 k ^ (k + 1)),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max C₀' CX5) CX52,
    fun k => le_max_of_le_right (hE3 k), by positivity, fun P hP => ?_⟩
  obtain ⟨hAs, hbA⟩ := homogenizedMatrix_symm_bounds hΛ hP
  obtain ⟨X₀, hX₀os, hX₀1, hX₀ae⟩ := h87 P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h50 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := h352 P hP
  refine ⟨fun a => max (max (X₀ a) (X₅ a)) (X₂ a),
    osBound_max (osBound_max hX₀os hX₅os) hX₂os,
    fun a => le_max_of_le_left (le_max_of_le_left (hX₀1 a)), ?_⟩
  filter_upwards [hX₀ae, hX₅ae, hX₂ae] with a ha0 ha5 ha2
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = max (max (X₀ a) (X₅ a)) (X₂ a) := ⟨_, rfl⟩
  rw [← hXs]
  have hX0s : X₀ a ≤ Xs := by rw [hXs]; exact le_max_of_le_left (le_max_left _ _)
  have hX5s : X₅ a ≤ Xs := by rw [hXs]; exact le_max_of_le_left (le_max_right _ _)
  have hX2s : X₂ a ≤ Xs := by rw [hXs]; exact le_max_right _ _
  have hXs1 : 1 ≤ Xs := (hX₀1 a).trans hX0s
  have hg : G812 C₀ δ γ θ C5 C52 a (homogenizedMatrix P) Xs := by
    unfold G812
    refine ⟨⟨hAs, hbA⟩, ?_, fun k r hr v hv => ha5 k r (hX5s.trans hr) v hv,
      fun k r hr q hq => ha2 k r (hX2s.trans hr) q hq⟩
    rw [hC₀def]
    exact level_zero_cyl _ (hX₀1 a) hX0s hC₀'.le hδ0.le ha0
  intro k
  obtain ⟨hI, hII, -⟩ := hkey k a _ Xs hXs1 hg
  have hIII := enlarge_iii_cyl hXs1 (hH3 k) (hC3 k) (hkey3 k a _ Xs hXs1 hg)
  have hle : ∀ (f p : Vec d × ℝ → ℝ) (R : ℝ), Xs ≤ R →
      scalarRms volume (parabolicCylinder d R) f ≤
        C k * (1 + Real.sqrt (H k ^ (d + 2)) * Cgr k * H k ^ k) * R ^ (-δ) *
          scalarRms volume (parabolicCylinder d R) p →
      scalarRms volume (parabolicCylinder d R) f ≤
        max (C k * (1 + Real.sqrt (H k ^ (d + 2)) * Cgr k * H k ^ k))
          ((C3 k + 1) * Real.sqrt (H3 k ^ (d + 2)) * H3 k ^ (k + 1)) * R ^ (-δ) *
            scalarRms volume (parabolicCylinder d R) p := fun f p R hR h =>
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)) (srms_nonneg_t812 _ _))
  have hpm : ∀ p ∈ caloricPolys (homogenizedMatrix P) k, ∀ R : ℝ,
      MemLp p 2 (volume.restrict (parabolicCylinder d R)) := fun p hp R => by
    obtain ⟨⟨Q, -, hQ⟩, -⟩ := hp
    rw [show p = evalSpaceTime Q from funext hQ]
    exact memLp_parabolicCylinder_evalSpaceTime Q R
  refine ⟨fun u hu => ?_, fun p hp => ?_, ciii_mono hIII (by linarith) (le_max_right _ _)⟩
  · obtain ⟨p, hp, hb⟩ := hI u hu
    exact ⟨p, hp, fun R hR => hle _ _ R hR (enlarge_poly_cyl hXs1 (hH k) (hC k) hδ0.le (hCgr k)
      (hgrow k _ hAs hbA p hp) (fun R' hR' => (hu.1 R' hR').memLp) (hpm p hp) hb R hR)⟩
  · obtain ⟨u, hu, hb⟩ := hII p hp
    exact ⟨u, hu, fun R hR => hle _ _ R hR (enlarge_poly_cyl hXs1 (hH k) (hC k) hδ0.le (hCgr k)
      (hgrow k _ hAs hbA p hp) (fun R' hR' => (hu.1 R' hR').memLp) (hpm p hp) hb R hR)⟩

end QSH
