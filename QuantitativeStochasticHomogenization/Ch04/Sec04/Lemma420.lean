import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma420Steps

/-!
# Lemma 4.20: spatial averages of elements of `A_k` control their weighted norm

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, Lemma 4.20 and its proof, at the origin: for `v ∈ A_k`, `r ≥ X` and `σ ∈ (0, σ₀]`,
`‖v‖²_{L²(Ψ_r)} ≤ C r^{-d} ∫_{B_{r/θ}} |∫_{Φ_{y,σr}} v|² dy`  (4.73).

The proof follows the book. `(i)_k` of Theorem 3.8 (`theorem_3_8`) and the growth of polynomials of
degree `≤ k` (`scalarRms_poly_growth`) give the doubling bound (4.74) above the scale `X`;
Caccioppoli (`caccioppoli_ball`) bounds the gradient; Steps 1 and 2 are
`lemma_4_20_of_doubling` (`Lemma420Steps.lean`), which uses Lemma 4.19 and the layer-cake formula
(4.79).

Differences from the print (see the docstring of `lemma_4_20`): the scale is the one of `(i)_k`
enlarged by a deterministic `H`, the right side of (4.73) carries the normalization `r^{-d}`,
and `C`, `θ` do not depend on `σ`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫_{B_R} v² = |B_R| ‖v‖²_{L̲²(B_R)}`, as a lower integral. -/
private theorem lintegral_ball_sq_eq {R : ℝ} (hR : 0 < R) {v : Vec d → ℝ}
    (hv : MemLp v 2 (volume.restrict (ball 0 R))) :
    ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2) =
      ENNReal.ofReal (volume.real (ball (0 : Vec d) R) * scalarRms volume (ball 0 R) v ^ 2) := by
  have hpos : 0 < volume.real (ball (0 : Vec d) R) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)
  unfold scalarRms
  rw [Real.sq_sqrt, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
    ofReal_integral_eq_lintegral_ofReal hv.integrable_sq
      (Eventually.of_forall fun y => sq_nonneg _)]
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg fun _ => sq_nonneg _)

/-- `|B_S| = (S/R)^d |B_R|`. -/
private theorem volume_real_ball_eq_div_pow_mul {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    volume.real (ball (0 : Vec d) S) = (S / R) ^ d * volume.real (ball (0 : Vec d) R) := by
  have h := volume_ball_mul (0 : Vec d) (div_pos hS hR) hR
  rw [div_mul_cancel₀ S hR.ne'] at h
  rw [measureReal_def, measureReal_def, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- **The doubling bound (4.74)** for the ball integrals of `v`, from `‖v - p‖_{L̲²(B_R)} ≤
‖p‖_{L̲²(B_R)}/2` for `R ≥ r` and the growth of polynomials of degree `≤ k`:
`∫_{B_S} v² ≤ 9 C_P² (S/R)^{2k+d} ∫_{B_R} v²` for `r ≤ R ≤ S`. -/
private theorem lintegral_ball_sq_doubling {A : Mat d} {k : ℕ} {CP : ℝ} (hCP0 : 0 ≤ CP)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ t s : ℝ, 0 < t → t ≤ s →
      scalarRms volume (ball 0 s) (fun x => MvPolynomial.eval x Q) ≤
        CP * (s / t) ^ k * scalarRms volume (ball 0 t) (fun x => MvPolynomial.eval x Q))
    {v p : Vec d → ℝ} (hp : p ∈ harmonicPolys A k)
    (hv : ∀ R : ℝ, 0 < R → MemLp v 2 (volume.restrict (ball 0 R)))
    {r : ℝ} (hr : 0 < r)
    (hvp : ∀ R : ℝ, r ≤ R → scalarRms volume (ball 0 R) (fun x => v x - p x) ≤
      1 / 2 * scalarRms volume (ball 0 R) p)
    {R S : ℝ} (hR : r ≤ R) (hRS : R ≤ S) :
    ∫⁻ y in ball 0 S, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (9 * CP ^ 2 * (S / R) ^ (2 * k + d)) *
        ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2) := by
  have hR0 : 0 < R := hr.trans_le hR
  have hS0 : 0 < S := hR0.trans_le hRS
  obtain ⟨⟨P, hPdeg, hPeval⟩, hph⟩ := hp
  have hpe : p = fun x => MvPolynomial.eval x P := funext hPeval
  have hpm : ∀ ρ : ℝ, 0 < ρ → MemLp p 2 (volume.restrict (ball 0 ρ)) := fun ρ hρ => (hph ρ hρ).1
  have h1 : scalarRms volume (ball 0 R) p ≤ 2 * scalarRms volume (ball 0 R) v := by
    have h := scalarRms_le_add_of_sub (hv R hR0) (hpm R hR0)
    linarith [hvp R hR]
  have h2 : scalarRms volume (ball 0 S) v ≤ 3 / 2 * scalarRms volume (ball 0 S) p := by
    have h := scalarRms_add_le (f := p) (g := fun x => v x - p x) (hpm S hS0)
      ((hv S hS0).sub (hpm S hS0))
    have e : (fun x => p x + (v x - p x)) = v := funext fun x => by ring
    rw [e] at h
    linarith [hvp S (hR.trans hRS)]
  have h3 : scalarRms volume (ball 0 S) p ≤ CP * (S / R) ^ k * scalarRms volume (ball 0 R) p := by
    rw [hpe]
    exact hpoly P hPdeg R S hR0 hRS
  have hvS := scalarRms_nonneg (ball (0 : Vec d) S) v
  have hpR := scalarRms_nonneg (ball (0 : Vec d) R) p
  have hpS := scalarRms_nonneg (ball (0 : Vec d) S) p
  have hCP : 0 ≤ CP * (S / R) ^ k := mul_nonneg hCP0 (pow_nonneg (div_nonneg hS0.le hR0.le) k)
  have h4 : scalarRms volume (ball 0 S) v ≤
      3 * CP * (S / R) ^ k * scalarRms volume (ball 0 R) v := by
    calc _ ≤ 3 / 2 * (CP * (S / R) ^ k * scalarRms volume (ball 0 R) p) := by linarith
      _ ≤ 3 / 2 * (CP * (S / R) ^ k * (2 * scalarRms volume (ball 0 R) v)) := by gcongr
      _ = _ := by ring
  have h5 : scalarRms volume (ball 0 S) v ^ 2 ≤
      9 * CP ^ 2 * (S / R) ^ (2 * k) * scalarRms volume (ball 0 R) v ^ 2 := by
    calc _ ≤ (3 * CP * (S / R) ^ k * scalarRms volume (ball 0 R) v) ^ 2 :=
          pow_le_pow_left₀ hvS h4 2
      _ = _ := by ring
  have hSR : 0 ≤ S / R := div_nonneg hS0.le hR0.le
  rw [lintegral_ball_sq_eq hS0 (hv S hS0), lintegral_ball_sq_eq hR0 (hv R hR0),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hSR _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [volume_real_ball_eq_div_pow_mul hR0 hS0]
  have hV := measureReal_nonneg (μ := volume) (s := ball (0 : Vec d) R)
  have hdV : 0 ≤ (S / R) ^ d * volume.real (ball (0 : Vec d) R) := mul_nonneg (pow_nonneg hSR d) hV
  calc (S / R) ^ d * volume.real (ball (0 : Vec d) R) * scalarRms volume (ball 0 S) v ^ 2
      ≤ (S / R) ^ d * volume.real (ball (0 : Vec d) R) *
          (9 * CP ^ 2 * (S / R) ^ (2 * k) * scalarRms volume (ball 0 R) v ^ 2) := by gcongr
    _ = _ := by ring

/-- **Caccioppoli** for an element of `A_k` with its weak gradient `G` on `ℝ^d`:
`∫_{B_R} |G|² ≤ 4Λ 32² R^{-2} ∫_{B_{2R}} v²`. -/
private theorem lintegral_ball_euclideanSq_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ}
    {k : ℕ} {v : Vec d → ℝ} (hv : v ∈ solutionGrowthSpace a k) {G : Vec d → Vec d}
    (hG : HasWeakGradient Set.univ v G) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball 0 R, ENNReal.ofReal (euclideanSq (G y)) ≤
      ENNReal.ofReal (4 * Λ * 32 ^ 2 / R ^ 2) *
        ∫⁻ y in ball 0 (2 * R), ENNReal.ofReal (v y ^ 2) := by
  obtain ⟨hv2, g, hgL, hgw, hdiv⟩ := hv.1 (2 * R) (by positivity)
  have hcac := caccioppoli_ball hΛ a (z := 0) hR (by linarith) hv2 hgL hgw hdiv 0
  have hae : G =ᵐ[volume.restrict (ball 0 (2 * R))] g :=
    hasWeakGradient_ae_eq_of_isOpen (isOpen_ball 0 _) (hasWeakGradient_mono (subset_univ _) hG)
      hgw
  have haeR : G =ᵐ[volume.restrict (ball 0 R)] g :=
    ae_restrict_of_ae_restrict_of_subset (ball_zero_subset_ball_zero (by linarith)) hae
  have hgi : IntegrableOn (fun x => euclideanSq (g x)) (ball 0 R) := by
    have h : Integrable (fun x => ∑ i, g x i ^ 2) (volume.restrict (ball 0 (2 * R))) :=
      integrable_finsetSum _ fun i _ => (hgL i).integrable_sq
    refine (h.mono_measure (Measure.restrict_mono
      (ball_zero_subset_ball_zero (by linarith)) le_rfl)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [euclideanSq, dot, sq]
  calc ∫⁻ y in ball 0 R, ENNReal.ofReal (euclideanSq (G y))
      = ∫⁻ y in ball 0 R, ENNReal.ofReal (euclideanSq (g y)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [haeR] with y hy
        rw [hy]
    _ = ENNReal.ofReal (∫ y in ball 0 R, euclideanSq (g y)) :=
        (ofReal_integral_eq_lintegral_ofReal hgi
          (Eventually.of_forall fun y => euclideanSq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4 * Λ * 32 ^ 2 / R ^ 2 * ∫ y in ball 0 (2 * R), v y ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (hcac.trans (le_of_eq ?_))
        simp only [sub_zero]
        rw [show 2 * R - R = R by ring]
        field_simp
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
          hv2.integrable_sq (Eventually.of_forall fun y => sq_nonneg _)]

/-- Departure from the printed proof (erratum E-4.20-scale): the printed scale `X_s` of Theorem 3.8 is raised to
`max(X_s, H(s, k, d, Λ))`, needed by (4.74); consumers fix `k` first (Theorem 4.6: `k = m`).

**Lemma 4.20** (Section 4.4), at the origin. Fix `s ∈ (0, d)` and `k ∈ ℕ`. There are
`σ₀(k, d, Λ) ∈ (0, 1/2]`, `C(k, d, Λ) < ∞` and `θ(k, d, Λ) ∈ (0, 1/2]` such that, for every
`v ∈ A_k`, every `r ≥ X` and every `σ ∈ (0, σ₀]`,
`‖v‖²_{L²(Ψ_r)} ≤ C r^{-d} ∫_{B_{r/θ}} |∫_{Φ_{y,σr}} v|² dy`  (4.73);
in particular `v ∈ L²(Ψ_r)`. Here `Ψ_r = expMask d r` is the weight (4.71) and
`∫_{Φ_{y,σr}} v = (Φ((σr)²) ∗ v)(y) = heatSmooth ((σ r)²) v y`.

Differences from the print:
* the print takes `r ≥ X_s`, "the random variable in Theorem 3.8"; `theorem_3_8` is an existential,
  so the lemma provides its scale `X = max(X_I, H)`: the scale of `(i)_k` enlarged by a
  deterministic `H(s, k, d, Λ)` above which `C R^{-δ} ≤ 1/2` in (3.40), so that (4.74) holds with
  a constant independent of `s`;
* the left side of (4.73) carries the factor `r^{-d}` and the printed right side does not; we state
  the scale-invariant form (the printed integral read as a normalized one); as `r ≥ X ≥ 1` it
  implies the literal printed inequality;
* the print has `C(σ, k, d, Λ)` and `θ(σ, k, d, Λ)`; the proof gives them independent of `σ`. -/
theorem lemma_4_20 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) (k : ℕ) :
    ∃ σ₀ C θ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ CX : ℝ, 0 < CX ∧
        ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
          ∀ v ∈ solutionGrowthSpace a k, ∀ r : ℝ, X a ≤ r →
            ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤ ∧
            ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
              ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) ≤
                ENNReal.ofReal (C * r ^ (-(d : ℝ))) *
                  ∫⁻ y in ball 0 (r / θ), ENNReal.ofReal (heatSmooth ((σ * r) ^ 2) v y ^ 2) := by
  obtain ⟨CP, hCP0, hpoly⟩ := scalarRms_poly_growth (d := d) k
  obtain ⟨σ₀, C, θ, hσ₀, hσ₀2, hC, hθ, hθ2, hdet⟩ := lemma_4_20_of_doubling (d := d)
    (4 * Λ * 32 ^ 2) (max 1 (9 * CP ^ 2)) (by positivity) (le_max_left _ _) (2 * k + d)
  refine ⟨σ₀, C, θ, hσ₀, hσ₀2, hC, hθ, hθ2, fun s hs hsd => ?_⟩
  obtain ⟨hI, -, -⟩ := theorem_3_8 hd hΛ hs hsd k
  obtain ⟨δ, hδ0, -, CI, CX, -, hCX, hIk⟩ := hI
  obtain ⟨H, hH1, hHs⟩ := exists_scale_rpow_le CI (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  refine ⟨(2 : ℝ) ^ s⁻¹ * max CX (H / Real.log 2 ^ s⁻¹), by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X, hXos, hX1, hXae⟩ := hIk P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => max (X a) H, osBound_max hXos hHos,
    fun a => (hX1 a).trans (le_max_left _ _), ?_⟩
  filter_upwards [hXae] with a ha
  intro v hv r hr
  have hXr : X a ≤ r := (le_max_left _ _).trans hr
  have hHr : H ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  obtain ⟨G, hG⟩ := exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace hv
  have hvm : AEStronglyMeasurable v volume :=
    (locallyIntegrableOn_univ.mp (hG ⟨0, by omega⟩).1).aestronglyMeasurable
  have hmem : ∀ R : ℝ, 0 < R → MemLp v 2 (volume.restrict (ball 0 R)) := fun R hR =>
    (hv.1 R hR).1
  obtain ⟨p, hp, hvp⟩ := ha v hv
  have hvp' : ∀ R : ℝ, r ≤ R → scalarRms volume (ball 0 R) (fun x => v x - p x) ≤
      1 / 2 * scalarRms volume (ball 0 R) p := fun R hR =>
    (hvp R (hXr.trans hR)).trans (mul_le_mul_of_nonneg_right (hHs R (hHr.trans hR))
      (scalarRms_nonneg _ _))
  refine hdet r hr0 v G hvm hG ?_ (fun R hR => lintegral_ball_euclideanSq_le hΛ.le hv hG hR)
    fun R S hR hRS => (lintegral_ball_sq_doubling hCP0 hpoly hp hmem hr0 hvp' hR hRS).trans ?_
  · rw [lintegral_ball_sq_eq hr0 (hmem r hr0)]
    exact ENNReal.ofReal_lt_top
  · have hSR : 0 ≤ (S / R) ^ (2 * k + d) :=
      pow_nonneg (div_nonneg (by linarith) (by linarith)) _
    gcongr
    exact le_max_right _ _

end QSH
