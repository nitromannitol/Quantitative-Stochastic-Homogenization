import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition618Sharp
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomForms

/-! The rate of (6.63) in Proposition 6.18 with the added smoothing of the datum. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

open Sec64Random RandomRateCalculus

variable {d : ℕ}

/-- The choice of γ in the boundary terms. This includes α=1/2 and p=∞. -/
private theorem sharpLayerGamma_admissible {ip α : ℝ} (hip0 : 0 ≤ ip) (hip : ip < 1 / 2)
    (hα : 0 < α) (hα1 : α ≤ 1 / 2) :
    0 ≤ max 0 (α + ip - 1 / 2) ∧ max 0 (α + ip - 1 / 2) ≤ ip ∧
      max 0 (α + ip - 1 / 2) < α ∧ α + ip - 1 / 2 ≤ max 0 (α + ip - 1 / 2) :=
  ⟨le_max_left _ _, max_le hip0 (by linarith), max_lt hα (by linarith), le_max_right _ _⟩

/-- Uniform rates after inserting the initial smoothing at R(ε). -/
private theorem exists_dirichletLayerSharp_rate {ip α γ : ℝ} (hip : ip < 1 / 2)
    (hα : 0 < α) (hγ : α + ip - 1 / 2 ≤ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ε / boundaryLayerWidth d ε ≤ K ∧
      ε / boundaryLayerWidth d ε * correctorSizeFactor d ε ≤ K ∧
      boundaryLayerWidth d ε ^ (-α) * layerCoeffX d ε ip α γ * correctorSizeFactor d ε ≤ K ∧
      boundaryLayerWidth d ε ^ (-α) * layerCoeffY d ε ip γ ≤ K ∧
      1 ≤ K ∧ ε ^ min α (1 / 2 - ip) * correctorSizeFactor d ε ≤ K := by
  have hc0 : 0 < min α (1 / 2 - ip) := lt_min hα (by linarith)
  obtain ⟨K₃, hK₃, h₃⟩ := exists_logMonomial_le (e := 1 / 2 - ip)
    (b := (layerLogExponent d / 2) * (3 / 2 - ip - α)) (e' := 0) (b' := 0)
    (by linarith) (fun h => by exfalso; linarith)
  obtain ⟨K₆, hK₆, h₆⟩ := exists_logMonomial_le (e := min α (1 / 2 - ip))
    (b := layerLogExponent d / 2) (e' := 0) (b' := 0) hc0.le
    (fun h => by exfalso; linarith)
  refine ⟨3 + K₃ + K₆, by positivity, fun ε hε hε2 => ?_⟩
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hR1 := boundaryLayerWidth_le_one (d := d) hε hε2
  have hL := abs_log_pos hε hε2
  have hb : ε / boundaryLayerWidth d ε ≤ 2 := (div_le_iff₀ hR).2 (le_two_mul_boundaryLayerWidth hε hε2)
  have hb' : ε / boundaryLayerWidth d ε * correctorSizeFactor d ε = 1 := by
    rw [div_boundaryLayerWidth_eq hε hL, correctorSizeFactor_eq_logMonomial,
      logMonomial_mul hε hL]
    have he : -(layerLogExponent d / 2) + layerLogExponent d / 2 = 0 := by ring
    simp [he, logMonomial_zero_zero]
  have hY : boundaryLayerWidth d ε ^ (-α) * layerCoeffY d ε ip γ ≤ 1 := by
    unfold layerCoeffY
    rw [← Real.rpow_add hR]
    exact Real.rpow_le_one hR.le hR1 (by linarith)
  have hx3 : boundaryLayerWidth d ε ^ (-α) * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
      ε ^ α * boundaryLayerWidth d ε ^ (-ip)) * correctorSizeFactor d ε ≤ K₃ := by
    have h := h₃ ε hε hε2
    rw [logMonomial_zero_zero, mul_one] at h
    refine le_trans ?_ h
    simp only [boundaryLayerWidth_rpow_eq hε, rpow_eq_logMonomial ε,
      correctorSizeFactor_eq_logMonomial, logMonomial_mul hε hL]
    exact (logMonomial_congr (by ring) (by ring)).le
  have hx : boundaryLayerWidth d ε ^ (-α) * layerCoeffX d ε ip α γ * correctorSizeFactor d ε ≤ K₃ + 1 := by
    unfold layerCoeffX
    calc _ = boundaryLayerWidth d ε ^ (-α) * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
        ε ^ α * boundaryLayerWidth d ε ^ (-ip)) * correctorSizeFactor d ε +
        (boundaryLayerWidth d ε ^ (-α) * layerCoeffY d ε ip γ) *
          (ε / boundaryLayerWidth d ε * correctorSizeFactor d ε) := by unfold layerCoeffY; ring
      _ ≤ _ := by rw [hb', mul_one]; exact add_le_add hx3 hY
  have h6 : ε ^ min α (1 / 2 - ip) * correctorSizeFactor d ε ≤ K₆ := by
    have h := h₆ ε hε hε2
    rw [logMonomial_zero_zero, mul_one] at h
    rw [correctorSizeFactor_eq]
    exact h
  exact ⟨hb.trans (by linarith), hb'.le.trans (by linarith), hx.trans (by linarith),
    hY.trans (by linarith), by linarith, h6.trans (by linarith)⟩

/-- The random variable in the sharp deterministic bound, expressed using Section 6.4 inputs. -/
private def layerYSharpMajorant (d : ℕ) (ε ip α γ x y yq : ℝ) : ℝ :=
  (ε / boundaryLayerWidth d ε + 1) +
    (ε / boundaryLayerWidth d ε + boundaryLayerWidth d ε ^ (-α) * layerCoeffX d ε ip α γ +
      ε ^ min α (1 / 2 - ip)) * x +
    boundaryLayerWidth d ε ^ (-α) * layerCoeffY d ε ip γ * y + yq

private theorem dirichletLayerYSharp_le {U : Set (Vec d)} {r ε : ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} {S : Vec d → Vec d → Mat d}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {x y yq : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyq : 0 ≤ yq)
    (hT : twoScaleXOn U ε p φ S ≤ ENNReal.ofReal x)
    (h1 : boundaryLayerCorrectorX U ε p φ ≤ ENNReal.ofReal x)
    (h2 : boundaryLayerCorrectorGradX U ε p Dφ ≤ ENNReal.ofReal y)
    (h3 : layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) Dφ ≤ ENNReal.ofReal yq)
    (h4 : layerCorrectorX U (2 * r) ε p φ ≤ ENNReal.ofReal x) :
    dirichletLayerYSharp U r ε p α γ φ Dφ S ≤
      ENNReal.ofReal (layerYSharpMajorant d ε (1 / p.toReal) α γ x y yq) := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hcX := layerCoeffX_pos (d := d) (t := 1 / p.toReal) (α := α) (γ := γ) hε hε2
  have hcY := layerCoeffY_pos (d := d) (t := 1 / p.toReal) (γ := γ) hε hε2
  have hεR := div_pos hε hR
  have hRm := Real.rpow_pos_of_pos hR (-α)
  have hεc := Real.rpow_pos_of_pos hε (min α (1 / 2 - 1 / p.toReal))
  have hB := boundaryLayerBound_le_ofReal (d := d) (p := p) (α := α) (γ := γ) hε hε2 hx hy h1 h2
  unfold dirichletLayerYSharp boundaryLayerZ layerYSharpMajorant
  let cx := layerCoeffX d ε (1 / p.toReal) α γ
  let cy := layerCoeffY d ε (1 / p.toReal) γ
  calc _ ≤ 1 + ENNReal.ofReal (ε / boundaryLayerWidth d ε) * (1 + ENNReal.ofReal x) +
      ENNReal.ofReal (boundaryLayerWidth d ε ^ (-α)) * ENNReal.ofReal (cx * x + cy * y) +
      ENNReal.ofReal yq + ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * ENNReal.ofReal x :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul' le_rfl (add_le_add le_rfl hT))) (mul_le_mul' le_rfl hB)) h3)
          (mul_le_mul' le_rfl h4)
    _ = ENNReal.ofReal (1 + ε / boundaryLayerWidth d ε * (1 + x) +
          boundaryLayerWidth d ε ^ (-α) * (cx * x + cy * y) + yq +
          ε ^ min α (1 / 2 - 1 / p.toReal) * x) := by
        conv_rhs =>
          rw [ENNReal.ofReal_add (q := ε ^ min α (1 / 2 - 1 / p.toReal) * x)
            (by positivity) (mul_nonneg hεc.le hx), ENNReal.ofReal_add (by positivity) hyq,
            ENNReal.ofReal_add (q := boundaryLayerWidth d ε ^ (-α) * (cx * x + cy * y))
              (by positivity) (by positivity),
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul hεR.le, ENNReal.ofReal_add zero_le_one hx,
            ENNReal.ofReal_mul hRm.le, ENNReal.ofReal_mul hεc.le]
        simp only [ENNReal.ofReal_one]
    _ = _ := by dsimp [cx, cy]; congr 1; ring

/-- Proposition 6.18 with the printed order range and the constant integrability scale of (6.63). -/
def proposition_6_18_printed_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 / 2 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Y : ℝ → ℝ → CoefficientField d Λ → ℝ,
    (∀ ε r : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ r → r ≤ 1 →
      OsBound P (Y r ε) (twoScaleIntegrabilityExponent d s δ) C) ∧
    ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, boundaryLayerWidth d ε ≤ r → r ≤ 1 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p univ p u Du → ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict (U \ innerParallelSet U r)) ≤
        ENNReal.ofReal (r ^ α * Y r ε a) * sobolevOnePlusNorm α p u Du D2u

/-- The fully printed boundary-layer estimate from the simultaneous stochastic input. -/
theorem proposition_6_18_printed_of_stochastic_input (hinput : section_6_4_stochastic_input_statement) :
    proposition_6_18_printed_statement := by
  intro d Λ hd hΛ
  obtain ⟨δ, hδ, hin⟩ := hinput d Λ hd hΛ
  refine ⟨δ, hδ, fun s α p hs0 hs2 hα hα1 hp U hU hUb => ?_⟩
  have hip0 := one_div_toReal_nonneg p
  have hip2 := one_div_toReal_lt_half hp
  let γ := max 0 (α + 1 / p.toReal - 1 / 2)
  obtain ⟨hγ0, hγp, hγα, hγm⟩ := sharpLayerGamma_admissible hip0 hip2 hα hα1
  obtain ⟨K, hK, hrate⟩ := exists_dirichletLayerSharp_rate (d := d) hip2 hα hγm
  obtain ⟨C₁, hC₁, hdet⟩ := proposition_6_18_sharp_deterministic Λ α γ p hd hΛ hα hα1 hp
    hγ0 hγp hγα U hU hUb
  obtain ⟨C, hC, hX⟩ := hin s hs0 hs2 U hU hUb
  have ht := twoScaleIntegrabilityExponent_pos (d := d) hs0 hδ
  have htδ := twoScaleIntegrabilityExponent_le (d := d) hs2 hδ
  have hq := two_lt_half_add_two hp
  have hS := layerYScale_pos (t := twoScaleIntegrabilityExponent d s δ) (hC p) (hC ((p + 2) / 2)) hK
  refine ⟨C₁ * layerYScale (twoScaleIntegrabilityExponent d s δ) (C p) (C ((p + 2) / 2)) K,
    by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun r ε a => C₁ * layerYSharpMajorant d ε (1 / p.toReal) α γ (max (X p ε (2 * r) a) 0)
    (max (Y p ε (2 * r) a) 0) (max (Y ((p + 2) / 2) ε (2 * r) a) 0),
    fun ε r hε0 hε1 hr1 _ => ?_, ?_⟩
  · have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h2r : boundaryLayerWidth d ε ≤ 2 * r := by linarith
    obtain ⟨hXp, hYp⟩ := hXY p hp ε (2 * r) hε0 hε1 h2r
    have hYq := (hXY ((p + 2) / 2) hq ε (2 * r) hε0 hε1 h2r).2
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrate ε hε0 hε1
    have h3 : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffX d ε (1 / p.toReal) α γ *
        correctorSizeFactor d ε ≤ K * 1 := by simpa only [min_eq_left hα1, mul_one] using r3
    have h4 : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffY d ε (1 / p.toReal) γ ≤ K * 1 := by
      simpa only [min_eq_left hα1, mul_one] using r4
    have h := (osBound_layerYMajorant_of_bulk ht htδ hε0 hε1 hXp hYp hYq
      (div_pos hε0 hR) (by simpa using r1) (by simpa using r2) h3 h4
      (by simpa using r5) (by simpa using r6)).const_mul hC₁
    simpa only [layerYSharpMajorant, mul_one, min_eq_left hα1] using h
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    intro ε hε0 hε1 r hr1 hr2 u Du D2u hu uε gε hH hdiv
    have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h2r : boundaryLayerWidth d ε ≤ 2 * r := by linarith
    obtain ⟨hT, h1, h4, h2, -⟩ := hD p hp ε (2 * r) hε0 hε1 h2r
    have h3 := (hD ((p + 2) / 2) hq ε (2 * r) hε0 hε1 h2r).2.2.2.2
    have hY := dirichletLayerYSharp_le (α := α) (γ := γ) hε0 hε1 (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _)
      (hT.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h4.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hr0 : 0 < r := hR.trans_le hr1
    calc _ ≤ ENNReal.ofReal (C₁ * r ^ α) * dirichletLayerYSharp U r ε p α γ D.φ D.Dφ D.S *
        sobolevOnePlusNorm α p u Du D2u := hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1
          r hr1 hr2 u Du D2u hu uε gε hH hdiv
      _ ≤ ENNReal.ofReal (C₁ * r ^ α) * ENNReal.ofReal
          (layerYSharpMajorant d ε (1 / p.toReal) α γ (max (X p ε (2 * r) a) 0)
            (max (Y p ε (2 * r) a) 0) (max (Y ((p + 2) / 2) ε (2 * r) a) 0)) *
          sobolevOnePlusNorm α p u Du D2u := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end QSH
