import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Step2
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Scale
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step1
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds

/-!
# Lemma 9.9 from Theorem 8.20 (the assembly)

Armstrong–Kuusi–Mourrat, Lemma 9.9, (9.39)-(9.40), AKM.txt 22415-22427; printed proof AKM.txt
22430-22566. `lemma_9_9_of`: `theorem_8_20_statement → lemma_9_9_statement`, with Proposition E.1
(`propositionE1_holds`) for the Aronson bound (E.7).

* `Λ = 1`: `Lemma99Of.statement_one`.
* `Λ > 1` (`Lemma99Of.statement_gt`): Theorem 8.20 for the data of Section 9.1
  (`theorem_8_20_semigroupData`) at `σ₈ = (σ + d)/2` gives the homogenization data `S` and the scale
  `Y₈`; the scale `X_σ` of Lemma 3.17 and Proposition 6.2 at every centre
  (`Lemma99Scale.exists_scale_X_sigma`, Remark 8.14 lattice-supremum form, ruling L99-Q Q2) is taken
  for that `S`; the scale of Lemma 9.9 is `Y = Lemma99Of.scale (max(√t₀, X_σ)) Y₈ (2c₁)` (the reach
  envelope (F1) of erratum L99-step2; the floor `√t₀`, `t₀ = t₀(d, σ, Λ, α)`, for R4 of ruling
  L99-F2far); `δ = min(δ₈/2, β/2)` with `β` the exponent of `X_σ` (taken `⩽ 1/d`, so that
  `β(d − σ) ⩽ 1`). The split (9.41) of `(a − ā)∇ₓP` into `(a − ā)∇ₓH` (Step 1,
  `Lemma99Step1.exists_step1_bound`) and `(a − ā)(∇ₓP − ∇ₓH)` (Step 2,
  `Lemma99Step2.exists_step2_bound`).

ROUTE DEVIATION (erratum L99-step2): printed justification of (9.43) incomplete: (8.71) needs
Y(z′) ⩽ r ⩽ √t/2 at all centres; fill by the reach envelope (F1) in 9.9's own Y and the cover (F2).
(9.43) is a misprint: read as the right side of (9.40).
(F2) far region corrected (lc-chk2 ruling L99-F2far): (F1) does not control X_σ(z′), so ∇φ_k and the
corrector increment are bounded on B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y) by (3.86) and Lemma 3.17 at the
centre y, above X_σ(y) ⩽ √t; fixed radius √t/8 on the whole cover; ∇P by Lemma 8.2 + (E.7).
Far threshold `K ⩾ 1/2`: the far balls are `|z′ − y| > R₀` with `R₀ = t/(4c₁²) − √d ⩾ √t/2` for
`t ⩾ t₀`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma99Of

variable {d : ℕ}

/-- `|∫ (f₁ + f₂)| ⩽ |∫ f₁| + |∫ f₂|` when `f₁` is integrable (if `f₂` is not, neither is the sum).
-/
theorem abs_integral_add_le_l99 {f₁ f₂ : Vec d → ℝ} (h₁ : Integrable f₁) :
    |∫ z, (f₁ z + f₂ z)| ≤ |∫ z, f₁ z| + |∫ z, f₂ z| := by
  by_cases h₂ : Integrable f₂
  · rw [integral_add h₁ h₂]
    exact abs_add_le _ _
  · have h : ¬Integrable (fun z => f₁ z + f₂ z) := fun h =>
      h₂ ((h.sub h₁).congr (Eventually.of_forall fun z => by simp))
    rw [integral_undef h, abs_zero]
    positivity

/-- **Lemma 9.9 for `Λ > 1`** from Theorem 8.20 (see the module docstring). -/
theorem statement_gt (h820 : theorem_8_20_statement) {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    Statement d Λ := by
  have hE1 := propositionE1_holds d Λ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  obtain ⟨δ₈, hδ₈, h8⟩ := theorem_8_20_semigroupData h820 hE1 hd hΛ
  obtain ⟨β, Kφ, hβ, hKφ, hXs⟩ := Lemma99Scale.exists_scale_X_sigma hd hΛ
  set β' := min β (1 / (d : ℝ)) with hβ'
  have hβ'0 : 0 < β' := lt_min hβ (by positivity)
  set δ := min (δ₈ / 2) (β' / 2) with hδ
  refine ⟨δ, lt_min (by positivity) (by positivity), fun σ hσ α hα => ?_⟩
  obtain ⟨hσ0, hσd⟩ := hσ
  set σ₈ := (σ + d) / 2 with hσ₈
  have hσ₈0 : 0 < σ₈ := by rw [hσ₈]; linarith
  have hσ₈d : σ₈ < d := by rw [hσ₈]; linarith
  have hσσ₈ : σ ≤ σ₈ := by rw [hσ₈]; linarith
  obtain ⟨C₀, θ₈, hC₀, hθ₈, C8, hC8, h8'⟩ := h8 σ₈ hσ₈0 hσ₈d
  obtain ⟨CX, hCX, hX⟩ := hXs σ hσ0 hσd
  set c₁ := (1 + Real.sqrt d) ^ (1 + θ₈) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set κ := 1 / (16 * c₁ ^ 4) with hκ
  have hκ0 : 0 < κ := by positivity
  set t₀ := max (max (8 * c₁ ^ 2 * Real.sqrt d) (16 * c₁ ^ 4)) 1 with ht₀
  have ht₀1 : 1 ≤ t₀ := le_max_right _ _
  set θ' := β' * ((d : ℝ) - σ) with hθ'
  have hθ'0 : 0 < θ' := mul_pos hβ'0 (by linarith)
  have hθ'1 : θ' ≤ 1 := by
    have h1 : β' ≤ 1 / d := min_le_right _ _
    calc θ' ≤ 1 / d * ((d : ℝ) - σ) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ 1 / d * d := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  have hθ'β : θ' ≤ β * ((d : ℝ) - σ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  set q := δ₈ * ((d : ℝ) - σ₈) with hq
  set α₁ := Lemma99Step2.alphaOne α Λ with hα₁
  have hα₁I : α₁ ∈ Ioo (0 : ℝ) Λ⁻¹ := by
    obtain ⟨h1, h2⟩ := hα
    rw [hα₁, Lemma99Step2.alphaOne]
    constructor <;> linarith
  obtain ⟨C1, hC1, hS1⟩ := Lemma99Step1.exists_step1_bound (d := d) (by omega) hΛ.le hα
  obtain ⟨C2, hC2, hS2⟩ := Lemma99Step2.exists_step2_bound (q := q) hd hΛ.le hE1 hα hKφ.le
    (hC8 α₁).le hκ0
  -- the `O_σ` bound of the scale (9.39)
  set C₁ := (2 : ℝ) ^ σ⁻¹ * max (Real.sqrt t₀ / Real.log 2 ^ σ⁻¹) CX with hC₁
  have hC₁0 : 0 < C₁ := mul_pos (by positivity) (lt_max_of_lt_right hCX)
  obtain ⟨Cs, hCs, hos⟩ := osBound_scale (Ω := CoefficientField d Λ) hσ0 hσσ₈ hC₀ hC₁0
    (by positivity : 0 < 2 * c₁) d
  refine ⟨max Cs (C1 * Kφ + C2), fun P g G DxG DyG hD => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  obtain ⟨S, -, Y₈, -, -, hY8os, hY81, hY8L, hgood⟩ := h8' P g G DxG DyG hD
  obtain ⟨X, hX1, hXos, hXae⟩ := hX P hD.law S
  set Xm : Vec d → CoefficientField d Λ → ℝ := fun z a => max (Real.sqrt t₀) (X z a) with hXm
  have hXmos : ∀ x, OsBound P (Xm x) σ C₁ := fun x =>
    osBound_max (osBound_of_le_const measurable_const hσ0 (Real.sqrt_pos.2 (by positivity))
      (Eventually.of_forall fun _ => le_rfl)) (hXos x)
  refine ⟨fun x a => scale (fun z => Xm z a) (fun z => Y₈ z a) (2 * c₁) x,
    fun x a => zero_le_one.trans (one_le_scale _ _ _ _),
    fun x => (hos P Xm Y₈ hY8os hXmos x).mono_scale (le_max_left _ _), ?_⟩
  have hsymm := homogenizedMatrix_transpose hD.law hΛ0
  have hā : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0 ξ, (homogenizedMatrix_dot_bounds hD.law hΛ0
        ξ).2⟩
  filter_upwards [hgood α₁ hα₁I.1 hα₁I.2, hXae,
    ae_le_scale_reach hσ₈0 hC₀ hθ₈ P Y₈ Xm hY8os hY81 hY8L] with a h8a hXa hra
  obtain ⟨cd, hφk, hDφk, hcd⟩ := hXa
  intro x y t s ht hs hts
  set Yy := scale (fun z => Xm z a) (fun z => Y₈ z a) (2 * c₁) y with hYy
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hY1 : 1 ≤ Yy := one_le_scale _ _ _ _
  have hYt : Yy ^ 2 ≤ t := (le_max_right _ _).trans ht
  have hYsq : Yy ≤ Real.sqrt t := (le_abs_self _).trans (Real.abs_le_sqrt hYt)
  have hXmY : Xm y a ≤ Yy := (le_max_left _ _).trans (le_max_right _ _)
  have hXY : X y a ≤ Yy := (le_max_right _ _).trans hXmY
  have htt₀ : t₀ ≤ t := by
    have h1 : Real.sqrt t₀ ≤ Yy := (le_max_left _ _).trans hXmY
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg t₀) h1 2
    rw [Real.sq_sqrt (by linarith)] at h2
    linarith
  have ht8 : 8 * c₁ ^ 2 * Real.sqrt d ≤ t :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans htt₀
  have ht16 : 16 * c₁ ^ 4 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans htt₀
  -- the near/far threshold `R₀ = t/(4c₁²) − √d`
  set R₀ := t / (4 * c₁ ^ 2) - Real.sqrt d with hR₀
  have hR₀a : t / (8 * c₁ ^ 2) ≤ R₀ := by
    rw [hR₀, le_sub_iff_add_le, div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have h4c : 4 * c₁ ^ 2 ≤ Real.sqrt t := by
    have h := Real.sqrt_le_sqrt ht16
    rwa [show (16 : ℝ) * c₁ ^ 4 = (4 * c₁ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
  have hR₀b : Real.sqrt t / 2 ≤ R₀ := by
    refine le_trans ?_ hR₀a
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h4c hsqt.le
    rw [Real.mul_self_sqrt ht0.le] at h1
    calc Real.sqrt t * (8 * c₁ ^ 2) = 2 * (Real.sqrt t * (4 * c₁ ^ 2)) := by ring
      _ ≤ 2 * t := by linarith
      _ = t * 2 := by ring
  have hκR : κ * t ^ 2 ≤ 4 * R₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hR₀a 2
    calc κ * t ^ 2 = 4 * (t / (8 * c₁ ^ 2)) ^ 2 := by rw [hκ]; field_simp; ring
      _ ≤ 4 * R₀ ^ 2 := by linarith
  -- the scale of Theorem 8.20 on the near region, by the reach envelope (F1)
  have hY8near : ∀ z' : Vec d, euclideanNorm (z' - y) ≤ R₀ → Y₈ z' a ≤ Real.sqrt t / 2 := by
    intro z' hz'
    have h := hra y z'
    rw [← hc₁] at h
    refine h.trans (max_le (by linarith) ?_)
    have h1 : euclideanNorm (z' - y) + Real.sqrt d ≤ t / (4 * c₁ ^
        2) := by rw [hR₀] at hz'; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div ht0.le, show (4 : ℝ) * c₁ ^ 2 = (2 * c₁) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h2
    calc c₁ * Real.sqrt (euclideanNorm (z' - y) + Real.sqrt d)
        ≤ c₁ * (Real.sqrt t / (2 * c₁)) := mul_le_mul_of_nonneg_left h2 hc₁0.le
      _ = Real.sqrt t / 2 := by field_simp
  have hY8y : Y₈ y a ≤ Real.sqrt t := by
    have h0 : euclideanNorm (y - y) ≤ R₀ := by
      have : euclideanNorm (y - y) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this]
      linarith
    linarith [hY8near y h0]
  -- the corrector bounds at the centre `y`, above `X_σ(y) ⩽ Y(y)`
  have hKm : max Kφ 0 ≤ Kφ := by rw [max_eq_left hKφ.le]
  have hφL : CorrectorL2Above cd.φ y Yy θ' Kφ := (hcd y).1.mono' (hX1 y a) hXY hθ'β hKm
  have hSL : FluxCorrectorL2Above cd.S y Yy θ' Kφ := (hcd y).2.mono' (hX1 y a) hXY hθ'β hKm
  -- Step 1
  obtain ⟨hi1, h1⟩ := hS1 a (homogenizedMatrix P) hsymm hā cd x y Yy θ' Kφ t s hθ'0 hθ'1 hKφ.le hY1
    hYt hts hφL hSL
  -- Step 2
  have hHz : ∀ z, greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z y =
      greenTwoScaleExpansionGrad (homogenizedMatrix P) (fun e => (S.corrector e).potential a)
        (fun e => (S.corrector e).grad a) t z y := fun z => by
    simp only [greenTwoScaleExpansionGrad, hφk, hDφk]
  have hnear : ∀ z' : Vec d, euclideanNorm (z' - y) ≤ R₀ →
      MemLp (fun z => DxG a t z y - greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z
          y) 2
        (volume.restrict (ball z' (Real.sqrt t / 2))) ∧
      vectorRms volume (ball z' (Real.sqrt t / 2))
        (fun z => DxG a t z y - greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z y) ≤
        C8 α₁ * t ^ (-q) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α₁ t (z' - y) := by
    intro z' hz'
    obtain ⟨-, -, h3, -⟩ := h8a z' y t ht0
    have h := h3 (hY8y) (Real.sqrt t / 2) (hY8near z' hz') le_rfl
    simp only [hHz]
    rw [show t ^ (-q) = t ^ (-δ₈ * ((d : ℝ) - σ₈)) by rw [hq, neg_mul]]
    exact h
  have hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2) :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have h2 := hS2 a (homogenizedMatrix P) hsymm hā (G a) (DxG a) (DyG a) (hD.green a) hm
    (hD.sliceGradY a) cd x y hY1 hYt hθ'0 hθ'1 ht1 hts hφL hR₀b hκR (ae_gradX_eq_gradY hD a ht0 y)
    hnear
  -- the split (9.41)
  have hsplit : ∀ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
      (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z)) =
      dot ((a z - homogenizedMatrix P).mulVec
          (greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z)) +
      dot ((a z - homogenizedMatrix P).mulVec
          (DxG a t z y - greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z)) := fun z => by
    rw [Matrix.mulVec_sub, dot_sub_left]
    ring
  -- the exponents
  have hdσ : 0 < (d : ℝ) - σ := by linarith
  have he1 : -(θ' / 2) - 1 / 2 ≤ -(δ * ((d : ℝ) - σ)) - 1 / 2 := by
    have : δ * ((d : ℝ) - σ) ≤ θ' / 2 := by
      rw [hθ']
      have := mul_le_mul_of_nonneg_right (min_le_right (δ₈ / 2) (β' / 2)) hdσ.le
      linarith
    linarith
  have he2 : -q - 1 / 2 ≤ -(δ * ((d : ℝ) - σ)) - 1 / 2 := by
    have : δ * ((d : ℝ) - σ) ≤ q := by
      rw [hq, hσ₈]
      have := mul_le_mul_of_nonneg_right (min_le_left (δ₈ / 2) (β' / 2)) hdσ.le
      linarith
    linarith
  have hr1 := Real.rpow_le_rpow_of_exponent_le ht1 he1
  have hr2 := Real.rpow_le_rpow_of_exponent_le ht1 he2
  have hs0 : 0 < s := ht0.trans_le hts
  have hW0 : 0 ≤ s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := by
    have : 0 ≤ (t + s) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    positivity
  have hC1K : 0 ≤ C1 * Kφ := mul_nonneg hC1 hKφ.le
  have htd : 0 ≤ t ^ (-(δ * ((d : ℝ) - σ)) - 1 / 2) := Real.rpow_nonneg ht0.le _
  calc |∫ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
        (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z))|
      = |∫ z, (dot ((a z - homogenizedMatrix P).mulVec
          (greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z)) +
      dot ((a z - homogenizedMatrix P).mulVec
          (DxG a t z y - greenTwoScaleExpansionGrad (homogenizedMatrix P) cd.φ cd.Dφ t z y))
        (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z)))| := by
        rw [integral_congr_ae (Eventually.of_forall hsplit)]
    _ ≤ _ := abs_integral_add_le_l99 hi1
    _ ≤ C1 * Kφ * t ^ (-(θ' / 2) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) +
        C2 * t ^ (-q - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := add_le_add h1 h2
    _ = (C1 * Kφ * t ^ (-(θ' / 2) - 1 / 2) + C2 * t ^ (-q - 1 / 2)) *
          (s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by ring
    _ ≤ ((C1 * Kφ + C2) * t ^ (-(δ * ((d : ℝ) - σ)) - 1 / 2)) *
          (s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
        refine mul_le_mul_of_nonneg_right ?_ hW0
        have a1 := mul_le_mul_of_nonneg_left hr1 hC1K
        have a2 := mul_le_mul_of_nonneg_left hr2 hC2
        linarith
    _ ≤ (max Cs (C1 * Kφ + C2) * t ^ (-(δ * ((d : ℝ) - σ)) - 1 / 2)) *
          (s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) htd) hW0
    _ = _ := by ring

end Lemma99Of

/-- **Lemma 9.9 from Theorem 8.20** (AKM.txt 22415-22566), with Proposition E.1
(`propositionE1_holds`); statement repair L99-ts (`t ⩽ s`).

ROUTE DEVIATION (erratum L99-step2): printed justification of (9.43) incomplete: (8.71) needs
Y(z′) ⩽ r ⩽ √t/2 at all centres; fill by the reach envelope (F1) in 9.9's own Y and the cover (F2).
(9.43) is a misprint: read as the right side of (9.40).
(F2) far region corrected (lc-chk2 ruling L99-F2far): (F1) does not control X_σ(z′), so ∇φ_k and the
corrector increment are bounded on B_{√t/8}(z′) ⊆ B_{2|z′−y|}(y) by (3.86) and Lemma 3.17 at the
centre y, above X_σ(y) ⩽ √t; fixed radius √t/8 on the whole cover; ∇P by Lemma 8.2 + (E.7). -/
theorem lemma_9_9_of (h820 : theorem_8_20_statement) : lemma_9_9_statement := by
  refine Lemma99Of.lemma_9_9_statement_of_forall fun d hd Λ hΛ => ?_
  rcases hΛ.eq_or_lt with h | h
  · subst h
    exact Lemma99Of.statement_one
  · exact Lemma99Of.statement_gt h820 hd h

end QSH
