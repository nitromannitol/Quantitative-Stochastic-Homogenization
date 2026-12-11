import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GradientLarge
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820CorrectorScale

/-!
# Theorem 8.20: the random layer of (8.71) for all radii

AKM Theorem 8.20 (lines 21119-21432 of the text), with Step 3 for all radii by the covering (A'')
(ROUTE DEVIATION, errata 8.20-large and 8.20-E1, `Theorem820GradientLarge`). This file builds the
random scale of the statement and assembles `theorem_8_20_statement` from Lemmas 8.22, 8.25 and the
named inputs `Theorem820ScaleInputs` (the lattice family of the minimal scales) and
`Theorem820StepThreeInputs` (Lemmas 8.1, 8.2, the `C^{1,1}` estimate, the corrector gradients).

ROUTE DEVIATION (erratum 8.20-large): the print's scale is `Y_σ = X_{(σ+d)/2}^{1+θ}` (AKM 21125).
Step 3 for the radii up to `√t/2` (AKM 21428-21432: "the desired estimate follows from the
Caccioppoli inequality, (8.70) and Lemma 8.24") is replaced by the covering (A''), which needs the
scale `max(E, √2 X^p)`, with the envelope `E = theorem820EnvelopeScale q Yl` (ruling lc-coord
2026-12-10T12:44Z). The scale of the statement here is
`Y = max(max 1 X_c, (max 1 E)^{1/p})^p`, `X_c = latticeSupScale (2^{1/(2p)} Yl)`
(`theorem820EnvelopeRandomScale`):
* `Y ⩾ X^p` and `Y ⩾ max(E, √2 X^p)` where the suprema of Remark 8.14 are finite, since
  `2^{1/(2p)} X ⩽ X_c` and `(2^{1/(2p)})^p = √2` (`le_theorem820EnvelopeRandomScale`);
* `Y ⩾ 1`, jointly measurable, continuous in `y`, and the exposure `Y^{1/p}` is 1-Lipschitz:
  `X_c` and `E` are 1-Lipschitz (Remark 8.14) and `u ↦ u^{1/p}` is 1-Lipschitz on `[1, ∞)`
  (Bernoulli, `abs_rpow_sub_rpow_le_of_one_le`); the exposure exponent of the statement is
  `θ = p - 1`: the print's `1+θ` (in `Y_σ = X^{1+θ}`, AKM 21125) is `p`;
* `Y = O_σ`: `Y ⩽ max(X_c^p, E)` almost surely (`theorem820EnvelopeRandomScale_le`),
  `X_c^p = O_σ` by `osBound_theorem820Scale` and `E = O_σ` by `osBound_theorem820EnvelopeScale`.

The exponents (erratum 8.20-E1, ruling coord-check-8.20-E1): `δ = β/(8(d + 2)²)` is chosen before
`σ` (`β` of `Theorem820ScaleInputs`, depending on `d, Λ`); for `σ`, `δ' = 2δ = β/(4(d + 2)²)`,
(8.70) is used at `(α, δ)` and at `(α₁, δ')`, Step 1's exponent of Step 3 is `θ = δ'(d - σ)`, so
that `θ₃ = δ'(d - σ) ⩾ c(d, Λ)(d - σ)` with `c = δ'`, `q = 1/(1 - θ₃)`, and
`δ(d - σ) = θ₃/2 ⩽ theorem820StepThreeRate`. The lattice family is `O_{((σ+d)/2+d)/2}`, which
gives `O_{q(σ+d)/2}` because `θ₃(σ + 3d) ⩽ d - σ`.

The Gaussian exponents for `α ∈ (0, Λ⁻¹)` are chosen before the law: `α₁ = α₂ = m = (α + Λ⁻¹)/2`,
`η = ε = ζ = (m - α)/(30m)`, `α₀ = α(1 + ζ)²`, `ε' = (m - α)/8`; the inequality used is
`(1 + ζ)⁴ ⩽ 1 + 15ζ`. Filled gap: the print writes `C(α, σ, d, Λ)` without saying where the
constant is chosen; here it is chosen before the law
(`theorem820GradientAbove_of_envelope_uniform`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Deterministic helpers -/

/-- `u ↦ u^s` is 1-Lipschitz on `[1, ∞)` for `s ∈ [0, 1]` (Bernoulli's inequality). -/
theorem abs_rpow_sub_rpow_le_of_one_le {u v s : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : |u ^ s - v ^ s| ≤ |u - v| := by
  have key : ∀ a b : ℝ, 1 ≤ b → b ≤ a → a ^ s - b ^ s ≤ a - b := by
    intro a b hb hba
    have hb0 : 0 < b := by linarith
    have hab : 0 ≤ a - b := by linarith
    have hh : 0 ≤ (a - b) / b := div_nonneg hab hb0.le
    have hB := rpow_one_add_le_one_add_mul_self (show -1 ≤ (a - b) / b by linarith) hs0 hs1
    have ha : a = b * (1 + (a - b) / b) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hb0.ne']
      ring
    have hbs : b ^ s ≤ b := by
      have h := Real.rpow_le_rpow_of_exponent_le hb hs1
      rwa [Real.rpow_one] at h
    have hq : b ^ s / b ≤ 1 := (div_le_one hb0).2 hbs
    have hq0 : 0 ≤ b ^ s / b := div_nonneg (Real.rpow_nonneg hb0.le _) hb0.le
    have e : b ^ s * (1 + s * ((a - b) / b)) = b ^ s + s * (a - b) * (b ^ s / b) := by
      rw [mul_add, mul_one, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have h1 : s * (a - b) ≤ a - b := mul_le_of_le_one_left hab hs1
    have h2 : s * (a - b) * (b ^ s / b) ≤ a - b := by
      calc s * (a - b) * (b ^ s / b) ≤ (a - b) * 1 :=
            mul_le_mul h1 hq hq0 hab
        _ = a - b := mul_one _
    have h3 : a ^ s ≤ b ^ s * (1 + s * ((a - b) / b)) := by
      calc a ^ s = (b * (1 + (a - b) / b)) ^ s := by rw [← ha]
        _ = b ^ s * (1 + (a - b) / b) ^ s := Real.mul_rpow hb0.le (by linarith)
        _ ≤ b ^ s * (1 + s * ((a - b) / b)) :=
            mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hb0.le _)
    linarith
  rcases le_total v u with h | h
  · have h2 : v ^ s ≤ u ^ s := Real.rpow_le_rpow (by linarith) h hs0
    rw [abs_of_nonneg (by linarith : 0 ≤ u ^ s - v ^ s), abs_of_nonneg (by linarith : 0 ≤ u - v)]
    exact key u v hv h
  · have h2 : u ^ s ≤ v ^ s := Real.rpow_le_rpow (by linarith) h hs0
    rw [abs_of_nonpos (by linarith : u ^ s - v ^ s ≤ 0), abs_of_nonpos (by linarith : u - v ≤ 0)]
    have := key v u hu h
    linarith

/-- `c X(x) ⩽ X_c(x)` for `c ⩾ 1`, where `X_c` is the scale of Remark 8.14 of the family `c Y`
and its supremum is finite. -/
theorem mul_latticeSupScale_le {Y : LatticeIndex d → ℝ} {c : ℝ} (hc : 1 ≤ c) {x : Vec d}
    (hb : BddAbove (range fun z => 2 * d * (c * Y z) - euclideanNorm (x - latticeShift z))) :
    c * latticeSupScale Y x ≤ latticeSupScale (fun z => c * Y z) x := by
  unfold latticeSupScale
  rw [Real.mul_iSup_of_nonneg (by linarith)]
  refine ciSup_mono hb fun z => ?_
  have hn : 0 ≤ euclideanNorm (x - latticeShift z) := Real.sqrt_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.2 hc) hn]

private theorem continuous_euclideanNorm_re : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- A function with `|f(x) - f(x')| ⩽ |x - x'|` is continuous. -/
theorem continuous_of_abs_sub_le_euclideanNorm {f : Vec d → ℝ}
    (h : ∀ x x', |f x - f x'| ≤ euclideanNorm (x - x')) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hg : Tendsto (fun x' => euclideanNorm (x' - x)) (𝓝 x) (𝓝 0) := by
    have hct : Continuous fun x' : Vec d => euclideanNorm (x' - x) :=
      continuous_euclideanNorm_re.comp (continuous_id.sub continuous_const)
    have h0 : euclideanNorm (x - x) = 0 := by
      simp [euclideanNorm, euclideanSq, dot]
    have := hct.tendsto x
    rwa [h0] at this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun x' => ?_) hg
  rw [Real.dist_eq]
  exact h x' x

/-- (8.70) above a scale holds above every larger scale. -/
theorem Theorem820PointwiseAbove.mono_scale {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {Y Y' : Vec d → CoefficientField d Λ → ℝ} {δ σ c α : ℝ} {a : CoefficientField d Λ}
    (h : Theorem820PointwiseAbove S Pg Y δ σ c α a) (hY : ∀ y, Y y a ≤ Y' y a) :
    Theorem820PointwiseAbove S Pg Y' δ σ c α a := fun x y t ht =>
  ⟨(h x y t ht).1, fun hy => (h x y t ht).2 ((hY y).trans hy)⟩

/-- (8.71) above a scale holds above every larger scale. -/
theorem Theorem820GradientAbove.mono_scale {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {DPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Y Y' : Vec d → CoefficientField d Λ → ℝ} {δ σ c α : ℝ} {a : CoefficientField d Λ}
    (h : Theorem820GradientAbove S DPg Y δ σ c α a) (hY : ∀ y, Y y a ≤ Y' y a) :
    Theorem820GradientAbove S DPg Y' δ σ c α a := fun x y t ht hy r hr1 hr2 =>
  h x y t ht ((hY y).trans hy) r ((hY x).trans hr1) hr2

/-- (8.47) with the constant `max (CA α) 0`. -/
theorem IsNashAronsonBounded.max_zero {Λ : ℝ} {P : ℝ → Vec d → Vec d → ℝ} {CA : ℝ → ℝ}
    (h : IsNashAronsonBounded Λ P CA) : IsNashAronsonBounded Λ P (fun α => max (CA α) 0) :=
  fun α hα hαΛ t ht x y => (h α hα hαΛ t ht x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianDecay_nonneg ht _))

/-- (8.52) with the constant `max (CG α) 0`. -/
theorem GreenGradientDecayAbove.max_zero {Λ : ℝ} {DP : ℝ → Vec d → Vec d → Vec d}
    {X : Vec d → ℝ} {CG : ℝ → ℝ} (h : GreenGradientDecayAbove Λ DP X CG) :
    GreenGradientDecayAbove Λ DP X (fun α => max (CG α) 0) := by
  intro α hα hαΛ t ht x z r hr1 hr2
  obtain ⟨h1, h2⟩ := h α hα hαΛ t ht x z r hr1 hr2
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg ht.le _)) (gaussianDecay_nonneg ht _))⟩

/-- `Theorem820ScaleAt` with the constant `max (CG α) 0` of (8.52). -/
theorem Theorem820ScaleAt.max_zero {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Yl : CoefficientField d Λ → LatticeIndex d → ℝ} {θ K : ℝ} {CG CE : ℝ → ℝ}
    {a : CoefficientField d Λ} (h : Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a) :
    Theorem820ScaleAt S DPg DyPg Yl θ K (fun α => max (CG α) 0) CE a :=
  ⟨h.1, h.2.1.max_zero, h.2.2⟩

/-- The constant `K` of the corrector bounds of `Theorem820ScaleAt` is nonnegative where the
supremum of Remark 8.14 is finite: (3.85) at `r = X(0) ⩾ 1`. -/
theorem Theorem820ScaleAt.nonneg_const {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Yl : CoefficientField d Λ → LatticeIndex d → ℝ} {θ K : ℝ} {CG CE : ℝ → ℝ}
    {a : CoefficientField d Λ} (hd : 1 ≤ d) (h : Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a)
    (hY1 : ∀ z, 1 ≤ Yl a z)
    (hbdd : BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z))) :
    0 ≤ K := by
  obtain ⟨⟨cd, -, hcorr⟩, -, -⟩ := h
  have hX1 := one_le_latticeSupScale hd hbdd hY1 0
  have hb := ((hcorr 0).2.1 _ le_rfl ⟨0, hd⟩).2
  have hpos : 0 < latticeSupScale (Yl a) 0 ^ (1 - θ) := Real.rpow_pos_of_pos (by linarith) _
  have hb' := (scalarRms_nonneg _ _).trans hb
  by_contra hK
  rw [not_le] at hK
  linarith [mul_neg_of_neg_of_pos hK hpos]

/-- **`Theorem820ScaleAt` is monotone in the lattice family**: for `Yl ⩽ Yl'` with the supremum of
Remark 8.14 of `Yl'` finite, `latticeSupScale Yl ⩽ latticeSupScale Yl'`
(`latticeSupScale_mono`), and
the bounds above the smaller scale hold above the larger one. -/
theorem Theorem820ScaleAt.mono_family {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Yl Yl' : CoefficientField d Λ → LatticeIndex d → ℝ} {θ K : ℝ} {CG CE : ℝ → ℝ}
    {a : CoefficientField d Λ} (h : Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a)
    (hle : ∀ z, Yl a z ≤ Yl' a z)
    (hb : BddAbove (range fun z => 2 * d * Yl' a z - euclideanNorm (latticeShift z))) :
    Theorem820ScaleAt S DPg DyPg Yl' θ K CG CE a := by
  obtain ⟨⟨cd, hcd, hc⟩, hG, hE⟩ := h
  have hX : ∀ y, latticeSupScale (Yl a) y ≤ latticeSupScale (Yl' a) y := latticeSupScale_mono hle hb
  exact ⟨⟨cd, hcd, fun y => ⟨fun r hr => (hc y).1 r ((hX y).trans hr),
    fun r hr => (hc y).2.1 r ((hX y).trans hr), fun r hr => (hc y).2.2 r ((hX y).trans hr)⟩⟩,
    hG.mono hX, hE⟩

/-! ## The scale -/

/-- **The base of the scale of Theorem 8.20 for (8.71) for all radii** (erratum 8.20-large):
`max(max 1 X_c, (max 1 E)^{1/p})`, with `X_c = latticeSupScale (2^{1/(2p)} Yl)` and the envelope
`E = theorem820EnvelopeScale q Yl`. -/
def theorem820EnvelopeRandomBase {Ω : Type*} (p q : ℝ) (Yl : Ω → LatticeIndex d → ℝ) (y : Vec d)
    (ω : Ω) : ℝ :=
  max (max 1 (latticeSupScale (fun z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) y))
    (max 1 (theorem820EnvelopeScale q (Yl ω) y) ^ (1 / p))

/-- **The scale of Theorem 8.20 for (8.71) for all radii** (erratum 8.20-large):
`Y = max(max 1 X_c, (max 1 E)^{1/p})^p`. -/
def theorem820EnvelopeRandomScale {Ω : Type*} (p q : ℝ) (Yl : Ω → LatticeIndex d → ℝ)
    (y : Vec d) (ω : Ω) : ℝ :=
  theorem820EnvelopeRandomBase p q Yl y ω ^ p

theorem one_le_theorem820EnvelopeRandomBase {Ω : Type*} (p q : ℝ) (Yl : Ω → LatticeIndex d → ℝ)
    (y : Vec d) (ω : Ω) : 1 ≤ theorem820EnvelopeRandomBase p q Yl y ω :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- `Y ⩾ 1` at every realization. -/
theorem one_le_theorem820EnvelopeRandomScale {p : ℝ} (hp : 0 ≤ p) {Ω : Type*} (q : ℝ)
    (Yl : Ω → LatticeIndex d → ℝ) (y : Vec d) (ω : Ω) :
    1 ≤ theorem820EnvelopeRandomScale p q Yl y ω :=
  Real.one_le_rpow (one_le_theorem820EnvelopeRandomBase p q Yl y ω) hp

/-- **The base is 1-Lipschitz** (Remark 8.14 for `X_c` and `E`; `u ↦ u^{1/p}` is 1-Lipschitz on
`[1, ∞)`). -/
theorem abs_theorem820EnvelopeRandomBase_sub_le {p : ℝ} (hp : 1 ≤ p) {Ω : Type*} (q : ℝ)
    (Yl : Ω → LatticeIndex d → ℝ) (ω : Ω) (x x' : Vec d) :
    |theorem820EnvelopeRandomBase p q Yl x ω - theorem820EnvelopeRandomBase p q Yl x' ω| ≤
      euclideanNorm (x - x') := by
  have hp0 : 0 < p := by linarith
  unfold theorem820EnvelopeRandomBase
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [max_comm (1 : ℝ), max_comm (1 : ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_latticeSupScale_sub_le _ x x')
  · refine (abs_rpow_sub_rpow_le_of_one_le (le_max_left _ _) (le_max_left _ _)
      (div_nonneg zero_le_one hp0.le) ((div_le_one hp0).2 hp)).trans ?_
    rw [max_comm (1 : ℝ), max_comm (1 : ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_latticeSupScale_sub_le _ x x')

/-- **The exposure**: `Y^{1/p}` is the base. -/
theorem theorem820EnvelopeRandomScale_rpow_inv {p : ℝ} (hp : 0 < p) {Ω : Type*} (q : ℝ)
    (Yl : Ω → LatticeIndex d → ℝ) (y : Vec d) (ω : Ω) :
    theorem820EnvelopeRandomScale p q Yl y ω ^ (1 / p) =
      theorem820EnvelopeRandomBase p q Yl y ω := by
  unfold theorem820EnvelopeRandomScale
  rw [← Real.rpow_mul (zero_le_one.trans (one_le_theorem820EnvelopeRandomBase p q Yl y ω)),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Continuity in `y`** at every realization. -/
theorem continuous_theorem820EnvelopeRandomScale {p : ℝ} (hp : 1 ≤ p) {Ω : Type*} (q : ℝ)
    (Yl : Ω → LatticeIndex d → ℝ) (ω : Ω) :
    Continuous fun y => theorem820EnvelopeRandomScale p q Yl y ω :=
  (continuous_of_abs_sub_le_euclideanNorm
    (abs_theorem820EnvelopeRandomBase_sub_le hp q Yl ω)).rpow_const fun _ => Or.inr (by linarith)

/-- **Joint measurability** of `(y, ω) ↦ Y(y)`. -/
theorem measurable_theorem820EnvelopeRandomScale {Ω : Type*} [MeasurableSpace Ω] (p q : ℝ)
    {Yl : Ω → LatticeIndex d → ℝ} (hm : ∀ z, Measurable fun ω => Yl ω z) :
    Measurable fun y : Vec d × Ω => theorem820EnvelopeRandomScale p q Yl y.1 y.2 := by
  have h1 : Measurable fun y : Vec d × Ω =>
      latticeSupScale (fun z => (2 : ℝ) ^ (1 / (2 * p)) * Yl y.2 z) y.1 :=
    measurable_latticeSupScale (Yl := fun ω z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z)
      fun z => measurable_const.mul (hm z)
  have h2 : Measurable fun y : Vec d × Ω => theorem820EnvelopeScale q (Yl y.2) y.1 :=
    measurable_latticeSupScale (Yl := fun ω z => (8 * d * Yl ω z) ^ q)
      fun z => (measurable_const.mul (hm z)).pow_const q
  unfold theorem820EnvelopeRandomScale theorem820EnvelopeRandomBase
  exact ((measurable_const.max h1).max ((measurable_const.max h2).pow_const _)).pow_const p

/-- **The scale dominates `X^p` and `max(E, √2 X^p)`** where the supremum of Remark 8.14 for the
family `2^{1/(2p)} Yl` is finite: `2^{1/(2p)} X ⩽ X_c` and `(2^{1/(2p)})^p = √2`. -/
theorem le_theorem820EnvelopeRandomScale (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {Ω : Type*} (q : ℝ)
    {Yl : Ω → LatticeIndex d → ℝ} {ω : Ω} (hY1 : ∀ z, 1 ≤ Yl ω z)
    (hc : ∀ x, BddAbove (range fun z =>
      2 * d * ((2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) - euclideanNorm (x - latticeShift z)))
    (y : Vec d) :
    theorem820Scale p Yl y ω ≤ theorem820EnvelopeRandomScale p q Yl y ω ∧
    max (theorem820EnvelopeScale q (Yl ω) y) (Real.sqrt 2 * theorem820Scale p Yl y ω) ≤
      theorem820EnvelopeRandomScale p q Yl y ω := by
  set c := (2 : ℝ) ^ (1 / (2 * p)) with hcdef
  have hc1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (div_nonneg zero_le_one (by linarith))
  set X := latticeSupScale (Yl ω) y
  have hX0 : 0 ≤ X := latticeSupScale_nonneg hd hY1 y
  have hXc : c * X ≤ latticeSupScale (fun z => c * Yl ω z) y := mul_latticeSupScale_le hc1 (hc y)
  set E := theorem820EnvelopeScale q (Yl ω) y
  set B := theorem820EnvelopeRandomBase p q Yl y ω
  have hB0 : 0 ≤ B := zero_le_one.trans (one_le_theorem820EnvelopeRandomBase p q Yl y ω)
  have hBc : latticeSupScale (fun z => c * Yl ω z) y ≤ B :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hBE : max 1 E ^ (1 / p) ≤ B := le_max_right _ _
  have hcp : c ^ p = Real.sqrt 2 := by
    rw [hcdef, ← Real.rpow_mul (x := 2) (by norm_num), Real.sqrt_eq_rpow]
    congr 1
    field_simp [hp.ne']
  have h1 : Real.sqrt 2 * X ^ p ≤ B ^ p := by
    calc Real.sqrt 2 * X ^ p = (c * X) ^ p := by
          rw [Real.mul_rpow (by linarith) hX0, hcp]
      _ ≤ B ^ p := Real.rpow_le_rpow (by nlinarith) (hXc.trans hBc) hp.le
  have hm0 : 0 ≤ max 1 E := zero_le_one.trans (le_max_left _ _)
  have h2 : E ≤ B ^ p := by
    calc E ≤ max 1 E := le_max_right _ _
      _ = (max 1 E ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hm0, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ B ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) hBE hp.le
  have hXp0 : 0 ≤ X ^ p := Real.rpow_nonneg hX0 _
  have hs2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : X ^ p ≤ B ^ p := (le_mul_of_one_le_left hXp0 hs2).trans h1
  exact ⟨h3, max_le h2 h1⟩

/-- **The scale is at most `max(X_c^p, E)`** where the suprema of Remark 8.14 for `2^{1/(2p)} Yl`
and for `(8d Yl)^q` are finite (then `X_c, E ⩾ 1`). -/
theorem theorem820EnvelopeRandomScale_le (hd : 1 ≤ d) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    {Ω : Type*} {Yl : Ω → LatticeIndex d → ℝ} {ω : Ω} (hY1 : ∀ z, 1 ≤ Yl ω z)
    (hc : BddAbove (range fun z =>
      2 * d * ((2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) - euclideanNorm (latticeShift z)))
    (hE : BddAbove (range fun z => 2 * d * (8 * d * Yl ω z) ^ q - euclideanNorm (latticeShift z)))
    (y : Vec d) :
    theorem820EnvelopeRandomScale p q Yl y ω ≤
      max (theorem820Scale p (fun ω' z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω' z) y ω)
        (theorem820EnvelopeScale q (Yl ω) y) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc1 : 1 ≤ (2 : ℝ) ^ (1 / (2 * p)) :=
    Real.one_le_rpow (by norm_num) (div_nonneg zero_le_one (by linarith))
  have hX1 : 1 ≤ latticeSupScale (fun z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) y :=
    one_le_latticeSupScale hd hc (fun z => one_le_mul_of_one_le_of_one_le hc1 (hY1 z)) y
  have hE1 : 1 ≤ theorem820EnvelopeScale q (Yl ω) y :=
    one_le_latticeSupScale hd hE (fun z => Real.one_le_rpow (by have := hY1 z; nlinarith) hq) y
  unfold theorem820EnvelopeRandomScale theorem820EnvelopeRandomBase
  rw [max_eq_right hX1, max_eq_right hE1]
  set Xc := latticeSupScale (fun z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) y
  set E := theorem820EnvelopeScale q (Yl ω) y
  rcases le_total Xc (E ^ (1 / p)) with h | h
  · rw [max_eq_right h, ← Real.rpow_mul (x := E) (by linarith), one_div_mul_cancel hp.ne',
      Real.rpow_one]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

/-! ## The named inputs of Step 3 and the assembly -/

/-- **Named input: the tools of Step 3** (AKM 21266-21432): the centred Lemmas 8.1 and 8.2 with
constants `C81, C82` depending on `d, Λ`; and, after the corrector exponent `θ`, the constant `K` of
the corrector bounds and the constants `CG, CE` of (8.52) and (E.8), constants `C₁, L` such that for
every law, homogenization data and lattice family `Yl ⩾ 1`, almost surely, where
`Theorem820ScaleAt` holds above `X = latticeSupScale Yl`: the `C^{1,1}` estimate (8.93) of
Theorem 8.12 above `X` at every centre (`CaloricC11At`, constant `C₁`), the corrector gradients
`‖∇φ_{e_k}‖_{L̲²(B_r(x))} ⩽ L` for `r ⩾ X(x)`, and the weak gradients of the correctors. -/
def Theorem820StepThreeInputs : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ C81 C82 : ℝ, 0 ≤ C81 ∧ 0 ≤ C82 ∧
  CentredLemma81 d Λ C81 ∧ CentredLemma82 d Λ C82 ∧
  ∀ (θ K : ℝ) (CG CE : ℝ → ℝ), ∃ C₁ L : ℝ, 0 ≤ C₁ ∧ 0 ≤ L ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (Yl : CoefficientField d Λ → LatticeIndex d → ℝ), (∀ a z, 1 ≤ Yl a z) →
  ∀ᵐ a ∂Pr, Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a →
    (∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) ∧
    (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
      MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
      ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) ∧
    (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))

/-- **The exponents of the assembly** (errata 8.20-s and 8.20-E1; N1, N2 of the audit ra203): for
`β ∈ (0, 1/d]`, `σ ∈ (0, d)` and `δ' = β/(4(d + 2)²)`, with the corrector exponent `θc = β(d - σ)`,
`κ = θc/(2(d + 2))` and Step 3's `θ = δ'(d - σ)`: `θc ⩽ 1`; the power `p = 1/(1 - κ)` of
`exists_theorem820Power`; `δ'(d - σ) = κ/(2(d + 2))`; `θ₃ = θ`, so that `q = 1/(1 - θ) ⩾ 1` and,
by `θ(σ + 3d) ⩽ d - σ`, `q(σ + d)/2 ⩽ ((σ + d)/2 + d)/2`; and `(δ'/2)(d - σ) ⩽ κ₃`, the rate
`theorem820StepThreeRate`. -/
theorem theorem820_envelope_exponents (hd : 2 ≤ d) {β σ δ' : ℝ} (hβ : 0 < β) (hβd : β * d ≤ 1)
    (hσ : 0 < σ) (hσd : σ < d) (hδ'def : δ' = β / (4 * ((d : ℝ) + 2) ^ 2)) :
    β * ((d : ℝ) - σ) ≤ 1 ∧
    (∃ p : ℝ, 1 < p ∧ p * σ ≤ (σ + d) / 2 ∧
      1 ≤ p * (1 - theorem820SplitExponent d (β * ((d : ℝ) - σ)))) ∧
    δ' * ((d : ℝ) - σ) ≤ theorem820SplitExponent d (β * ((d : ℝ) - σ)) / (2 * ((d : ℝ) + 2)) ∧
    δ' / 2 * ((d : ℝ) - σ) ≤
      theorem820SplitExponent d (β * ((d : ℝ) - σ)) / (2 * ((d : ℝ) + 2)) ∧
    1 ≤ theorem820EnvelopePower d (δ' * ((d : ℝ) - σ)) δ' σ ∧
    theorem820EnvelopePower d (δ' * ((d : ℝ) - σ)) δ' σ * ((σ + d) / 2) ≤
      ((σ + d) / 2 + d) / 2 ∧
    δ' / 2 * ((d : ℝ) - σ) ≤
      theorem820StepThreeRate d (δ' * ((d : ℝ) - σ)) δ' σ (β * ((d : ℝ) - σ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ' : 0 < δ' := by rw [hδ'def]; positivity
  have hD : 0 < (d : ℝ) - σ := by linarith
  -- the corrector exponent and the power `p` (erratum 8.20-s)
  set θc := β * ((d : ℝ) - σ) with hθcdef
  have hθc : 0 < θc := mul_pos hβ hD
  have hθc1 : θc ≤ 1 := by
    have : β * ((d : ℝ) - σ) ≤ β * d := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  set κs := theorem820SplitExponent d θc with hκs
  have hκs0 : 0 < κs := div_pos hθc (by positivity)
  have hκsσ : κs ≤ ((d : ℝ) - σ) / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : κs * (2 * d) ≤ κs * (2 * ((d : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hκs0.le
    have hκd : κs * (2 * ((d : ℝ) + 2)) = θc := by
      rw [hκs, theorem820SplitExponent]
      exact div_mul_cancel₀ θc (by positivity)
    have h2 : θc ≤ (d : ℝ) - σ := by
      have : β * ((d : ℝ) - σ) ≤ (1 / d) * ((d : ℝ) - σ) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 (by linarith)) (by linarith)
      have h3 : (1 / d) * ((d : ℝ) - σ) ≤ (d : ℝ) - σ := by
        rw [one_div_mul_eq_div]
        exact div_le_self (by linarith) (by linarith)
      linarith
    linarith
  obtain ⟨p, hp1, hpσ, hpκ⟩ := exists_theorem820Power (d := d) hσ hσd hκs0 hκsσ
  have hp0 : 0 < p := by linarith
  -- Step 3's exponents (erratum 8.20-E1)
  have hX4 : (4 * ((d : ℝ) + 2) ^ 2) ≠ 0 := by positivity
  set θ := δ' * ((d : ℝ) - σ) with hθdef
  have hθ0 : 0 < θ := mul_pos hδ' hD
  have hκsδ : κs / (2 * ((d : ℝ) + 2)) = θ := by
    rw [hκs, theorem820SplitExponent, hθcdef, hθdef, hδ'def, div_div, div_mul_eq_mul_div]
    congr 1
    ring
  have h4d : δ' * (4 * d) ≤ 1 := by
    rw [hδ'def, div_mul_eq_mul_div, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ 2 := by nlinarith
    linarith [show β * (4 * (d : ℝ)) = 4 * (β * d) by ring]
  have hθd : θ ≤ ((d : ℝ) - σ) / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have e : θ * (4 * d) = δ' * (4 * d) * ((d : ℝ) - σ) := by rw [hθdef]; ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_right h4d hD.le]
  have hθ₃ : theorem820RadiusExponent d θ δ' σ = θ := by
    have h : min (min θ θ) (((d : ℝ) - σ) / (4 * d)) = θ := by rw [min_self, min_eq_left hθd]
    exact h
  set q := theorem820EnvelopePower d θ δ' σ with hqdef
  have hq : q = 1 / (1 - θ) := by rw [hqdef, theorem820EnvelopePower, hθ₃]
  have hθ14 : θ ≤ 1 / 4 := by
    have : ((d : ℝ) - σ) / (4 * d) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hq1 : 1 ≤ q := by
    rw [hq, le_div_iff₀ (by linarith)]
    linarith
  -- N2: `θ₃(σ + 3d) ⩽ d - σ`, hence `q(σ + d)/2 ⩽ ((σ + d)/2 + d)/2`
  have hN2 : θ * (σ + 3 * d) ≤ (d : ℝ) - σ := by
    have h1 : θ * (4 * d) ≤ (d : ℝ) - σ := (le_div_iff₀ (by positivity)).1 hθd
    linarith [mul_le_mul_of_nonneg_left (show σ + 3 * d ≤ 4 * d by linarith) hθ0.le]
  have hqσ : q * ((σ + d) / 2) ≤ ((σ + d) / 2 + d) / 2 := by
    rw [hq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    have e : ((σ + d) / 2 + d) / 2 * (1 - θ) = (σ + 3 * d) / 4 - θ * (σ + 3 * d) / 4 := by ring
    linarith [hN2]
  -- `δ(d - σ) ⩽ κ` (the rate of Step 3)
  have hθθc : θ * (4 * ((d : ℝ) + 2) ^ 2) = θc := by
    rw [hθdef, hθcdef, hδ'def, div_mul_eq_mul_div, div_mul_cancel₀ _ hX4]
  have hθle : θ * 64 ≤ θc := by
    have h64 : (64 : ℝ) ≤ 4 * ((d : ℝ) + 2) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h64 hθ0.le]
  have hδrate : δ' / 2 * ((d : ℝ) - σ) ≤ theorem820StepThreeRate d θ δ' σ θc := by
    unfold theorem820StepThreeRate
    rw [hθ₃]
    have e : δ' / 2 * ((d : ℝ) - σ) = θ / 2 := by rw [hθdef]; ring
    have h3 : θc * (3 / 4) ≤ θc * (1 - θ) := mul_le_mul_of_nonneg_left (by linarith) hθc.le
    refine le_min (le_min ?_ ?_) ?_
    · linarith
    · linarith [e, hθdef]
    · linarith [e, h3, hθle, hθc]
  have hδ1 : δ' * ((d : ℝ) - σ) ≤ κs / (2 * ((d : ℝ) + 2)) := by rw [hκsδ]
  have hδ2 : δ' / 2 * ((d : ℝ) - σ) ≤ κs / (2 * ((d : ℝ) + 2)) := by
    rw [hκsδ]
    have e : δ' / 2 * ((d : ℝ) - σ) = θ / 2 := by rw [hθdef]; ring
    linarith
  exact ⟨hθc1, ⟨p, hp1, hpσ, hpκ⟩, hδ1, hδ2, hq1, hqσ, hδrate⟩

/-- The supremum of Remark 8.14 is finite at every centre if it is finite at the origin. -/
theorem bddAbove_supTerm_of_zero {Y : LatticeIndex d → ℝ}
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z))) (x : Vec d) :
    BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x - latticeShift z)) := by
  have h0 : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (0 - latticeShift z)) := by
    simpa only [zero_sub, euclideanNorm_neg_vec] using h
  exact bddAbove_supTerm_shift h0 x

/-- **The suprema of the scale are finite almost surely** (Remark 8.14 for the families
`2^{1/(2p)} Yl` and `(8d Yl)^q`), with `Yl ⩽ O_{((σ+d)/2+d)/2}(C₀)` and
`q(σ + d)/2 ⩽ ((σ + d)/2 + d)/2`; and `E = O_σ(C)` almost surely. -/
theorem ae_bddAbove_theorem820EnvelopeRandomScale (hd : 1 ≤ d) {σ C₀ p q : ℝ} (hσ : 0 < σ)
    (hσd : σ < d) (hC₀ : 0 < C₀) (hp : 0 < p) (hq1 : 1 ≤ q)
    (hqσ : q * ((σ + d) / 2) ≤ ((σ + d) / 2 + d) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω), IsProbabilityMeasure Pr →
      ∀ Yl : Ω → LatticeIndex d → ℝ, (∀ ω z, 1 ≤ Yl ω z) →
      (∀ z, OsBound Pr (fun ω => Yl ω z) (((σ + d) / 2 + d) / 2) C₀) →
      (∀ᵐ ω ∂Pr, BddAbove (range fun z =>
        2 * d * ((2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) - euclideanNorm (latticeShift z))) ∧
      (∀ᵐ ω ∂Pr, BddAbove (range fun z =>
        2 * d * (8 * d * Yl ω z) ^ q - euclideanNorm (latticeShift z))) ∧
      ∀ x, AEOsBound Pr (fun ω => theorem820EnvelopeScale q (Yl ω) x) σ C := by
  have hσ' : 0 < (σ + d) / 2 := by linarith
  have hσ'd : (σ + d) / 2 < d := by linarith
  have hc1 : 1 ≤ (2 : ℝ) ^ (1 / (2 * p)) :=
    Real.one_le_rpow (by norm_num) (div_nonneg zero_le_one (by linarith))
  have hc0 : 0 < (2 : ℝ) ^ (1 / (2 * p)) := by linarith
  have he : 0 < 2 * Real.exp 1 - 1 := by
    have : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  obtain ⟨C₂s, hC₂s, hEs⟩ := osBound_theorem820EnvelopeScale hd hσ hσd
    (mul_pos (Real.rpow_pos_of_pos he (q * ((σ + d) / 2))⁻¹) hC₀) hq1
  obtain ⟨C814c, -, h814c⟩ := remark_8_14 d ((σ + d) / 2) ((2 : ℝ) ^ (1 / (2 * p)) * C₀) hd
    hσ' hσ'd (mul_pos hc0 hC₀)
  refine ⟨C₂s, hC₂s, fun {Ω} _ Pr hPr Yl hY1 hYos => ?_⟩
  obtain ⟨hbddc, -⟩ := h814c Pr hPr (fun ω z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z)
    (fun ω z => zero_le_one.trans (one_le_mul_of_one_le_of_one_le hc1 (hY1 ω z)))
    (fun z => (hYos z).const_mul hc0)
  obtain ⟨hbE0, hEae⟩ := hEs Pr hPr Yl (fun ω z => zero_le_one.trans (hY1 ω z))
    (fun z => (hYos z).mono_exponent (mul_pos (by linarith) hσ') hqσ)
  exact ⟨hbddc, hbE0, hEae⟩

/-- **`Y = O_σ`, with the constant before the law** (erratum 8.20-large): for `σ ∈ (0, d)`,
`C₀ > 0`, `p ⩾ 1` with `pσ ⩽ (σ + d)/2` and `q ⩾ 1` with `q(σ + d)/2 ⩽ ((σ + d)/2 + d)/2`, there is
`C` such that for every probability measure and every lattice family `Yl ⩾ 1` with
`Yl(z) ⩽ O_{((σ+d)/2+d)/2}(C₀)`: the suprema of Remark 8.14 for `2^{1/(2p)} Yl` and `(8d Yl)^q` are
finite almost surely, and `Y(y) ⩽ O_σ(C)` at every `y`: `Y ⩽ max(X_c^p, E)` almost surely,
`X_c^p = O_σ` (`osBound_theorem820Scale`), `E = O_σ` (`osBound_theorem820EnvelopeScale`, with
`OsBound.mono_exponent` to the exponent `q(σ + d)/2`) and `osBound_max`. -/
theorem osBound_theorem820EnvelopeRandomScale (hd : 1 ≤ d) {σ C₀ p q : ℝ} (hσ : 0 < σ)
    (hσd : σ < d) (hC₀ : 0 < C₀) (hp1 : 1 ≤ p) (hpσ : p * σ ≤ (σ + d) / 2) (hq1 : 1 ≤ q)
    (hqσ : q * ((σ + d) / 2) ≤ ((σ + d) / 2 + d) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω), IsProbabilityMeasure Pr →
      ∀ Yl : Ω → LatticeIndex d → ℝ, (∀ ω z, 1 ≤ Yl ω z) →
      (∀ z, OsBound Pr (fun ω => Yl ω z) (((σ + d) / 2 + d) / 2) C₀) →
      (∀ᵐ ω ∂Pr, ∀ x, BddAbove (range fun z =>
        2 * d * ((2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) - euclideanNorm (x - latticeShift z))) ∧
      (∀ᵐ ω ∂Pr, ∀ x, BddAbove (range fun z =>
        2 * d * (8 * d * Yl ω z) ^ q - euclideanNorm (x - latticeShift z))) ∧
      ∀ y, OsBound Pr (fun ω => theorem820EnvelopeRandomScale p q Yl y ω) σ C := by
  have hp0 : 0 < p := by linarith
  have hσ' : 0 < (σ + d) / 2 := by linarith
  have hσ'd : (σ + d) / 2 < d := by linarith
  have hc1 : 1 ≤ (2 : ℝ) ^ (1 / (2 * p)) :=
    Real.one_le_rpow (by norm_num) (div_nonneg zero_le_one (by linarith))
  have hc0 : 0 < (2 : ℝ) ^ (1 / (2 * p)) := by linarith
  obtain ⟨C₁s, hC₁s, hXs⟩ := osBound_theorem820Scale hd hσ hσ' hσ'd (mul_pos hc0 hC₀) hp1 hpσ
  obtain ⟨C₂s, hC₂s, hB⟩ := ae_bddAbove_theorem820EnvelopeRandomScale hd hσ hσd hC₀ hp0 hq1 hqσ
  refine ⟨(2 : ℝ) ^ σ⁻¹ * max C₁s C₂s,
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC₁s),
    fun {Ω} _ Pr hPr Yl hY1 hYos => ?_⟩
  obtain ⟨hbddc, hbE0, hEae⟩ := hB Pr hPr Yl hY1 hYos
  refine ⟨hbddc.mono fun ω h x => bddAbove_supTerm_of_zero h x,
    hbE0.mono fun ω h x => bddAbove_supTerm_of_zero h x, fun y => ?_⟩
  have hmy : Measurable fun ω => theorem820EnvelopeRandomScale p q Yl y ω := by
    have h := (measurable_theorem820EnvelopeRandomScale p q (fun z => (hYos z).1)).comp
      ((measurable_const (a := y)).prodMk (measurable_id (α := Ω)))
    exact h
  obtain ⟨E', hEE', hE'os⟩ := (hEae y).exists_osBound
  have hXc : OsBound Pr (theorem820Scale p (fun ω z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z) y) σ
      C₁s := hXs Pr hPr (fun ω z => (2 : ℝ) ^ (1 / (2 * p)) * Yl ω z)
    (fun ω z => one_le_mul_of_one_le_of_one_le hc1 (hY1 ω z)) (fun z => (hYos z).const_mul hc0) y
  refine (osBound_max hXc hE'os).of_le_ae hmy ?_
  filter_upwards [hbddc, hbE0, hEE'] with ω ha hb he
  have h := theorem820EnvelopeRandomScale_le hd hp0 (by linarith) (hY1 ω) ha hb y
  have he' : theorem820EnvelopeScale q (Yl ω) y = E' ω := he
  rw [he'] at h
  exact h

/-- **The constant of (8.70) and (8.71) for `α`, before the law** (Filled gap: the print's
`C(α, σ, d, Λ)`). The Gaussian exponents: `α₁ = α₂ = m = (α + Λ⁻¹)/2`,
`η = ε = ζ = (m - α)/(30m)`, `α₀ = α(1 + ζ)²`, `ε' = (m - α)/8`, from `(1 + ζ)⁴ ⩽ 1 + 15ζ`. The
constant is the one of (8.70) at `(α, δ'/2)` (`theorem820PointwiseAbove_of_scale`) plus the one of
`theorem820GradientAbove_of_envelope_uniform`, with (8.70) at `(m, δ')` as its input. For `K < 0`,
`Theorem820ScaleAt` cannot hold where the supremum of Remark 8.14 is finite
(`Theorem820ScaleAt.nonneg_const`). -/
theorem theorem820_envelope_constant (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {C81 C82 C₁ L K θc δ' θ σ p : ℝ} (CA CG CE : ℝ → ℝ)
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82) (hC81 : 0 ≤ C81)
    (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hθc : 0 < θc) (hθc1 : θc ≤ 1)
    (hpκ : 1 ≤ p * (1 - theorem820SplitExponent d θc))
    (hδ1 : δ' * ((d : ℝ) - σ) ≤ theorem820SplitExponent d θc / (2 * ((d : ℝ) + 2)))
    (hδ2 : δ' / 2 * ((d : ℝ) - σ) ≤ theorem820SplitExponent d θc / (2 * ((d : ℝ) + 2)))
    (hδ' : 0 < δ') (hσ : 0 < σ) (hσd : σ < d) (hθ0 : 0 < θ)
    (hδrate : δ' / 2 * ((d : ℝ) - σ) ≤ theorem820StepThreeRate d θ δ' σ θc)
    {α : ℝ} (hα : 0 < α) (hαΛ : α < Λ⁻¹) :
    ∃ Cα : ℝ, 0 < Cα ∧
    ∀ (Pr : Measure (CoefficientField d Λ)) (S : HomogenizationData Pr)
      (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Yl : CoefficientField d Λ → LatticeIndex d → ℝ) (a : CoefficientField d Λ),
      LawHypotheses Pr → IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => Pg a t w x) (fun w => DPg a t w x)) →
      HasGreenSemigroupProperty (Pg a) → IsNashAronsonBounded Λ (Pg a) CA →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ z, 1 ≤ Yl a z) →
      BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      (∀ x, BddAbove (range fun z =>
        2 * d * (8 * d * Yl a z) ^ theorem820EnvelopePower d θ δ' σ -
          euclideanNorm (x - latticeShift z))) →
      Theorem820ScaleAt S DPg DyPg Yl θc K CG CE a →
      (∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) →
      (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2
          (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      Theorem820PointwiseAbove S Pg (theorem820Scale p Yl) (δ' / 2) σ Cα α a ∧
      Theorem820GradientAbove S DPg (fun x a' => max
        (theorem820EnvelopeScale (theorem820EnvelopePower d θ δ' σ) (Yl a') x)
        (Real.sqrt 2 * theorem820Scale p Yl x a')) (δ' / 2) σ Cα α a := by
  have hd1 : 1 ≤ d := by omega
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hΛi : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  set m := (α + Λ⁻¹) / 2 with hm
  have hm0 : 0 < m := by linarith
  have hαm : α < m := by linarith
  have hmΛ : m < Λ⁻¹ := by linarith
  set ζ := (m - α) / (30 * m) with hζ
  have hζ0 : 0 < ζ := div_pos (by linarith) (by linarith)
  have hζ1 : ζ ≤ 1 / 30 := by
    rw [hζ, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hz2 : ζ * ζ ≤ ζ := by nlinarith
  have h15 : (1 + ζ) ^ 4 ≤ 1 + 15 * ζ := by
    have e : (1 + ζ) ^ 4 = 1 + 4 * ζ + ζ * ζ * (6 + 4 * ζ + ζ * ζ) := by ring
    have h1 : 6 + 4 * ζ + ζ * ζ ≤ 11 := by nlinarith
    have h2 : ζ * ζ * (6 + 4 * ζ + ζ * ζ) ≤ ζ * 11 := by
      calc ζ * ζ * (6 + 4 * ζ + ζ * ζ) ≤ ζ * (6 + 4 * ζ + ζ * ζ) :=
            mul_le_mul_of_nonneg_right hz2 (by positivity)
        _ ≤ ζ * 11 := mul_le_mul_of_nonneg_left h1 hζ0.le
    linarith
  have hζm : ζ * (30 * m) = m - α := by
    rw [hζ]
    exact div_mul_cancel₀ _ (by linarith : (0 : ℝ) < 30 * m).ne'
  have hαζ : α * (15 * ζ) ≤ (m - α) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hαm.le hζ0.le, hζm]
  have hα4 : α * (1 + ζ) ^ 2 * (1 + ζ) ^ 2 ≤ α + (m - α) / 2 := by
    have e : α * (1 + ζ) ^ 2 * (1 + ζ) ^ 2 = α * (1 + ζ) ^ 4 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h15 hα.le]
  have hεα : α * (1 + ζ) ^ 2 * (1 + ζ) ^ 2 ≤ m := by linarith
  have hεα₂ : α * (1 + ζ) ^ 2 * (1 + ζ) ^ 2 ≤ m - 4 * ((m - α) / 8) := by linarith
  obtain ⟨cP, hcP, hPsp⟩ := theorem820PointwiseAbove_of_scale h822 h825 d Λ hd θc hθc hθc1 α
    hα hαΛ CA CG CE K
  obtain ⟨cB, hcB, hBsp⟩ := theorem820PointwiseAbove_of_scale h822 h825 d Λ hd θc hθc hθc1 m
    hm0 hmΛ CA CG CE K
  by_cases hK : 0 ≤ K
  · obtain ⟨cG, hcG, hU⟩ := theorem820GradientAbove_of_envelope_uniform
      (CA := fun α' => max (CA α') 0) (CG := fun α' => max (CG α') 0) (C₁ := C₁)
      (α₀ := α * (1 + ζ) ^ 2) (α₁ := m) (α₂ := m) (η := ζ) (ε := ζ) (ε' := (m - α) / 8)
      (θ := θ) (θc := θc) (K := K) (L := L) (δ' := δ') (δ := δ' / 2) (σ := σ) (cB := cB)
      h81 h82 hC81 hC82 hC₁ hΛ0 (le_max_right _ _) hd1 (le_max_right _ _) hα hζ0 le_rfl hm0
      hmΛ hm0 hmΛ hζ0 hεα (by linarith) hεα₂ hK hL hcB.le hδ' hσ hσd hθ0 hθc hδrate
    refine ⟨cP + cG, by linarith, fun Pr S Pg DPg DyPg Yl a hLaw hP hgrad hsemi hNA hφc hY1
      hbdd hbE hsc hC11 hDφ hφg => ?_⟩
    obtain ⟨⟨cd, hcd, hcorr⟩, hGD, hGE⟩ := hsc
    have hsymm := homogenizedMatrix_transpose hLaw hΛ0
    have hbd : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := fun ξ =>
      ⟨euclideanSq_le_dot_homogenizedMatrix hLaw (by linarith) ξ,
        (homogenizedMatrix_dot_bounds hLaw (by linarith) ξ).2⟩
    have hφc' : ∀ k : Fin d, Continuous (cd.φ (unitVector k)) := fun k => by
      rw [hcd k]
      exact hφc k
    have h870α := hPsp p (δ' / 2) σ hpκ hδ2 S Pg DPg DyPg Yl a hsymm hbd cd hcd hφc' hP hgrad
      hsemi hNA hGE hY1 hbdd hGD hcorr
    have h870m := hBsp p δ' σ hpκ hδ1 S Pg DPg DyPg Yl a hsymm hbd cd hcd hφc' hP hgrad hsemi
      hNA hGE hY1 hbdd hGD hcorr
    have hG := hU S hLaw hP (fun y τ hτ => hgrad τ hτ y) hNA.max_zero hφc hφg hY1 hbdd hbE
      (Theorem820ScaleAt.max_zero ⟨⟨cd, hcd, hcorr⟩, hGD, hGE⟩) hC11 hDφ h870m
    exact ⟨h870α.mono (by linarith), hG.mono (by linarith)⟩
  · refine ⟨cP, hcP, fun Pr S Pg DPg DyPg Yl a hLaw hP hgrad hsemi hNA hφc hY1 hbdd hbE hsc
      hC11 hDφ hφg => ?_⟩
    exact absurd (hsc.nonneg_const hd1 hY1 hbdd) hK

/-- **Theorem 8.20 from Lemmas 8.22, 8.25 and the named inputs, with (8.71) for all radii**
(AKM 21119-21432; ROUTE DEVIATION, errata 8.20-large and 8.20-E1; erratum 8.20-s for the power
`p`). The constants (N1 of the audit ra203): `δ = β/(8(d + 2)²)` is chosen before `σ`; for `σ`,
`δ' = β/(4(d + 2)²)`, Step 3's `θ₃ = δ'(d - σ) ⩾ c(d, Λ)(d - σ)` with `c = δ'`, `q = 1/(1 - θ₃)`,
`p = 1/(1 - κ)`, `κ = β(d - σ)/(2(d + 2))`; the constant `C₀` of `O_σ` before `CA`; `C(α)` after
`CA`, before the law: the constant of (8.70) at `α` plus the constant of
`theorem820GradientAbove_of_envelope_uniform` at the Gaussian exponents chosen from `α`. The scale
is `theorem820EnvelopeRandomScale p q Yl` (module docstring), with exposure exponent `p - 1`. (8.70)
holds above `X^p ⩽ Y`, (8.71) above `max(E, √2 X^p) ⩽ Y`, and (8.76) follows from (8.70) by
symmetry. The O_σ check uses `q(σ + d)/2 ⩽ ((σ + d)/2 + d)/2`, from `θ₃(σ + 3d) ⩽ d - σ` (N2).

The Step 3 input is used only at the exponent `θ = β(d - σ) > 0` of `Theorem820ScaleInputs` and
where the supremum of Remark 8.14 at the origin is finite (almost surely), so it is assumed in that
form: `Theorem820StepThreeInputs` with the hypotheses `0 < θ` and `BddAbove (…)` added
(`theorem_8_20_of_envelope_inputs` is the corollary for the named input). The Step 3 conclusions
are asked only for the lattice families above a lower family `Z ⩾ 1` with `Z(z) ⩽ O_s(C_Z)`, `C_Z`
chosen after `s` and before `θ, K, CG, CE` (the device of
`corollary821GradientInputs_of_scaleInputs`):
the proof takes `s = ((σ + d)/2 + d)/2` and the family `max(Yl, Z)`, `Yl` from
`Theorem820ScaleInputs` (`osBound_max`, `Theorem820ScaleAt.mono_family`), so the
constant `C₀` of the family, `2^{1/s} max(C₀, C_Z)`, is still chosen before `CA`. -/
theorem theorem_8_20_of_envelope_inputs_above (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hS : Theorem820ScaleInputs)
    (hT : ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ C81 C82 : ℝ, 0 ≤ C81 ∧ 0 ≤ C82 ∧
      CentredLemma81 d Λ C81 ∧ CentredLemma82 d Λ C82 ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ CZ : ℝ, 0 < CZ ∧
      ∀ (θ K : ℝ) (CG CE : ℝ → ℝ), 0 < θ → ∃ C₁ L : ℝ, 0 ≤ C₁ ∧ 0 ≤ L ∧
      ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
      ∃ Z : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Z a z) ∧
        (∀ z, OsBound Pr (fun a => Z a z) s CZ) ∧
      ∀ (S : HomogenizationData Pr) (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
        (Yl : CoefficientField d Λ → LatticeIndex d → ℝ), (∀ a z, 1 ≤ Yl a z) →
      ∀ᵐ a ∂Pr, (∀ z, Z a z ≤ Yl a z) →
        BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
        Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a →
        (∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) ∧
        (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
          MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2
            (volume.restrict (ball x r))) ∧
          ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) ∧
        (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
          ((S.corrector (unitVector k)).grad a))) :
    theorem_8_20_statement := by
  intro d Λ hd hΛ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨β, hβ, hβd, hS1⟩ := hS d Λ hd hΛ
  obtain ⟨C81, C82, hC81, hC82, h81, h82, hT1⟩ := hT d Λ hd hΛ
  set δ' := β / (4 * ((d : ℝ) + 2) ^ 2) with hδ'def
  have hδ' : 0 < δ' := by positivity
  refine ⟨δ' / 2, by positivity, fun σ hσ hσd => ?_⟩
  have hD : 0 < (d : ℝ) - σ := by linarith
  have hσ' : 0 < (σ + d) / 2 := by linarith
  have hσ'd : (σ + d) / 2 < d := by linarith
  obtain ⟨hθc1, ⟨p, hp1, hpσ, hpκ⟩, hδ1, hδ2, hq1, hqσ, hδrate⟩ :=
    theorem820_envelope_exponents hd hβ hβd hσ hσd hδ'def
  have hθc : 0 < β * ((d : ℝ) - σ) := mul_pos hβ hD
  have hθ0 : 0 < δ' * ((d : ℝ) - σ) := mul_pos hδ' hD
  have hp0 : 0 < p := by linarith
  set q := theorem820EnvelopePower d (δ' * ((d : ℝ) - σ)) δ' σ
  obtain ⟨C₀l, K, hC₀l, hS2⟩ := hS1 σ hσ hσd
  obtain ⟨CZ, hCZ, hT1'⟩ := hT1 (((σ + d) / 2 + d) / 2) (by linarith) (by linarith)
  set C₀ := (2 : ℝ) ^ (((σ + d) / 2 + d) / 2)⁻¹ * max C₀l CZ
  have hC₀ : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC₀l)
  obtain ⟨Cos, hCos, hOs⟩ := osBound_theorem820EnvelopeRandomScale hd1 hσ hσd hC₀ hp1.le hpσ hq1 hqσ
  obtain ⟨C814, -, h814⟩ := remark_8_14 d ((σ + d) / 2) C₀ hd1 hσ' hσ'd hC₀
  refine ⟨Cos, p - 1, hCos, by linarith, fun CA => ?_⟩
  obtain ⟨CG, CE, hS3⟩ := hS2 CA
  obtain ⟨C₁, L, hC₁, hL, hT2⟩ := hT1' (β * ((d : ℝ) - σ)) K CG CE hθc
  have key := fun (α : ℝ) (hα : 0 < α) (hαΛ : α < Λ⁻¹) =>
    theorem820_envelope_constant h822 h825 hd hΛ (K := K) CA CG CE h81 h82 hC81 hC82 hC₁ hL hθc
      hθc1 hpκ hδ1 hδ2 hδ' hσ hσd hθ0 hδrate hα hαΛ
  choose! Cf hCf0 hCf using key
  refine ⟨fun α => max (Cf α) 1, fun α => lt_of_lt_of_le one_pos (le_max_right _ _),
    fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  obtain ⟨Yl0, hY10, hYos0, hae0⟩ := hS3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨Z, hZ1, hZos, hT2'⟩ := hT2 Pr hLaw
  -- the lattice family above `Z`
  set Yl : CoefficientField d Λ → LatticeIndex d → ℝ := fun a z => max (Yl0 a z) (Z a z)
  have hY1 : ∀ a z, 1 ≤ Yl a z := fun a z => le_max_of_le_left (hY10 a z)
  have hYos : ∀ z, OsBound Pr (fun a => Yl a z) (((σ + d) / 2 + d) / 2) C₀ := fun z =>
    osBound_max (hYos0 z) (hZos z)
  have hT3 := hT2' S DPg DyPg Yl hY1
  obtain ⟨hbdd, -⟩ := h814 Pr hLaw.1 Yl (fun a z => zero_le_one.trans (hY1 a z)) hYos
  have hae : ∀ᵐ a ∂Pr, Theorem820ScaleAt S DPg DyPg Yl (β * ((d : ℝ) - σ)) K CG CE a := by
    filter_upwards [hae0, hbdd] with a ha hb
    exact ha.mono_family (fun z => le_max_left _ _) hb
  obtain ⟨hbcx, hbEx, hos⟩ := hOs Pr hLaw.1 Yl hY1 hYos
  have hcont' : ∀ᵐ a ∂Pr, ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a) :=
    ae_all_iff.2 fun k => hcont (unitVector k)
  have hmJ := measurable_theorem820EnvelopeRandomScale p q (fun z => (hYos z).1)
  refine ⟨fun y a => theorem820EnvelopeRandomScale p q Yl y a, hmJ,
    fun a => continuous_theorem820EnvelopeRandomScale hp1.le q Yl a, fun y => ?_,
    fun y a => one_le_theorem820EnvelopeRandomScale hp0.le q Yl y a, fun a x x' => ?_,
    fun α hα hαΛ => ?_⟩
  · exact hos y
  · -- the exposure, `θ = p - 1`
    show |theorem820EnvelopeRandomScale p q Yl x a ^ (1 / (1 + (p - 1))) -
      theorem820EnvelopeRandomScale p q Yl x' a ^ (1 / (1 + (p - 1)))| ≤ euclideanNorm (x - x')
    rw [show (1 : ℝ) + (p - 1) = p by ring, theorem820EnvelopeRandomScale_rpow_inv hp0,
      theorem820EnvelopeRandomScale_rpow_inv hp0]
    exact abs_theorem820EnvelopeRandomBase_sub_le hp1.le q Yl a x x'
  · filter_upwards [hae, hT3, hbdd, hbcx, hbEx, hcont'] with a hsc hTa hb hbc hbE hc
    obtain ⟨hC11, hDφ, hφg⟩ := hTa (fun z => le_max_right _ _) hb hsc
    obtain ⟨hP, hG⟩ := hCf α hα hαΛ Pr S Pg DPg DyPg Yl a hLaw (hgreen a)
      (fun t ht x => hgrad a t ht x) (hsemi a) (hNA a) hc (hY1 a) hb hbE hsc hC11 hDφ hφg
    have hlo := fun y => le_theorem820EnvelopeRandomScale hd1 hp0 q (hY1 a) hbc y
    have hP' := (hP.mono (le_max_left (Cf α) 1)).mono_scale
      (Y' := fun y a => theorem820EnvelopeRandomScale p q Yl y a) fun y => (hlo y).1
    have hG' := (hG.mono (le_max_left (Cf α) 1)).mono_scale
      (Y' := fun y a => theorem820EnvelopeRandomScale p q Yl y a) fun y => (hlo y).2
    intro x y t ht
    obtain ⟨hH, h870⟩ := hP' x y t ht
    refine ⟨hH, h870, hG' x y t ht, fun hmin => ?_⟩
    have hdiff : ∀ x' y' : Vec d, theorem820EnvelopeRandomScale p q Yl y' a ≤ Real.sqrt t →
        |Pg a t x' y' - homogenizedHeatKernel (homogenizedMatrix Pr) t (x' - y')| ≤
          max (Cf α) 1 * t ^ (-(δ' / 2) * ((d : ℝ) - σ)) * gaussianDecay α t (x' - y') := by
      intro x' y' hy'
      have hb' := (hP' x' y' t ht).2 hy'
      have h0 : 0 ≤ |greenTwoScaleExpansion (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) t x' y' - Pg a t x' y'| := abs_nonneg _
      linarith
    exact abs_sub_homogenizedHeatKernel_le_of_min_le (A := homogenizedMatrix Pr)
      (Y := fun y' => theorem820EnvelopeRandomScale p q Yl y' a)
      (c := max (Cf α) 1 * t ^ (-(δ' / 2) * ((d : ℝ) - σ))) ((hgreen a).symm t ht) hdiff hmin

/-- **Theorem 8.20 from Lemmas 8.22, 8.25, `Theorem820ScaleInputs` and the Step 3 input at `θ > 0`
for every lattice family**: the corollary of `theorem_8_20_of_envelope_inputs_above` with the lower
family `Z = 1` (`O_s` by `osBound_of_le_const`). -/
theorem theorem_8_20_of_envelope_inputs_pos (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hS : Theorem820ScaleInputs)
    (hT : ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ C81 C82 : ℝ, 0 ≤ C81 ∧ 0 ≤ C82 ∧
      CentredLemma81 d Λ C81 ∧ CentredLemma82 d Λ C82 ∧
      ∀ (θ K : ℝ) (CG CE : ℝ → ℝ), 0 < θ → ∃ C₁ L : ℝ, 0 ≤ C₁ ∧ 0 ≤ L ∧
      ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
      ∀ (S : HomogenizationData Pr) (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
        (Yl : CoefficientField d Λ → LatticeIndex d → ℝ), (∀ a z, 1 ≤ Yl a z) →
      ∀ᵐ a ∂Pr, BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
        Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a →
        (∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) ∧
        (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
          MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2
            (volume.restrict (ball x r))) ∧
          ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) ∧
        (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
          ((S.corrector (unitVector k)).grad a))) :
    theorem_8_20_statement := by
  refine theorem_8_20_of_envelope_inputs_above h822 h825 hS fun d Λ hd hΛ => ?_
  obtain ⟨C81, C82, hC81, hC82, h81, h82, hT1⟩ := hT d Λ hd hΛ
  refine ⟨C81, C82, hC81, hC82, h81, h82, fun s hs _ =>
    ⟨1 / Real.log 2 ^ s⁻¹, div_pos one_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _),
      fun θ K CG CE hθ => ?_⟩⟩
  obtain ⟨C₁, L, hC₁, hL, hT2⟩ := hT1 θ K CG CE hθ
  refine ⟨C₁, L, hC₁, hL, fun Pr hLaw => ⟨fun _ _ => 1, fun _ _ => le_rfl, fun _ => ?_,
    fun S DPg DyPg Yl hY1 => (hT2 Pr hLaw S DPg DyPg Yl hY1).mono fun _ ha _ => ha⟩⟩
  have : IsProbabilityMeasure Pr := hLaw.1
  exact osBound_of_le_const measurable_const hs one_pos
    (Filter.Eventually.of_forall fun _ => le_rfl)

/-- **Theorem 8.20 from Lemmas 8.22, 8.25 and the named inputs** `Theorem820ScaleInputs` and
`Theorem820StepThreeInputs`: the corollary of `theorem_8_20_of_envelope_inputs_pos` (the named input
implies its weaker form). -/
theorem theorem_8_20_of_envelope_inputs (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hS : Theorem820ScaleInputs) (hT : Theorem820StepThreeInputs) :
    theorem_8_20_statement := by
  refine theorem_8_20_of_envelope_inputs_pos h822 h825 hS fun d Λ hd hΛ => ?_
  obtain ⟨C81, C82, hC81, hC82, h81, h82, hT1⟩ := hT d Λ hd hΛ
  refine ⟨C81, C82, hC81, hC82, h81, h82, fun θ K CG CE _ => ?_⟩
  obtain ⟨C₁, L, hC₁, hL, hT2⟩ := hT1 θ K CG CE
  exact ⟨C₁, L, hC₁, hL, fun Pr hLaw S DPg DyPg Yl hY1 =>
    (hT2 Pr hLaw S DPg DyPg Yl hY1).mono fun _ ha _ => ha⟩

end QSH
