import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Proposition E.3, card E3-6: parabolic Hölder continuity from oscillation decay

FILL (library; the proof of Proposition E.3, AKM.txt 30286-30300, is "based on the parabolic
De Giorgi–Nash–Moser theory", without details). This file is the abstract iteration of the plan
(ref e3plan, step 5): no equation is used. For a measurable `Ω ⊆ ℝ^d × ℝ`, functions `u, ψ`, and
`θ ∈ (0, 1)`, assume the oscillation decay on the cylinders `Q_ρ(z) ∩ Ω`,
`Q_ρ(z) = B_ρ(x) × (t - ρ², t)` (`backwardCylinder`), for every center `z = (x, t)` with
`t ≤ t₀` and `ρ ≤ r/4`:
`essOsc (Q_{ρ/8}(z) ∩ Ω) u ≤ (1 - θ) essOsc (Q_ρ(z) ∩ Ω) u + osc_{Q_ρ(z) ∩ Ω} ψ`.
(The ratio `1/8` is the one given by the weak Harnack inequality near the lateral boundary, card
E3-5, AppE/PropositionE3Oscillation.lean.) Then, with `γ = log(1 - θ) / (2 log(1/8))`
(`decayExponent`, so `(1/8)^{2γ} = 1 - θ`) and `α = γ ∧ β`,
`r^α [u]_{C^{0,α}_par(Q_r(x₀, t₀) ∩ Ω)}`
`≤ C(θ) (‖u‖_{L^∞(Q_{3r/2} ∩ Ω)} + r^β [ψ]_{C^{0,β}_par(Q_{3r/2} ∩ Ω)})`
(`essParabolicHolderSeminorm_le_of_decay`), with the essential seminorm and norm of
AppE/Statements.lean (`essParabolicHolderSeminorm`, `essSupNorm`, `parabolicHolderSeminorm`).
The constant does not depend on `β ∈ (0, 1]`: the exponent `γ` is half of the decay exponent,
so the geometric sums are bounded by `1/(1 - 8^{-γ})`.

The essential oscillation is the essential supremum over pairs (`parEssOsc`), as the essential
Hölder seminorm; the a.e. pairs of `(Q_r ∩ Ω)²` are covered by the countably many cylinders with
centers in a countable dense set and radii `(r/4) 8^{-j}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Definitions -/

/-- The essential oscillation of an a.e. class on `V`: the essential supremum over pairs
`(z, w) ∈ V × V` of `|u(z) - u(w)|`. -/
def parEssOsc (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun p : (Vec d × ℝ) × (Vec d × ℝ) => ENNReal.ofReal |u p.1 - u p.2|)
    ((volume.restrict V).prod (volume.restrict V))

/-- The oscillation `sup_{z, w ∈ V} |ψ(z) - ψ(w)|` of a function given at every point. -/
def parOsc (V : Set (Vec d × ℝ)) (ψ : Vec d × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ z ∈ V, ⨆ w ∈ V, ENNReal.ofReal |ψ z - ψ w|

/-- The Hölder exponent of the decay factor `1 - θ`: `γ = log(1 - θ) / (2 log(1/8))`, so that
`(1/8)^{2γ} = 1 - θ`. -/
def decayExponent (θ : ℝ) : ℝ := Real.log (1 - θ) / (2 * Real.log (1 / 8))

/-- The decay exponent is positive for θ ∈ (0, 1). -/
theorem decayExponent_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 0 < decayExponent θ := by
  have h1 : Real.log (1 - θ) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : Real.log (1 / 8) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact div_pos_of_neg_of_neg h1 (by linarith)

/-- (1/8)^(2γ) = 1 - θ for γ = decayExponent θ. -/
theorem eighth_rpow_two_mul_decayExponent {θ : ℝ} (hθ1 : θ < 1) :
    (1 / 8 : ℝ) ^ (2 * decayExponent θ) = 1 - θ := by
  have hl : Real.log (1 / 8) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  rw [Real.rpow_def_of_pos (by norm_num), decayExponent]
  have e : Real.log (1 / 8) * (2 * (Real.log (1 - θ) / (2 * Real.log (1 / 8)))) =
      Real.log (1 - θ) := by
    calc Real.log (1 / 8) * (2 * (Real.log (1 - θ) / (2 * Real.log (1 / 8))))
        = Real.log (1 - θ) * ((2 * Real.log (1 / 8)) / (2 * Real.log (1 / 8))) := by ring
      _ = Real.log (1 - θ) := by rw [div_self (mul_ne_zero two_ne_zero hl), mul_one]
  rw [e, Real.exp_log (by linarith)]

/-! ## Elementary facts -/

private theorem euclideanNorm_sub_le_e36 (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have := PDE.vecEuclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

private theorem euclideanNorm_sub_comm_e36 (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) :=
  PDE.vecEuclideanNorm_sub_comm x y

private theorem continuous_euclideanNorm_e36 : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- Membership in the backward cylinder Q_R(x, t). -/
theorem mem_backwardCylinder_iff {x : Vec d} {t R : ℝ} {p : Vec d × ℝ} :
    p ∈ backwardCylinder x t R ↔
      euclideanNorm (p.1 - x) < R ∧ t - R ^ 2 < p.2 ∧ p.2 < t :=
  Iff.rfl

/-- The backward cylinder Q_R(x, t) is measurable. -/
theorem measurableSet_backwardCylinder_E3 (x : Vec d) (t R : ℝ) :
    MeasurableSet (backwardCylinder x t R) :=
  (measurableSet_lt (continuous_euclideanNorm_e36.comp
    (continuous_id.sub continuous_const)).measurable measurable_const).prod measurableSet_Ioo

/-- The parabolic distance is symmetric. -/
theorem parabolicDist_comm (z w : Vec d × ℝ) : parabolicDist z w = parabolicDist w z := by
  rw [parabolicDist, parabolicDist, euclideanNorm_sub_comm_e36, abs_sub_comm]

/-- The parabolic distance is nonnegative. -/
theorem parabolicDist_nonneg_e36 (z w : Vec d × ℝ) : 0 ≤ parabolicDist z w :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `((1/8)^a)^n = ((1/8)^n)^a`. -/
private theorem eighth_rpow_pow_comm (a : ℝ) (n : ℕ) :
    ((1 / 8 : ℝ) ^ a) ^ n = ((1 / 8 : ℝ) ^ n) ^ a := by
  rw [← Real.rpow_natCast ((1 / 8 : ℝ) ^ a) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8),
    ← Real.rpow_natCast (1 / 8 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8), mul_comm]

/-! ## Essential oscillations -/

/-- A cylinder `V` gives the bound of its essential oscillation for almost every pair of
`W × W` lying in `V × V`. -/
theorem ae_le_parEssOsc_of_mem {W V : Set (Vec d × ℝ)} (hV : MeasurableSet V)
    (u : Vec d × ℝ → ℝ) :
    ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)), p ∈ V ×ˢ V →
      ENNReal.ofReal |u p.1 - u p.2| ≤ parEssOsc V u := by
  have h1 : ∀ᵐ p ∂((volume.restrict V).prod (volume.restrict V)),
      ENNReal.ofReal |u p.1 - u p.2| ≤ parEssOsc V u := ENNReal.ae_le_essSup _
  have hle : (volume.restrict W).restrict V ≤ volume.restrict V := by
    rw [Measure.restrict_restrict hV]
    exact Measure.restrict_mono inter_subset_left le_rfl
  have hac : ((volume.restrict W).prod (volume.restrict W)).restrict (V ×ˢ V) ≪
      (volume.restrict V).prod (volume.restrict V) := by
    rw [← Measure.prod_restrict]
    exact (Measure.absolutelyContinuous_of_le hle).prod (Measure.absolutelyContinuous_of_le hle)
  exact (ae_restrict_iff' (hV.prod hV)).1 (hac.ae_le h1)

/-- The essential oscillation is monotone in the set. -/
theorem parEssOsc_mono {V V' : Set (Vec d × ℝ)} (hVV' : V ⊆ V') (u : Vec d × ℝ → ℝ) :
    parEssOsc V u ≤ parEssOsc V' u := by
  have hle : volume.restrict V ≤ volume.restrict V' := Measure.restrict_mono hVV' le_rfl
  have hac : (volume.restrict V).prod (volume.restrict V) ≪
      (volume.restrict V').prod (volume.restrict V') :=
    (Measure.absolutelyContinuous_of_le hle).prod (Measure.absolutelyContinuous_of_le hle)
  exact essSup_le_of_ae_le _ (hac.ae_le (ENNReal.ae_le_essSup _))

/-- `essOsc_V u ≤ 2 ‖u‖_{L^∞(V)}`. -/
theorem parEssOsc_le_two_mul (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) :
    parEssOsc V u ≤ 2 * essSupNorm V u := by
  set μ := volume.restrict V with hμ
  set M := essSupNorm V u with hM
  have hae : ∀ᵐ z ∂μ, ENNReal.ofReal |u z| ≤ M := ENNReal.ae_le_essSup _
  rw [ae_iff] at hae
  set N := {z | ¬ENNReal.ofReal |u z| ≤ M} with hN
  have h1 : ∀ᵐ p ∂(μ.prod μ), ENNReal.ofReal |u p.1| ≤ M := by
    rw [ae_iff]
    refine measure_mono_null (t := toMeasurable μ N ×ˢ univ) (fun p hp =>
      ⟨subset_toMeasurable μ N hp, mem_univ _⟩) ?_
    rw [Measure.prod_prod, measure_toMeasurable, hae, zero_mul]
  have h2 : ∀ᵐ p ∂(μ.prod μ), ENNReal.ofReal |u p.2| ≤ M := by
    rw [ae_iff]
    refine measure_mono_null (t := univ ×ˢ toMeasurable μ N) (fun p hp =>
      ⟨mem_univ _, subset_toMeasurable μ N hp⟩) ?_
    rw [Measure.prod_prod, measure_toMeasurable, hae, mul_zero]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h1, h2] with p a b
  calc ENNReal.ofReal |u p.1 - u p.2| ≤ ENNReal.ofReal (|u p.1| + |u p.2|) :=
        ENNReal.ofReal_le_ofReal (abs_sub _ _)
    _ = ENNReal.ofReal |u p.1| + ENNReal.ofReal |u p.2| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ M + M := add_le_add a b
    _ = 2 * M := (two_mul M).symm

/-! ## Cylinders around good centers -/

/-- A cylinder of radius `R ≤ r/4` around a center `z` with `|z_x - x₀| < 5r/4` and
`t₀ - r² < z_t ≤ t₀` lies in `Q_{3r/2}(x₀, t₀)`. -/
theorem backwardCylinder_subset_of_good {x₀ : Vec d} {t₀ r R : ℝ} (hR0 : 0 < R)
    (hR : R ≤ r / 4) {z : Vec d × ℝ} (hz1 : euclideanNorm (z.1 - x₀) < 5 * r / 4)
    (hz2 : t₀ - r ^ 2 < z.2) (hz3 : z.2 ≤ t₀) :
    backwardCylinder z.1 z.2 R ⊆ backwardCylinder x₀ t₀ (3 * r / 2) := by
  intro w hw
  rw [mem_backwardCylinder_iff] at hw ⊢
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hR2 : R ^ 2 ≤ r ^ 2 / 16 := by nlinarith
  refine ⟨?_, ?_, by linarith⟩
  · have := euclideanNorm_sub_le_e36 w.1 z.1 x₀
    linarith
  · nlinarith

/-- **The oscillation of `ψ` on a cylinder** `Q_R(z) ∩ Ω ⊆ V'`:
`osc_{Q_R(z) ∩ Ω} ψ ≤ [ψ]_{C^{0,β}_par(V')} (3R)^β` (two points of `Q_R(z)` are at parabolic
distance `< 3R`). -/
theorem parOsc_le_of_subset {Ω V' : Set (Vec d × ℝ)} {z : Vec d × ℝ} {R β : ℝ} (hR : 0 < R)
    (hβ : 0 < β) (hsub : backwardCylinder z.1 z.2 R ∩ Ω ⊆ V') (ψ : Vec d × ℝ → ℝ) :
    parOsc (backwardCylinder z.1 z.2 R ∩ Ω) ψ ≤
      parabolicHolderSeminorm β V' ψ * ENNReal.ofReal ((3 * R) ^ β) := by
  refine iSup₂_le fun w hw => iSup₂_le fun w' hw' => ?_
  obtain ⟨hw1, hw2, hw3⟩ := mem_backwardCylinder_iff.1 hw.1
  obtain ⟨hw1', hw2', hw3'⟩ := mem_backwardCylinder_iff.1 hw'.1
  set D := parabolicDist w w' with hD
  have hD0 : 0 ≤ D := parabolicDist_nonneg_e36 w w'
  have hDlt : D < 3 * R := by
    have h1 : euclideanNorm (w.1 - w'.1) < 2 * R := by
      have := euclideanNorm_sub_le_e36 w.1 z.1 w'.1
      rw [euclideanNorm_sub_comm_e36 z.1 w'.1] at this
      linarith
    have h2 : Real.sqrt |w.2 - w'.2| < R := by
      rw [Real.sqrt_lt' hR, abs_lt]
      constructor <;> nlinarith
    show euclideanNorm (w.1 - w'.1) + Real.sqrt |w.2 - w'.2| < 3 * R
    linarith
  rcases hD0.eq_or_lt with h0 | hpos
  · have ha : euclideanNorm (w.1 - w'.1) = 0 := by
      have := Real.sqrt_nonneg |w.2 - w'.2|
      have := Real.sqrt_nonneg (euclideanSq (w.1 - w'.1))
      have h0' : euclideanNorm (w.1 - w'.1) + Real.sqrt |w.2 - w'.2| = 0 := h0.symm
      have : 0 ≤ euclideanNorm (w.1 - w'.1) := Real.sqrt_nonneg _
      linarith
    have hb : Real.sqrt |w.2 - w'.2| = 0 := by
      have h0' : euclideanNorm (w.1 - w'.1) + Real.sqrt |w.2 - w'.2| = 0 := h0.symm
      linarith
    have he1 : w.1 = w'.1 := sub_eq_zero.1 (PDE.vecEuclideanNorm_eq_zero_iff.1 ha)
    have he2 : w.2 = w'.2 := by
      have := (Real.sqrt_eq_zero (abs_nonneg _)).1 hb
      linarith [abs_eq_zero.1 this]
    have hww : w = w' := Prod.ext he1 he2
    rw [hww, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hDβ : 0 < D ^ β := Real.rpow_pos_of_pos hpos β
  have hS : ENNReal.ofReal (|ψ w - ψ w'| / D ^ β) ≤ parabolicHolderSeminorm β V' ψ :=
    (le_iSup₂ (f := fun w' (_ : w' ∈ V') =>
        ENNReal.ofReal (|ψ w - ψ w'| / parabolicDist w w' ^ β)) w' (hsub hw')).trans
      (le_iSup₂ (f := fun w (_ : w ∈ V') => ⨆ w' ∈ V',
        ENNReal.ofReal (|ψ w - ψ w'| / parabolicDist w w' ^ β)) w (hsub hw))
  calc ENNReal.ofReal |ψ w - ψ w'| = ENNReal.ofReal (|ψ w - ψ w'| / D ^ β * D ^ β) := by
        rw [div_mul_cancel₀ _ hDβ.ne']
    _ = ENNReal.ofReal (|ψ w - ψ w'| / D ^ β) * ENNReal.ofReal (D ^ β) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ parabolicHolderSeminorm β V' ψ * ENNReal.ofReal ((3 * R) ^ β) :=
        mul_le_mul' hS (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hD0 hDlt.le hβ.le))

/-! ## The iteration -/

/-- **The iteration of the decay**: if `ω_{j+1} ≤ (1/8)^{2γ} ω_j + B ((1/8)^β)^j` with `γ > 0` and
`β ≤ 1`, then `ω_j ≤ ((1/8)^α)^j (ω_0 + c B)`, `α = γ ∧ β`, `c = 8/(1 - (1/8)^γ)`. -/
theorem le_of_decay_iterate {γ β : ℝ} (hγ : 0 < γ) (hβ1 : β ≤ 1)
    {ω : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hω : ∀ j, ω (j + 1) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ (2 * γ)) * ω j +
      B * ENNReal.ofReal (((1 / 8 : ℝ) ^ β) ^ j)) (j : ℕ) :
    ω j ≤ ENNReal.ofReal (((1 / 8 : ℝ) ^ min γ β) ^ j) *
      (ω 0 + ENNReal.ofReal (8 / (1 - (1 / 8 : ℝ) ^ γ)) * B) := by
  set α := min γ β with hα
  set g : ℝ := (1 / 8 : ℝ) ^ γ with hg
  set l : ℝ := (1 / 8 : ℝ) ^ (2 * γ) with hl
  set a : ℝ := (1 / 8 : ℝ) ^ α with ha
  set e : ℝ := (1 / 8 : ℝ) ^ β with he
  set c : ℝ := 8 / (1 - g) with hc
  have hg0 : 0 < g := Real.rpow_pos_of_pos (by norm_num) _
  have hg1 : g < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hl0 : 0 ≤ l := (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have he0 : 0 ≤ e := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hαγ : α ≤ γ := min_le_left _ _
  have hαβ : α ≤ β := min_le_right _ _
  have hga : g ≤ a := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hαγ
  have hla : l ≤ g * a := by
    rw [hl, show 2 * γ = γ + γ by ring, Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left hga hg0.le
  have hea : e ≤ a := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hαβ
  have ha8 : 1 / 8 ≤ a := by
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
      (hαβ.trans hβ1)
    rwa [Real.rpow_one] at this
  have hcg : g * c + 8 = c := by
    have h := div_mul_cancel₀ (8 : ℝ) (show 1 - g ≠ 0 by linarith)
    rw [← hc] at h
    linear_combination (-1 : ℝ) * h
  have hstep : ∀ j : ℕ, l * (c * a ^ j) + e ^ j ≤ c * a ^ (j + 1) := by
    intro j
    have h1 : l * (c * a ^ j) ≤ g * c * a ^ (j + 1) := by
      calc l * (c * a ^ j) ≤ (g * a) * (c * a ^ j) :=
            mul_le_mul_of_nonneg_right hla (by positivity)
        _ = g * c * a ^ (j + 1) := by rw [pow_succ]; ring
    have h2 : e ^ j ≤ 8 * a ^ (j + 1) := by
      refine (pow_le_pow_left₀ he0 hea j).trans ?_
      rw [pow_succ]
      nlinarith [mul_nonneg (pow_nonneg ha0.le j) (show (0 : ℝ) ≤ 8 * a - 1 by linarith)]
    calc l * (c * a ^ j) + e ^ j ≤ g * c * a ^ (j + 1) + 8 * a ^ (j + 1) := add_le_add h1 h2
      _ = (g * c + 8) * a ^ (j + 1) := by ring
      _ = c * a ^ (j + 1) := by rw [hcg]
  have claim : ∀ j : ℕ, ω j ≤ ENNReal.ofReal (l ^ j) * ω 0 + ENNReal.ofReal (c * a ^ j) * B := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, ENNReal.ofReal_one, one_mul]
      exact le_self_add
    | succ j ih =>
      calc ω (j + 1) ≤ ENNReal.ofReal l * ω j + B * ENNReal.ofReal (e ^ j) := hω j
        _ ≤ ENNReal.ofReal l * (ENNReal.ofReal (l ^ j) * ω 0 + ENNReal.ofReal (c * a ^ j) * B) +
              B * ENNReal.ofReal (e ^ j) := by gcongr
        _ = ENNReal.ofReal (l ^ (j + 1)) * ω 0 +
              ENNReal.ofReal (l * (c * a ^ j) + e ^ j) * B := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), pow_succ, mul_comm (l ^ j) l,
              ENNReal.ofReal_mul hl0, ENNReal.ofReal_mul hl0]
            ring
        _ ≤ ENNReal.ofReal (l ^ (j + 1)) * ω 0 + ENNReal.ofReal (c * a ^ (j + 1)) * B := by
            gcongr
            exact hstep j
  have hlj : l ^ j ≤ a ^ j :=
    pow_le_pow_left₀ hl0 (hla.trans (mul_le_of_le_one_left ha0.le hg1.le)) j
  calc ω j ≤ ENNReal.ofReal (l ^ j) * ω 0 + ENNReal.ofReal (c * a ^ j) * B := claim j
    _ ≤ ENNReal.ofReal (a ^ j) * ω 0 + ENNReal.ofReal (a ^ j) * (ENNReal.ofReal c * B) := by
        rw [mul_comm c, ENNReal.ofReal_mul (by positivity), mul_assoc]
        gcongr
    _ = _ := by ring

/-! ## A pair of points -/

/-- **The bound for one pair** `q_t ≤ p_t` of `Q_r(x₀, t₀)` from the cylinder bounds: with
`δ = |p - q|_par`, either `δ > r/8` (the bound `Osc₀` on `Q_{3r/2}`), or a cylinder of radius
`R = (r/4) 8^{-n} ∈ [2δ, 16δ)` centered at a point `z` of the dense set `D` just after `p`
contains `p` and `q`, where `|u(p) - u(q)| ≤ ((1/8)^α)^n K`. -/
theorem ofReal_rpow_mul_quotient_le {u : Vec d × ℝ → ℝ} {x₀ : Vec d} {t₀ r α : ℝ} (hr : 0 < r)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {D : Set (Vec d × ℝ)} (hD : Dense D) {Osc₀ K : ℝ≥0∞}
    {p q : Vec d × ℝ} (hp : p ∈ backwardCylinder x₀ t₀ r) (hq : q ∈ backwardCylinder x₀ t₀ r)
    (hqp : q.2 ≤ p.2) (hbig : ENNReal.ofReal |u p - u q| ≤ Osc₀)
    (hcell : ∀ z ∈ D, euclideanNorm (z.1 - x₀) < 5 * r / 4 → t₀ - r ^ 2 < z.2 → z.2 ≤ t₀ →
      ∀ j : ℕ, p ∈ backwardCylinder z.1 z.2 (r / 4 * (1 / 8) ^ j) →
        q ∈ backwardCylinder z.1 z.2 (r / 4 * (1 / 8) ^ j) →
        ENNReal.ofReal |u p - u q| ≤ ENNReal.ofReal (((1 / 8 : ℝ) ^ α) ^ j) * K) :
    ENNReal.ofReal (r ^ α) * ENNReal.ofReal (|u p - u q| / parabolicDist p q ^ α) ≤
      ENNReal.ofReal 64 * (Osc₀ + K) := by
  obtain ⟨hp1, hp2, hp3⟩ := mem_backwardCylinder_iff.1 hp
  obtain ⟨hq1, hq2, hq3⟩ := mem_backwardCylinder_iff.1 hq
  set δ := parabolicDist p q with hδ
  have hδ0 : 0 ≤ δ := parabolicDist_nonneg_e36 p q
  rcases hδ0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hα0.ne', div_zero, ENNReal.ofReal_zero, mul_zero]
    exact bot_le
  have hxy : euclideanNorm (p.1 - q.1) ≤ δ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hts : p.2 - q.2 ≤ δ ^ 2 := by
    have h1 : Real.sqrt |p.2 - q.2| ≤ δ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (abs_nonneg _)] at h2
    exact (le_abs_self _).trans h2
  have hRe : ENNReal.ofReal (r ^ α) * ENNReal.ofReal (|u p - u q| / δ ^ α) =
      ENNReal.ofReal ((r / δ) ^ α) * ENNReal.ofReal |u p - u q| := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.div_rpow hr.le hpos.le]
    congr 1
    ring
  rw [hRe]
  have h64 : (64 : ℝ) ^ α ≤ 64 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hα1
    rwa [Real.rpow_one] at this
  by_cases hbigδ : r / 8 < δ
  · have hrδ : (r / δ) ^ α ≤ 64 := by
      refine (Real.rpow_le_rpow (by positivity) (le_of_lt ?_) hα0.le).trans h64
      rw [div_lt_iff₀ hpos]
      linarith
    calc ENNReal.ofReal ((r / δ) ^ α) * ENNReal.ofReal |u p - u q| ≤ ENNReal.ofReal 64 * Osc₀ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hrδ) hbig
      _ ≤ ENNReal.ofReal 64 * (Osc₀ + K) := mul_le_mul' le_rfl le_self_add
  rw [not_lt] at hbigδ
  -- the scale
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := r / (8 * δ))
    (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num : (1 : ℝ) < 8)
  have h8n : (0 : ℝ) < 8 ^ n := by positivity
  set R := r / 4 * (1 / 8 : ℝ) ^ n with hR
  have hR' : R = r / 4 / 8 ^ n := by rw [hR, one_div_pow]; ring
  have hR1 : 2 * δ ≤ R := by
    rw [hR', le_div_iff₀ h8n]
    rw [le_div_iff₀ (by positivity)] at hn1
    linarith
  have hR2 : R < 16 * δ := by
    rw [hR', div_lt_iff₀ h8n]
    rw [div_lt_iff₀ (by positivity), pow_succ] at hn2
    linarith
  -- the center
  set O := {z : Vec d × ℝ | euclideanNorm (z.1 - p.1) < δ / 2 ∧ p.2 < z.2 ∧
    z.2 < min t₀ (p.2 + δ ^ 2 / 2)} with hO
  have hOopen : IsOpen O :=
    (isOpen_lt (continuous_euclideanNorm_e36.comp (continuous_fst.sub continuous_const))
      continuous_const).inter ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hmin : p.2 < min t₀ (p.2 + δ ^ 2 / 2) := lt_min hp3 (by nlinarith)
  have hOne : O.Nonempty := by
    refine ⟨(p.1, (p.2 + min t₀ (p.2 + δ ^ 2 / 2)) / 2), ?_, ?_, ?_⟩
    · show euclideanNorm (p.1 - p.1) < δ / 2
      have h0 : PDE.vecEuclideanNorm (0 : Vec d) = 0 := PDE.vecEuclideanNorm_eq_zero_iff.2 rfl
      rw [sub_self]
      exact h0.trans_lt (by linarith)
    · show p.2 < (p.2 + min t₀ (p.2 + δ ^ 2 / 2)) / 2
      linarith
    · show (p.2 + min t₀ (p.2 + δ ^ 2 / 2)) / 2 < min t₀ (p.2 + δ ^ 2 / 2)
      linarith
  obtain ⟨z, hzD, hz1, hz2, hz3⟩ := hD.exists_mem_open hOopen hOne
  have hz3a : z.2 < t₀ := hz3.trans_le (min_le_left _ _)
  have hz3b : z.2 < p.2 + δ ^ 2 / 2 := hz3.trans_le (min_le_right _ _)
  have hRsq : 4 * δ ^ 2 ≤ R ^ 2 := by nlinarith
  have hgood1 : euclideanNorm (z.1 - x₀) < 5 * r / 4 := by
    have := euclideanNorm_sub_le_e36 z.1 p.1 x₀
    linarith
  have hpz : p ∈ backwardCylinder z.1 z.2 R := by
    refine mem_backwardCylinder_iff.2 ⟨?_, by nlinarith, hz2⟩
    rw [euclideanNorm_sub_comm_e36]
    linarith
  have hqz : q ∈ backwardCylinder z.1 z.2 R := by
    refine mem_backwardCylinder_iff.2 ⟨?_, by nlinarith, by linarith⟩
    have h1 := euclideanNorm_sub_le_e36 q.1 p.1 z.1
    rw [euclideanNorm_sub_comm_e36 q.1 p.1, euclideanNorm_sub_comm_e36 p.1 z.1] at h1
    linarith
  have hu := hcell z hzD hgood1 (by linarith) hz3a.le n hpz hqz
  have hpow : (r / δ) ^ α * ((1 / 8 : ℝ) ^ α) ^ n ≤ 64 := by
    rw [eighth_rpow_pow_comm, one_div_pow, ← Real.mul_rpow (by positivity) (by positivity)]
    refine (Real.rpow_le_rpow (by positivity) (le_of_lt ?_) hα0.le).trans h64
    rw [show r / δ * (1 / 8 ^ n) = r / 8 ^ n / δ by ring, div_lt_iff₀ hpos]
    rw [hR'] at hR2
    have : r / 4 / 8 ^ n = r / 8 ^ n / 4 := by ring
    linarith
  calc ENNReal.ofReal ((r / δ) ^ α) * ENNReal.ofReal |u p - u q|
      ≤ ENNReal.ofReal ((r / δ) ^ α) * (ENNReal.ofReal (((1 / 8 : ℝ) ^ α) ^ n) * K) :=
        mul_le_mul' le_rfl hu
    _ = ENNReal.ofReal ((r / δ) ^ α * ((1 / 8 : ℝ) ^ α) ^ n) * K := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal 64 * K := mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl
    _ ≤ ENNReal.ofReal 64 * (Osc₀ + K) := mul_le_mul' le_rfl le_add_self

/-- The decay along the cylinders `Q_{(r/4) 8^{-j}}(z) ∩ Ω` of a good center `z`:
`essOsc (Q_{(r/4) 8^{-j}}(z) ∩ Ω) u ≤ ((1/8)^α)^j (Osc₀ + c [ψ]_β (3r/4)^β)`. -/
theorem parEssOsc_le_of_decay {θ β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {Ω : Set (Vec d × ℝ)} {u ψ : Vec d × ℝ → ℝ} {x₀ : Vec d} {t₀ r : ℝ}
    (hr : 0 < r)
    (hdec : ∀ z : Vec d × ℝ, z.2 ≤ t₀ → ∀ ρ ∈ Ioc (0 : ℝ) (r / 4),
      parEssOsc (backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω) u ≤
        ENNReal.ofReal (1 - θ) * parEssOsc (backwardCylinder z.1 z.2 ρ ∩ Ω) u +
          parOsc (backwardCylinder z.1 z.2 ρ ∩ Ω) ψ)
    {z : Vec d × ℝ} (hz1 : euclideanNorm (z.1 - x₀) < 5 * r / 4) (hz2 : t₀ - r ^ 2 < z.2)
    (hz3 : z.2 ≤ t₀) (j : ℕ) :
    parEssOsc (backwardCylinder z.1 z.2 (r / 4 * (1 / 8) ^ j) ∩ Ω) u ≤
      ENNReal.ofReal (((1 / 8 : ℝ) ^ min (decayExponent θ) β) ^ j) *
        (parEssOsc (backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω) u +
          ENNReal.ofReal (8 / (1 - (1 / 8 : ℝ) ^ decayExponent θ)) *
            (parabolicHolderSeminorm β (backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω) ψ *
              ENNReal.ofReal ((3 * (r / 4)) ^ β))) := by
  set W' := backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω with hW'
  set S := parabolicHolderSeminorm β W' ψ with hS
  have hrad : ∀ i : ℕ, 0 < r / 4 * (1 / 8 : ℝ) ^ i := fun i => by positivity
  have hrad' : ∀ i : ℕ, r / 4 * (1 / 8 : ℝ) ^ i ≤ r / 4 := fun i =>
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hsub : ∀ i : ℕ, backwardCylinder z.1 z.2 (r / 4 * (1 / 8) ^ i) ∩ Ω ⊆ W' := fun i =>
    inter_subset_inter_left Ω (backwardCylinder_subset_of_good (hrad i) (hrad' i) hz1 hz2 hz3)
  have hit := le_of_decay_iterate (decayExponent_pos hθ0 hθ1) hβ1
    (ω := fun i => parEssOsc (backwardCylinder z.1 z.2 (r / 4 * (1 / 8) ^ i) ∩ Ω) u)
    (B := S * ENNReal.ofReal ((3 * (r / 4)) ^ β)) (fun i => by
      have h1 := hdec z hz3 (r / 4 * (1 / 8) ^ i) ⟨hrad i, hrad' i⟩
      rw [show r / 4 * (1 / 8 : ℝ) ^ i / 8 = r / 4 * (1 / 8) ^ (i + 1) by rw [pow_succ]; ring]
        at h1
      rw [eighth_rpow_two_mul_decayExponent hθ1]
      refine h1.trans (add_le_add le_rfl ((parOsc_le_of_subset (hrad i) hβ0 (hsub i) ψ).trans
        (le_of_eq ?_)))
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show 3 * (r / 4 * (1 / 8 : ℝ) ^ i) = 3 * (r / 4) * (1 / 8) ^ i by ring,
        Real.mul_rpow (by positivity) (by positivity), eighth_rpow_pow_comm]) j
  refine hit.trans (mul_le_mul' le_rfl (add_le_add ?_ le_rfl))
  exact parEssOsc_mono (hsub 0) u

/-- **Parabolic Hölder continuity from oscillation decay** (Proposition E.3, card E3-6; library
FILL for the De Giorgi–Nash–Moser step of AKM.txt 30298-30300): for `θ ∈ (0, 1)` there is `C(θ)`
such that, for `β ∈ (0, 1]`, a measurable `Ω`, functions `u, ψ` and `r > 0`, the decay
`essOsc (Q_{ρ/8}(z) ∩ Ω) u ≤ (1 - θ) essOsc (Q_ρ(z) ∩ Ω) u + osc_{Q_ρ(z) ∩ Ω} ψ` for all `z`
with `z_t ≤ t₀` and `ρ ≤ r/4` gives, with `α = γ ∧ β`, `γ = decayExponent θ`,
`r^α [u]_{C^{0,α}_par(Q_r(x₀, t₀) ∩ Ω)}`
`≤ C (‖u‖_{L^∞(Q_{3r/2} ∩ Ω)} + r^β [ψ]_{C^{0,β}_par(Q_{3r/2} ∩ Ω)})`. -/
theorem essParabolicHolderSeminorm_le_of_decay {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (Vec d × ℝ), MeasurableSet Ω →
      ∀ (u ψ : Vec d × ℝ → ℝ) (x₀ : Vec d) (t₀ r : ℝ), 0 < r →
      (∀ z : Vec d × ℝ, z.2 ≤ t₀ → ∀ ρ ∈ Ioc (0 : ℝ) (r / 4),
        parEssOsc (backwardCylinder z.1 z.2 (ρ / 8) ∩ Ω) u ≤
          ENNReal.ofReal (1 - θ) * parEssOsc (backwardCylinder z.1 z.2 ρ ∩ Ω) u +
            parOsc (backwardCylinder z.1 z.2 ρ ∩ Ω) ψ) →
      ENNReal.ofReal (r ^ min (decayExponent θ) β) *
          essParabolicHolderSeminorm (min (decayExponent θ) β) (backwardCylinder x₀ t₀ r ∩ Ω) u ≤
        ENNReal.ofReal C * (essSupNorm (backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω) u +
          ENNReal.ofReal (r ^ β) *
            parabolicHolderSeminorm β (backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω) ψ) := by
  have hγ := decayExponent_pos hθ0 hθ1
  set γ := decayExponent θ with hγdef
  set c : ℝ := 8 / (1 - (1 / 8 : ℝ) ^ γ) with hc
  have hg1 : (1 / 8 : ℝ) ^ γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  refine ⟨64 * (4 + c), by positivity, fun β hβ Ω hΩ u ψ x₀ t₀ r hr hdec => ?_⟩
  set α := min γ β with hα
  have hα0 : 0 < α := lt_min hγ hβ.1
  have hα1 : α ≤ 1 := (min_le_right _ _).trans hβ.2
  set W := backwardCylinder x₀ t₀ r ∩ Ω with hW
  set W' := backwardCylinder x₀ t₀ (3 * r / 2) ∩ Ω with hW'
  have hWm : MeasurableSet W := (measurableSet_backwardCylinder_E3 _ _ _).inter hΩ
  have hW'm : MeasurableSet W' := (measurableSet_backwardCylinder_E3 _ _ _).inter hΩ
  have hWW' : W ⊆ W' := by
    refine inter_subset_inter_left Ω fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := mem_backwardCylinder_iff.1 hw
    exact mem_backwardCylinder_iff.2 ⟨by linarith, by nlinarith, h3⟩
  set M := essSupNorm W' u with hM
  set S := parabolicHolderSeminorm β W' ψ with hS
  set Osc₀ := parEssOsc W' u with hOsc
  set B := S * ENNReal.ofReal ((3 * (r / 4)) ^ β) with hB
  set K := Osc₀ + ENNReal.ofReal c * B with hK
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Vec d × ℝ)
  have : Countable D := hDc.to_subtype
  set cell : D → ℕ → Set (Vec d × ℝ) := fun z j =>
    backwardCylinder (z : Vec d × ℝ).1 (z : Vec d × ℝ).2 (r / 4 * (1 / 8) ^ j) ∩ Ω with hcell
  have hgood : ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)),
      (p.1 ∈ W ∧ p.2 ∈ W) ∧ (p ∈ W' ×ˢ W' → ENNReal.ofReal |u p.1 - u p.2| ≤ Osc₀) ∧
      ∀ z : D, ∀ j : ℕ, p ∈ cell z j ×ˢ cell z j →
        ENNReal.ofReal |u p.1 - u p.2| ≤ parEssOsc (cell z j) u := by
    have hmem : ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)), p.1 ∈ W ∧ p.2 ∈ W := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (hWm.prod hWm)
    have hcells : ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)),
        ∀ z : D, ∀ j : ℕ, p ∈ cell z j ×ˢ cell z j →
          ENNReal.ofReal |u p.1 - u p.2| ≤ parEssOsc (cell z j) u :=
      ae_all_iff.2 fun z => ae_all_iff.2 fun j =>
        ae_le_parEssOsc_of_mem ((measurableSet_backwardCylinder_E3 _ _ _).inter hΩ) u
    filter_upwards [hmem, ae_le_parEssOsc_of_mem (W := W) hW'm u, hcells] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the pointwise bound for an ordered pair
  have key : ∀ p q : Vec d × ℝ, p ∈ W → q ∈ W → q.2 ≤ p.2 →
      ENNReal.ofReal |u p - u q| ≤ Osc₀ →
      (∀ z : D, ∀ j : ℕ, p ∈ cell z j → q ∈ cell z j →
        ENNReal.ofReal |u p - u q| ≤ parEssOsc (cell z j) u) →
      ENNReal.ofReal (r ^ α) * ENNReal.ofReal (|u p - u q| / parabolicDist p q ^ α) ≤
        ENNReal.ofReal 64 * (Osc₀ + K) := by
    intro p q hp hq hqp hbig hc'
    refine ofReal_rpow_mul_quotient_le hr hα0 hα1 hDd hp.1 hq.1 hqp hbig ?_
    intro z hzD hz1 hz2 hz3 j hpz hqz
    exact (hc' ⟨z, hzD⟩ j ⟨hpz, hp.2⟩ ⟨hqz, hq.2⟩).trans
      (parEssOsc_le_of_decay hθ0 hθ1 hβ.1 hβ.2 hr hdec hz1 hz2 hz3 j)
  have hfin : ENNReal.ofReal 64 * (Osc₀ + K) ≤
      ENNReal.ofReal (64 * (4 + c)) * (M + ENNReal.ofReal (r ^ β) * S) := by
    have hO : Osc₀ ≤ 2 * M := parEssOsc_le_two_mul W' u
    have hBr : B ≤ ENNReal.ofReal (r ^ β) * S := by
      rw [hB, mul_comm S]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity) (by linarith) hβ.1.le)) le_rfl
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) hc0,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    set X := ENNReal.ofReal (r ^ β) * S with hX
    calc (64 : ℝ≥0∞) * (Osc₀ + K) = 64 * (Osc₀ + (Osc₀ + ENNReal.ofReal c * B)) := rfl
      _ ≤ 64 * (2 * M + (2 * M + ENNReal.ofReal c * X)) := by gcongr
      _ = 64 * (4 * M + ENNReal.ofReal c * X) := by ring
      _ ≤ 64 * ((4 * M + ENNReal.ofReal c * X) + (4 * X + ENNReal.ofReal c * M)) :=
          mul_le_mul' le_rfl le_self_add
      _ = 64 * (4 + ENNReal.ofReal c) * (M + X) := by ring
  rw [essParabolicHolderSeminorm, ← ENNReal.essSup_const_mul]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hgood] with pr hpr
  obtain ⟨⟨hp, hq⟩, hbig, hcells⟩ := hpr
  refine le_trans ?_ hfin
  rcases le_total pr.2.2 pr.1.2 with hle | hle
  · exact key pr.1 pr.2 hp hq hle (hbig ⟨hWW' hp, hWW' hq⟩)
      fun z j hpz hqz => hcells z j ⟨hpz, hqz⟩
  · have h := key pr.2 pr.1 hq hp hle
      (by rw [abs_sub_comm]; exact hbig ⟨hWW' hp, hWW' hq⟩)
      (fun z j hqz hpz => by rw [abs_sub_comm]; exact hcells z j ⟨hpz, hqz⟩)
    rwa [abs_sub_comm, parabolicDist_comm] at h

end QSH
