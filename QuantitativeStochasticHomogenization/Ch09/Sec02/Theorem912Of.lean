import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma917Of
import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch09.Sec02.MeasurableCorrectors

/-!
# Theorem 9.12 from the induction step (9.73): the end of the printed proof

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 9.12, AKM.txt 24197-24204:

"According to the Nash–Aronson estimate, for each fixed T ⩾ 1, there exists C(T, σ, α, d, Λ) < ∞
such that S(T, C, σ, α) is valid. We therefore deduce by induction that, for some constant
C(σ, α, d, Λ) < ∞, the statement S(T, C, σ, α) holds for every T < ∞. That is, S(∞, C, σ, α) is
valid. Finally, we obtain the desired bound (9.51) on P − P̄ from (9.62), the triangle inequality,
the estimates (9.66) and (9.71) and the validity of S(∞, C, σ, α)."

`theorem_9_12_of_correctors`: the inputs (9.73) (`induction_9_73_statement`), Lemma 9.15
(`lemma_9_15_statement`, which is (9.71)), (9.66), (9.70), the Nash–Aronson estimate (E.7)
(`propositionE1_statement`) and the uniqueness of the parabolic Green function give the bound (9.51)
for every law and every family of first-order correctors `φ_{e_k}` with measurable potentials.
`theorem_9_12_of`: with correctors from `measurableCorrectors_statement` (batch b19), Theorem 9.12.
Printed step proved; inputs open. The uniqueness and b19 are discharged in `theorem_9_12_of_inputs`
(`MeasurableCorrectorsProof.lean`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Theorem912

/-- `log^{1/2} 2 ⩽ dimLog d (1 + t)` for `t ⩾ 1`. -/
theorem log_two_rpow_le_dimLog {t : ℝ} (ht : 1 ≤ t) :
    Real.log 2 ^ (1 / 2 : ℝ) ≤ dimLog d (1 + t) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  unfold dimLog
  split_ifs
  · exact Real.rpow_le_one hl.le hl1.le (by norm_num)
  · exact Real.rpow_le_rpow hl.le (Real.log_le_log (by norm_num) (by linarith)) (by norm_num)

theorem log_two_rpow_pos : 0 < Real.log 2 ^ (1 / 2 : ℝ) :=
  Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _

/-- A random variable below a positive constant plus `O_σ(θ)` is
`O_σ(2·2^{1/σ}(c/log^{1/σ} 2 + θ))`. -/
theorem aeOsBound_of_le_const_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {σ θ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hY : AEOsBound P Y σ θ) (hX : AEMeasurable X P) (hle : ∀ᵐ ω ∂P, X ω ≤ c + Y ω) :
    AEOsBound P X σ (2 * 2 ^ σ⁻¹ * (c / Real.log 2 ^ σ⁻¹ + θ)) := by
  have hc' : AEOsBound P (fun _ => c) σ (c / Real.log 2 ^ σ⁻¹) :=
    (osBound_of_le_const measurable_const hσ hc
      (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
      (Eventually.of_forall fun _ => rfl)
  exact (hc'.add_le_sum hY).of_le_ae hX hle

/-- The pointwise bound of the base case: for `1 ⩽ t ⩽ T₀`,
`|P − K| ⩽ |P| + |Q| + |K − Q|`, and the first two are at most
`c t^{−d/2} e ⩽ c T₀^{1/2} t^{−1/2−d/2} e`. -/
theorem abs_sub_le_base {g k q cE c70 T0 t L e : ℝ} (ht : 1 ≤ t) (htT : t ≤ T0)
    (hL : Real.log 2 ^ (1 / 2 : ℝ) ≤ L) (he : 0 ≤ e)
    (hg : |g| ≤ cE * t ^ (-(d : ℝ) / 2) * e) (hq : |q| ≤ c70 * t ^ (-(d : ℝ) / 2) * e) :
    |g - k| ≤ ((|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) + 1) * L *
        t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * e + |k - q| := by
  have ht0 : 0 < t := by linarith
  have hl0 := log_two_rpow_pos
  have hL0 : 0 < L := hl0.trans_le hL
  have key : |g - k| ≤ |g| + |q| + |k - q| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self g, neg_abs_le g, le_abs_self q, neg_abs_le q,
      le_abs_self (k - q), neg_abs_le (k - q)]
  have htd : 0 < t ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have htq : 0 < t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hsplit : t ^ (-(d : ℝ) / 2) = t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have hT : t ^ (1 / 2 : ℝ) ≤ T0 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht0.le htT (by norm_num)
  have hA0 : 0 ≤ |cE| + |c70| := by positivity
  have hgq : |g| + |q| ≤ (|cE| + |c70|) * t ^ (-(d : ℝ) / 2) * e := by
    have h1 : cE * t ^ (-(d : ℝ) / 2) * e ≤ |cE| * t ^ (-(d : ℝ) / 2) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) htd.le) he
    have h2 : c70 * t ^ (-(d : ℝ) / 2) * e ≤ |c70| * t ^ (-(d : ℝ) / 2) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) htd.le) he
    have h3 : (|cE| + |c70|) * t ^ (-(d : ℝ) / 2) * e =
        |cE| * t ^ (-(d : ℝ) / 2) * e + |c70| * t ^ (-(d : ℝ) / 2) * e := by ring
    linarith
  have hB0 : 0 ≤ (|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) :=
    mul_nonneg hA0 (Real.rpow_nonneg (by linarith) _)
  have hk : (|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) ≤
      ((|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) + 1) * L := by
    have h : (|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) ≤
        (|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl0]
      exact mul_le_mul_of_nonneg_left hL hB0
    nlinarith
  have hte : 0 ≤ t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * e := mul_nonneg htq.le he
  calc |g - k| ≤ |g| + |q| + |k - q| := key
    _ ≤ (|cE| + |c70|) * t ^ (-(d : ℝ) / 2) * e + |k - q| := by linarith
    _ = (|cE| + |c70|) * t ^ (1 / 2 : ℝ) * (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * e) + |k - q| := by
        rw [hsplit]; ring
    _ ≤ (|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) * (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * e) +
        |k - q| := by
        gcongr
    _ ≤ ((|cE| + |c70|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) + 1) * L *
        (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * e) + |k - q| := by
        gcongr
    _ = _ := by ring

/-- **The base case of the induction** (AKM.txt 24197-24199): for `T₀ ⩾ 1`, `S(T₀, C, σ, α)` holds
for every `C` above a constant built from the constants of (E.7), (9.70) and Lemma 9.15 and `T₀`.
FILL: the book cites only the Nash–Aronson estimate (E.7), for `P`; `K = Q + ∑ₖ(φ_{e_k} −
(φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}Q` is bounded by (9.70) for `Q` and by Lemma 9.15 for `K − Q`. -/
theorem greenExpansionBound_base {Λ σ α C₁₅ C₇₀ CE T0 C : ℝ} (hσ : 0 < σ) (hT0 : 1 ≤ T0)
    {P : Measure (CoefficientField d Λ)} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {φ : (k : Fin d) → Corrector P (unitVector k)} (hdata : IsGreenFunctionData P G DxG DyG)
    (hφ : ∀ k : Fin d, Measurable
      (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2))
    (h915 : ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t →
      AEOsBound P (fun a =>
          |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
            firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
        (C₁₅ * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * t))))
    (hG : ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      |G a t x y| ≤ CE * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))
    (hQ : ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      |firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y| ≤
        C₇₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))
    (hC : 2 * 2 ^ σ⁻¹ * (((|CE| + |C₇₀|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) + 1) /
      Real.log 2 ^ σ⁻¹ + |C₁₅|) ≤ C) :
    greenExpansionBound P G φ (ENNReal.ofReal T0) C σ α := by
  have : IsProbabilityMeasure P := hdata.law.1
  intro t ht htT x y
  have htT' : t ≤ T0 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 htT
  have ht0 : 0 < t := by linarith
  have hL := log_two_rpow_le_dimLog (d := d) ht
  have hL0 : 0 < dimLog d (1 + t) := log_two_rpow_pos.trans_le hL
  have he := Real.exp_pos (-α * euclideanSq (x - y) / (4 * t))
  have htq : 0 < t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  set cD := (|CE| + |C₇₀|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) + 1 with hcD
  have hcD0 : 0 < cD := by
    have : 0 ≤ (|CE| + |C₇₀|) * T0 ^ (1 / 2 : ℝ) / Real.log 2 ^ (1 / 2 : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        log_two_rpow_pos.le
    rw [hcD]; linarith
  obtain ⟨hGm, -, hKm⟩ :=
    Lemma917.measurable_green_Q_K (homogenizedMatrix P) hdata.family.measurable_green hφ t y
  have hXm : Measurable (fun a => |G a t x y -
      twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y|) :=
    ((hGm.sub hKm).comp (measurable_id.prodMk measurable_const)).abs
  have hle : ∀ᵐ a ∂P, |G a t x y -
      twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y| ≤
      cD * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * t)) +
        |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
          firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y| :=
    Eventually.of_forall fun a =>
      abs_sub_le_base ht htT' hL he.le (hG a t ht0 x y) (hQ a t ht0 x y)
  have h := aeOsBound_of_le_const_add hσ (by positivity) (h915 x y t ht) hXm.aemeasurable hle
  refine h.mono_scale ?_
  have hW : 0 ≤ dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by positivity
  have hcS : 0 < 2 * (2 : ℝ) ^ σ⁻¹ := by positivity
  have hcoef : 2 * (2 : ℝ) ^ σ⁻¹ * (cD / Real.log 2 ^ σ⁻¹ + C₁₅) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₁₅]) hcS.le) hC
  calc 2 * 2 ^ σ⁻¹ * (cD * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * t)) / Real.log 2 ^ σ⁻¹ +
        C₁₅ * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * t)))
      = 2 * 2 ^ σ⁻¹ * (cD / Real.log 2 ^ σ⁻¹ + C₁₅) * (dimLog d (1 + t) *
          t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
        ring
    _ ≤ C * (dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * t))) := mul_le_mul_of_nonneg_right hcoef hW
    _ = _ := by ring

/-- **The induction** (AKM.txt 24199-24201): from `S(T₀, C, σ, α)` with `T₀, C ⩾ C₀` and the
induction step (9.73), `S(2ⁿT₀, C, σ, α)` for every `n`, hence `S(∞, C, σ, α)`: the bound at every
`t ⩾ 1`. -/
theorem greenExpansionBound_all {Λ σ α C₀ T0 C : ℝ} {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {φ : (k : Fin d) → Corrector P (unitVector k)} (hT0 : 1 ≤ T0) (hC₀T : C₀ ≤ T0)
    (hstep : ∀ T : ℝ, C₀ ≤ T → greenExpansionBound P G φ (ENNReal.ofReal T) C σ α →
      greenExpansionBound P G φ (ENNReal.ofReal (2 * T)) C σ α)
    (hbase : greenExpansionBound P G φ (ENNReal.ofReal T0) C σ α) :
    greenExpansionBound P G φ ⊤ C σ α := by
  have hall : ∀ n : ℕ, greenExpansionBound P G φ (ENNReal.ofReal (2 ^ n * T0)) C σ α := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, one_mul] using hbase
    | succ n ih =>
      have hT : C₀ ≤ 2 ^ n * T0 :=
        hC₀T.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
      have h := hstep _ hT ih
      rwa [show 2 * (2 ^ n * T0) = 2 ^ (n + 1) * T0 by ring] at h
  intro t ht _ x y
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  have htn : t ≤ 2 ^ n * T0 := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  exact hall n t ht (ENNReal.ofReal_le_ofReal htn) x y

end Theorem912

open Theorem912 in
/-- **Theorem 9.12 for every family of correctors with measurable potentials**, from (9.73),
Lemma 9.15, (9.66), (9.70), Proposition E.1 (E.7) and the uniqueness of the parabolic Green
function (AKM.txt 24197-24204): printed step proved; inputs open. The base case (Nash–Aronson,
`greenExpansionBound_base`), the induction (`greenExpansionBound_all`), and (9.62) with the triangle
inequality, (9.66) and (9.71). The correctors `φ_{e_k}` are a parameter here: the statement of
Theorem 9.12 has none, and the existence of correctors with jointly measurable potentials is not in
the library. -/
theorem theorem_9_12_of_correctors (h973 : induction_9_73_statement)
    (h915 : lemma_9_15_statement) (h966 : estimate_9_66_statement)
    (h970 : estimate_9_70_statement) (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
      propositionE1_statement d Λ)
    (huniq : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → parabolicGreenFunction_unique_statement d Λ) :
    ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
      ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
        (φ : (k : Fin d) → Corrector P (unitVector k)),
        IsGreenFunctionData P G DxG DyG →
        (∀ k : Fin d, Measurable
          (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
        (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
        ∀ t : ℝ, 1 ≤ t → ∀ x y : Vec d,
          AEOsBound P (fun a => |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)|)
            σ (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
  intro d hd Λ hΛ σ hσ α hα
  obtain ⟨C₀, h973'⟩ := h973 d hd Λ hΛ σ hσ α hα
  obtain ⟨C₁₅, h915'⟩ := h915 d hd Λ hΛ σ hσ α hα
  obtain ⟨C₆₆, h966'⟩ := h966 d hd Λ hΛ σ hσ α hα
  obtain ⟨C₇₀, h970'⟩ := h970 d hd Λ hΛ α hα
  obtain ⟨CE, hCE⟩ := hE1 d hd Λ hΛ
  have hσ0 : 0 < σ := hσ.1
  set T0 : ℝ := max C₀ 1 with hT0
  set Cb : ℝ := 2 * 2 ^ σ⁻¹ * (((|CE α| + |C₇₀|) * T0 ^ (1 / 2 : ℝ) /
      Real.log 2 ^ (1 / 2 : ℝ) + 1) / Real.log 2 ^ σ⁻¹ + |C₁₅|) with hCb
  set C : ℝ := max C₀ Cb with hC
  refine ⟨2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C + |C₁₅|) + |C₆₆|), ?_⟩
  intro P G DxG DyG φ hdata hφ hcont t ht x y
  have : IsProbabilityMeasure P := hdata.law.1
  have ht0 : 0 < t := by linarith
  -- the Nash–Aronson estimate (E.7) for `G a`, by uniqueness
  have hG : ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      |G a t x y| ≤ CE α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
    intro a t ht x y
    obtain ⟨Pa, DxPa, DyPa, hPa, ⟨_, _, hb⟩, _⟩ := hCE a
    rw [huniq d hd Λ hΛ a (G a) Pa (DxG a) (DyG a) DxPa DyPa (hdata.family.green a) hPa t ht x y]
    exact (hb α hα t ht x y).1
  -- (9.70) for `Q`
  have hQ : ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      |firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y| ≤
        C₇₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
    intro a t ht x y
    refine le_trans (le_add_of_nonneg_left ?_) (h970' P G DxG DyG hdata a t ht x y)
    exact add_nonneg (add_nonneg (mul_nonneg ht.le (abs_nonneg _))
      (mul_nonneg ht.le (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- `S(T₀, C)`, then `S(∞, C)`
  have hbase : greenExpansionBound P G φ (ENNReal.ofReal T0) C σ α :=
    greenExpansionBound_base hσ0 (le_max_right _ _) hdata hφ (h915' P G DxG DyG φ hdata hφ hcont)
      hG hQ (le_max_right _ _)
  have hS := greenExpansionBound_all (le_max_right _ _) (le_max_left _ _)
    (fun T hT hST => h973' P G DxG DyG φ hdata hφ hcont T C hT (le_max_left _ _) hST) hbase
  -- (9.62) and the triangle inequality
  have h1 := (hS t ht le_top x y).add_le_sum (h915' P G DxG DyG φ hdata hφ hcont x y t ht)
  have h2 := h1.add_le_sum (h966' P G DxG DyG hdata t ht0 x y)
  have hm : Measurable
      (fun a => |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)|) :=
    ((hdata.family.measurable_green.comp
      (measurable_id.prodMk (measurable_const (a := (t, x, y))))).sub_const _).abs
  refine (h2.of_le_ae hm.aemeasurable (Eventually.of_forall fun a => ?_)).mono_scale ?_
  · set g := G a t x y
    set k := twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y
    set q := firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y
    set p := homogenizedHeatKernel (homogenizedMatrix P) t (x - y)
    show |g - p| ≤ |g - k| + |k - q| + |p - q|
    rw [abs_le]
    constructor <;> linarith [le_abs_self (g - k), neg_abs_le (g - k), le_abs_self (k - q),
      neg_abs_le (k - q), le_abs_self (p - q), neg_abs_le (p - q)]
  · have hL0 : 0 < dimLog d (1 + t) := log_two_rpow_pos.trans_le (log_two_rpow_le_dimLog ht)
    have hW : 0 ≤ dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by positivity
    have hcS : 0 < 2 * (2 : ℝ) ^ σ⁻¹ := by positivity
    have hcoef : 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C + C₁₅) + C₆₆) ≤
        2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C + |C₁₅|) + |C₆₆|) := by
      have h1 : 2 * 2 ^ σ⁻¹ * (C + C₁₅) ≤ 2 * 2 ^ σ⁻¹ * (C + |C₁₅|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₁₅]) hcS.le
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₆₆]) hcS.le
    calc 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t)) +
          C₁₅ * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) +
          C₆₆ * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t)))
        = 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C + C₁₅) + C₆₆) * (dimLog d (1 + t) *
            t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
          ring
      _ ≤ _ * (dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := mul_le_mul_of_nonneg_right hcoef hW
      _ = _ := by ring

/-- **Theorem 9.12** (AKM.txt 22920-22936; proof AKM.txt 24197-24204): printed step proved; inputs
open: (9.73), Lemma 9.15, (9.66), (9.70), Proposition E.1, the uniqueness of the parabolic Green
function, and the correctors with jointly measurable potentials of batch b19, which supply the
`φ_{e_k}` of `S(T, C, σ, α)` and (9.59) (`theorem_9_12_of_correctors`). The uniqueness
(`parabolicGreenFunction_unique`) and b19 (`measurableCorrectors`) are discharged in
`theorem_9_12_of_inputs` (`MeasurableCorrectorsProof.lean`). -/
theorem theorem_9_12_of (h973 : induction_9_73_statement)
    (h915 : lemma_9_15_statement) (h966 : estimate_9_66_statement)
    (h970 : estimate_9_70_statement) (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
      propositionE1_statement d Λ)
    (huniq : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → parabolicGreenFunction_unique_statement d Λ)
    (hcorr : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → measurableCorrectors_statement d Λ) :
    theorem_9_12_statement := by
  intro d hd Λ hΛ σ hσ α hα
  obtain ⟨C, hC⟩ := theorem_9_12_of_correctors h973 h915 h966 h970 hE1 huniq d hd Λ hΛ σ hσ α hα
  refine ⟨C, fun P G DxG DyG hdata t ht x y => ?_⟩
  obtain ⟨φ, hφ⟩ := hcorr d hd Λ hΛ P hdata.law
  exact hC P G DxG DyG φ hdata (fun k => (hφ k).1) (fun k => (hφ k).2) t ht x y

end QSH
