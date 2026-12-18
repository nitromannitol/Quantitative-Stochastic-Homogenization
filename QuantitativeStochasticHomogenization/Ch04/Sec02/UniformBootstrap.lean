import QuantitativeStochasticHomogenization.Ch04.Sec02AdditiveStructureOfJ1
import Mathlib.Analysis.MeanInequalities

/-!
# The bootstrap of Theorem 4.6 with constants chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.2, proof of Theorem 4.6. The constants of Theorem 4.6 depend only on `s`, `d` and `Λ`.
In the proof this is the statement that the implications of Propositions 4.10, 4.11 and 4.12 hold
with an output constant that depends on the input constant and the exponents, but not on the law.

Defined here: Definitions 4.7–4.9 with the numerical witness exposed (`AddEstimateAt`,
`FlucEstimateAt`, `LocFieldEstimateAt`), so that `FlucEstimate P J s α ↔ ∃ C > 0,
FlucEstimateAt P J s α C`, and similarly for the other two.

Proved here:
* `OsBound.mono_exponent_sharp`: `X ≤ O_u(θ)` implies `X ≤ O_s((log 2)^{1/u - 1/s} θ)` for
  `0 < s ≤ u`, by the weighted arithmetic–geometric mean inequality and the convexity of the
  exponential;
* `fluctuation_endpoint_of_steps`: a fixed positive increment reaches an endpoint in finitely
  many steps;
* following the printed proof, for a family of laws and fields with the implications of
  Propositions 4.10, 4.11 and 4.12 with output constants chosen before the member of the family,
  at a fixed exponent `u ∈ (1, 2)`: Step 1 (`uniform_flucEstimate_step`), Step 2
  (`uniform_flucEstimate_lt_half_dim`, (4.30)) and Step 3 (`uniform_flucEstimate_half_dim`, (4.31),
  with the corrected `α` and `δ` of erratum E-4.6-S3).
-/

open MeasureTheory

noncomputable section

namespace QSH

/-! ## The scale multiplier when lowering the stochastic exponent -/

/-- **`O_u(θ) ⊂ O_s((log 2)^{1/u - 1/s} θ)` for `0 < s ≤ u`.** The multiplier is attained by a
constant random variable. -/
theorem OsBound.mono_exponent_sharp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {u s θ : ℝ} (hX : OsBound P X u θ)
    (hs : 0 < s) (hsu : s ≤ u) :
    OsBound P X s ((Real.log 2) ^ (u⁻¹ - s⁻¹) * θ) := by
  obtain ⟨hm, hu, hθ, hfi, hE⟩ := osBound_iff_ogammaLE.mp hX
  let t := s / u
  let k := (Real.log 2) ^ (u⁻¹ - s⁻¹)
  have ht : 0 ≤ t := (div_pos hs hu).le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hu).mpr hsu)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk : 0 < k := Real.rpow_pos_of_pos hl _
  have hkt : (k⁻¹) ^ s = (Real.log 2) ^ (1 - t) := by
    dsimp [k, t]
    rw [← Real.rpow_neg hl.le, ← Real.rpow_mul hl.le]
    congr 1
    field_simp
    ring
  let f (ω : Ω) := Real.exp ((θ⁻¹ * max (X ω) 0) ^ u)
  let g (ω : Ω) := Real.exp (((k * θ)⁻¹ * max (X ω) 0) ^ s)
  have hpt (ω : Ω) : g ω ≤ (1 - t) * 2 + t * f ω := by
    let y := θ⁻¹ * max (X ω) 0
    have hy : 0 ≤ y := mul_nonneg (inv_nonneg.mpr hθ.le) (le_max_right _ _)
    have hpow : (((k * θ)⁻¹ * max (X ω) 0) ^ s) =
        (Real.log 2) ^ (1 - t) * (y ^ u) ^ t := by
      rw [mul_inv, mul_assoc, Real.mul_rpow (inv_nonneg.mpr hk.le) hy, hkt,
        ← Real.rpow_mul hy, show u * t = s by dsimp [t]; field_simp]
    have harith := Real.geom_mean_le_arith_mean2_weighted ht' ht hl.le
      (Real.rpow_nonneg hy u) (by ring)
    have hexp : Real.exp ((1 - t) * Real.log 2 + t * y ^ u) ≤
        (1 - t) * Real.exp (Real.log 2) + t * Real.exp (y ^ u) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht' ht (by ring)
    dsimp only [g]
    rw [hpow]
    exact (Real.exp_le_exp.mpr harith).trans (by simpa only [Real.exp_log two_pos] using hexp)
  have hI : Integrable (fun ω => (1 - t) * 2 + t * f ω) P :=
    (integrable_const _).add (hfi.const_mul t)
  have hg : Integrable g P := hI.mono' (measurable_osIntegrand hm s _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpt ω)
  refine osBound_iff_ogammaLE.mpr ⟨hm, hs, mul_pos hk hθ, hg, ?_⟩
  calc ∫ ω, g ω ∂P ≤ ∫ ω, ((1 - t) * 2 + t * f ω) ∂P := integral_mono hg hI hpt
    _ = (1 - t) * 2 + t * ∫ ω, f ω ∂P := by
      rw [integral_add (integrable_const _) (hfi.const_mul t), integral_const_mul t f]
      simp
    _ ≤ (1 - t) * 2 + t * 2 := add_le_add_right (mul_le_mul_of_nonneg_left hE ht) _
    _ = 2 := by ring

/-! ## Definitions 4.7–4.9 with the numerical witness -/

section Witnesses

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **`Fluc(s, α)` with constant `C`**, Definition 4.8. -/
def FlucEstimateAt (P : Measure Ω) (J : Ω → Vec d → ℝ → Vec d → Vec d → ℝ) (s α C : ℝ) :
    Prop :=
  ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
    euclideanNorm p < 1 → euclideanNorm q < 1 →
    Integrable (fun a => J a z r p q) P ∧
    OsBound P (fun a => |J a z r p q - ∫ a', J a' z r p q ∂P|) s (C * r ^ (-α))

/-- **`Add(s, α)` with constant `C`**, Definition 4.7. -/
def AddEstimateAt (P : Measure Ω) (J : Ω → Vec d → ℝ → Vec d → Vec d → ℝ) (s α C : ℝ) :
    Prop :=
  ∀ (z : Vec d) (r R : ℝ), 1 ≤ r → r < R → ∀ p q : Vec d,
    euclideanNorm p < 1 → euclideanNorm q < 1 →
    (∀ᵐ a ∂P, Integrable fun x => heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x * J a x r p q) ∧
    OsBound P (fun a => |J a z R p q -
      ∫ x, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x * J a x r p q|) s (C * r ^ (-α))

/-- **`Loc(s, δ, α)` by a measurable field with constant `C`**, Definition 4.9 in the form
`LocFieldEstimate`. -/
def LocFieldEstimateAt (P : Measure Ω) (F : Set (Vec d) → MeasurableSpace Ω)
    (J : Ω → Vec d → ℝ → Vec d → Vec d → ℝ) (s δ α C : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
    ∃ Jδ : Ω → Vec d → ℝ,
      (∀ U : Set (Vec d), MeasurableSet U →
        @Measurable (Ω × Vec d) ℝ
          (@Prod.instMeasurableSpace Ω (Vec d) (F (euclideanThickening (r ^ (1 + δ)) U)) _) _
          (fun w => U.indicator (Jδ w.1) w.2)) ∧
      ∀ z : Vec d, OsBound P (fun a => |J a z r p q - Jδ a z|) s (C * r ^ (-α))

variable {P : Measure Ω} {F : Set (Vec d) → MeasurableSpace Ω}
  {J : Ω → Vec d → ℝ → Vec d → Vec d → ℝ}

theorem flucEstimate_iff_exists_at (s α : ℝ) :
    FlucEstimate P J s α ↔ ∃ C > 0, FlucEstimateAt P J s α C := Iff.rfl

theorem addEstimate_iff_exists_at (s α : ℝ) :
    AddEstimate P J s α ↔ ∃ C > 0, AddEstimateAt P J s α C := Iff.rfl

theorem locFieldEstimate_iff_exists_at (s δ α : ℝ) :
    LocFieldEstimate P F J s δ α ↔ ∃ C > 0, LocFieldEstimateAt P F J s δ α C := Iff.rfl

theorem FlucEstimateAt.mono_rate {s α β C : ℝ} (h : FlucEstimateAt P J s α C) (hC : 0 ≤ C)
    (hβα : β ≤ α) : FlucEstimateAt P J s β C := by
  intro z r hr p q hp hq
  obtain ⟨hi, hb⟩ := h z r hr p q hp hq
  exact ⟨hi, hb.mono_scale (mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hr hβα) hC)⟩

theorem AddEstimateAt.mono_rate {s α β C : ℝ} (h : AddEstimateAt P J s α C) (hC : 0 ≤ C)
    (hβα : β ≤ α) : AddEstimateAt P J s β C := by
  intro z r R hr hrR p q hp hq
  obtain ⟨hi, hb⟩ := h z r R hr hrR p q hp hq
  exact ⟨hi, hb.mono_scale (mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hr hβα) hC)⟩

theorem AddEstimateAt.mono_const {s α C C' : ℝ} (h : AddEstimateAt P J s α C) (hCC : C ≤ C') :
    AddEstimateAt P J s α C' := by
  intro z r R hr hrR p q hp hq
  obtain ⟨hi, hb⟩ := h z r R hr hrR p q hp hq
  exact ⟨hi, hb.mono_scale (mul_le_mul_of_nonneg_right hCC
    (Real.rpow_nonneg (zero_le_one.trans hr) _))⟩

theorem LocFieldEstimateAt.mono_rate {s δ α β C : ℝ} (h : LocFieldEstimateAt P F J s δ α C)
    (hC : 0 ≤ C) (hβα : β ≤ α) : LocFieldEstimateAt P F J s δ β C := by
  intro r hr p q hp hq
  obtain ⟨Jδ, hm, hb⟩ := h r hr p q hp hq
  exact ⟨Jδ, hm, fun z => (hb z).mono_scale
    (mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hr hβα) hC)⟩

theorem FlucEstimateAt.mono_exponent_sharp [IsProbabilityMeasure P] {u s α C : ℝ}
    (h : FlucEstimateAt P J u α C) (hs : 0 < s) (hsu : s ≤ u) :
    FlucEstimateAt P J s α ((Real.log 2) ^ (u⁻¹ - s⁻¹) * C) := by
  intro z r hr p q hp hq
  obtain ⟨hi, hF⟩ := h z r hr p q hp hq
  exact ⟨hi, by simpa only [mul_assoc] using hF.mono_exponent_sharp hs hsu⟩

end Witnesses

/-! ## The finite induction -/

/-- A fixed positive increment reaches the closed endpoint after finitely many steps. -/
theorem fluctuation_endpoint_of_steps (F : ℝ → Prop) {a₀ b h : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ ≤ b) (hh : 0 < h) (hbase : F a₀)
    (hstep : ∀ a β, 0 < a → a ≤ β → β ≤ b → β ≤ a + h → F a → F β) :
    F b := by
  have hb := ha₀.trans_le hab
  let a (n : ℕ) := min b (a₀ + (n : ℝ) * h)
  have hpos (n : ℕ) : 0 < a n := lt_min hb (by positivity)
  have hle (n : ℕ) : a n ≤ b := min_le_left _ _
  have hmono (n : ℕ) : a n ≤ a (n + 1) :=
    min_le_min le_rfl (by push_cast; linarith)
  have hinc (n : ℕ) : a (n + 1) ≤ a n + h := by
    dsimp only [a]
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by push_cast; linarith)
  have hind (n : ℕ) : F (a n) := by
    induction n with
    | zero => simpa [a, min_eq_right hab] using hbase
    | succ n ih => exact hstep _ _ (hpos n) (hmono n) (hle _) (hinc n) ih
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a₀) / h)
  have hend : b ≤ a₀ + (n : ℝ) * h := by
    rw [div_le_iff₀ hh] at hn
    linarith
  simpa only [a, min_eq_left hend] using hind n

/-! ## Steps 1–3 of the proof of Theorem 4.6, uniformly in a family of laws

Throughout, `u ∈ (1, 2)` is fixed (the stochastic exponent at which Proposition 4.12 applies), and
the three implications of Propositions 4.10, 4.11 and 4.12 are given with output constants chosen
before the member `i` of the family. -/

section Steps

variable {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : ι → Measure Ω)
  (σ : Set (Vec d) → MeasurableSpace Ω) (J : ι → Ω → Vec d → ℝ → Vec d → Vec d → ℝ)

/-- Proposition 4.10 (first conclusion) at the exponent `u`, with the improvement `ν`. -/
def UniformAddStep (u ν : ℝ) : Prop :=
  ∀ a C, 0 < a → a ≤ (d : ℝ) / 2 → 0 < C → ∃ D > 0,
    ∀ i, FlucEstimateAt (P i) (J i) u a C → AddEstimateAt (P i) (J i) u (a + ν) D

/-- Proposition 4.11 at the exponent `u`: `Fluc(u, a) ⟹ Loc(u, δ, (a(1+δ) + δ) ∧ d/u - η)`. -/
def UniformLocStep (u : ℝ) : Prop :=
  ∀ a δ η C, 0 < a → a ≤ (d : ℝ) / 2 → 0 < δ → 0 < η → 0 < C → ∃ D > 0,
    ∀ i, FlucEstimateAt (P i) (J i) u a C →
      LocFieldEstimateAt (P i) σ (J i) u δ (min (a * (1 + δ) + δ) ((d : ℝ) / u) - η) D

/-- Proposition 4.12 at the exponent `u`: `Add(u, B)` and `Loc(u, δ, B)` imply `Fluc(u, β)` when
`β (1 + δ) < B`. -/
def UniformFlucStep (u : ℝ) : Prop :=
  ∀ β B δ C D, 0 < β → β ≤ (d : ℝ) / 2 → 0 < δ → β * (1 + δ) < B → 0 < C → 0 < D →
    ∃ K > 0, ∀ i, AddEstimateAt (P i) (J i) u B C → LocFieldEstimateAt (P i) σ (J i) u δ B D →
      FlucEstimateAt (P i) (J i) u β K

variable {P σ J}

/-- **Step 1 of the proof of Theorem 4.6**, uniformly in the family: for `ε > 0` there is
`τ > 0` such that `Fluc(u, α) ⟹ Fluc(u, α + τ)` for `α ∈ (0, d/2 - ε]`. As printed:
`η ≤ ε/2` from Proposition 4.10, `δ := η/(1 + d/2)`, Propositions 4.10 and 4.11 give `Add` and
`Loc` at `α(1+δ) + δ/2`, and Proposition 4.12 with `τ := δ/(4 + 4δ)`. Run at `u ∈ (1, 2)`
(erratum E-4.6-S1, see `exists_uniform_flucEstimateAt_half_dim`). -/
theorem uniform_flucEstimate_step {u ν ε : ℝ} (hd : 1 ≤ d) (hu₁ : 1 < u) (hu₂ : u < 2)
    (hν : 0 < ν) (hε : 0 < ε) (hadd : UniformAddStep P J u ν) (hloc : UniformLocStep P σ J u)
    (hfluc : UniformFlucStep P σ J u) :
    ∃ τ > 0, ∀ α C, 0 < α → α ≤ (d : ℝ) / 2 - ε → 0 < C → ∃ K > 0,
      ∀ i, FlucEstimateAt (P i) (J i) u α C → FlucEstimateAt (P i) (J i) u (α + τ) K := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set η : ℝ := min ν (ε / 2) with hηdef
  have hη : 0 < η := lt_min hν (by linarith)
  have hην : η ≤ ν := min_le_left _ _
  have hηε : η ≤ ε / 2 := min_le_right _ _
  set δ : ℝ := η / (1 + (d : ℝ) / 2) with hδdef
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hδη : δ * (1 + (d : ℝ) / 2) = η := by
    rw [hδdef]
    field_simp
  have hδle : δ ≤ η := by
    rw [hδdef]
    exact div_le_self hη.le (by linarith [div_nonneg hd0 (by norm_num : (0 : ℝ) ≤ 2)])
  set τ : ℝ := δ / (4 + 4 * δ) with hτdef
  have hτ : 0 < τ := div_pos hδ (by positivity)
  have hτδ : τ * (1 + δ) = δ / 4 := by
    rw [hτdef]
    field_simp
  have hτle : τ ≤ δ / 4 := by
    rw [hτdef]
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  refine ⟨τ, hτ, fun α C hα hαle hC => ?_⟩
  have hαd : α ≤ (d : ℝ) / 2 := by linarith
  have key : α * (1 + δ) + δ ≤ α + η := by
    have : δ * (α + 1) ≤ δ * ((d : ℝ) / 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    nlinarith [hδη]
  have hlt : α * (1 + δ) + δ ≤ (d : ℝ) / u := by
    have := half_dim_lt_dim_div hd (by linarith) hu₂
    linarith
  obtain ⟨DA, hDA, hA⟩ := hadd α C hα hαd hC
  obtain ⟨DL, hDL, hL⟩ := hloc α δ (δ / 2) C hα hαd hδ (by linarith) hC
  obtain ⟨K, hK, hF⟩ := hfluc (α + τ) (α * (1 + δ) + δ / 2) δ DA DL (by linarith) (by linarith)
    hδ (by nlinarith [hτδ]) hDA hDL
  refine ⟨K, hK, fun i hi => hF i ((hA i hi).mono_rate hDA.le (by linarith)) ?_⟩
  have hrate : min (α * (1 + δ) + δ) ((d : ℝ) / u) - δ / 2 = α * (1 + δ) + δ / 2 := by
    rw [min_eq_left hlt]
    ring
  exact hrate ▸ hL i hi

/-- **Step 2 of the proof of Theorem 4.6**, uniformly in the family: from `Fluc(u, a₀)`
(Proposition 4.3), `Fluc(u, α)` holds for every `α < d/2` (4.30), by Step 1. -/
theorem uniform_flucEstimate_lt_half_dim {u ν a₀ α : ℝ} (hd : 1 ≤ d) (hu₁ : 1 < u)
    (hu₂ : u < 2) (hν : 0 < ν) (ha₀ : 0 < a₀) (hα : α < (d : ℝ) / 2)
    (hbase : ∃ C > 0, ∀ i, FlucEstimateAt (P i) (J i) u a₀ C)
    (hadd : UniformAddStep P J u ν) (hloc : UniformLocStep P σ J u)
    (hfluc : UniformFlucStep P σ J u) :
    ∃ C > 0, ∀ i, FlucEstimateAt (P i) (J i) u α C := by
  obtain ⟨C₀, hC₀, hF₀⟩ := hbase
  rcases le_or_gt α 0 with hα0 | hα0
  · exact ⟨C₀, hC₀, fun i => (hF₀ i).mono_rate hC₀.le (by linarith)⟩
  set ε : ℝ := (d : ℝ) / 2 - α with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨τ, hτ, hstep⟩ := uniform_flucEstimate_step hd hu₁ hu₂ hν hε hadd hloc hfluc
  have hb0 : 0 < min a₀ α := lt_min ha₀ hα0
  refine fluctuation_endpoint_of_steps (fun a => ∃ C > 0, ∀ i, FlucEstimateAt (P i) (J i) u a C)
    hb0 (min_le_right _ _) hτ
    ⟨C₀, hC₀, fun i => (hF₀ i).mono_rate hC₀.le (min_le_left _ _)⟩ ?_
  rintro a β ha haβ hβα hinc ⟨C, hC, hF⟩
  obtain ⟨K, hK, hK'⟩ := hstep a C ha (by linarith) hC
  exact ⟨K, hK, fun i => (hK' i (hF i)).mono_rate hK.le hinc⟩

/-- Departure from the printed proof (erratum E-4.6-S3): the printed Step 3 (proof of Theorem 4.6, (4.31)) takes
`δ := η/(d+1) ∧ d(2-s)/(2s) ∧ ½` and `α := (d - δ)/(2(1+δ))`; then `α(1+δ) + δ = d/2 + δ/2`, so
Proposition 4.11 gives `Loc` only below `d/2 + δ/2`, while Proposition 4.12 with `β = d/2` needs
an exponent above `d/2 (1+δ)`; and `d(2-s)/(2s)` does not keep `α(1+δ) + δ` below the cap `d/s`
for `d ≥ 2`. Replacement: `α := d/2 - δ/(2(1+δ))` (so that `α(1+δ) + δ = d/2 (1+δ) + δ/2`) and
`δ := η/(d+1) ∧ (2-s)/(2s) ∧ ½`; Proposition 4.11 is applied with the loss `δ/4`.

**Step 3 of the proof of Theorem 4.6**, uniformly in the family: `Fluc(u, d/2)` (4.31), from
`Fluc(u, α)` (Step 2), `Add` and `Loc` at `d/2 (1+δ) + δ/4` (Propositions 4.10 and 4.11) and
Proposition 4.12. -/
theorem uniform_flucEstimate_half_dim {u ν a₀ : ℝ} (hd : 1 ≤ d) (hu₁ : 1 < u) (hu₂ : u < 2)
    (hν : 0 < ν) (ha₀ : 0 < a₀) (hbase : ∃ C > 0, ∀ i, FlucEstimateAt (P i) (J i) u a₀ C)
    (hadd : UniformAddStep P J u ν) (hloc : UniformLocStep P σ J u)
    (hfluc : UniformFlucStep P σ J u) :
    ∃ C > 0, ∀ i, FlucEstimateAt (P i) (J i) u ((d : ℝ) / 2) C := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 < u := by linarith
  set δ : ℝ := min (min (ν / ((d : ℝ) + 1)) ((2 - u) / (2 * u))) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
    (by norm_num)
  have hδν : δ * ((d : ℝ) + 1) ≤ ν := by
    have h : δ ≤ ν / ((d : ℝ) + 1) := (min_le_left _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by linarith)] at h
  have hδu : δ * (2 * u) ≤ 2 - u := by
    have h : δ ≤ (2 - u) / (2 * u) := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  set α : ℝ := (d : ℝ) / 2 - δ / (2 * (1 + δ)) with hαdef
  have hq : 0 < δ / (2 * (1 + δ)) := div_pos hδ (by positivity)
  have hq' : δ / (2 * (1 + δ)) ≤ δ / 2 :=
    div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have hq'' : δ / (2 * (1 + δ)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hα0 : 0 < α := by linarith
  have hαlt : α < (d : ℝ) / 2 := by linarith
  obtain ⟨C, hC, hF⟩ := uniform_flucEstimate_lt_half_dim hd hu₁ hu₂ hν ha₀ hαlt hbase hadd hloc
    hfluc
  set B : ℝ := (d : ℝ) / 2 * (1 + δ) + δ / 2 with hBdef
  have hαB : α * (1 + δ) + δ = B := by
    rw [hαdef, hBdef]
    field_simp
    ring
  have hBν : B ≤ α + ν := by
    rw [hBdef, hαdef]
    nlinarith
  have hBu : B ≤ (d : ℝ) / u := by
    rw [hBdef, le_div_iff₀ hu0]
    nlinarith
  obtain ⟨DA, hDA, hA⟩ := hadd α C hα0 hαlt.le hC
  obtain ⟨DL, hDL, hL⟩ := hloc α δ (δ / 4) C hα0 hαlt.le hδ (by positivity) hC
  obtain ⟨K, hK, hK'⟩ := hfluc ((d : ℝ) / 2) (B - δ / 4) δ DA DL (by positivity) le_rfl hδ
    (by rw [hBdef]; linarith) hDA hDL
  refine ⟨K, hK, fun i => hK' i ((hA i (hF i)).mono_rate hDA.le (by linarith)) ?_⟩
  have hrate : min (α * (1 + δ) + δ) ((d : ℝ) / u) - δ / 4 = B - δ / 4 := by
    rw [hαB, min_eq_left hBu]
  exact hrate ▸ hL i (hF i)

end Steps

end QSH
