import QuantitativeStochasticHomogenization.Ch04.Sec05.Proposition412
import QuantitativeStochasticHomogenization.Ch05.Sec04.Lemma529Boundary
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatSemigroupAverages
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationObjectivePair
import QuantitativeStochasticHomogenization.AppA.OsNotationCountable

/-!
# Lemma 4.23: a weaker form of the fluctuation estimates

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Section 4.5, Lemma 4.23: for `s ∈ (1, 2]`, `α ∈ (0, ∞)`, `β ∈ (0, α ∧ d/2)` and
`δ ∈ (0, (α - β)(d - 2β)/(β d))`, `Add(s, α)` and `Loc(s, α, δ)` imply `Fluc(s, β)`.

The statement has the form of `exists_flucEstimateAt_of_add_local` (Proposition 4.12): a bounded
jointly measurable field `J`, local σ-algebras of unit range of dependence, and the constant of
`Fluc(s, β)` chosen before the law. The hypothesis `α > 0` is not stated, since it follows from
`0 < β < α`.

The proof follows the printed proof:
* (4.106)-(4.108): it suffices to bound the centered localized quantities `J₁^{(δ)}(z, r)`
  (truncated at the bound of `J`, `truncatedField`), which are centered local fields with the
  additivity (4.109) (`exists_flucEstimateAt_of_centeredFieldBound`, shared with Proposition 4.12);
* the statement `A(R₁, C)` (`PointBound`) and its base case from the bound of the fields
  (`pointBound_base`);
* the induction step (4.110) (`exists_centeredOsBound_field_step`): for `R ∈ (R₁, 2R₁]`, with
  `r := R^{β/α}` (4.111), the additivity (4.112), the decomposition of the heat average over the
  cells `z + r^{1+δ}(k + [-1/2, 1/2)^d)`, `k ∈ ℤ^d`, the induction hypothesis at the scale `r`,
  Lemma A.10 for each cell (`centeredOsBound_integral_indicator_heatKernel`) and Lemma A.12 for
  their sum over all the cells (colouring by residues modulo `8`; the countable family by finite
  subsets and Fatou's lemma, as in `OsNotationCountable.lean`), the bound
  `∑ (∫ Φ 1_{cell})² ≤ C r^{d(1+δ)} R^{-d}`, and the exponent
  `r^{-β + d(1+δ)/2} R^{-d/2} = R^{-β-ε}` with `ε > 0` exactly when
  `δ < (α - β)(d - 2β)/(β d)` (`lemma423Exponent`).
* the iteration of the step along `2^n R₀` (`exists_centeredOsBound_field_of_induction`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace QSH

variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Set (Vec d) → MeasurableSpace Ω}
  {s δ α B A : ℝ}

/-! ### Heat kernel masses of cells -/

/-- The cell `cellAt z L k` as a product of half-open intervals. -/
theorem cellAt_eq_pi (z : Vec d) (L : ℝ) (k : LatticeIndex d) :
    cellAt z L k =
      Set.univ.pi fun i => Set.Ico (z i + L * k i - L / 2) (z i + L * k i + L / 2) := by
  ext y
  simp only [cellAt, latticeCell, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ico, Pi.sub_apply]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- A cell of positive side has positive volume. -/
theorem volume_cellAt_ne_zero (z : Vec d) {L : ℝ} (hL : 0 < L) (k : LatticeIndex d) :
    volume (cellAt z L k) ≠ 0 := by
  rw [cellAt_eq_pi, Real.volume_pi_Ico, Finset.prod_ne_zero_iff]
  intro i _
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  linarith

/-- A cell of side `L` has volume at most `L^d`. -/
theorem volume_real_cellAt_le (z : Vec d) {L : ℝ} (hL : 0 ≤ L) (k : LatticeIndex d) :
    volume.real (cellAt z L k) ≤ L ^ d := by
  rw [← volume_real_closedCube (z + L • latticeShift k) hL]
  refine measureReal_mono (cellAt_subset_closedCube z L k) ?_
  rw [volume_closedCube _ hL]
  exact ENNReal.ofReal_ne_top

/-- **Lemma A.10 for the weight `Φ_{z,ρ} 1_S`**: if `D(·, x) = 𝒪_s(θ)` at every point, then
`∫ Φ_{z,ρ} 1_S D = 𝒪_s((∫_S Φ_{z,ρ}) θ)`. -/
theorem centeredOsBound_integral_indicator_heatKernel [IsProbabilityMeasure P]
    {D : Ω → Vec d → ℝ} {θ : ℝ} (hDm : Measurable fun w : Ω × Vec d => D w.1 w.2)
    (hD : ∀ x, CenteredOsBound P (fun a => D a x) s θ) (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hS0 : volume S ≠ 0) :
    CenteredOsBound P (fun a => ∫ y, S.indicator (heatKernel z ρ) y * D a y) s
      ((∫ y, S.indicator (heatKernel z ρ) y) * θ) := by
  have : Fact (0 < ρ) := ⟨hρ⟩
  set μ := (heatMeasure z ρ).restrict S with hμ
  have hμ0 : μ ≠ 0 := by
    intro h
    have h1 : heatMeasure z ρ S = 0 := by
      have := congrArg (fun ν : Measure (Vec d) => ν Set.univ) h
      simpa [hμ, Measure.restrict_apply_univ] using this
    unfold heatMeasure at h1
    rw [withDensity_apply_eq_zero' (f := fun y => ((heatKernel z ρ y).toNNReal : ENNReal))
      (measurable_heatKernel_right z ρ).real_toNNReal.coe_nnreal_ennreal.aemeasurable] at h1
    apply hS0
    convert h1 using 2
    ext y
    simpa [Real.toNNReal_eq_zero] using fun _ : y ∈ S => heatKernel_pos z hρ y
  have hXm : Measurable (Function.uncurry fun (x : Vec d) (a : Ω) => D a x) :=
    hDm.comp measurable_swap
  have h := centeredOsBound_integral (μ := μ) hμ0 hXm hD
  have e1 : ∀ g : Vec d → ℝ, ∫ y, g y ∂μ = ∫ y, S.indicator (heatKernel z ρ) y * g y := by
    intro g
    rw [hμ, ← integral_indicator hS, integral_heatMeasure]
    congr 1
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  have e2 : μ.real Set.univ = ∫ y, S.indicator (heatKernel z ρ) y := by
    have := e1 fun _ => 1
    rw [integral_const, smul_eq_mul, mul_one] at this
    simpa using this
  rw [e2] at h
  convert h using 2 with a
  exact (e1 (D a)).symm

/-- `∫_S Φ_{z,ρ} ≤ (4πρ²)^{-d/2} |S|`: the heat kernel is at most its peak. -/
theorem integral_indicator_heatKernel_le (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) {S : Set (Vec d)}
    (hS : MeasurableSet S) (hSt : volume S ≠ ⊤) :
    ∫ y, S.indicator (heatKernel z ρ) y ≤
      (4 * Real.pi * ρ ^ 2) ^ (-(d : ℝ) / 2) * volume.real S := by
  rw [integral_indicator hS]
  calc ∫ y in S, heatKernel z ρ y ≤ ∫ _y in S, (4 * Real.pi * ρ ^ 2) ^ (-(d : ℝ) / 2) :=
        setIntegral_mono_on (integrable_heatKernel z hρ).integrableOn (integrableOn_const hSt)
          hS fun y _ => heatKernel_le_peak z hρ.ne' y
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- `∫_S Φ_{z,ρ} ≥ 0`. -/
theorem integral_indicator_heatKernel_nonneg (z : Vec d) (ρ : ℝ) (S : Set (Vec d)) :
    0 ≤ ∫ y, S.indicator (heatKernel z ρ) y :=
  integral_nonneg fun y => Set.indicator_nonneg (fun y _ => heatKernel_nonneg z ρ y) y

/-- The masses of the cells of a box sum to at most one. -/
theorem sum_integral_indicator_cellAt_le_one (z : Vec d) {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (N : ℕ) : ∑ k ∈ latticeBox d N, ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y ≤ 1 := by
  have hi : ∀ k, Integrable ((cellAt z L k).indicator (heatKernel z ρ)) := fun k =>
    (integrable_heatKernel z hρ).indicator (measurableSet_cellAt z L k)
  have hS : Integrable ((boxAt z L N)ᶜ.indicator (heatKernel z ρ)) :=
    (integrable_heatKernel z hρ).indicator (measurableSet_boxAt z hL N).compl
  have h : ∫ y, (∑ k ∈ latticeBox d N, (cellAt z L k).indicator (heatKernel z ρ) y +
      (boxAt z L N)ᶜ.indicator (heatKernel z ρ) y) = 1 := by
    rw [← integral_heatKernel z hρ]
    congr 1
    funext y
    exact sum_indicator_cellAt_add z hL N _ y
  rw [integral_add (integrable_finsetSum _ fun k _ => hi k) hS,
    integral_finsetSum _ fun k _ => hi k] at h
  have := integral_indicator_heatKernel_nonneg z ρ (boxAt z L N)ᶜ
  linarith

/-! ### The statement `A(R₁, C)` and its base case -/

/-- **The statement `A(R₁, C)`** of the proof of Lemma 4.23: for every `z` and `r ∈ [1, R₁]`,
`J₁^{(δ)}(z, r) = 𝒪_s(C r^{-β})`. -/
def PointBound (X : CenteredLocalFields P F s δ α B A) (β R₁ C : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → r ≤ R₁ → ∀ z : Vec d,
    CenteredOsBound P (fun a => X.field r a z) s (C * r ^ (-β))

/-- **The base case**: since the fields are bounded by `B`, `A(R₁, C)` holds for every
`C ≥ C(s) B R₁^β`. -/
theorem pointBound_base (hs1 : 1 < s) (hs2 : s ≤ 2) (hB0 : 0 < B) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (X : CenteredLocalFields P F s δ α B A) (β R₁ C : ℝ), 0 ≤ β →
      C₀ * B * R₁ ^ β ≤ C → PointBound X β R₁ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_centeredOsBound_of_abs_le hs1 hs2
  refine ⟨C₀, hC₀, fun P _ X β R₁ C hβ hC r hr1 hrR z => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hR₁ : 0 < R₁ := hr0.trans_le hrR
  have h := h₀ P (fun a => X.field r a z) B
    ((X.measurable r).comp (measurable_id.prodMk measurable_const)) hB0
    (fun a => X.abs_le r a z) (X.centered r z)
  refine h.mono_scale ?_
  have h1 : R₁ ^ (-β) ≤ r ^ (-β) := Real.rpow_le_rpow_of_nonpos hr0 hrR (by linarith)
  have h2 : C₀ * B = C₀ * B * R₁ ^ β * R₁ ^ (-β) := by
    rw [mul_assoc (C₀ * B), ← Real.rpow_add hR₁, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [h2]
  calc C₀ * B * R₁ ^ β * R₁ ^ (-β) ≤ C * R₁ ^ (-β) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR₁.le _)
    _ ≤ C * r ^ (-β) := mul_le_mul_of_nonneg_left h1
        ((mul_nonneg (mul_nonneg hC₀.le hB0.le) (Real.rpow_nonneg hR₁.le _)).trans hC)

/-! ### The induction step -/

/-- The exponent `ε` of the induction step: with `κ = β/α`,
`r^{-β + d(1+δ)/2} R^{-d/2} = R^{-β-ε}` for `r = R^κ`, where
`ε = ((1 - κ)(d - 2β) - κ d δ)/2`. -/
noncomputable def lemma423Exponent (d : ℕ) (α β δ : ℝ) : ℝ :=
  ((1 - β / α) * ((d : ℝ) - 2 * β) - β / α * d * δ) / 2

/-- The constant `(2 · 8^d (2π)^{-d/2})^{1/2}` of the sum over the cells (Lemma A.12 with the
colouring modulo `8`). -/
noncomputable def lemma423CellConst (d : ℕ) : ℝ :=
  Real.sqrt (2 * 8 ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2))

/-- **The induction step (4.110)**: if `A(R₁, C)` holds, then for `R ∈ [1, 2R₁]` with
`R^{1-β/α} ≥ 2` and every `z`, with `r = R^{β/α}`,
`J₁^{(δ)}(z, R) = 𝒪_s(A R^{-β} + K₁ C R^{-β-ε})`. The integral of (4.112) is decomposed over all
the cells `z + r^{1+δ}(k + [-1/2, 1/2)^d)`, `k ∈ ℤ^d`, as printed; Lemma A.12 for this countable
family is applied as in `OsNotationCountable.lean`: Lemma A.11 (with the colouring modulo `8`,
`centeredOsBound_sum_of_colouring`) on the finite families of the cells of index `|k| ≤ N`, and
the passage `N → ∞` by Fatou's lemma (`centeredOsBound_of_ae_tendsto`; fill: A.11 applied to
possibly infinite classes, by finite subsets and Fatou). For each `a`, the partial sums converge
to the integral by dominated convergence (`|J₁^{(δ)}| ≤ B`). The countable form
`exists_l2Sum_centeredOsBound_lattice` is not called: the printed A.12 asks `X(x)` to be
`F(□_{2R}(x))`-measurable with `x ∈ RZ^d`, while the cell integral is measurable for the
`r^{1+δ}`-neighbourhood of its cell (half-width `3L/2` around the centre, `L = r^{1+δ}`), so no
`R` fits both the lattice `LZ^d` and the dependence sets; the proof of A.12 is run with the
colouring modulo `8` instead of `3` (fill). -/
theorem exists_centeredOsBound_field_step {β : ℝ} (hβ0 : 0 ≤ β) (P : Measure Ω)
    [IsProbabilityMeasure P] (hF : HasUnitRange P F) (hmono : Monotone F)
    (X : CenteredLocalFields P F s δ α B A) (R₁ C R : ℝ) (hA : PointBound X β R₁ C) (hC : 0 < C)
    (hα0 : 0 < α) (hδ0 : 0 < δ) (hRR₁ : R ≤ 2 * R₁) (hR : 1 ≤ R)
    (hR2 : 2 ≤ R ^ (1 - β / α)) (z : Vec d) :
    CenteredOsBound P (fun a => X.field R a z) s
      (A * R ^ (-β) + lemma423CellConst d * C * R ^ (-β - lemma423Exponent d α β δ)) := by
  classical
  set κ : ℝ := β / α with hκdef
  set ε : ℝ := lemma423Exponent d α β δ with hεdef
  have hκ0 : 0 ≤ κ := div_nonneg hβ0 hα0.le
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hRβ : 0 ≤ R ^ (-β) := Real.rpow_nonneg hR0.le _
  -- the scales `r = R^{β/α}` (4.111), `ρ = √(R² - r²)` and the cell side `L = r^{1+δ}`
  set r : ℝ := R ^ κ with hrdef
  have hr1 : 1 ≤ r := Real.one_le_rpow hR hκ0
  have hRr : 2 * r ≤ R := by
    calc 2 * r ≤ R ^ (1 - κ) * r := mul_le_mul_of_nonneg_right hR2 (by linarith)
      _ = R := by rw [hrdef, ← Real.rpow_add hR0, sub_add_cancel, Real.rpow_one]
  have hrR : r < R := by linarith
  have hrR₁ : r ≤ R₁ := by linarith
  set ρ : ℝ := Real.sqrt (R ^ 2 - r ^ 2) with hρdef
  have hρsq : ρ ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith)
  have hρR2 : R ^ 2 / 2 ≤ ρ ^ 2 := by rw [hρsq]; nlinarith
  have hρR : ρ ≤ R := by
    rw [hρdef]
    calc Real.sqrt (R ^ 2 - r ^ 2) ≤ Real.sqrt (R ^ 2) :=
          Real.sqrt_le_sqrt (by have := sq_nonneg r; linarith)
      _ = R := Real.sqrt_sq hR0.le
  set L : ℝ := r ^ (1 + δ) with hLdef
  have hL1 : 1 ≤ L := Real.one_le_rpow hr1 (by linarith)
  have hL0 : 0 < L := by linarith
  -- the additivity (4.112)
  have hadd := X.additive r R hr1 hrR z
  set m : LatticeIndex d → ℝ := fun k => ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y
    with hmdef
  set θ : ℝ := C * r ^ (-β) with hθdef
  set K₁ : ℝ := lemma423CellConst d with hK₁def
  have hK₁0 : 0 ≤ K₁ := Real.sqrt_nonneg _
  -- the partial sums over the cells `|k| ≤ N`: Lemmas A.10 and A.12 (finite form)
  have hpartial : ∀ N : ℕ, CenteredOsBound P (fun a => ∑ k ∈ latticeBox d N,
      ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y * X.field r a y) s
      (K₁ * C * R ^ (-β - ε)) := by
    intro N
    set T : Finset (LatticeIndex d) := latticeBox d N with hTdef
    have hT : T.Nonempty := ⟨0, mem_latticeBox.mpr fun i => by simp⟩
    -- Lemma A.10 on each cell, from the induction hypothesis at the scale `r`
    have hpiece : ∀ k, CenteredOsBound P
        (fun a => ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y *
        X.field r a y) s (m k * θ) := fun k =>
      centeredOsBound_integral_indicator_heatKernel (X.measurable r) (fun x => hA r hr1 hrR₁ x) z
        hρ (measurableSet_cellAt z L k) (volume_cellAt_ne_zero z hL0 k)
    -- Lemma A.12: the cells coloured by their residues modulo `8`
    set U : LatticeIndex d → Set (Vec d) :=
      fun k => euclideanThickening (r ^ (1 + δ)) (closedCube (z + L • latticeShift k) L) with hUdef
    have hwm : ∀ k, Measurable ((cellAt z L k).indicator (heatKernel z ρ)) := fun k =>
      (measurable_heatKernel_right z ρ).indicator (measurableSet_cellAt z L k)
    have hwz : ∀ k y, y ∉ closedCube (z + L • latticeShift k) L →
        (cellAt z L k).indicator (heatKernel z ρ) y = 0 := fun k y hy =>
      Set.indicator_of_notMem (fun h => hy (cellAt_subset_closedCube z L k h)) _
    have hloc : ∀ k, Measurable[F (U k)]
        (fun a => ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y *
        X.field r a y) := fun k =>
      measurable_integral_mul_local (X.isLocal r hr1 _ (measurableSet_closedCube _ _)) (hwm k)
        (hwz k)
    have : Nonempty T := hT.coe_sort
    have hsum := centeredOsBound_sum_of_colouring hF hmono (ι := T) (κ := Fin d → ZMod 8)
      (fun k => latticeResidue8 k.1) (U := fun k => U k.1)
      (fun k => measurableSet_euclideanThickening _ _)
      (fun k k' hkk hres => separatedByUnit_of_latticeResidue8 hL1 le_rfl
        (fun h => hkk (Subtype.ext h)) hres)
      (X := fun k a => ∫ y, (cellAt z L k.1).indicator (heatKernel z ρ) y * X.field r a y)
      (θ := fun k => m k.1 * θ) (fun k => hloc k.1) (fun k => hpiece k.1)
    have hcard : (Fintype.card (Fin d → ZMod 8) : ℝ) = 8 ^ d := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      ring
    have e : (fun a => ∑ k : T, ∫ y, (cellAt z L k.1).indicator (heatKernel z ρ) y *
        X.field r a y) = fun a => ∑ k ∈ T, ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y *
        X.field r a y :=
      funext fun a => Finset.sum_coe_sort T
        (fun k => ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y * X.field r a y)
    have eθ : ∑ k : T, (m k.1 * θ) ^ 2 = ∑ k ∈ T, (m k * θ) ^ 2 :=
      Finset.sum_coe_sort T (fun k => (m k * θ) ^ 2)
    rw [hcard, e, eθ] at hsum
    -- `∑ (∫ Φ 1_{cell})² ≤ C r^{d(1+δ)} R^{-d}`
    set Mx : ℝ := (4 * Real.pi * ρ ^ 2) ^ (-(d : ℝ) / 2) with hMxdef
    have hMx0 : 0 ≤ Mx := Real.rpow_nonneg (by positivity) _
    have hm0 : ∀ k, 0 ≤ m k := fun k => integral_indicator_heatKernel_nonneg z ρ _
    have hmle : ∀ k, m k ≤ Mx * L ^ d := by
      intro k
      have hct : volume (cellAt z L k) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [volume_closedCube _ hL0.le]; exact ENNReal.ofReal_ne_top)
          (measure_mono (cellAt_subset_closedCube z L k))
      exact (integral_indicator_heatKernel_le z hρ (measurableSet_cellAt z L k) hct).trans
        (mul_le_mul_of_nonneg_left (volume_real_cellAt_le z hL0.le k) hMx0)
    have hmsq : ∑ k ∈ T, m k ^ 2 ≤ Mx * L ^ d := by
      calc ∑ k ∈ T, m k ^ 2 ≤ ∑ k ∈ T, Mx * L ^ d * m k :=
            Finset.sum_le_sum fun k _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hmle k) (hm0 k)
        _ = Mx * L ^ d * ∑ k ∈ T, m k := by rw [Finset.mul_sum]
        _ ≤ Mx * L ^ d * 1 := mul_le_mul_of_nonneg_left
            (sum_integral_indicator_cellAt_le_one z hL0 hρ N) (by positivity)
        _ = Mx * L ^ d := mul_one _
    have hMxR : Mx ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ (-(d : ℝ)) := by
      have h2 : Mx ≤ (2 * Real.pi * R ^ 2) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
          (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      have h3 : (2 * Real.pi * R ^ 2) ^ (-(d : ℝ) / 2) =
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ (-(d : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR0.le]
        congr 2
        push_cast
        ring
      rwa [h3] at h2
    -- the exponent: `r^{-2β} L^d R^{-d} = (R^{-β-ε})²`
    have hexpo : (r ^ (-β)) ^ 2 * L ^ d * R ^ (-(d : ℝ)) = (R ^ (-β - ε)) ^ 2 := by
      have e1 : r ^ (-β) = R ^ (κ * -β) := by rw [hrdef, ← Real.rpow_mul hR0.le]
      have e2 : L ^ d = R ^ (κ * (1 + δ) * d) := by
        rw [hLdef, hrdef, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      rw [e1, e2, ← Real.rpow_natCast (R ^ (κ * -β)) 2, ← Real.rpow_natCast (R ^ (-β - ε)) 2,
        ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0,
        ← Real.rpow_add hR0]
      congr 1
      rw [hεdef, lemma423Exponent, ← hκdef]
      push_cast
      ring
    have hcells : Real.sqrt (2 * 8 ^ d) * Real.sqrt (∑ k ∈ T, (m k * θ) ^ 2) ≤
        K₁ * C * R ^ (-β - ε) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hθ2 : ∑ k ∈ T, (m k * θ) ^ 2 = θ ^ 2 * ∑ k ∈ T, m k ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hb : 2 * 8 ^ d * ∑ k ∈ T, (m k * θ) ^ 2 ≤ (K₁ * C * R ^ (-β - ε)) ^ 2 := by
        have hK : K₁ ^ 2 = 2 * 8 ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
          rw [hK₁def, lemma423CellConst, Real.sq_sqrt (by positivity)]
        have hL : 0 ≤ L ^ d := by positivity
        rw [hθ2, hθdef]
        calc 2 * 8 ^ d * ((C * r ^ (-β)) ^ 2 * ∑ k ∈ T, m k ^ 2)
            ≤ 2 * 8 ^ d * ((C * r ^ (-β)) ^ 2 *
              ((2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ (-(d : ℝ)) * L ^ d)) := by
              gcongr
              exact hmsq.trans (mul_le_mul_of_nonneg_right hMxR hL)
          _ = 2 * 8 ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2) * C ^ 2 *
              ((r ^ (-β)) ^ 2 * L ^ d * R ^ (-(d : ℝ))) := by ring
          _ = (K₁ * C * R ^ (-β - ε)) ^ 2 := by rw [hexpo, mul_pow, mul_pow, hK]
      calc Real.sqrt (2 * 8 ^ d * ∑ k ∈ T, (m k * θ) ^ 2)
          ≤ Real.sqrt ((K₁ * C * R ^ (-β - ε)) ^ 2) := Real.sqrt_le_sqrt hb
        _ = K₁ * C * R ^ (-β - ε) :=
            Real.sqrt_sq (mul_nonneg (mul_nonneg hK₁0 hC.le) (Real.rpow_nonneg hR0.le _))
    exact hsum.mono_scale hcells
  -- all the cells: the partial sums converge to the integral, and Fatou's lemma
  have hint : ∀ a, Tendsto (fun N : ℕ => ∑ k ∈ latticeBox d N,
      ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y * X.field r a y) atTop
      (𝓝 (∫ y, heatKernel z ρ y * X.field r a y)) := by
    intro a
    have hik : ∀ k, Integrable fun y => (cellAt z L k).indicator (heatKernel z ρ) y *
        X.field r a y := fun k =>
      X.integrable_mul r a ((integrable_heatKernel z hρ).indicator (measurableSet_cellAt z L k))
    have hiS : ∀ N : ℕ, Integrable fun y => (boxAt z L N)ᶜ.indicator (heatKernel z ρ) y *
        X.field r a y := fun N =>
      X.integrable_mul r a ((integrable_heatKernel z hρ).indicator
        (measurableSet_boxAt z hL0 N).compl)
    have hsplit : ∀ N : ℕ, ∑ k ∈ latticeBox d N,
        ∫ y, (cellAt z L k).indicator (heatKernel z ρ) y * X.field r a y =
        (∫ y, heatKernel z ρ y * X.field r a y) -
          ∫ y, (boxAt z L N)ᶜ.indicator (heatKernel z ρ) y * X.field r a y := by
      intro N
      have hpt : (fun y => heatKernel z ρ y * X.field r a y) = fun y =>
          (∑ k ∈ latticeBox d N, (cellAt z L k).indicator (heatKernel z ρ) y * X.field r a y) +
            (boxAt z L N)ᶜ.indicator (heatKernel z ρ) y * X.field r a y := by
        funext y
        rw [← Finset.sum_mul, ← add_mul, sum_indicator_cellAt_add z hL0 N]
      rw [hpt, integral_add (integrable_finsetSum _ fun k _ => hik k) (hiS N),
        integral_finsetSum _ fun k _ => hik k]
      ring
    have htail : Tendsto (fun N : ℕ =>
        ∫ y, (boxAt z L N)ᶜ.indicator (heatKernel z ρ) y * X.field r a y) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun y => B * heatKernel z ρ y)
        (fun N => (hiS N).aestronglyMeasurable)
        ((integrable_heatKernel z hρ).const_mul B)
        (fun N => Filter.Eventually.of_forall fun y => ?_)
        (Filter.Eventually.of_forall fun y => ?_)
      · simpa using h
      · rw [Real.norm_eq_abs, abs_mul]
        by_cases hy : y ∈ (boxAt z L N)ᶜ
        · rw [Set.indicator_of_mem hy, abs_of_nonneg (heatKernel_nonneg z ρ y), mul_comm]
          exact mul_le_mul_of_nonneg_right (X.abs_le r a y) (heatKernel_nonneg z ρ y)
        · rw [Set.indicator_of_notMem hy, abs_zero, zero_mul]
          exact mul_nonneg (le_trans (abs_nonneg _) (X.abs_le r a y)) (heatKernel_nonneg z ρ y)
      · set c := cellIndex L (y - z) with hc
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨Finset.univ.sup fun i => (c i).natAbs, fun N hN => ?_⟩
        have hy : y ∈ boxAt z L N := by
          show c ∈ latticeBox d N
          refine mem_latticeBox.mpr fun i => ?_
          have h1 : (c i).natAbs ≤ N :=
            (Finset.le_sup (f := fun i => (c i).natAbs) (Finset.mem_univ i)).trans hN
          rw [Int.abs_eq_natAbs]
          exact_mod_cast h1
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), zero_mul]
    have h := (tendsto_const_nhds (x := ∫ y, heatKernel z ρ y * X.field r a y)).sub htail
    rw [sub_zero] at h
    exact h.congr fun N => (hsplit N).symm
  have hfull : CenteredOsBound P (fun a => ∫ y, heatKernel z ρ y * X.field r a y) s
      (K₁ * C * R ^ (-β - ε)) :=
    centeredOsBound_of_ae_tendsto (measurable_integral_mul (measurable_heatKernel_right z ρ)
      (X.measurable r)) hpartial (Filter.Eventually.of_forall hint)
  -- assembling (4.112) with the sum over the cells
  refine (hadd.add hfull).congr_ae ((X.measurable R).comp (measurable_id.prodMk measurable_const))
    (Filter.Eventually.of_forall fun a => ?_) |>.mono_scale ?_
  · show _ = X.field R a z
    beta_reduce
    ring
  · have hr : A * r ^ (-α) ≤ A * R ^ (-β) := by
      have e : r ^ (-α) = R ^ (-β) := by
        rw [hrdef, ← Real.rpow_mul hR0.le, hκdef]
        congr 1
        field_simp
      rw [e]
    linarith

/-! ### The iteration -/

/-- **The iteration of (4.110)**: for `s ∈ (1, 2]`, `0 < β < α`, `δ > 0` with `ε > 0`
(`lemma423Exponent`), there is `C` such that for every law with local σ-algebras of unit range
of dependence and all centered local fields `X` with bound `B` and additivity constant `A`,
`X(R, ·, z) = 𝒪_s(C R^{-β})` for every `R ≥ 1` and `z`, that is, (4.108). -/
theorem exists_centeredOsBound_field_of_induction (hmono : Monotone F) (hs1 : 1 < s)
    (hs2 : s ≤ 2) (hB0 : 0 < B) (hA0 : 0 < A) {β : ℝ} (hβ0 : 0 < β) (hβα : β < α)
    (hδ0 : 0 < δ) (hε : 0 < lemma423Exponent d α β δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P], HasUnitRange P F →
      ∀ (X : CenteredLocalFields P F s δ α B A) (R : ℝ), 1 ≤ R → ∀ z : Vec d,
      CenteredOsBound P (fun a => X.field R a z) s (C * R ^ (-β)) := by
  obtain ⟨C₀, hC₀, hbase⟩ := pointBound_base (Ω := Ω) (F := F) (δ := δ) (α := α) (A := A) hs1 hs2
    hB0
  have hα0 : 0 < α := hβ0.trans hβα
  set κ : ℝ := β / α with hκdef
  have hκ1 : 0 < 1 - κ := by rw [hκdef, sub_pos, div_lt_one hα0]; exact hβα
  set ε : ℝ := lemma423Exponent d α β δ with hεdef
  set K₁ : ℝ := lemma423CellConst d with hK₁def
  have hK₁ : 0 ≤ K₁ := Real.sqrt_nonneg _
  set R₀ : ℝ := max 2 (max ((2 : ℝ) ^ (1 - κ)⁻¹) ((2 * K₁) ^ ε⁻¹)) with hR₀def
  have hR₀2 : 2 ≤ R₀ := le_max_left _ _
  have hR₀ : 0 < R₀ := by linarith
  set C : ℝ := max (2 * A) (C₀ * B * R₀ ^ β) with hCdef
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C, hC, fun P _ hF X => ?_⟩
  -- the step at a scale `R ≥ R₀` keeps the constant `C`
  have hstepC : ∀ R₁ R : ℝ, PointBound X β R₁ C → R₀ ≤ R → R ≤ 2 * R₁ → ∀ z : Vec d,
      CenteredOsBound P (fun a => X.field R a z) s (C * R ^ (-β)) := by
    intro R₁ R hA hR hRR₁ z
    have hR1 : 1 ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    have hR2 : 2 ≤ R ^ (1 - κ) := le_rpow_of_rpow_inv_le (by norm_num) hκ1
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
    have hRε : 2 * K₁ ≤ R ^ ε := le_rpow_of_rpow_inv_le (by positivity) hε
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
    have h := exists_centeredOsBound_field_step hβ0.le P hF hmono X R₁ C R hA hC hα0 hδ0 hRR₁
      hR1 hR2 z
    refine h.mono_scale ?_
    have hRβ : 0 ≤ R ^ (-β) := Real.rpow_nonneg hR0.le _
    have hsplit : R ^ (-β - ε) = R ^ (-β) * R ^ (-ε) := by
      rw [sub_eq_add_neg, Real.rpow_add hR0]
    have hKε : K₁ * R ^ (-ε) ≤ 1 / 2 := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hAK : A ≤ C / 2 := by have := le_max_left (2 * A) (C₀ * B * R₀ ^ β); linarith
    rw [hsplit]
    calc A * R ^ (-β) + K₁ * C * (R ^ (-β) * R ^ (-ε))
        = (A + C * (K₁ * R ^ (-ε))) * R ^ (-β) := by ring
      _ ≤ (C / 2 + C * (1 / 2)) * R ^ (-β) := by gcongr
      _ = C * R ^ (-β) := by ring
  -- `A(2^n R₀, C)` for every `n`
  have hind : ∀ n : ℕ, PointBound X β (2 ^ n * R₀) C := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact hbase P X β R₀ C hβ0.le (le_max_right _ _)
    | succ n ih =>
      intro R hR1 hRR z
      by_cases hRn : R ≤ 2 ^ n * R₀
      · exact ih R hR1 hRn z
      · push Not at hRn
        have hR₀R : R₀ ≤ R := le_trans (le_mul_of_one_le_left hR₀.le (one_le_pow₀ one_le_two))
          hRn.le
        exact hstepC (2 ^ n * R₀) R ih hR₀R (by rw [pow_succ] at hRR; linarith) z
  intro R hR z
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / R₀) one_lt_two
  rw [div_lt_iff₀ hR₀] at hn
  exact hind n R hR hn.le z

/-! ### Lemma 4.23 -/

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
4.23, the printed route (the induction (4.110)-(4.112) with Lemmas A.10 and A.12) is replaced
by: derived from Proposition 4.12 (`exists_flucEstimateAt_of_add_local`); the printed step is
correct.

**Lemma 4.23** with the output constant chosen before the law: for `s ∈ (1, 2]`, `α`,
`β ∈ (0, α ∧ d/2)`, `δ ∈ (0, (α - β)(d - 2β)/(β d))`, a bound `M` and the constants `C_A`, `C_L`
of `Add(s, α)` and `Loc(s, δ, α)`, there is `C_F` such that for every law with local σ-algebras of
unit range of dependence and every jointly measurable field `J` bounded by `M` on the unit balls
of `p, q`, `Add(s, α)` with constant `C_A` and `Loc(s, δ, α)` with constant `C_L` give
`Fluc(s, β)` with constant `C_F`. The proof follows the printed proof: the reduction
(4.106)-(4.108) and the induction (4.110)-(4.112) on the scale with `r = R^{β/α}` and the cells
of side `r^{1+δ}` (`exists_centeredOsBound_field_of_induction`). -/
theorem lemma_4_23 (hmono : Monotone F) (hFle : ∀ U, F U ≤ (inferInstance : MeasurableSpace Ω))
    {M CA CL s α β δ : ℝ} (hCA : 0 < CA) (hCL : 0 < CL) (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hβ0 : 0 < β) (hβα : β < α) (hβd : β < (d : ℝ) / 2) (hδ0 : 0 < δ)
    (hδ : δ < (α - β) * ((d : ℝ) - 2 * β) / (β * d)) :
    ∃ CF : ℝ, 0 < CF ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P], HasUnitRange P F →
      ∀ J : Ω → Vec d → ℝ → Vec d → Vec d → ℝ,
      (∀ a z r p q, euclideanNorm p < 1 → euclideanNorm q < 1 → |J a z r p q| ≤ M) →
      (∀ r p q, Measurable fun w : Ω × Vec d => J w.1 w.2 r p q) →
      AddEstimateAt P J s α CA → LocFieldEstimateAt P F J s δ α CL →
        FlucEstimateAt P J s β CF := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hα0 : 0 < α := hβ0.trans hβα
  -- the condition on `δ` is `ε > 0`
  have hε : 0 < lemma423Exponent d α β δ := by
    have h1 : δ * (β * d) < (α - β) * ((d : ℝ) - 2 * β) := by
      rwa [lt_div_iff₀ (by positivity)] at hδ
    have e : lemma423Exponent d α β δ =
        ((α - β) * ((d : ℝ) - 2 * β) - δ * (β * d)) / (2 * α) := by
      rw [lemma423Exponent]
      field_simp
    rw [e]
    exact div_pos (by linarith) (by positivity)
  refine exists_flucEstimateAt_of_centeredFieldBound hFle hCA hCL hs1 hs2 hα0 hβα.le
    fun B A hB hA => ?_
  exact exists_centeredOsBound_field_of_induction (Ω := Ω) (F := F) (δ := δ) (α := α) hmono hs1
    hs2 hB hA hβ0 hβα hδ0 hε

end QSH
