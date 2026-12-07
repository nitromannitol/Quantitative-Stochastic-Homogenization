import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41StationaryCorrectorSteps
import QuantitativeStochasticHomogenization.Ch05.Sec04.StationaryPotentialUniqueness
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestCorrectorTranslation
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientCentering
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatKernelThirdDerivative

/-!
# Theorem 4.1, (4.5): the stationary corrector in `d ≥ 3`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.1, (4.5) and the sentence before it, by Step 2 of its proof: in `d ≥ 3` the limit
`(φ_e)_∞ = lim_n (φ_e ∗ Φ_{2^n})(0)` exists almost surely and is the same at every centre
(`theorem_4_1_largeScaleLimit`), so the additive constant of `φ_e` can be chosen in a stationary
way by requiring `(φ_e)_∞ = 0`.

* The candidate `φ̃_e(a, x) = φ_e(a, x) − (φ_e)_∞(a)` does not depend on the additive constant of
  the potential. It is written through `∇φ_e` alone (`Corrector.stationaryPotential`): the
  potential `gradPotential (∇φ_e(a))` rebuilt from the gradient (Lebesgue differentiation and
  the heat increments of C5, `Theorem41StationaryCorrectorSteps`) minus
  `gradLargeScaleLimit (∇φ_e(a)) = lim_n ((φ_e ∗ Φ_{2^n})(0) − (φ_e ∗ Φ_1)(0))`. Both are limits
  of measurable functions of `(a, x)`, so `φ̃_e` is jointly measurable, and almost surely it is
  `φ_e(a) − (φ_e)_∞(a)` almost everywhere (`Corrector.ae_stationaryPotential_eq`).
* Stationarity (`Corrector.isStationaryRandomField_stationaryPotential`): `φ_e(a, · + z)` and
  `φ_e(T_z a, ·)` have the same gradient, so they differ by a constant `κ`; the heat averages at
  the centre `z` for `a` are those at `0` for `T_z a` plus `κ`, and both converge to the same
  limit (4.133), so `(φ_e)_∞(a) = (φ_e)_∞(T_z a) + κ`.
* The bound: `‖φ̃_e‖_{L²(□₀)} ≤ ‖φ_e − (φ_e ∗ Φ_1)(0)‖_{L²(□₀)} + |(φ_e ∗ Φ_1)(0) − (φ_e)_∞|`;
  the second term is `O_s(C)` for `s` in the range of (4.132), which goes above `2`
  (`theorem_4_1_largeScaleLimit` at `m = 0`); the first is (4.135) at `R = 1`, taken here as the
  hypothesis `Theorem41LocalBoundAtOne`.
* Centring by `c = E ∫_{□₀} φ̃_e` and uniqueness (`ae_eq_of_stationary_potential`).

The final statement is `theorem_4_1_stationaryCorrector_of_localBound`; its conclusion is the
approved (4.5) (`theorem_4_1_stationaryCorrector` of the drafts).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The large-scale constant through the gradient -/

/-- `(φ ∗ Φ_{2^n})(0) − (φ ∗ Φ_1)(0)` through the gradient alone
(`HeatCalculusData.gradLargeScaleApprox_eq`). -/
def gradLargeScaleApprox (g : Vec d → Vec d) (n : ℕ) : ℝ :=
  gradHeatIncrement g (1 / 2) (((2 : ℝ) ^ n) ^ 2) 0 - gradHeatIncrement g (1 / 2) 1 0

/-- `lim_n ((φ ∗ Φ_{2^n})(0) − (φ ∗ Φ_1)(0))` (`limUnder`). -/
def gradLargeScaleLimit (g : Vec d → Vec d) : ℝ :=
  limUnder atTop fun n => gradLargeScaleApprox g n

theorem measurable_gradLargeScaleApprox {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → Vec d → Vec d} (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (n : ℕ) :
    Measurable fun p : Ω × Vec d => gradLargeScaleApprox (G p.1) n := by
  have h0 : Measurable fun p : Ω × Vec d => (p.1, (0 : Vec d)) :=
    measurable_fst.prodMk measurable_const
  have h1 := (measurable_gradHeatIncrement hG (1 / 2) (((2 : ℝ) ^ n) ^ 2)).comp h0
  have h2 := (measurable_gradHeatIncrement hG (1 / 2) 1).comp h0
  exact h1.sub h2

theorem measurable_gradLargeScaleLimit {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → Vec d → Vec d} (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) :
    Measurable fun p : Ω × Vec d => gradLargeScaleLimit (G p.1) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : Ω × Vec d) => gradLargeScaleApprox (G p.1) n)
    fun n => (measurable_gradLargeScaleApprox hG n).stronglyMeasurable).measurable

theorem HeatCalculusData.gradLargeScaleApprox_eq {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) (n : ℕ) :
    gradLargeScaleApprox g n = (∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * f y) - heatSmooth 1 f 0 := by
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  unfold gradLargeScaleApprox
  rw [← H.heatSmooth_sub_heatSmooth_eq (by norm_num) (by linarith) 0,
    ← H.heatSmooth_sub_heatSmooth_eq (by norm_num) (by norm_num) 0,
    integral_heatKernel_mul_eq_heatSmooth]
  ring

/-! ## The candidate and its stationarity -/

variable {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- **The candidate stationary corrector** `φ_e − (φ_e)_∞`, written through `∇φ_e` alone. -/
def Corrector.stationaryPotential (φ : Corrector P e) (a : CoefficientField d Λ)
    (x : Vec d) : ℝ :=
  gradPotential (φ.grad a) x - gradLargeScaleLimit (φ.grad a)

theorem Corrector.measurable_stationaryPotential (φ : Corrector P e) :
    Measurable fun p : CoefficientField d Λ × Vec d => φ.stationaryPotential p.1 p.2 :=
  (measurable_gradPotential φ.measurable_grad).sub
    (measurable_gradLargeScaleLimit φ.measurable_grad)

/-- Almost surely `(φ_e ∗ Φ_{2^n})(x) → (φ_e)_∞` (`theorem_4_1_largeScaleLimit` at `s = 1`). -/
theorem Corrector.ae_tendsto_largeScaleLimit (hd : 3 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (he : euclideanNorm e < 1) (φ : Corrector P e) (x : Vec d) :
    ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y * φ.potential a y) atTop
      (𝓝 (φ.largeScaleLimit a)) := by
  obtain ⟨ε, hε, -, h⟩ := theorem_4_1_largeScaleLimit hd hΛ
  have h1 : 1 < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C, -, hC⟩ := h 1 one_pos h1
  exact (hC P hP e he φ x).1

/-- Almost surely, `φ̃_e(a) = φ_e(a) − (φ_e)_∞(a)` almost everywhere. -/
theorem Corrector.ae_stationaryPotential_eq (hd : 3 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (he : euclideanNorm e < 1) (φ : Corrector P e) :
    ∀ᵐ a ∂P, φ.stationaryPotential a =ᵐ[volume]
      fun x => φ.potential a x - φ.largeScaleLimit a := by
  filter_upwards [φ.ae_tendsto_largeScaleLimit hd hΛ hP he 0, φ.ae_heatCalculusData hΛ.le]
    with a hl H
  have hK : Tendsto (fun n => gradLargeScaleApprox (φ.grad a) n) atTop
      (𝓝 (φ.largeScaleLimit a - heatSmooth 1 (φ.potential a) 0)) := by
    simp only [H.gradLargeScaleApprox_eq]
    exact hl.sub_const _
  filter_upwards [H.ae_gradPotential_eq (by omega)] with x hx
  show φ.stationaryPotential a x = φ.potential a x - φ.largeScaleLimit a
  rw [Corrector.stationaryPotential, hx, gradLargeScaleLimit, hK.limUnder_eq]
  ring

/-- **Stationarity of the candidate** under the `ℤ^d` shifts. -/
theorem Corrector.isStationaryRandomField_stationaryPotential (hd : 3 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (he : euclideanNorm e < 1) (φ : Corrector P e) :
    IsStationaryRandomField P φ.stationaryPotential := by
  refine ⟨φ.measurable_stationaryPotential, fun z => ?_⟩
  set v := latticeShift z with hv
  have hT : MeasurePreserving (translate v) P P := ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hE := φ.ae_stationaryPotential_eq hd hΛ hP he
  have hq := hT.quasiMeasurePreserving
  filter_upwards [hE, hq.ae hE, φ.stationary z, φ.weak_gradient, hq.ae φ.weak_gradient,
    φ.ae_tendsto_largeScaleLimit hd hΛ hP he v,
    hq.ae (φ.ae_tendsto_largeScaleLimit hd hΛ hP he 0), hq.ae (φ.ae_heatCalculus hΛ.le)]
    with a hEa hETa hstat hw hwT hlv hl0T hHT
  -- the two potentials differ by a constant `κ`
  have hleft : HasWeakGradient Set.univ (fun x => φ.potential a (x + v))
      (φ.grad (translate v a)) := by
    have h1 : HasWeakGradient Set.univ (fun x => φ.potential a (x + v))
        (fun x => φ.grad a (x + v)) := by
      simpa only [add_comm] using hw.comp_add_left v
    refine hasWeakGradient_congr_ae isOpen_univ h1 (ae_eq_refl _) ?_
    rw [Measure.restrict_univ]
    exact hstat
  have hwf := hasWeakGradient_sub hleft hwT
  have hloc : LocallyIntegrable
      (fun x => φ.potential a (x + v) - φ.potential (translate v a) x) volume :=
    locallyIntegrableOn_univ.mp (hwf ⟨0, by omega⟩).1
  obtain ⟨κ, hκ⟩ := ae_eq_const_of_zero_weak_gradient hloc (fun l ψ hψ => by
    have h := (hwf l).2.2 ψ hψ
    simpa only [Measure.restrict_univ, Pi.sub_apply, sub_self, zero_mul, integral_zero,
      neg_zero] using h)
  -- the heat averages at the centre `v` for `a` and at `0` for `T_v a`
  have hheat : ∀ n : ℕ, (∫ y, heatKernel v ((2 : ℝ) ^ n) y * φ.potential a y) =
      (∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * φ.potential (translate v a) y) + κ := by
    intro n
    have hR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [show (∫ y, heatKernel v ((2 : ℝ) ^ n) y * φ.potential a y) =
        ∫ y, heatKernel v ((2 : ℝ) ^ n) (y + v) * φ.potential a (y + v) from
      (integral_add_right_eq_self (fun y => heatKernel v ((2 : ℝ) ^ n) y *
        φ.potential a y) v).symm]
    have e1 : (fun y => heatKernel v ((2 : ℝ) ^ n) (y + v) * φ.potential a (y + v)) =ᵐ[volume]
        fun y => heatKernel 0 ((2 : ℝ) ^ n) y * φ.potential (translate v a) y +
          κ * heatKernel 0 ((2 : ℝ) ^ n) y := by
      filter_upwards [hκ] with y hy
      have hK : heatKernel v ((2 : ℝ) ^ n) (y + v) = heatKernel 0 ((2 : ℝ) ^ n) y := by
        simp only [heatKernel, add_sub_cancel_right, sub_zero]
      have hy' : φ.potential a (y + v) = φ.potential (translate v a) y + κ := by
        have h : φ.potential a (y + v) - φ.potential (translate v a) y = κ := hy
        linarith
      rw [hK, hy']
      ring
    rw [integral_congr_ae e1, integral_add (hHT.2.1 0 _ hR)
      ((integrable_heatKernel 0 hR).const_mul κ), integral_const_mul, integral_heatKernel 0 hR,
      mul_one]
  have hLL : φ.largeScaleLimit a = φ.largeScaleLimit (translate v a) + κ := by
    have h2 : Tendsto (fun n : ℕ => ∫ y, heatKernel v ((2 : ℝ) ^ n) y * φ.potential a y) atTop
        (𝓝 (φ.largeScaleLimit (translate v a) + κ)) := by
      simp only [hheat]
      exact hl0T.add_const κ
    exact tendsto_nhds_unique hlv h2
  have hEa' : (fun x => φ.stationaryPotential a (x + v)) =ᵐ[volume]
      fun x => φ.potential a (x + v) - φ.largeScaleLimit a :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hEa
  filter_upwards [hEa', hETa, hκ] with x h1 h2 h3
  have h1' : φ.stationaryPotential a (x + v) = φ.potential a (x + v) - φ.largeScaleLimit a := h1
  have h2' : φ.stationaryPotential (translate v a) x =
      φ.potential (translate v a) x - φ.largeScaleLimit (translate v a) := h2
  have h3' : φ.potential a (x + v) - φ.potential (translate v a) x = κ := h3
  rw [h1', h2']
  linarith

/-! ## The unit cell -/

private theorem volume_unitCell_sc : volume (unitCell d) = 1 := by
  have h := volume_latticeCell_one (0 : LatticeIndex d)
  rw [latticeCell_one_eq_translate_unitCell] at h
  have hz : latticeShift (0 : LatticeIndex d) = 0 := by
    ext i
    simp [latticeShift]
  simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h

private theorem volumeReal_unitCell_sc : volume.real (unitCell d) = 1 := by
  rw [measureReal_def, volume_unitCell_sc, ENNReal.toReal_one]

private theorem unitCell_subset_ball_sc : unitCell d ⊆ ball (0 : Vec d) (2 + Real.sqrt d) := by
  intro x hx
  have hcoord (i : Fin d) : |x i| ≤ 1 := by
    have hi : x i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) := hx i (Set.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith [hi.1, hi.2]
  change euclideanNorm (x - 0) < 2 + Real.sqrt d
  have h := euclideanNorm_le_sqrt_mul_of_abs_le hcoord
  simp only [sub_zero, mul_one] at h ⊢
  linarith

private instance isProbabilityMeasure_unitCell_sc :
    IsProbabilityMeasure ((volume : Measure (Vec d)).restrict (unitCell d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCell_sc]⟩

/-- `∫_{□₀} (f − κ)² = ∫_{□₀} f² − 2κ ∫_{□₀} f + κ²` (`|□₀| = 1`). -/
theorem setIntegral_unitCell_sub_sq {f : Vec d → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (unitCell d))) (κ : ℝ) :
    ∫ x in unitCell d, (f x - κ) ^ 2 =
      (∫ x in unitCell d, f x ^ 2) - 2 * κ * (∫ x in unitCell d, f x) + κ ^ 2 := by
  have hfi : Integrable f ((volume : Measure (Vec d)).restrict (unitCell d)) :=
    hf.integrable one_le_two
  have hf2 := hf.integrable_sq
  have e : ∀ x, (f x - κ) ^ 2 = f x ^ 2 - 2 * κ * f x + κ ^ 2 := fun x => by ring
  simp_rw [e]
  rw [integral_add (f := fun x => f x ^ 2 - 2 * κ * f x) (g := fun _ => κ ^ 2)
      (hf2.sub (hfi.const_mul _)) (integrable_const _),
    integral_sub (f := fun x => f x ^ 2) (g := fun x => 2 * κ * f x) hf2 (hfi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- `(∫_{□₀} f)² ≤ ∫_{□₀} f²`. -/
theorem sq_setIntegral_unitCell_le {f : Vec d → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (unitCell d))) :
    (∫ x in unitCell d, f x) ^ 2 ≤ ∫ x in unitCell d, f x ^ 2 := by
  have h0 : 0 ≤ ∫ x in unitCell d, (f x - ∫ x in unitCell d, f x) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  rw [setIntegral_unitCell_sub_sq hf] at h0
  nlinarith

/-- `‖f − κ‖_{L²(□₀)} ≤ ‖f‖_{L²(□₀)} + |κ|`. -/
theorem sqrt_setIntegral_unitCell_sub_sq_le {f : Vec d → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Vec d)).restrict (unitCell d))) (κ : ℝ) :
    Real.sqrt (∫ x in unitCell d, (f x - κ) ^ 2) ≤
      Real.sqrt (∫ x in unitCell d, f x ^ 2) + |κ| := by
  set A := ∫ x in unitCell d, f x ^ 2 with hA
  set m := ∫ x in unitCell d, f x with hm
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hmA : |m| ≤ Real.sqrt A := Real.abs_le_sqrt (sq_setIntegral_unitCell_le hf)
  rw [setIntegral_unitCell_sub_sq hf]
  have hsq : A - 2 * κ * m + κ ^ 2 ≤ (Real.sqrt A + |κ|) ^ 2 := by
    have h1 : |κ * m| ≤ |κ| * Real.sqrt A := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hmA (abs_nonneg κ)
    have h2 := neg_abs_le (κ * m)
    have h3 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
    have h4 : |κ| ^ 2 = κ ^ 2 := sq_abs κ
    nlinarith
  calc Real.sqrt (A - 2 * κ * m + κ ^ 2) ≤ Real.sqrt ((Real.sqrt A + |κ|) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A + |κ| := Real.sqrt_sq (by positivity)

/-! ## (4.5) -/

/-- **(4.135) at `R = 1`** (Theorem 4.1, Step 2, `d ≥ 3`), the local input of (4.5):
`‖φ_e − (φ_e ∗ Φ_1)(0)‖_{L²(□₀)} ≤ O_{2+δ}(C)` with `δ` and `C` chosen before the law, for every
`S` and `e ∈ B₁`. In the book it comes from Lemma 4.19 at `R = 1` ((4.131)), the first term by
(4.133) and (4.132), the small scales by (4.134) and (3.87). -/
def Theorem41LocalBoundAtOne (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      AEOsBound P (fun a => Real.sqrt (∫ x in unitCell d, ((S.corrector e).potential a x -
        ∫ y, heatKernel 0 1 y * (S.corrector e).potential a y) ^ 2)) (2 + δ) C

/-- **Theorem 4.1, (4.5)** and the sentence before it, `d ≥ 3`, from (4.135) at `R = 1`
(`Theorem41LocalBoundAtOne`): there is a `ℤ^d`-stationary potential `φ_e` of `∇φ_e` with
`E[∫_{□₀} φ_e] = 0` and `‖φ_e‖_{L²(□₀)} ≤ O_{2+δ}(C)`, unique among the stationary potentials
with that normalization. The conclusion is the approved statement `theorem_4_1_stationaryCorrector`
(drafts/thm41-statements.lean). -/
theorem theorem_4_1_stationaryCorrector_of_localBound (hd : 3 ≤ d) (hΛ : 1 < Λ)
    (hloc : Theorem41LocalBoundAtOne d Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∃ φ : CoefficientField d Λ → Vec d → ℝ,
        IsStationaryRandomField P φ ∧
        (∀ᵐ a ∂P, HasWeakGradient Set.univ (φ a) ((S.corrector e).grad a)) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => φ a x ^ 2) (unitCell d) volume) ∧
        Integrable (fun a => ∫ x in unitCell d, φ a x) P ∧
        (∫ a, ∫ x in unitCell d, φ a x ∂volume ∂P) = 0 ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, φ a x ^ 2)) (2 + δ) C ∧
        ∀ ψ : CoefficientField d Λ → Vec d → ℝ, IsStationaryRandomField P ψ →
          (∀ᵐ a ∂P, HasWeakGradient Set.univ (ψ a) ((S.corrector e).grad a)) →
          Integrable (fun a => ∫ x in unitCell d, ψ a x) P →
          (∫ a, ∫ x in unitCell d, ψ a x ∂volume ∂P) = 0 →
          ∀ᵐ a ∂P, ψ a =ᵐ[volume] φ a := by
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hL⟩ := hloc
  obtain ⟨ε, hε, -, hlarge⟩ := theorem_4_1_largeScaleLimit hd hΛ
  -- an exponent `2 + δ₁` above `2` in the range of (4.132)
  set δ₁ : ℝ := ε ^ 2 / (4 * (1 + ε)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hs₁ : 2 + δ₁ < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) := by
    have hε1 : (1 + ε) ≠ 0 := by positivity
    have key : δ₁ * (2 * (2 + ε - 1)) = ε ^ 2 / 2 := by
      rw [hδ₁]
      field_simp
      ring
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [key, sq_pos_of_pos hε]
  obtain ⟨C₁, hC₁, hlim⟩ := hlarge (2 + δ₁) (by positivity) hs₁
  set δ : ℝ := min δ₀ δ₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hδ₁0
  have hs0 : 0 < 2 + δ := by linarith
  have hs1 : 1 ≤ 2 + δ := by linarith
  set κ₀ : ℝ := (2 * Real.exp 1 - 1) ^ (2 + δ)⁻¹ with hκ₀
  have hκ₀0 : 0 < κ₀ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set θ : ℝ := κ₀ * C₀ + κ₀ * C₁ with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hl2 : 0 < Real.log 2 ^ (2 + δ)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, θ + 2 * θ / Real.log 2 ^ (2 + δ)⁻¹, hδ0, by positivity, fun P hP S e he => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  set φ := S.corrector e with hφ
  have hGm := φ.measurable_stationaryPotential
  have hE := φ.ae_stationaryPotential_eq hd hΛ hP he
  have hGs := φ.isStationaryRandomField_stationaryPotential hd hΛ hP he
  set G := φ.stationaryPotential with hG
  -- square integrability on the cell
  have hφL2 : ∀ᵐ a ∂P, MemLp (φ.potential a) 2 (volume.restrict (unitCell d)) := by
    filter_upwards [φ.locally_square_integrable] with a ha
    exact (ha (2 + Real.sqrt d) (by positivity)).1.mono_measure
      (Measure.restrict_mono unitCell_subset_ball_sc le_rfl)
  have hGL2 : ∀ᵐ a ∂P, MemLp (G a) 2 (volume.restrict (unitCell d)) := by
    filter_upwards [hφL2, hE] with a ha hEa
    exact (ha.sub (memLp_const (φ.largeScaleLimit a))).ae_eq
      (Filter.EventuallyEq.symm (ae_restrict_of_ae (s := unitCell d) hEa))
  -- the bound before centring
  obtain ⟨Y₁, hY₁eq, hY₁b'⟩ := AEOsBound.exists_osBound (hL P hP S e he)
  obtain ⟨Y₂, hY₂eq, hY₂b'⟩ := AEOsBound.exists_osBound ((hlim P hP e he φ 0).2 0)
  have hY₁b := hY₁b'.mono_exponent hs0 (by linarith [min_le_left δ₀ δ₁])
  have hY₂b := hY₂b'.mono_exponent hs0 (by linarith [min_le_right δ₀ δ₁])
  simp only [pow_zero, Real.one_rpow, mul_one] at hY₂eq hY₂b
  have hYsum : OsBound P (fun a => Y₁ a + Y₂ a) (2 + δ) θ := osBound_add hY₁b hY₂b hs1
  set X : CoefficientField d Λ → ℝ := fun a => Real.sqrt (∫ x in unitCell d, G a x ^ 2)
    with hXdef
  have hXm : Measurable X :=
    ((hGm.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)).restrict (unitCell d))).measurable.sqrt
  have hXle : ∀ᵐ a ∂P, X a ≤ Y₁ a + Y₂ a := by
    filter_upwards [hE, hφL2, hY₁eq, hY₂eq] with a hEa hφa h1 h2
    set c := ∫ y, heatKernel 0 1 y * φ.potential a y with hc
    have e1 : ∫ x in unitCell d, G a x ^ 2 =
        ∫ x in unitCell d, ((φ.potential a x - c) - (φ.largeScaleLimit a - c)) ^ 2 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hEa] with x hx
      rw [hx]
      ring
    have h := sqrt_setIntegral_unitCell_sub_sq_le (f := fun x => φ.potential a x - c)
      (hφa.sub (memLp_const c)) (φ.largeScaleLimit a - c)
    show Real.sqrt (∫ x in unitCell d, G a x ^ 2) ≤ Y₁ a + Y₂ a
    rw [e1, ← h1, ← h2]
    exact h
  have hX : OsBound P X (2 + δ) θ := hYsum.of_le_ae hXm hXle
  obtain ⟨hXi, hXE⟩ := hX.integrable_and_integral_le hs1 (fun a => Real.sqrt_nonneg _)
  -- the cell means and the centring constant
  set m : CoefficientField d Λ → ℝ := fun a => ∫ x in unitCell d, G a x with hmdef
  have hmm : Measurable m := (hGm.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)).restrict (unitCell d))).measurable
  have hmX : ∀ᵐ a ∂P, |m a| ≤ X a := by
    filter_upwards [hGL2] with a ha
    exact Real.abs_le_sqrt (sq_setIntegral_unitCell_le ha)
  have hmi : Integrable m P :=
    hXi.mono' hmm.aestronglyMeasurable (hmX.mono fun a ha => by rwa [Real.norm_eq_abs])
  set c₀ : ℝ := ∫ a, m a ∂P with hc₀
  have hc₀le : |c₀| ≤ 2 * θ :=
    (abs_integral_le_integral_abs).trans ((integral_mono_ae hmi.abs hXi hmX).trans hXE)
  have hmean : (fun a => ∫ x in unitCell d, (G a x - c₀)) =ᵐ[P] fun a => m a - c₀ := by
    filter_upwards [hGL2] with a ha
    rw [integral_sub (ha.integrable one_le_two) (integrable_const c₀), setIntegral_const,
      volumeReal_unitCell_sc, one_smul]
  -- the seven conjuncts
  have hstat : IsStationaryRandomField P fun a x => G a x - c₀ := by
    refine ⟨hGm.sub measurable_const, fun z => ?_⟩
    filter_upwards [hGs.2 z] with a ha
    filter_upwards [ha] with x hx
    simp only [hx]
  have hwg : ∀ᵐ a ∂P, HasWeakGradient Set.univ (fun x => G a x - c₀) (φ.grad a) := by
    filter_upwards [hE, φ.weak_gradient] with a hEa hw
    have h1 := hasWeakGradient_sub_const Set.univ
      (hasWeakGradient_sub_const Set.univ hw (φ.largeScaleLimit a)) c₀
    refine hasWeakGradient_congr_ae isOpen_univ h1 ?_ (ae_eq_refl _)
    rw [Measure.restrict_univ]
    filter_upwards [hEa] with x hx
    simp only [hx]
  have hsq : ∀ᵐ a ∂P, IntegrableOn (fun x => (G a x - c₀) ^ 2) (unitCell d) volume := by
    filter_upwards [hGL2] with a ha
    exact (ha.sub (memLp_const c₀)).integrable_sq
  have hint : Integrable (fun a => ∫ x in unitCell d, (G a x - c₀)) P :=
    (hmi.sub (integrable_const c₀)).congr hmean.symm
  have hzero : (∫ a, ∫ x in unitCell d, (G a x - c₀) ∂volume ∂P) = 0 := by
    rw [integral_congr_ae hmean, integral_sub hmi (integrable_const c₀), integral_const,
      probReal_univ, one_smul, sub_self]
  have hFm : Measurable fun a => Real.sqrt (∫ x in unitCell d, (G a x - c₀) ^ 2) :=
    (((hGm.sub measurable_const).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)).restrict (unitCell d))).measurable.sqrt
  have hc : OsBound P (fun _ => |c₀|) (2 + δ) (2 * θ / Real.log 2 ^ (2 + δ)⁻¹) :=
    osBound_of_le_const measurable_const hs0 (by positivity)
      (Eventually.of_forall fun _ => hc₀le)
  have hbound : OsBound P (fun a => Real.sqrt (∫ x in unitCell d, (G a x - c₀) ^ 2)) (2 + δ)
      (θ + 2 * θ / Real.log 2 ^ (2 + δ)⁻¹) := by
    refine (osBound_add hX hc hs1).of_le_ae hFm ?_
    filter_upwards [hGL2] with a ha
    exact sqrt_setIntegral_unitCell_sub_sq_le ha c₀
  refine ⟨fun a x => G a x - c₀, hstat, hwg, hsq, hint, hzero, hbound, ?_⟩
  intro ψ hψ hgψ hiψ hmψ
  exact ae_eq_of_stationary_potential (by omega) hP hψ hstat hgψ hwg hiψ hint hmψ hzero

end QSH
