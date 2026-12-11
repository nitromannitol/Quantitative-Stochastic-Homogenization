import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityBounds
import QuantitativeStochasticHomogenization.AppE.GreenSemigroup
import QuantitativeStochasticHomogenization.AppE.GreenBoundsOfE1
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.AppD.HeatSmoothing

/-!
# The semigroup identity for the solution (9.2)

Library FILL for `semigroupSolution_regular_statement` (batch b16, AKM.txt 21516–21526), second
piece. For one coefficient field, with the parabolic Green function `P` and the bounds (E.7) and
(E.8) of Proposition E.1:

* `lintegral_gradY_le`: at EVERY time `t > 0`, `∫ |∇_yP(t, x, y)| dy ≤ M(t)` uniformly in `x`
  (`gradYBound`). The slice `∇_yP(t, x, ·)` is pinned at every `t` only as a weak gradient, and
  (E.8) bounds `∇_yP` in space-time. The semigroup property `P(t) = P(t - s) P(s)`, averaged over
  `s` in a window, writes `∇_yP(t, x, ·)` as a space-time superposition of the `∇_yP(s, z, ·)`
  (`gradY_ae_eq_superposition`, from `hasWeakGradient_superposition` and the uniqueness of weak
  gradients), and (E.8) bounds the superposition (`lintegral_gradY_slab_le`).
* `abs_kernelSolution_le`: the solution `u(t, x) = -∫ g(y) · ∇_yP(t, x, y) dy` is bounded by `M(t)`.
* `kernelSolution_semigroup`: `u(t, x) = ∫ P(t - s, x, z) u(s, z) dz` for `0 < s < t`, the first
  equality of (9.29) (AKM.txt 22050–22060); for the random field, `semigroupSolution_semigroup`
  (from Proposition E.1).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace SemigroupRegularity

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem euclideanSq_nonneg' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem abs_dot_le_euclideanNorm (a b : Vec d) :
    |dot a b| ≤ euclideanNorm a * euclideanNorm b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (euclideanSq_nonneg' a)]
  apply Real.abs_le_sqrt
  simpa [dot, euclideanSq, sq] using h

private theorem enorm_apply_le_ofReal_euclideanNorm (v : Vec d) (i : Fin d) :
    ‖v i‖ₑ ≤ ENNReal.ofReal (euclideanNorm v) := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_apply_le_euclideanNorm'' v i)

/-- `|v| ≤ Σᵢ |vᵢ|`, in `ℝ≥0∞`. -/
private theorem ofReal_euclideanNorm_le_sum (v : Vec d) :
    ENNReal.ofReal (euclideanNorm v) ≤ ∑ i, ‖v i‖ₑ := by
  calc ENNReal.ofReal (euclideanNorm v) ≤ ENNReal.ofReal (∑ i, |v i|) :=
        ENNReal.ofReal_le_ofReal (euclideanNorm_le_sum_abs_apply v)
    _ = ∑ i, ‖v i‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
        simp only [Real.enorm_eq_ofReal_abs]

/-- **Uniqueness of weak gradients in `ℝ^d`.** -/
private theorem hasWeakGradient_ae_eq_univ {f : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d}
    (H₁ : HasWeakGradient univ f g₁) (H₂ : HasWeakGradient univ f g₂) :
    g₁ =ᵐ[volume] g₂ := by
  have hcomp : ∀ i : Fin d, ∀ᵐ x ∂(volume : Measure (Vec d)), g₁ x i = g₂ x i := by
    intro i
    have hloc : LocallyIntegrableOn (fun x => g₁ x i - g₂ x i) univ volume :=
      (H₁ i).2.1.sub (H₂ i).2.1
    have h0 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun ψ hψ hψc hψU => by
        have htest : IsSpatialTest univ ψ := ⟨hψ, hψc, hψU⟩
        have e1 := (H₁ i).2.2 ψ htest
        have e2 := (H₂ i).2.2 ψ htest
        have i1 : IntegrableOn (fun x => g₁ x i * ψ x) univ :=
          integrableOn_mul_spatialTest (H₁ i).2.1 htest
        have i2 : IntegrableOn (fun x => g₂ x i * ψ x) univ :=
          integrableOn_mul_spatialTest (H₂ i).2.1 htest
        rw [Measure.restrict_univ] at e1 e2
        rw [integrableOn_univ] at i1 i2
        have hsplit : ∫ x, g₁ x i * ψ x = ∫ x, g₂ x i * ψ x := by linarith
        calc ∫ x, ψ x • (g₁ x i - g₂ x i) = ∫ x, (g₁ x i * ψ x - g₂ x i * ψ x) := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              simp only [smul_eq_mul]
              ring
          _ = 0 := by rw [integral_sub i1 i2, hsplit, sub_self]
    filter_upwards [h0] with x hx
    exact sub_eq_zero.1 (hx (mem_univ x))
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  funext i
  exact hx i

/-! ## Superpositions of weak gradients -/

private theorem integrable_kernel_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ]
    {K : Ω → ℝ} {F : Ω → Vec d → ℝ} (hK : Measurable K)
    (hF : Measurable (fun q : Ω × Vec d => F q.1 q.2))
    (hfin : ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y, ‖F ω y‖ₑ) ∂ρ < ⊤) :
    Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2) (ρ.prod volume) := by
  have hm : Measurable (fun q : Ω × Vec d => K q.1 * F q.1 q.2) := (hK.comp measurable_fst).mul hF
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have e : ∫⁻ q, ‖K q.1 * F q.1 q.2‖ₑ ∂(ρ.prod volume) =
      ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y, ‖F ω y‖ₑ) ∂ρ := by
    rw [lintegral_prod _ hm.enorm.aemeasurable]
    refine lintegral_congr fun ω => ?_
    simp only [enorm_mul]
    exact lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id)).enorm
  show ∫⁻ q, ‖K q.1 * F q.1 q.2‖ₑ ∂(ρ.prod volume) < ⊤
  rw [e]
  exact hfin

/-- **Weak gradient of a superposition**: if `DF(ω, ·)` is the weak gradient of `F(ω, ·)` in `ℝ^d`
for `ρ`-a.e. `ω`, and `∫ |K| ∫ |F|`, `∫ |K| ∫ |DF|` are finite, then `∫ K(ω) DF(ω, ·) dρ(ω)` is the
weak gradient of `∫ K(ω) F(ω, ·) dρ(ω)` (Fubini against each test function). -/
theorem hasWeakGradient_superposition {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ]
    {K : Ω → ℝ} {F : Ω → Vec d → ℝ} {DF : Ω → Vec d → Vec d}
    (hK : Measurable K) (hF : Measurable (fun q : Ω × Vec d => F q.1 q.2))
    (hDF : Measurable (fun q : Ω × Vec d => DF q.1 q.2))
    (hKF : ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y, ‖F ω y‖ₑ) ∂ρ < ⊤)
    (hKDF : ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y, ENNReal.ofReal (euclideanNorm (DF ω y))) ∂ρ < ⊤)
    (hgrad : ∀ᵐ ω ∂ρ, HasWeakGradient univ (F ω) (DF ω)) :
    HasWeakGradient univ (fun y => ∫ ω, K ω * F ω y ∂ρ)
      (fun y i => ∫ ω, K ω * DF ω y i ∂ρ) := by
  intro i
  have hI : Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2) (ρ.prod volume) :=
    integrable_kernel_mul hK hF hKF
  have hDi : Measurable (fun q : Ω × Vec d => DF q.1 q.2 i) := (measurable_pi_apply i).comp hDF
  have hJ : Integrable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i) (ρ.prod volume) := by
    refine integrable_kernel_mul (F := fun ω y => DF ω y i) hK hDi
      (lt_of_le_of_lt (lintegral_mono fun ω => ?_) hKDF)
    exact mul_le_mul_of_nonneg_left
      (lintegral_mono fun y => enorm_apply_le_ofReal_euclideanNorm _ _) zero_le
  refine ⟨hI.integral_prod_right.locallyIntegrable.locallyIntegrableOn _,
    hJ.integral_prod_right.locallyIntegrable.locallyIntegrableOn _, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, -⟩ := hφ
  have hψc : Continuous (fun x => coordinateDerivative i φ x) :=
    continuous_coordinateDerivative (hφs.of_le (by simp)) i
  obtain ⟨Cψ, hCψ⟩ := hψc.bounded_above_of_compact_support
    (hasCompactSupport_coordinateDerivative hφc i)
  obtain ⟨Cφ, hCφ⟩ := hφs.continuous.bounded_above_of_compact_support hφc
  rw [Measure.restrict_univ]
  have h1 : Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2 * coordinateDerivative i φ q.2)
      (ρ.prod volume) :=
    hI.mul_bdd (hψc.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => hCψ q.2)
  have h2 : Integrable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i * φ q.2) (ρ.prod volume) :=
    hJ.mul_bdd (hφs.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => hCφ q.2)
  calc ∫ y, (∫ ω, K ω * F ω y ∂ρ) * coordinateDerivative i φ y
      = ∫ y, ∫ ω, K ω * F ω y * coordinateDerivative i φ y ∂ρ ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ ω, ∫ y, K ω * F ω y * coordinateDerivative i φ y ∂volume ∂ρ :=
        (integral_integral_swap (f := fun ω y => K ω * F ω y * coordinateDerivative i φ y)
          h1).symm
    _ = ∫ ω, -(∫ y, K ω * DF ω y i * φ y) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad] with ω hω
        have e := (hω i).2.2 φ ⟨hφs, hφc, subset_univ _⟩
        rw [Measure.restrict_univ] at e
        calc ∫ y, K ω * F ω y * coordinateDerivative i φ y
            = K ω * ∫ y, F ω y * coordinateDerivative i φ y := by
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only
              ring
          _ = -∫ y, K ω * DF ω y i * φ y := by
              rw [e, mul_neg, ← integral_const_mul]
              congr 1
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only
              ring
    _ = -∫ ω, ∫ y, K ω * DF ω y i * φ y ∂volume ∂ρ := integral_neg _
    _ = -∫ y, (∫ ω, K ω * DF ω y i ∂ρ) * φ y := by
        rw [integral_integral_swap (f := fun ω y => K ω * DF ω y i * φ y) h2]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact integral_mul_const _ _

/-! ## The Green function at positive times -/

/-- `G` at positive times, `0` at the other times: a measurable version of the kernel. -/
def greenPos (G : ℝ → Vec d → Vec d → ℝ) (s : ℝ) (x y : Vec d) : ℝ :=
  if 0 < s then G s x y else 0

theorem greenPos_of_pos {G : ℝ → Vec d → Vec d → ℝ} {s : ℝ} (hs : 0 < s) (x y : Vec d) :
    greenPos G s x y = G s x y := by
  simp [greenPos, hs]

/-- `greenPos G` is measurable when `G` is continuous at positive times. -/
theorem measurable_greenPos {G : ℝ → Vec d → Vec d → ℝ}
    (hG : ContinuousOn (fun p : ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ)) :
    Measurable (fun p : ℝ × Vec d × Vec d => greenPos G p.1 p.2.1 p.2.2) := by
  classical
  have e : (fun p : ℝ × Vec d × Vec d => greenPos G p.1 p.2.1 p.2.2) =
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d × Vec d))).piecewise (fun p => G p.1 p.2.1 p.2.2)
        (fun _ => 0) := by
    funext p
    by_cases h : 0 < p.1 <;> simp [greenPos, Set.piecewise, h]
  rw [e]
  exact hG.measurable_piecewise continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)

/-- **The bound (E.7)** (AKM.txt 30204–30258, Proposition E.1) with constants `C`, `α`:
`|P(t, x, y)| ≤ C t^{-d/2} exp(-α|x - y|²/(4t))` for `t > 0`. -/
def HasGaussianBound (G : ℝ → Vec d → Vec d → ℝ) (C α : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
    |G t x y| ≤ C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}

theorem greenPos_nonneg (hG : IsParabolicGreenFunction a G DxG DyG) (s : ℝ) (x y : Vec d) :
    0 ≤ greenPos G s x y := by
  unfold greenPos
  split_ifs with h
  · exact hG.nonneg s h x y
  · exact le_rfl

/-- `y ↦ P(τ, x, y)` is continuous for `τ > 0`. -/
theorem continuous_green_snd (hG : IsParabolicGreenFunction a G DxG DyG) {τ : ℝ} (hτ : 0 < τ)
    (x : Vec d) : Continuous (G τ x) :=
  hG.continuousOn.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    fun _ => ⟨hτ, mem_univ _⟩

/-- `x ↦ P(τ, x, y)` is continuous for `τ > 0`. -/
theorem continuous_green_fst (hG : IsParabolicGreenFunction a G DxG DyG) {τ : ℝ} (hτ : 0 < τ)
    (y : Vec d) : Continuous (fun x => G τ x y) :=
  hG.continuousOn.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    fun _ => ⟨hτ, mem_univ _⟩

/-- `y ↦ P(τ, x, y)` is integrable for `τ > 0` (mass `1`, (E.4)). -/
theorem integrable_green_snd (hG : IsParabolicGreenFunction a G DxG DyG) {τ : ℝ} (hτ : 0 < τ)
    (x : Vec d) : Integrable (G τ x) := by
  refine ⟨(continuous_green_snd hG hτ x).aestronglyMeasurable, ?_⟩
  show ∫⁻ y, ‖G τ x y‖ₑ < ⊤
  simp_rw [Real.enorm_eq_ofReal_abs]
  rw [hG.mass_snd τ hτ x]
  exact ENNReal.one_lt_top

/-- (E.7) bounds `P(s, ·, ·)` by `C s^{-d/2}`. -/
theorem abs_green_le (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 ≤ α) {s : ℝ}
    (hs : 0 < s) (z y : Vec d) : |G s z y| ≤ C * s ^ (-(d : ℝ) / 2) := by
  have hq := euclideanSq_nonneg' (z - y)
  calc |G s z y| ≤ C * s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (z - y) / (4 * s)) :=
        hGa s hs z y
    _ ≤ C * s ^ (-(d : ℝ) / 2) * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    _ = C * s ^ (-(d : ℝ) / 2) := mul_one _

/-- **The semigroup property in `ℝ≥0∞`**: `∫ P(t - s, x, z) P(s, z, y) dz = P(t, x, y)`,
`0 < s < t`. -/
theorem lintegral_green_mul_green (hG : IsParabolicGreenFunction a G DxG DyG)
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 ≤ α) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (x y : Vec d) :
    ∫⁻ z, ENNReal.ofReal (G (t - s) x z * G s z y) = ENNReal.ofReal (G t x y) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hint : Integrable (fun z => G (t - s) x z * G s z y) :=
    (integrable_green_snd hG hts x).mul_bdd (continuous_green_fst hG hs y).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_green_le hGa hC hα hs z y)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
      mul_nonneg (hG.nonneg _ hts _ _) (hG.nonneg _ hs _ _)),
    ← parabolicGreenFunction_semigroup a hG hts hs x y, sub_add_cancel]

/-! ## The gradient `∇_yP(t, x, ·)` as a superposition -/

/-- **`∇_yP(t, x, ·)` as a superposition**: for a probability measure `ν` on times in `(0, t)`,
`∇_yP(t, x, y) = ∫∫ P(t - s, x, z) ∇_yP(s, z, y) dz dν(s)` for a.e. `y`, as soon as the right side
is absolutely integrable. The semigroup property writes `P(t, x, ·)` as the same superposition of
the `P(s, z, ·)`; `hasWeakGradient_superposition` and the uniqueness of weak gradients. -/
theorem gradY_ae_eq_superposition (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t) (x : Vec d)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ s ∂ν, s ∈ Ioo 0 t)
    (hfin : ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
        (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) ∂(ν.prod volume) < ⊤) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), DyG t x y = fun i =>
      ∫ p : ℝ × Vec d, greenPos G (t - p.1) x p.2 * DyG p.1 p.2 y i ∂(ν.prod volume) := by
  have hGm := measurable_greenPos hG.continuousOn
  have hK : Measurable (fun p : ℝ × Vec d => greenPos G (t - p.1) x p.2) :=
    hGm.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hF : Measurable (fun q : (ℝ × Vec d) × Vec d => greenPos G q.1.1 q.1.2 q.2) :=
    hGm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hDF : Measurable (fun q : (ℝ × Vec d) × Vec d => DyG q.1.1 q.1.2 q.2) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hpos : ∀ᵐ p ∂(ν.prod (volume : Measure (Vec d))), p.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae hν
  have hmass : ∀ (s : ℝ) (z : Vec d), ∫⁻ y, ‖greenPos G s z y‖ₑ ≤ 1 := by
    intro s z
    by_cases hs : 0 < s
    · simp_rw [greenPos_of_pos hs, Real.enorm_eq_ofReal_abs]
      rw [hG.mass_snd s hs z]
    · simp [greenPos, hs]
  have hKmass : ∫⁻ p, ‖greenPos G (t - p.1) x p.2‖ₑ ∂(ν.prod volume) ≤ 1 := by
    rw [lintegral_prod _ hK.enorm.aemeasurable]
    calc ∫⁻ s, ∫⁻ z, ‖greenPos G (t - (s, z).1) x (s, z).2‖ₑ ∂volume ∂ν ≤ ∫⁻ _s, 1 ∂ν :=
          lintegral_mono fun s => hmass (t - s) x
      _ = 1 := by simp
  have hKF : ∫⁻ p, ‖greenPos G (t - p.1) x p.2‖ₑ * (∫⁻ y, ‖greenPos G p.1 p.2 y‖ₑ)
      ∂(ν.prod volume) < ⊤ := by
    refine lt_of_le_of_lt (le_trans (lintegral_mono fun p => ?_) hKmass) ENNReal.one_lt_top
    calc ‖greenPos G (t - p.1) x p.2‖ₑ * ∫⁻ y, ‖greenPos G p.1 p.2 y‖ₑ
        ≤ ‖greenPos G (t - p.1) x p.2‖ₑ * 1 := by gcongr; exact hmass _ _
      _ = _ := mul_one _
  have hgrad : ∀ᵐ p ∂(ν.prod (volume : Measure (Vec d))),
      HasWeakGradient univ (greenPos G p.1 p.2) (DyG p.1 p.2) := by
    filter_upwards [hpos] with p hp
    have e : greenPos G p.1 p.2 = G p.1 p.2 := funext fun y => greenPos_of_pos hp.1 _ _
    rw [e]
    exact hY p.1 hp.1 p.2
  have hsup := hasWeakGradient_superposition (ρ := ν.prod (volume : Measure (Vec d)))
    (F := fun p y => greenPos G p.1 p.2 y) (DF := fun p y => DyG p.1 p.2 y) hK hF hDF hKF hfin
    hgrad
  have hfun : (fun y => ∫ p, greenPos G (t - p.1) x p.2 * greenPos G p.1 p.2 y
      ∂(ν.prod volume)) = G t x := by
    funext y
    have hmy : Measurable
        (fun p : ℝ × Vec d => greenPos G (t - p.1) x p.2 * greenPos G p.1 p.2 y) :=
      hK.mul (hF.comp (measurable_id.prodMk measurable_const))
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p =>
        mul_nonneg (greenPos_nonneg hG _ _ _) (greenPos_nonneg hG _ _ _)) hmy.aestronglyMeasurable,
      lintegral_prod _ hmy.ennreal_ofReal.aemeasurable]
    have e : ∫⁻ s, ∫⁻ z, ENNReal.ofReal (greenPos G (t - (s, z).1) x (s, z).2 *
        greenPos G (s, z).1 (s, z).2 y) ∂volume ∂ν = ∫⁻ _s, ENNReal.ofReal (G t x y) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hν] with s hs
      have hts : 0 < t - s := sub_pos.2 hs.2
      show ∫⁻ z, ENNReal.ofReal (greenPos G (t - s) x z * greenPos G s z y) = _
      simp_rw [greenPos_of_pos hts, greenPos_of_pos hs.1]
      exact lintegral_green_mul_green hG hGa hC hα hs.1 hs.2 x y
    rw [e, lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (hG.nonneg t ht x y)]
  rw [hfun] at hsup
  exact hasWeakGradient_ae_eq_univ (hY t ht x) hsup

/-- The bound of `∫ |∇_yP(t, x, ·)|` by the superposition of `gradY_ae_eq_superposition`. -/
theorem lintegral_gradY_le_superposition (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t) (x : Vec d)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ s ∂ν, s ∈ Ioo 0 t)
    (hfin : ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
        (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) ∂(ν.prod volume) < ⊤) :
    ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG t x y)) ≤
      d * ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
        (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) ∂(ν.prod volume) := by
  set ρ := ν.prod (volume : Measure (Vec d)) with hρ
  have hrep := gradY_ae_eq_superposition hG hY hm hGa hC hα ht x hν hfin
  have hK : Measurable (fun p : ℝ × Vec d => greenPos G (t - p.1) x p.2) :=
    (measurable_greenPos hG.continuousOn).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hE : Measurable (Function.uncurry fun (y : Vec d) (p : ℝ × Vec d) =>
      ‖greenPos G (t - p.1) x p.2‖ₑ * ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) := by
    rw [Function.uncurry_def]
    exact (hK.comp measurable_snd).enorm.mul (ENNReal.measurable_ofReal.comp
      (PDE.continuous_vecEuclideanNorm.measurable.comp
        (hm.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)))))
  have hpt : ∀ᵐ y ∂(volume : Measure (Vec d)), ENNReal.ofReal (euclideanNorm (DyG t x y)) ≤
      d * ∫⁻ p, ‖greenPos G (t - p.1) x p.2‖ₑ *
        ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y)) ∂ρ := by
    filter_upwards [hrep] with y hy
    rw [hy]
    refine (ofReal_euclideanNorm_le_sum _).trans ?_
    calc ∑ i : Fin d, ‖∫ p, greenPos G (t - p.1) x p.2 * DyG p.1 p.2 y i ∂ρ‖ₑ
        ≤ ∑ _i : Fin d, ∫⁻ p, ‖greenPos G (t - p.1) x p.2‖ₑ *
            ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y)) ∂ρ := by
          refine Finset.sum_le_sum fun i _ => (enorm_integral_le_lintegral_enorm _).trans ?_
          refine lintegral_mono fun p => ?_
          rw [enorm_mul]
          gcongr
          exact enorm_apply_le_ofReal_euclideanNorm _ _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG t x y))
      ≤ ∫⁻ y, d * ∫⁻ p, ‖greenPos G (t - p.1) x p.2‖ₑ *
          ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y)) ∂ρ := lintegral_mono_ae hpt
    _ = d * ∫⁻ y, ∫⁻ p, ‖greenPos G (t - p.1) x p.2‖ₑ *
          ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y)) ∂ρ :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d)
    _ = d * ∫⁻ p, ∫⁻ y, ‖greenPos G (t - p.1) x p.2‖ₑ *
          ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y)) ∂volume ∂ρ := by
        rw [lintegral_lintegral_swap hE.aemeasurable]
    _ = _ := by
        congr 1
        refine lintegral_congr fun p => ?_
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (PDE.continuous_vecEuclideanNorm.measurable.comp
            (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))))

/-! ## The bound at every time -/

/-- The constant of `lintegral_gradY_le`: `M(t) = d ℓ⁻¹ K(t/2) A(t)`, with `ℓ = t/8` the length
of the time window, `K(t/2) = (√(t/2)/2) C (4π/α)^{d/2}` the slab bound of
`lintegral_gradY_slab_le` and `A(t) = C (t/2)^{-d/2} (4πt/α)^{d/2}` the mass of the Gaussian bound
of `P(t - s, x, ·)`, `s` in the window. It is a constant times `t^{-1/2}`. -/
def gradYBound (d : ℕ) (C α t : ℝ) : ℝ :=
  d * ((Real.sqrt (t / 2) / 2) ^ 2)⁻¹ *
    (Real.sqrt (t / 2) / 2 * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
    (C * (t / 2) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2))

theorem gradYBound_nonneg (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    0 ≤ gradYBound d C α t := by
  unfold gradYBound
  positivity

/-- **`∇_yP(t, x, ·)` is integrable at every time `t > 0`, uniformly in `x`**:
`∫ |∇_yP(t, x, y)| dy ≤ M(t)` (`gradYBound`), from (E.7) and (E.8). The superposition of
`gradY_ae_eq_superposition` over the window `s ∈ (3t/8, t/2)`, `ν` the normalized Lebesgue measure;
`P(t - s, x, z) ≤ C (t/2)^{-d/2} e^{-α|x - z|²/(4t)}` on the window and the slab bound
`lintegral_gradY_slab_le` at the time `t/2`. -/
theorem lintegral_gradY_le (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound DyG C α) (hC : 0 ≤ C)
    (hα : 0 < α) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG t x y)) ≤ ENNReal.ofReal (gradYBound d C α t) := by
  set τ : ℝ := t / 2 with hτdef
  have hτ : 0 < τ := by positivity
  set r : ℝ := Real.sqrt τ / 2 with hrdef
  set ℓ : ℝ := r ^ 2 with hℓdef
  have hℓ : ℓ = t / 8 := by
    rw [hℓdef, hrdef, div_pow, Real.sq_sqrt hτ.le, hτdef]; ring
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  set W : Set ℝ := Ioo (τ - r ^ 2) τ with hWdef
  have hW : W ⊆ Ioo 0 t := fun s hs => by
    have h1 := hs.1; have h2 := hs.2
    rw [← hℓdef, hℓ, hτdef] at h1
    rw [hτdef] at h2
    exact ⟨by linarith, by linarith⟩
  set ν : Measure ℝ := ENNReal.ofReal ℓ⁻¹ • volume.restrict W with hνdef
  have hνprob : IsProbabilityMeasure ν := ⟨by
    rw [hνdef, Measure.smul_apply, Measure.restrict_apply_univ, hWdef, Real.volume_Ioo,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hℓ0.le), sub_sub_cancel, ← hℓdef,
      inv_mul_cancel₀ hℓ0.ne', ENNReal.ofReal_one]⟩
  have hν : ∀ᵐ s ∂ν, s ∈ Ioo 0 t :=
    Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hW hs) _
  set A : ℝ := C * (t / 2) ^ (-(d : ℝ) / 2) with hAdef
  have hA : 0 ≤ A := by positivity
  set Ks : ℝ := r * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hKsdef
  have hKs : 0 ≤ Ks := by positivity
  set Gs : ℝ := (4 * Real.pi * t / α) ^ ((d : ℝ) / 2) with hGsdef
  -- measurability
  have hK : Measurable (fun p : ℝ × Vec d => greenPos G (t - p.1) x p.2) :=
    (measurable_greenPos hG.continuousOn).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hDm : Measurable (fun q : (ℝ × Vec d) × Vec d =>
      ENNReal.ofReal (euclideanNorm (DyG q.1.1 q.1.2 q.2))) :=
    ENNReal.measurable_ofReal.comp (PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))
  have hD : Measurable
      (fun p : ℝ × Vec d => ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) :=
    hDm.lintegral_prod_right'
  set Γ : Vec d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (A * Real.exp (-α * euclideanSq (x - z) / (4 * t))) with hΓdef
  have hsq : Continuous (fun z : Vec d => euclideanSq (x - z)) := by
    unfold euclideanSq dot
    fun_prop
  have hΓm : Measurable Γ :=
    ENNReal.measurable_ofReal.comp ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul hsq).div_const _))).measurable)
  -- the kernel on the window
  have hKΓ : ∀ s ∈ W, ∀ z : Vec d, ‖greenPos G (t - s) x z‖ₑ ≤ Γ z := by
    intro s hs z
    have hs' := hW hs
    have hts : 0 < t - s := sub_pos.2 hs'.2
    have hsτ : s < τ := hs.2
    rw [greenPos_of_pos hts, Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((hGa (t - s) hts x z).trans ?_)
    have hq := euclideanSq_nonneg' (x - z)
    have hpow : (t - s) ^ (-(d : ℝ) / 2) ≤ (t / 2) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hτdef] at hsτ; linarith)
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hexp : Real.exp (-α * euclideanSq (x - z) / (4 * (t - s))) ≤
        Real.exp (-α * euclideanSq (x - z) / (4 * t)) := by
      apply Real.exp_le_exp.2
      rw [neg_mul, neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [hs'.1]))
    rw [hAdef, mul_assoc C, mul_assoc C]
    gcongr
  -- the slab bound at the time `τ`
  have hslab : ∀ z : Vec d, ∫⁻ s in W, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG s z y)) ≤
      ENNReal.ofReal Ks := by
    intro z
    have hmz : AEMeasurable (fun z' : Vec d × ℝ => ENNReal.ofReal (euclideanNorm (DyG z'.2 z z'.1)))
        ((volume : Measure (Vec d)).prod (volume.restrict W)) :=
      (ENNReal.measurable_ofReal.comp (PDE.continuous_vecEuclideanNorm.measurable.comp
        (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))))).aemeasurable
    have h := lintegral_gradY_slab_le hB hm hC hα hτ z
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm _ hmz] at h
    exact h
  have hgauss : ∫⁻ z, Γ z = ENNReal.ofReal A * ENNReal.ofReal Gs := by
    have e : ∀ z, Γ z = ENNReal.ofReal A *
        ENNReal.ofReal (Real.exp (-α * euclideanSq (z - x) / (4 * t))) := fun z => by
      show ENNReal.ofReal (A * Real.exp (-α * euclideanSq (x - z) / (4 * t))) = _
      rw [euclideanSq_sub_comm, ENNReal.ofReal_mul hA]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_euclideanSq_sub hα ht x]
  -- the chain
  have hchain : ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
      (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) ∂(ν.prod volume) ≤
      ENNReal.ofReal ℓ⁻¹ * (ENNReal.ofReal Ks * (ENNReal.ofReal A * ENNReal.ofReal Gs)) := by
    have hKD : Measurable (fun p : ℝ × Vec d => ‖greenPos G (t - p.1) x p.2‖ₑ *
        ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) := hK.enorm.mul hD
    rw [lintegral_prod _ hKD.aemeasurable, hνdef, lintegral_smul_measure, smul_eq_mul]
    gcongr
    calc ∫⁻ s in W, ∫⁻ z, ‖greenPos G (t - (s, z).1) x (s, z).2‖ₑ *
          ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG (s, z).1 (s, z).2 y))
        ≤ ∫⁻ s in W, ∫⁻ z, Γ z * ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG s z y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          refine lintegral_mono fun z => ?_
          gcongr
          exact hKΓ s hs z
      _ = ∫⁻ z, ∫⁻ s in W, Γ z * ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG s z y)) :=
          lintegral_lintegral_swap ((hΓm.comp measurable_snd).mul
            (hD.comp (measurable_fst.prodMk measurable_snd))).aemeasurable
      _ = ∫⁻ z, Γ z * ∫⁻ s in W, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG s z y)) := by
          refine lintegral_congr fun z => ?_
          exact lintegral_const_mul _ (hD.comp (measurable_id.prodMk measurable_const))
      _ ≤ ∫⁻ z, Γ z * ENNReal.ofReal Ks := lintegral_mono fun z => by gcongr; exact hslab z
      _ = ENNReal.ofReal Ks * (ENNReal.ofReal A * ENNReal.ofReal Gs) := by
          rw [lintegral_mul_const _ hΓm, hgauss, mul_comm]
  have hfin : ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
      (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) ∂(ν.prod volume) < ⊤ :=
    lt_of_le_of_lt hchain (by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)))
  refine (lintegral_gradY_le_superposition hG hY hm hGa hC hα.le ht x hν hfin).trans ?_
  have e : ENNReal.ofReal (gradYBound d C α t) = (d : ℝ≥0∞) * (ENNReal.ofReal ℓ⁻¹ *
      (ENNReal.ofReal Ks * (ENNReal.ofReal A * ENNReal.ofReal Gs))) := by
    have e' : gradYBound d C α t = d * (ℓ⁻¹ * (Ks * (A * Gs))) := by
      simp only [gradYBound, hℓdef, hrdef, hKsdef, hAdef, hGsdef, hτdef]
      ring
    rw [e', ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (inv_nonneg.2 hℓ0.le), ENNReal.ofReal_mul hKs, ENNReal.ofReal_mul hA]
  exact (mul_le_mul_of_nonneg_left hchain zero_le).trans e.symm.le

/-! ## The solution (9.2) for one coefficient field -/

/-- The solution (9.2) of (9.1) for one coefficient field: `u(t, x) = -∫ g(y) · ∇_yP(t, x, y) dy`
(`semigroupSolution g DyG a = kernelSolution (g a) (DyG a)`). -/
def kernelSolution (g : Vec d → Vec d) (DyG : ℝ → Vec d → Vec d → Vec d) (t : ℝ) (x : Vec d) : ℝ :=
  -∫ y, dot (g y) (DyG t x y)

theorem semigroupSolution_eq_kernelSolution {Λ' : ℝ}
    (g : CoefficientField d Λ' → Vec d → Vec d)
    (DyG' : CoefficientField d Λ' → ℝ → Vec d → Vec d → Vec d) (a' : CoefficientField d Λ') :
    semigroupSolution g DyG' a' = kernelSolution (g a') (DyG' a') :=
  rfl

/-- **The solution is bounded at every time**: `|u(t, x)| ≤ M(t)` (`gradYBound`), for
`|g| ≤ 1` a.e. -/
theorem abs_kernelSolution_le (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound DyG C α) (hC : 0 ≤ C)
    (hα : 0 < α) {g : Vec d → Vec d}
    (hg1 : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (g y) ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    |kernelSolution g DyG t x| ≤ gradYBound d C α t := by
  rw [kernelSolution, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (gradYBound_nonneg hC hα ht) ?_
  refine le_trans (lintegral_mono_ae ?_) (lintegral_gradY_le hG hY hm hGa hB hC hα ht x)
  filter_upwards [hg1] with y hy
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs]
  refine (abs_dot_le_euclideanNorm _ _).trans ?_
  calc euclideanNorm (g y) * euclideanNorm (DyG t x y) ≤ 1 * euclideanNorm (DyG t x y) :=
        mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _)
    _ = _ := one_mul _

/-- The solution as a superposition: for a probability measure `ν` on times in `(0, t)` with the
integrability of `gradY_ae_eq_superposition`,
`u(t, x) = ∫∫ P(t - s, x, z) u(s, z) dz dν(s)`. -/
theorem kernelSolution_eq_superposition (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hC : 0 ≤ C) (hα : 0 ≤ α) {g : Vec d → Vec d}
    (hg : Measurable g) (hg1 : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (g y) ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Vec d)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ s ∂ν, s ∈ Ioo 0 t)
    (hfin : ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
        (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) ∂(ν.prod volume) < ⊤) :
    kernelSolution g DyG t x =
      ∫ p : ℝ × Vec d, greenPos G (t - p.1) x p.2 * kernelSolution g DyG p.1 p.2
        ∂(ν.prod volume) := by
  set ρ := ν.prod (volume : Measure (Vec d)) with hρ
  have hrep := gradY_ae_eq_superposition hG hY hm hGa hC hα ht x hν hfin
  have hK : Measurable (fun p : ℝ × Vec d => greenPos G (t - p.1) x p.2) :=
    (measurable_greenPos hG.continuousOn).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hDF : Measurable (fun q : (ℝ × Vec d) × Vec d => DyG q.1.1 q.1.2 q.2) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  -- the components
  have hcomp : ∀ i : Fin d, Integrable
      (fun q : (ℝ × Vec d) × Vec d => greenPos G (t - q.1.1) x q.1.2 * DyG q.1.1 q.1.2 q.2 i)
      (ρ.prod volume) := by
    intro i
    refine integrable_kernel_mul (F := fun p y => DyG p.1 p.2 y i) hK
      ((measurable_pi_apply i).comp hDF) (lt_of_le_of_lt (lintegral_mono fun p => ?_) hfin)
    gcongr with y
    exact enorm_apply_le_ofReal_euclideanNorm _ _
  -- the whole integrand
  have hdotm : Measurable (fun q : (ℝ × Vec d) × Vec d => dot (g q.2) (DyG q.1.1 q.1.2 q.2)) :=
    Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hg.comp measurable_snd)).mul
        ((measurable_pi_apply i).comp hDF)
  have hΦ : Integrable
      (fun q : (ℝ × Vec d) × Vec d =>
        greenPos G (t - q.1.1) x q.1.2 * dot (g q.2) (DyG q.1.1 q.1.2 q.2))
      (ρ.prod volume) := by
    refine integrable_kernel_mul (F := fun p y => dot (g y) (DyG p.1 p.2 y)) hK hdotm
      (lt_of_le_of_lt (lintegral_mono fun p => ?_) hfin)
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
    filter_upwards [hg1] with y hy
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_dot_le_euclideanNorm _ _).trans ?_)
    calc euclideanNorm (g y) * euclideanNorm (DyG p.1 p.2 y) ≤ 1 * euclideanNorm (DyG p.1 p.2 y) :=
          mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have hdot : ∀ᵐ y ∂(volume : Measure (Vec d)), dot (g y) (DyG t x y) =
      ∫ p, greenPos G (t - p.1) x p.2 * dot (g y) (DyG p.1 p.2 y) ∂ρ := by
    filter_upwards [hrep, ae_all_iff.2 fun i => (hcomp i).prod_left_ae] with y hy hint
    rw [hy]
    unfold dot
    calc ∑ i, g y i * ∫ p, greenPos G (t - p.1) x p.2 * DyG p.1 p.2 y i ∂(ν.prod volume)
        = ∑ i, ∫ p, g y i * (greenPos G (t - p.1) x p.2 * DyG p.1 p.2 y i) ∂(ν.prod volume) :=
          Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
      _ = ∫ p, ∑ i, g y i * (greenPos G (t - p.1) x p.2 * DyG p.1 p.2 y i) ∂(ν.prod volume) :=
          (integral_finsetSum _ fun i _ => (hint i).const_mul (g y i)).symm
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          show _ = greenPos G (t - p.1) x p.2 * ∑ i, g y i * DyG p.1 p.2 y i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  calc kernelSolution g DyG t x
      = -∫ y, ∫ p, greenPos G (t - p.1) x p.2 * dot (g y) (DyG p.1 p.2 y) ∂ρ := by
        rw [kernelSolution, integral_congr_ae hdot]
    _ = -∫ p, ∫ y, greenPos G (t - p.1) x p.2 * dot (g y) (DyG p.1 p.2 y) ∂volume ∂ρ := by
        rw [← integral_integral_swap (f := fun (p : ℝ × Vec d) (y : Vec d) =>
          greenPos G (t - p.1) x p.2 * dot (g y) (DyG p.1 p.2 y)) hΦ]
    _ = ∫ p, greenPos G (t - p.1) x p.2 * kernelSolution g DyG p.1 p.2 ∂ρ := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [kernelSolution]
        rw [integral_const_mul]
        ring

/-- **The semigroup identity for the solution** (the first equality of (9.29),
AKM.txt 22050–22060): for `0 < s < t`, `u(t, x) = ∫ P(t - s, x, z) u(s, z) dz`. -/
theorem kernelSolution_semigroup (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hGa : HasGaussianBound G C α) (hB : HasGradYCylinderBound DyG C α) (hC : 0 ≤ C)
    (hα : 0 < α) {g : Vec d → Vec d} (hg : Measurable g)
    (hg1 : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (g y) ≤ 1) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (x : Vec d) :
    kernelSolution g DyG t x = ∫ z, G (t - s) x z * kernelSolution g DyG s z := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.2 hst
  have hν : ∀ᵐ s' ∂(Measure.dirac s), s' ∈ Ioo 0 t :=
    (ae_dirac_iff measurableSet_Ioo).2 ⟨hs, hst⟩
  have hK : Measurable (fun p : ℝ × Vec d => greenPos G (t - p.1) x p.2) :=
    (measurable_greenPos hG.continuousOn).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hD : Measurable
      (fun p : ℝ × Vec d => ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) :=
    (ENNReal.measurable_ofReal.comp (PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))))).lintegral_prod_right'
  have hfin : ∫⁻ p : ℝ × Vec d, ‖greenPos G (t - p.1) x p.2‖ₑ *
      (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y)))
        ∂((Measure.dirac s).prod volume) < ⊤ := by
    have hKD : Measurable (fun p : ℝ × Vec d => ‖greenPos G (t - p.1) x p.2‖ₑ *
        ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG p.1 p.2 y))) := hK.enorm.mul hD
    rw [lintegral_prod _ hKD.aemeasurable, lintegral_dirac]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_ :
      _ ≤ ∫⁻ z, ‖G (t - s) x z‖ₑ * ENNReal.ofReal (gradYBound d C α s)) ?_
    · show ‖greenPos G (t - s) x z‖ₑ * _ ≤ _
      rw [greenPos_of_pos hts]
      gcongr
      exact lintegral_gradY_le hG hY hm hGa hB hC hα hs z
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      simp_rw [Real.enorm_eq_ofReal_abs]
      rw [hG.mass_snd _ hts x, one_mul]
      exact ENNReal.ofReal_lt_top
  rw [kernelSolution_eq_superposition hG hY hm hGa hC hα.le hg hg1 ht x hν hfin,
    Measure.dirac_prod, (measurableEmbedding_prodMk_left s).integral_map]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [greenPos_of_pos hts]

end Green

/-! ## The random field -/

/-- A coefficient field in dimension `d ≥ 1` has `Λ ≥ 1`. -/
theorem one_le_of_coefficientField {Λ : ℝ} (hd : 0 < d) (a : CoefficientField d Λ) : 1 ≤ Λ := by
  have h := (a.elliptic 0 (fun _ => 1)).1.trans (a.elliptic 0 (fun _ => 1)).2
  have e : euclideanSq (fun _ : Fin d => (1 : ℝ)) = d := by simp [euclideanSq, dot]
  rw [e] at h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  nlinarith

/-- **The semigroup identity for the solution (9.2)** (the first equality of (9.29),
AKM.txt 22050–22060), from Proposition E.1: for `0 < s < t` and every `x`,
`u(t, x) = ∫ P(t - s, x, z) u(s, z) dz`. -/
theorem semigroupSolution_semigroup {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (x : Vec d) :
    semigroupSolution g DyG a t x = ∫ z, G a (t - s) x z * semigroupSolution g DyG a s z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [semigroupSolution, dot]
  have hΛ := one_le_of_coefficientField hd a
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by
    rw [hαdef]; exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  have hb := hCf a (G a) (DxG a) (DyG a) (hD.green a) α hα
  have hGa : HasGaussianBound (G a) (Cf α) α := fun t ht x y => (hb t ht x y).1
  have hB : HasGradYCylinderBound (DyG a) (Cf α) α := fun t ht x y r hr =>
    le_trans (by gcongr; exact le_add_self) ((hb t ht x y).2 r hr)
  have hC : 0 ≤ Cf α := by
    have h := hGa 1 one_pos 0 0
    simp only [sub_self, Real.one_rpow, mul_one] at h
    have e : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [e, mul_zero, zero_div, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2) :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (g a) := hD.stationary.1.comp (measurable_const.prodMk measurable_id)
  exact kernelSolution_semigroup (hD.green a) (hD.sliceGradY a) hm hGa hB hC hα.1 hg
    (hD.bounded a) hs hst x

end SemigroupRegularity

end QSH
