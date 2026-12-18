import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectorsLocal
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector

/-!
# Homogenization data with continuous, jointly measurable corrector potentials

Library filled gap. Lemma 9.18 and the induction (9.73) take, as a plain hypothesis, the joint
measurability of `(a, x) ↦ φ_{e_k}(a, x)`; Theorem 8.20 uses continuous corrector potentials.
`Corrector` is frozen and its potential carries no measurability in `a`, so this file builds, from
any homogenization data, data with the same homogenized matrix and the same corrector gradients
whose potentials are jointly measurable and, for `P`-a.e. `a`, continuous.

The potential is a formula in the gradient only (`continuousPotential`):
`Ψ(a, x) = limsup_n ∫₀¹ (ζ_{1/(n+1)} ∗ ∇φ_e(a))(t x) · x dt`.
It is jointly measurable because `∇φ_e` is (`measurable_lineMollified`, `Measurable.limsup`); no
measurable selection is used. For `P`-a.e. `a` the line integral equals
`ζ_ε ∗ φ_e(a) (x) - ζ_ε ∗ φ_e(a) (0)` (`lineMollified_eq`), which converges at every `x` to
`w(x) - w(0)` for a continuous representative `w` of `φ_e(a)`
(`exists_continuous_tendsto_mollifierConv`; interior Hölder estimate, `d ≥ 2`). So `Ψ(a, ·)` is
continuous and differs from `φ_e(a)` a.e. by the constant `-w(0)`. The corrector equations survive:
the gradient is unchanged, and the centered sublinearity does not see a constant.

* `HasContinuousPotentials H`: every potential is jointly measurable and a.s. continuous.
* `exists_continuousPotentials`: such data with the same `ā` and the same gradients, whose
  potentials differ from the given ones a.s. by a constant, a.e. in `x`.
* `homogenizationDataExists_continuous`: such data exist for every law (`d ≥ 2`, `Λ > 1`);
  `homogenizationDataExists_continuous_unitVector` gives, for `φ k := H.corrector (unitVector k)`,
  the hypotheses of Lemmas 9.15, 9.17, 9.18 and (9.73) in their frozen form.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Continuous, jointly measurable corrector potentials**: for every direction `e`, the
potential `(a, x) ↦ φ_e(a, x)` is measurable for the product σ-algebra, and `φ_e(a, ·)` is
continuous for `P`-a.e. `a`. -/
def HasContinuousPotentials {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) :
    Prop :=
  ∀ e : Vec d,
    Measurable (fun p : CoefficientField d Λ × Vec d => (H.corrector e).potential p.1 p.2) ∧
      ∀ᵐ a ∂P, Continuous ((H.corrector e).potential a)

/-- The potential built from the gradient field alone:
`Ψ(a, x) = limsup_n ∫₀¹ (ζ_{1/(n+1)} ∗ g a)(t x) · x dt`. -/
def continuousPotential (g : CoefficientField d Λ → Vec d → Vec d) (a : CoefficientField d Λ)
    (x : Vec d) : ℝ :=
  limsup (fun n : ℕ => lineMollified (1 / ((n : ℝ) + 1)) (g a) x) atTop

/-- **The potential built from a jointly measurable gradient is jointly measurable.** -/
theorem measurable_continuousPotential {g : CoefficientField d Λ → Vec d → Vec d}
    (hg : Measurable fun p : CoefficientField d Λ × Vec d => g p.1 p.2) :
    Measurable fun p : CoefficientField d Λ × Vec d => continuousPotential g p.1 p.2 :=
  Measurable.limsup fun _ => measurable_lineMollified _ hg

/-- **At one realization.** If `∇u = g` weakly on `ℝ^d`, `u, g ∈ L²_loc` and `x ↦ e·x + u(x)` is
`a`-harmonic, then `continuousPotential` at `a` is continuous and equals `u + c` a.e. for a
constant `c`. -/
theorem continuousPotential_spec (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {g : CoefficientField d Λ → Vec d → Vec d} (a : CoefficientField d Λ) (e : Vec d)
    {u : Vec d → ℝ} (hu : HasWeakGradient Set.univ u (g a))
    (hL2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp (g a) 2 (volume.restrict (ball 0 R)))
    (hdiv : HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + g a x)) (fun _ => 0)) :
    Continuous (continuousPotential g a) ∧
      ∃ c : ℝ, continuousPotential g a =ᵐ[volume] fun x => u x + c := by
  obtain ⟨w, hwc, huw, hlim⟩ := exists_continuous_tendsto_mollifierConv hd hΛ a e hu hL2 hdiv
  have hloc : LocallyIntegrable u volume :=
    locallyIntegrableOn_univ.1 (hu ⟨0, by omega⟩).1
  have hΨ : continuousPotential g a = fun x => w x - w 0 := by
    funext x
    refine Tendsto.limsup_eq ?_
    have h := (hlim x).sub (hlim 0)
    refine h.congr fun n => ?_
    exact (lineMollified_eq Nat.one_div_pos_of_nat hloc hu x).symm
  refine ⟨hΨ ▸ hwc.sub continuous_const, -w 0, ?_⟩
  rw [hΨ]
  filter_upwards [huw] with x hx
  rw [hx]
  ring

/-- **The corrector fields hold `P`-a.s. for the new potential**: continuity, and agreement with
the given potential up to a constant, a.e. in `x`. -/
theorem ae_continuousPotential (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, Continuous (continuousPotential φ.grad a) ∧
      ∃ c : ℝ, continuousPotential φ.grad a =ᵐ[volume] fun x => φ.potential a x + c := by
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic] with a h1 h2 h3
  exact continuousPotential_spec hd hΛ a e h1 h2 h3

private theorem volume_ball_ne_top_cc (R : ℝ) : volume (ball (0 : Vec d) R) ≠ ⊤ := by
  refine ((measure_mono fun y (hy : y ∈ ball 0 R) => ?_).trans_lt
    (measure_ball_lt_top (x := (0 : Vec d)) (r := R))).ne
  rw [Metric.mem_ball, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i => ?_) |>.trans_lt hy
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  show (y - 0) i ^ 2 ≤ ∑ j, (y - 0) j * (y - 0) j
  rw [sq]
  exact Finset.single_le_sum (f := fun j => (y - 0) j * (y - 0) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private theorem volume_ball_pos_cc {R : ℝ} (hR : 0 < R) : 0 < volume (ball (0 : Vec d) R) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - 0) := by
    show Continuous fun y : Vec d => Real.sqrt (∑ i, (y - 0) i * (y - 0) i)
    have hi : ∀ i : Fin d, Continuous fun y : Vec d => (y - 0) i := fun i =>
      (continuous_apply i).comp (continuous_id.sub continuous_const)
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (hi i).mul (hi i))
  have hopen : IsOpen (ball (0 : Vec d) R) := isOpen_lt hc continuous_const
  refine hopen.measure_pos volume ⟨0, ?_⟩
  show Real.sqrt (∑ i, (0 - 0 : Vec d) i * (0 - 0 : Vec d) i) < R
  simpa using hR

/-- **The corrector with the continuous potential**: the same gradient, with potential
`continuousPotential φ.grad`. -/
def Corrector.withContinuousPotential (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} {e : Vec d} (φ : Corrector P e) : Corrector P e where
  potential := continuousPotential φ.grad
  grad := φ.grad
  measurable_grad := φ.measurable_grad
  weak_gradient := by
    filter_upwards [φ.weak_gradient, ae_continuousPotential hd hΛ φ] with a h1 h2
    obtain ⟨-, c, hc⟩ := h2
    have h := hasWeakGradient_add h1 (hasWeakGradient_const c)
    refine hasWeakGradient_congr_ae isOpen_univ h ?_ (Eventually.of_forall fun x => ?_)
    · rw [Measure.restrict_univ]; exact hc.symm
    · simp only [add_zero]
  locally_square_integrable := by
    filter_upwards [φ.locally_square_integrable, ae_continuousPotential hd hΛ φ] with a h1 h2 R hR
    obtain ⟨-, c, hc⟩ := h2
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top_cc R)
    exact ⟨((h1 R hR).1.add (memLp_const c)).ae_eq (ae_restrict_of_ae hc.symm), (h1 R hR).2⟩
  stationary := φ.stationary
  harmonic := φ.harmonic
  sublinear := by
    filter_upwards [φ.sublinear, φ.locally_square_integrable, ae_continuousPotential hd hΛ φ]
      with a hs hL h2
    obtain ⟨-, c, hc⟩ := h2
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top_cc R)
    have : NeZero (volume.restrict (ball (0 : Vec d) R)) :=
      ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (volume_ball_pos_cc hR).ne'⟩
    have hint : Integrable (φ.potential a) (volume.restrict (ball (0 : Vec d) R)) :=
      (hL R hR).1.integrable one_le_two
    have havg : ⨍ y in ball 0 R, continuousPotential φ.grad a y ∂volume =
        (⨍ y in ball 0 R, φ.potential a y ∂volume) + c := by
      rw [average_congr (ae_restrict_of_ae hc), average_fun_add hint (integrable_const c),
        average_const]
    show R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
        (φ.potential a x - ⨍ y in ball 0 R, φ.potential a y ∂volume) ^ 2 ∂volume) =
      R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
        (continuousPotential φ.grad a x -
          ⨍ y in ball 0 R, continuousPotential φ.grad a y ∂volume) ^ 2 ∂volume)
    rw [havg]
    congr 2
    refine average_congr ?_
    filter_upwards [ae_restrict_of_ae hc] with x hx
    rw [hx]
    ring

/-- **Homogenization data with continuous potentials**: every corrector replaced by
`Corrector.withContinuousPotential`; the homogenized matrix is unchanged. -/
def HomogenizationData.withContinuousPotentials (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) : HomogenizationData P where
  corrector e := (H.corrector e).withContinuousPotential hd hΛ
  homogenized := H.homogenized
  symmetric := H.symmetric
  variational_limit := H.variational_limit

/-- **Continuous, jointly measurable corrector potentials (B1).** Every homogenization data has a
version with the same homogenized matrix and the same corrector gradients whose potentials are
jointly measurable and a.s. continuous; the new potentials differ from the given ones, for
`P`-a.e. `a`, by a constant, a.e. in `x`. -/
theorem exists_continuousPotentials (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) :
    ∃ H' : HomogenizationData P, HasContinuousPotentials H' ∧
      H'.homogenized = H.homogenized ∧ ∀ e, (H'.corrector e).grad = (H.corrector e).grad ∧
        ∀ᵐ a ∂P, ∃ c : ℝ, (H'.corrector e).potential a =ᵐ[volume]
          fun x => (H.corrector e).potential a x + c :=
  ⟨H.withContinuousPotentials hd hΛ,
    fun e => ⟨measurable_continuousPotential (H.corrector e).measurable_grad,
      (ae_continuousPotential hd hΛ (H.corrector e)).mono fun _ h => h.1⟩,
    rfl, fun e => ⟨rfl, (ae_continuousPotential hd hΛ (H.corrector e)).mono fun _ h => h.2⟩⟩

/-- **Existence of homogenization data with continuous, jointly measurable potentials** for
every law, from `homogenizationDataExists`. -/
theorem homogenizationDataExists_continuous : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 < Λ →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ H : HomogenizationData P, HasContinuousPotentials H := by
  intro d hd Λ hΛ P hP
  obtain ⟨H⟩ := homogenizationDataExists d hd Λ hΛ P hP
  obtain ⟨H', hH', -⟩ := exists_continuousPotentials hd hΛ.le H
  exact ⟨H', hH'⟩

/-- **The hypotheses of Lemmas 9.15, 9.17, 9.18 and (9.73)**, for
`φ k := H.corrector (unitVector k)`:
for every law there are homogenization data whose coordinate correctors have jointly measurable
potentials, `P`-a.s. continuous (the forms `∀ k, Measurable (fun p => (φ k).potential p.1 p.2)`
and `∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)`). -/
theorem homogenizationDataExists_continuous_unitVector : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 < Λ →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ H : HomogenizationData P,
        (∀ k : Fin d, Measurable (fun p : CoefficientField d Λ × Vec d =>
          (H.corrector (unitVector k)).potential p.1 p.2)) ∧
        ∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((H.corrector (unitVector k)).potential a) := by
  intro d hd Λ hΛ P hP
  obtain ⟨H, hH⟩ := homogenizationDataExists_continuous d hd Λ hΛ P hP
  exact ⟨H, fun k => (hH (unitVector k)).1, fun k => (hH (unitVector k)).2⟩

end QSH
