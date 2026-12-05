import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch11.Sec04.LocalGradientHolder
import QuantitativeStochasticHomogenization.Ch11.Sec04.GradientHolderBound

/-!
# Lemma 11.12: regularity of minimizers of the effective Lagrangian

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.12, equations (11.74) and (11.75).

The estimate (11.74) is `lemma_11_12_meyers`.  For (11.75), the local estimate on balls
`exists_ball_gradient_holder` feeds `exists_gradient_holder_of_local`, which gives for every
affine function `x ↦ q ⬝ x + c` a representative `G_{q,c}` of the weak gradient on `B_{R/2}` that
is Hölder continuous and within `(C/R) ‖u - (q ⬝ x + c)‖_{L̲²(B_R)}` of `q`.  The representatives
are continuous on the open ball and agree almost everywhere, hence agree everywhere, so a single
representative `g'` serves for all `(q, c)`.  Its deviation from the mean of `∇u` over `B_{R/2}`
is at most twice this bound (the mean of `g'` is within the bound of `q`), and its Hölder
seminorm is bounded by `(C/R) R^{-β}` times the same quantity.  Taking the infimum over
`(q, c)` gives (11.75) with the constant `3 C`.

* `lemma_11_12`: the statement of the lemma.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem dot_le_mul_euclideanNorm (x y : Vec d) :
    dot x y ≤ euclideanNorm x * euclideanNorm y := by
  have h : dot x y ^ 2 ≤ euclideanSq x * euclideanSq y :=
    calc dot x y ^ 2 = (∑ i, x i * y i) ^ 2 := rfl
      _ ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = euclideanSq x * euclideanSq y := by simp only [euclideanSq, dot, sq]
  refine (le_abs_self _).trans ?_
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (euclideanSq_nonneg x)]
  exact Real.abs_le_sqrt h

private theorem euclideanNorm_sq_eq_sum (v : Vec d) : euclideanNorm v ^ 2 = ∑ i, v i * v i :=
  Real.sq_sqrt (euclideanSq_nonneg v)

private theorem euclideanNorm_zero_vec : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

/-- A map satisfying a Hölder bound with exponent `β > 0` on a set is continuous on it. -/
private theorem continuousOn_of_holder {F : Vec d → Vec d} {W : Set (Vec d)} {M R β : ℝ}
    (hβ : 0 < β)
    (h : ∀ x ∈ W, ∀ y ∈ W, euclideanNorm (F x - F y) ≤ M * (euclideanNorm (x - y) / R) ^ β) :
    ContinuousOn F W := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : Vec d => M * (euclideanNorm (y - x) / R) ^ β :=
    continuous_const.mul
      ((((continuous_euclideanNorm (d := d)).comp (continuous_id.sub continuous_const)).div_const
        R).rpow_const fun _ => Or.inr hβ.le)
  have h0 : Tendsto (fun y : Vec d => M * (euclideanNorm (y - x) / R) ^ β) (𝓝[W] x) (𝓝 0) := by
    have := (hc.continuousAt (x := x)).tendsto.mono_left (nhdsWithin_le_nhds (s := W))
    simpa [euclideanNorm_zero_vec, Real.zero_rpow hβ.ne'] using this
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with y hy
  calc ‖F y i - F x i‖ = |(F y - F x) i| := by simp
    _ ≤ euclideanNorm (F y - F x) := abs_apply_le_euclideanNorm _ i
    _ ≤ _ := h y hy x hx

/-- The vector of means of an integrable field that stays within `T` of `q` is within `T` of
`q`, for a probability measure. -/
private theorem euclideanNorm_integral_sub_le {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {f : Vec d → Vec d} {q : Vec d} {T : ℝ} (hf : ∀ i, Integrable (fun x => f x i) ν)
    (hb : ∀ᵐ x ∂ν, euclideanNorm (f x - q) ≤ T) :
    euclideanNorm ((fun i => ∫ x, f x i ∂ν) - q) ≤ T := by
  set v : Vec d := (fun i => ∫ x, f x i ∂ν) - q with hv
  have hT : 0 ≤ T := by
    obtain ⟨x, hx⟩ := hb.exists
    exact (euclideanNorm_nonneg _).trans hx
  have hvi : ∀ i, v i = ∫ x, (f x i - q i) ∂ν := fun i => by
    rw [integral_sub (hf i) (integrable_const _)]
    simp [hv]
  have hint : ∀ i, Integrable (fun x => v i * (f x i - q i)) ν := fun i =>
    ((hf i).sub (integrable_const _)).const_mul _
  have hint' : Integrable (fun x => dot v (f x - q)) ν :=
    integrable_finsetSum _ fun i _ => hint i
  have hsq : euclideanNorm v ^ 2 = ∫ x, dot v (f x - q) ∂ν := by
    rw [euclideanNorm_sq_eq_sum]
    simp only [dot, Pi.sub_apply]
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, ← hvi]
  have hle : ∫ x, dot v (f x - q) ∂ν ≤ euclideanNorm v * T := by
    calc ∫ x, dot v (f x - q) ∂ν ≤ ∫ _, euclideanNorm v * T ∂ν := by
          refine integral_mono_ae hint' (integrable_const _) ?_
          filter_upwards [hb] with x hx
          exact (dot_le_mul_euclideanNorm _ _).trans
            (mul_le_mul_of_nonneg_left hx (euclideanNorm_nonneg _))
      _ = euclideanNorm v * T := by simp
  by_contra hlt
  have hlt := not_le.1 hlt
  have hvpos : 0 < euclideanNorm v := lt_of_le_of_lt hT hlt
  nlinarith

/-- The vector of averages of an integrable field that stays within `T` of `q` is within `T`
of `q`. -/
private theorem euclideanNorm_average_sub_le {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    [NeZero μ] {f : Vec d → Vec d} {q : Vec d} {T : ℝ}
    (hf : ∀ i, Integrable (fun x => f x i) μ) (hb : ∀ᵐ x ∂μ, euclideanNorm (f x - q) ≤ T) :
    euclideanNorm ((fun i => ⨍ x, f x i ∂μ) - q) ≤ T := by
  have hne : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp [NeZero.ne μ])
  exact euclideanNorm_integral_sub_le (ν := (μ univ)⁻¹ • μ)
    (fun i => (hf i).smul_measure hne) (Measure.ae_smul_measure hb _)

/-- A pointwise bound on a measurable set bounds the normalized `L^∞` norm. -/
private theorem eLpMeanNormOn_top_le {B : Set (Vec d)} (hB : MeasurableSet B) {F : Vec d → ℝ}
    {M : ℝ} (hF : AEStronglyMeasurable F (volume.restrict B)) (h : ∀ x ∈ B, ‖F x‖ ≤ M) :
    PDE.eLpMeanNormOn B ⊤ F ≤ ENNReal.ofReal M := by
  have hF' : AEStronglyMeasurable F (PDE.normalizedVolumeOn B) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hF.smul_measure _
  have hae : ∀ᵐ x ∂(PDE.normalizedVolumeOn B), ‖F x‖ ≤ M :=
    Measure.ae_smul_measure (ae_restrict_of_forall_mem hB h) _
  rw [PDE.eLpMeanNormOn, eLpNorm_exponent_top hF']
  exact eLpNormEssSup_le_of_ae_bound hae

/-- The Hölder seminorm bound from a pointwise Hölder estimate. -/
private theorem holderSeminorm_le {β R M : ℝ} (hβ : 0 < β) (hR : 0 < R) (hM : 0 ≤ M)
    {U : Set (Vec d)} {F : Vec d → Vec d}
    (h : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (F x - F y) ≤ M * (euclideanNorm (x - y) / R) ^ β) :
    holderSeminorm β U F ≤ ENNReal.ofReal (M / R ^ β) := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun _ => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hr := euclideanNorm_nonneg (x - y)
  rcases hr.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hβ.ne', div_zero]
    positivity
  · rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos β)]
    calc euclideanNorm (F x - F y) ≤ M * (euclideanNorm (x - y) / R) ^ β := h x hx y hy
      _ = M / R ^ β * euclideanNorm (x - y) ^ β := by
        rw [Real.div_rpow hr hR.le]
        ring

/-- The bound for one affine function `x ↦ q ⬝ x + c`, with `S` the corresponding `L̲²` norm. -/
private theorem bound_of_affine {β C R S : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R)
    (hS : 0 ≤ S) {g g' : Vec d → Vec d} {q : Vec d}
    (hae : ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) (R / 2) → g' x = g x)
    (hcont : ContinuousOn g' (ball (0 : Vec d) (R / 2)))
    (h1 : ∀ x ∈ ball (0 : Vec d) (R / 2), euclideanNorm (g' x - q) ≤ C / R * S)
    (h2 : ∀ x ∈ ball (0 : Vec d) (R / 2), ∀ y ∈ ball (0 : Vec d) (R / 2),
      euclideanNorm (g' x - g' y) ≤ C / R * S * (euclideanNorm (x - y) / R) ^ β) :
    PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) ⊤
        (fun x => euclideanNorm (g' x - fun i => ⨍ y in ball (0 : Vec d) (R / 2), g y i)) +
      ENNReal.ofReal (R ^ β) * holderSeminorm β (ball (0 : Vec d) (R / 2)) g' ≤
    ENNReal.ofReal (3 * C / R * S) := by
  set B : Set (Vec d) := ball (0 : Vec d) (R / 2) with hB
  have hBm : MeasurableSet B := (isOpen_ball_zero _).measurableSet
  have hT : 0 ≤ C / R * S := by positivity
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2 (volume_ball_zero_lt_top _).ne
  have : NeZero (volume.restrict B) :=
    ⟨by
      rw [← Measure.measure_univ_pos, Measure.restrict_apply_univ]
      exact volume_ball_pos_of_pos 0 (by positivity)⟩
  have hmeas : ∀ i, AEStronglyMeasurable (fun x => g' x i) (volume.restrict B) := fun i =>
    ((continuous_apply i).comp_continuousOn hcont).aestronglyMeasurable hBm
  have hint : ∀ i, Integrable (fun x => g' x i) (volume.restrict B) := fun i => by
    refine Integrable.of_bound (hmeas i) (C / R * S + |q i|)
      (ae_restrict_of_forall_mem hBm fun x hx => ?_)
    have h3 := abs_apply_le_euclideanNorm (g' x - q) i
    have h4 := abs_sub_abs_le_abs_sub (g' x i) (q i)
    simp only [Pi.sub_apply] at h3
    rw [Real.norm_eq_abs]
    linarith [h1 x hx]
  have hav : euclideanNorm ((fun i => ⨍ y in B, g y i) - q) ≤ C / R * S := by
    have hg : ∀ i, (fun y => g y i) =ᵐ[volume.restrict B] fun y => g' y i := fun i => by
      filter_upwards [(ae_restrict_iff' hBm).2 hae] with x hx
      rw [hx]
    have := euclideanNorm_average_sub_le hint (ae_restrict_of_forall_mem hBm h1)
    simpa only [average_congr (hg _)] using this
  have hmeasF : AEStronglyMeasurable
      (fun x => euclideanNorm (g' x - fun i => ⨍ y in B, g y i)) (volume.restrict B) :=
    (continuous_euclideanNorm.comp_continuousOn
      (hcont.sub continuousOn_const)).aestronglyMeasurable hBm
  have hdev : ∀ x ∈ B, ‖euclideanNorm (g' x - fun i => ⨍ y in B, g y i)‖ ≤ 2 * (C / R * S) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
    calc euclideanNorm (g' x - fun i => ⨍ y in B, g y i)
        = euclideanNorm ((g' x - q) + (q - fun i => ⨍ y in B, g y i)) := by
          rw [sub_add_sub_cancel]
      _ ≤ euclideanNorm (g' x - q) + euclideanNorm (q - fun i => ⨍ y in B, g y i) :=
          euclideanNorm_add_le _ _
      _ ≤ C / R * S + C / R * S := by
          rw [euclideanNorm_sub_comm q]
          exact add_le_add (h1 x hx) hav
      _ = 2 * (C / R * S) := by ring
  have hH := holderSeminorm_le hβ hR hT h2
  calc _ ≤ ENNReal.ofReal (2 * (C / R * S)) +
        ENNReal.ofReal (R ^ β) * ENNReal.ofReal (C / R * S / R ^ β) :=
        add_le_add (eLpMeanNormOn_top_le hBm hmeasF hdev) (mul_le_mul' le_rfl hH)
    _ = ENNReal.ofReal (3 * C / R * S) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

/-- Passing from a bound for every index to the infimum. -/
private theorem le_ofReal_mul_iInf {ι : Type*} [Nonempty ι] {L : ℝ≥0∞} {k : ℝ} (hk : 0 < k)
    {S : ι → ℝ} (hS : ∀ i, 0 ≤ S i) (h : ∀ i, L ≤ ENNReal.ofReal (k * S i)) :
    L ≤ ENNReal.ofReal (k * ⨅ i, S i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hL : L ≠ ⊤ := ((h i₀).trans_lt ENNReal.ofReal_lt_top).ne
  have h1 : ∀ i, L.toReal / k ≤ S i := fun i =>
    (div_le_iff₀ hk).2 (by
      rw [mul_comm]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk.le (hS i)) (h i))
  have h2 : L.toReal ≤ k * ⨅ i, S i := by
    have := (div_le_iff₀ hk).1 (le_ciInf h1)
    rwa [mul_comm] at this
  calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

/-- A single representative of the weak gradient on `B_{R/2}` which realizes the bounds for all
affine functions at once. -/
private theorem exists_representative_bound {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R)
    {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hG : ∀ (q : Vec d) (c : ℝ), ∃ G : Vec d → Vec d,
      (∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) (R / 2) → G x = g x) ∧
      (∀ x ∈ ball (0 : Vec d) (R / 2), euclideanNorm (G x - q) ≤
        C / R * scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c))) ∧
      ∀ x ∈ ball (0 : Vec d) (R / 2), ∀ y ∈ ball (0 : Vec d) (R / 2),
        euclideanNorm (G x - G y) ≤ C / R * (euclideanNorm (x - y) / R) ^ β *
          scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c))) :
    ∃ g' : Vec d → Vec d, (∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) (R / 2) → g' x = g x) ∧
      PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) ⊤
          (fun x => euclideanNorm (g' x - fun i => ⨍ y in ball (0 : Vec d) (R / 2), g y i)) +
        ENNReal.ofReal (R ^ β) * holderSeminorm β (ball (0 : Vec d) (R / 2)) g' ≤
      ENNReal.ofReal (3 * C / R * ⨅ qc : Vec d × ℝ,
        scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot qc.1 x + qc.2))) := by
  choose G hGae hG1 hG2 using fun qc : Vec d × ℝ => hG qc.1 qc.2
  have hBo : IsOpen (ball (0 : Vec d) (R / 2)) := isOpen_ball_zero _
  have hBm : MeasurableSet (ball (0 : Vec d) (R / 2)) := hBo.measurableSet
  have hcont : ∀ qc, ContinuousOn (G qc) (ball (0 : Vec d) (R / 2)) := fun qc =>
    continuousOn_of_holder (R := R) (M := C / R * scalarRms volume (ball (0 : Vec d) R)
      (fun x => u x - (dot qc.1 x + qc.2))) hβ fun x hx y hy => by
      rw [← mul_right_comm]
      exact hG2 qc x hx y hy
  have hae : ∀ qc, G qc =ᵐ[volume.restrict (ball (0 : Vec d) (R / 2))] g := fun qc =>
    (ae_restrict_iff' hBm).2 (hGae qc)
  have hEq : ∀ qc, EqOn (G qc) (G (0, 0)) (ball (0 : Vec d) (R / 2)) := fun qc =>
    Measure.eqOn_open_of_ae_eq ((hae qc).trans (hae (0, 0)).symm) hBo (hcont qc) (hcont _)
  refine ⟨G (0, 0), hGae (0, 0), ?_⟩
  refine le_ofReal_mul_iInf (by positivity) (fun qc => scalarRms_nonneg _ _) fun qc => ?_
  refine bound_of_affine (q := qc.1) hβ hC hR (scalarRms_nonneg _ _) (hGae (0, 0)) (hcont (0, 0))
    (fun x hx => ?_) (fun x hx y hy => ?_)
  · rw [← hEq qc hx]
    exact hG1 qc x hx
  · rw [← hEq qc hx, ← hEq qc hy, mul_right_comm]
    exact hG2 qc x hx y hy

/-- **Lemma 11.12**, (11.74) and (11.75), for the minimizers of the effective Lagrangian `L̄`.

(i) For every bounded Lipschitz domain `U ⊆ ℝᵈ` there are `δ₀(U, d, Λ) > 0` and `C(U, d, Λ) < ∞`
such that, for every `δ ∈ [0, δ₀]` and `f ∈ W^{1,2+δ}(U)`, if `u ∈ f + H¹₀(U)` is an
`L̄`-minimizer in `U`, then `‖∇u‖_{L^{2+δ}(U)} ≤ C ‖∇f‖_{L^{2+δ}(U)}`.

(ii) There are `β(d, Λ) > 0` and `C(d, Λ) < ∞` such that, for every `R > 0`, if `u ∈ H¹(B_R)` is an
`L̄`-minimizer in `B_R`, then
`‖∇u - (∇u)_{B_{R/2}}‖_{L^∞(B_{R/2})} + R^β [∇u]_{C^{0,β}(B_{R/2})}
  ≤ (C/R) inf_{p ∈ P₁} ‖u - p‖_{L̲²(B_R)}`.

Interpretations and departures:
* The text of the book reads "`L`-minimizers"; the sentence before the lemma ("basic regularity
  estimates for `L̄`-minimizers") and its use in the proofs of Theorem 11.10 and (11.106) are for
  the effective Lagrangian `L̄ = effLagrangian P`, and the proof uses `∇·D L̄(0) = 0`, which holds
  because `L̄` does not depend on `x`.  An `L̄`-minimizer in `U` is a weak solution of
  `-∇·D L̄(∇u) = 0` in `U`: `HasWeakDivergence U (effFlux P ∘ g) 0`, `g` the weak gradient of `u`.
* The constants depend on `U, d, Λ` only and are chosen before `K` and the law `P`; `2 ≤ d` is
  the standing assumption; no `1 < Λ` (see `theorem_11_10`).
* (i): the `L^{2+δ}` norms are normalized (`PDE.eLpMeanNormOn`); `U` being fixed before the
  constants, the normalization is immaterial.  The inequality lives in `ℝ≥0∞`.
* (ii): `∇u` is an almost everywhere class and `[∇u]_{C^{0,β}}` a pointwise seminorm, so the
  statement asserts a representative `g'` of the weak gradient on `B_{R/2}` for which the bound
  holds.  `L^∞` is the essential supremum of the Euclidean norm; the infimum over `P₁` is a real
  `⨅` over `(q, c) ∈ ℝᵈ × ℝ` of nonnegative numbers.  `β ≤ 1` is not asserted. -/
theorem lemma_11_12 (hd : 2 ≤ d) {Λ : ℝ} :
    (∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
      ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C *
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))) ∧
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ R : ℝ, 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → HasWeakDivergence (ball 0 R) (fun x => effFlux P (g x)) (fun _ => 0) →
        ∃ g' : Vec d → Vec d, (∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) (R / 2) → g' x = g x) ∧
          PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) ⊤
              (fun x => euclideanNorm (g' x - fun i => ⨍ y in ball (0 : Vec d) (R / 2), g y i)) +
            ENNReal.ofReal (R ^ β) * holderSeminorm β (ball (0 : Vec d) (R / 2)) g' ≤
          ENNReal.ofReal (C / R * ⨅ qc : Vec d × ℝ,
            scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot qc.1 x + qc.2))) := by
  obtain ⟨β, C₀, hβ, -, hC₀, hloc⟩ := exists_ball_gradient_holder hd Λ
  obtain ⟨C, hC, hmain⟩ := exists_gradient_holder_of_local (Λ := Λ) hβ hC₀
  refine ⟨lemma_11_12_meyers hd, β, 3 * C, hβ, by positivity, ?_⟩
  intro K hK P hP R hR u g hu hdiv
  exact exists_representative_bound hβ hC hR
    (hmain K hK P hP (hloc K hK P hP) R hR u g hu hdiv)

end QSH
