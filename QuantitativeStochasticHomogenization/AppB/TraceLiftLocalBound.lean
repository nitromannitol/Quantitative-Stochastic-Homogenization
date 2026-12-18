import QuantitativeStochasticHomogenization.AppB.TraceLiftLocal
import PDEFoundation.Sobolev.Trace.Extension.FlatTransfer
import PDEFoundation.Sobolev.Trace.Smooth.GagSum

/-!
# A Besov norm bound for each local trace lift

The boundary and volume energies use the same exponent p. Transfer the
boundary energies to the flat chart, apply the flat extension bound, and
take p-th roots before applying the bounded cutoff-chart transport.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- Scalar Lp norm and p-energy in the real-exponent notation used here. -/
theorem trace_eLpNorm_rpow_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ENNReal.ofReal (|f x|^p) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- A bounded cutoff pullback has controlled scalar p-energy under graph
measure domination. -/
theorem lintegral_localizedTracePullback_le {Φ : Vec n → Vec (n+1)} (hΦ : Measurable Φ)
    {A : Set (Vec n)} (hA : MeasurableSet A) {σ : Measure (Vec (n+1))}
    {K : ℝ≥0} (hμ : Measure.map Φ (volume.restrict A) ≤ (K : ℝ≥0∞) • σ)
    {χ : Vec n → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hχ : ∀ x, |χ x| ≤ M)
    {p : ℝ} (hp : 0 < p) {g : Vec (n+1) → ℝ} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (|localizedTracePullback Φ A χ g x|^p) ≤
      ENNReal.ofReal (M^p) * K * ∫⁻ X, ENNReal.ofReal (|g X|^p) ∂σ := by
  let F := fun X => ENNReal.ofReal (|g X|^p)
  have hF : Measurable F := (hg.abs.pow_const p).ennreal_ofReal
  have hbound : ∀ x, ENNReal.ofReal (|localizedTracePullback Φ A χ g x|^p) ≤
      A.indicator (fun v => ENNReal.ofReal (M^p) * F (Φ v)) x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [localizedTracePullback, indicator_of_mem hx, Function.comp_apply, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), F]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hχ x) hp.le)) _
    · simp [localizedTracePullback,hx,Real.zero_rpow hp.ne']
  calc _ ≤ ∫⁻ x, A.indicator (fun v => ENNReal.ofReal (M^p) * F (Φ v)) x := lintegral_mono hbound
    _ = ENNReal.ofReal (M^p) * ∫⁻ x in A, F (Φ x) := by
      rw [lintegral_indicator hA]
      exact lintegral_const_mul'' _ (f := fun v => F (Φ v)) (hF.comp hΦ).aemeasurable
    _ = ENNReal.ofReal (M^p) * ∫⁻ X, F X ∂Measure.map Φ (volume.restrict A) := by
      rw [lintegral_map hF hΦ]
    _ ≤ _ := by
      have hle := lintegral_mono' hμ (f := F) le_rfl
      rw [lintegral_smul_measure, smul_eq_mul] at hle
      rw [mul_assoc]
      exact mul_le_mul_right hle _

/-- The localized data have a uniform combined energy bound in the native
boundary measure convention. -/
theorem exists_flatBoundaryData_energy_of_lipschitzChart
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζK : HasCompactSupport ζ)
    (hζN : tsupport ζ ⊆ N) {p : ℝ} (hp : 1 < p) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
    ∃ D : ℝ≥0, ∀ g : Vec (n+1) → ℝ, Measurable g →
      PDE.IsBesov U (1-1/p) p g →
      MemLp (w g) (ENNReal.ofReal p) volume ∧
      ((∫⁻ v, ENNReal.ofReal (|w g v|^p)) + flatGagliardo n ((n : ℝ)+p-1) p (w g)) ≤
        D * PDE.besovNorm U (1-1/p) p g ^ p := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  let ν := PDE.boundarySurfaceMeasure U
  have := finite_boundarySurfaceMeasure_of_lipschitzDomain hU hUb
  obtain ⟨_,B,_,hB,hcomp⟩ := traceSurfaceMeasure_comparable n
  have hσν : σ ≤ (B : ℝ≥0∞) • ν := (hcomp U).2
  obtain ⟨M,hM,hMb⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζK
  obtain ⟨D,hD⟩ := exists_flatBoundaryData_of_lipschitzChart hU hUb hN hQ hγ hUN hζ hζK hζN hp
  have hΦ : Measurable Φ := measurable_levelGraph hQ hγ le_rfl
  have hAm : MeasurableSet A := hΦ (isClosed_frontier.measurableSet.inter hN.measurableSet)
  let K := projConst n ^ n
  have hμ : Measure.map Φ (volume.restrict A) ≤ (K : ℝ≥0∞) • σ := by
    have h := map_levelGraph_restrict_le_hausdorff hQ hγ (frontier U ∩ N)
    rw [ENNReal.rpow_natCast] at h
    refine h.trans ?_
    have hrestr : (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U ∩ N) ≤ σ :=
      Measure.restrict_mono inter_subset_left le_rfl
    have hs : (K : ℝ≥0∞) = (projConst n : ℝ≥0∞)^n := ENNReal.coe_pow _ _
    rw [hs]
    gcongr
  refine ⟨((M^p).toNNReal*K*B + D*(B+B*B)), fun g hgm hg => ?_⟩
  have hp0 : 0 < p := by linarith
  let S := PDE.besovNorm U (1-1/p) p g
  have hgn : MemLp g (ENNReal.ofReal p) ν :=
    lt_of_le_of_lt le_self_add hg.2
  have hgσ := (hgn.smul_measure (show (B : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)).mono_measure hσν
  obtain ⟨hwm,hG⟩ := hD g hgm hgσ
  refine ⟨hwm,?_⟩
  have hL : ∫⁻ x, ENNReal.ofReal (|g x|^p) ∂σ ≤ (B : ℝ≥0∞) * S^p := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (|g x|^p) ∂((B : ℝ≥0∞) • ν) := lintegral_mono' hσν le_rfl
      _ = (B : ℝ≥0∞) * (eLpNorm g (ENNReal.ofReal p) ν)^p := by
        rw [lintegral_smul_measure, smul_eq_mul, ← trace_eLpNorm_rpow_eq hp0 hgn.aestronglyMeasurable]
      _ ≤ _ := by gcongr; exact le_self_add
  have hF : Measurable (fun z : Vec (n+1) × Vec (n+1) => flatKerF p ((n : ℝ)+p-1) g z.1 z.2) := by
    unfold flatKerF
    exact ENNReal.measurable_ofReal.comp
      ((((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).abs.pow_const _).div
        ((PDE.continuous_vecEuclideanNorm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _))
  have hS : (∫⁻ x, ∫⁻ y, flatKerF p ((n : ℝ)+p-1) g x y ∂σ ∂σ) ≤
      (B : ℝ≥0∞)*(B : ℝ≥0∞)*S^p := by
    calc _ ≤ ∫⁻ x, ∫⁻ y, flatKerF p ((n : ℝ)+p-1) g x y ∂((B : ℝ≥0∞) • ν)
        ∂((B : ℝ≥0∞) • ν) := lintegral_mono' hσν fun x => lintegral_mono' hσν le_rfl
      _ = (B : ℝ≥0∞)*(B : ℝ≥0∞)*PDE.gagliardoSeminorm U (1-1/p) p g ^ p := by
        simp_rw [lintegral_smul_measure, smul_eq_mul]
        rw [lintegral_const_mul'' _ hF.lintegral_prod_right'.aemeasurable, ← gagliardoSeminorm_rpow U hp0 g]
        ring
      _ ≤ _ := by gcongr; exact le_add_self
  have hwL := lintegral_localizedTracePullback_le hΦ hAm hμ hM
    (fun v => hMb (Φ v)) hp0 hgm
  refine (add_le_add (hwL.trans (mul_le_mul_right hL _)) (hG.trans (mul_le_mul_right (add_le_add hL hS) _))).trans_eq ?_
  have hMP : ((M^p).toNNReal : ℝ≥0∞) = ENNReal.ofReal (M^p) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.rpow_nonneg hM _)]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, hMP]
  unfold S
  ring

/-- The norm of a real Sobolev pair is bounded by twice the p-th root of
the combined value and gradient energy. -/
theorem w1pPairNorm_le_energy_rpow {U : Set (Vec (n+1))} {p : ℝ} (hp : 1 < p)
    {f : Vec (n+1) → ℝ} {G : Vec (n+1) → Vec (n+1)}
    (h : IsW1p U (ENNReal.ofReal p) f G) :
    PDE.w1pPairNorm U p f G ≤ 2 * (∫⁻ x in U,
      ENNReal.ofReal (|f x|^p) + ENNReal.ofReal (PDE.vecEuclideanNorm (G x)^p))^(1/p) := by
  have hp0 : 0 < p := by linarith
  let E := ∫⁻ x in U, ENNReal.ofReal (|f x|^p) + ENNReal.ofReal (PDE.vecEuclideanNorm (G x)^p)
  have hval : eLpNorm f (ENNReal.ofReal p) (volume.restrict U) ≤ E^(1/p) := by
    have he := trace_eLpNorm_rpow_eq hp0 h.1.aestronglyMeasurable
    have hroot := congrArg (fun a : ℝ≥0∞ => a^(1/p)) he
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hroot
    rw [hroot]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun _ => le_self_add) (by positivity)
  have hgrad : eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p)
      (volume.restrict U) ≤ E^(1/p) := by
    have he := trace_eLpNorm_rpow_eq hp0
      (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable h.2.1.aestronglyMeasurable)
    have hroot := congrArg (fun a : ℝ≥0∞ => a^(1/p)) he
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hroot
    rw [hroot]
    simp only [abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun _ => le_add_self) (by positivity)
  unfold PDE.w1pPairNorm
  simpa only [two_mul] using add_le_add hval hgrad

/-- One chart piece has a bounded Sobolev lift and the desired trace.
All constants are uniform over the boundary data. -/
theorem exists_traceLocalModel_bound
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ θ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζK : HasCompactSupport ζ) (hζN : tsupport ζ ⊆ N)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    (hθ1 : ∀ x ∈ tsupport ζ, θ x = 1) {p : ℝ} (hp : 1 < p) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
    ∃ C : ℝ≥0, ∀ g : Vec (n+1) → ℝ, Measurable g → PDE.IsBesov U (1-1/p) p g →
      ∃ h : IsW1p U (ENNReal.ofReal p) (traceLocalLift Q i γ θ (traceFlatModel i (w g)))
        (traceLocalLiftGrad Q i γ θ (traceFlatModel i (w g)) (gradient (traceFlatModel i (w g)))),
        PDE.IsTraceOf U p h.toW1pFunction (fun x => ζ x*g x) ∧
        PDE.w1pNorm U p h.toW1pFunction ≤ C * PDE.besovNorm U (1-1/p) p g := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
  obtain ⟨D,hD⟩ := exists_flatBoundaryData_energy_of_lipschitzChart hU hUb hN hQ hγ hUN
    (hζ.of_le (by exact_mod_cast le_top)) hζK hζN hp
  obtain ⟨B,hB⟩ := exists_traceFlatModel_energy_le n hp
  obtain ⟨A',hA'⟩ := exists_traceLocalLift_bound hU.1 hN hQ hγ hUN hθ hθK hθN hp
  let K := ((B : ℝ≥0∞) * D)^(1/p)
  have hp0 : 0 < p := by linarith
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
  refine ⟨A'*2*K.toNNReal, fun g hgm hg => ?_⟩
  let S := PDE.besovNorm U (1-1/p) p g
  obtain ⟨hw,he⟩ := hD g hgm hg
  have hfin : flatGagliardo n ((n : ℝ)+p-1) p (w g) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (le_add_self.trans he) (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg hp0.le hg.2.ne))))
  have hgn : MemLp g (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) :=
    lt_of_le_of_lt le_self_add hg.2
  obtain ⟨hflat,hE⟩ := hB i (w g) hw hfin
  obtain ⟨hlocal,hlocalbd⟩ := hA' hflat
  obtain ⟨h,htr⟩ := isTraceOf_traceLocalModel hU hUb hN hQ hγ hUN hζ hζN hζK hθ hθK hθN hθ1 hp
    hgm hgn hw hfin
  refine ⟨h,htr,?_⟩
  have hflatNorm := w1pPairNorm_le_energy_rpow hp hflat
  have hfull : (∫⁻ x in traceFlatHalf i, ENNReal.ofReal (|traceFlatModel i (w g) x|^p) +
      ENNReal.ofReal (PDE.vecEuclideanNorm (gradient (traceFlatModel i (w g)) x)^p)) ≤
      (B : ℝ≥0∞) * D * S^p := by
    simp_rw [← euclideanNorm_eq_vecEuclideanNorm]
    exact hE.trans (by rw [mul_assoc]; exact mul_le_mul_right he _)
  have hroot := ENNReal.rpow_le_rpow hfull (show 0 ≤ 1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hroot
  change PDE.w1pPairNorm U p _ _ ≤ _
  calc _ ≤ (A' : ℝ≥0∞) * PDE.w1pPairNorm (traceFlatHalf i) p _ _ := hlocalbd
    _ ≤ (A' : ℝ≥0∞) * (2*(K*S)) :=
      mul_le_mul_right (hflatNorm.trans (mul_le_mul_right hroot _)) _
    _ = _ := by
      push_cast
      rw [ENNReal.coe_toNNReal hK]
      ring

/-- Almost-everywhere equality of the native boundary data transfers to
their local flat pullbacks. -/
theorem localizedTracePullback_congr_ae {U N : Set (Vec (n+1))}
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {ζ g h : Vec (n+1) → ℝ}
    (he : g =ᵐ[PDE.boundarySurfaceMeasure U] h) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    localizedTracePullback Φ A (ζ ∘ Φ) g =ᵐ[volume]
      localizedTracePullback Φ A (ζ ∘ Φ) h := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  obtain ⟨_,B,_,_,hcomp⟩ := traceSurfaceMeasure_comparable n
  have hΦ : Measurable Φ := measurable_levelGraph hQ hγ le_rfl
  have hAm : MeasurableSet A := hΦ (isClosed_frontier.measurableSet.inter hN.measurableSet)
  have hμ : Measure.map Φ (volume.restrict A) ≤
      (projConst n : ℝ≥0∞)^(n : ℝ) • σ :=
    (map_levelGraph_restrict_le_hausdorff hQ hγ (frontier U ∩ N)).trans
      (by gcongr; exact Measure.restrict_mono inter_subset_left le_rfl)
  obtain ⟨M,hsub,hMm,hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 he)
  have hσ0 : σ M = 0 := le_antisymm (((hcomp U).2 M).trans (by simp [Measure.smul_apply,hM0])) bot_le
  have hpre : (volume.restrict A) (Φ ⁻¹' M) = 0 := by
    have hle := hμ M
    rw [Measure.map_apply hΦ hMm,Measure.smul_apply,hσ0,smul_zero] at hle
    exact le_antisymm hle bot_le
  have hae : ∀ᵐ v ∂volume.restrict A, Φ v ∉ M := by
    rw [ae_iff]
    have hs : {v : Vec n | ¬ Φ v ∉ M} = Φ ⁻¹' M := by
      ext v
      simp only [mem_ofPred_eq,not_not,mem_preimage]
    rw [hs]
    exact hpre
  rw [ae_restrict_iff' hAm] at hae
  filter_upwards [hae] with v hv
  change localizedTracePullback Φ A (ζ ∘ Φ) g v = localizedTracePullback Φ A (ζ ∘ Φ) h v
  by_cases hvA : v ∈ A
  · have hEq : g (Φ v) = h (Φ v) := by
      by_contra hne
      exact hv hvA (hsub hne)
    simp only [localizedTracePullback,indicator_of_mem hvA,Function.comp_apply,hEq]
  · simp only [localizedTracePullback,indicator_of_notMem hvA]

/-- The same local bound extends from measurable representatives to the
native a.e.-defined Besov class. -/
theorem exists_traceLocalModel_bound_ae
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ θ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζK : HasCompactSupport ζ) (hζN : tsupport ζ ⊆ N)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    (hθ1 : ∀ x ∈ tsupport ζ, θ x = 1) {p : ℝ} (hp : 1 < p) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
    ∃ C : ℝ≥0, ∀ g : Vec (n+1) → ℝ, PDE.IsBesov U (1-1/p) p g →
      ∃ h : IsW1p U (ENNReal.ofReal p) (traceLocalLift Q i γ θ (traceFlatModel i (w g)))
        (traceLocalLiftGrad Q i γ θ (traceFlatModel i (w g)) (gradient (traceFlatModel i (w g)))),
        PDE.IsTraceOf U p h.toW1pFunction (fun x => ζ x*g x) ∧
        PDE.w1pNorm U p h.toW1pFunction ≤ C * PDE.besovNorm U (1-1/p) p g := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
  obtain ⟨C,hC⟩ := exists_traceLocalModel_bound hU hUb hN hQ hγ hUN hζ hζK hζN hθ hθK hθN hθ1 hp
  refine ⟨C,fun g hg => ?_⟩
  let g' := hg.1.mk g
  have he : g =ᵐ[PDE.boundarySurfaceMeasure U] g' := hg.1.ae_eq_mk
  have hnorm : PDE.besovNorm U (1-1/p) p g = PDE.besovNorm U (1-1/p) p g' := by
    unfold PDE.besovNorm
    rw [eLpNorm_congr_ae he, gagliardoSeminorm_eq, gagliardoSeminorm_eq, gagInt_congr_ae he]
  have hg' : PDE.IsBesov U (1-1/p) p g' := ⟨hg.1.measurable_mk.aemeasurable, hnorm ▸ hg.2⟩
  obtain ⟨h,htr,hbd⟩ := hC g' hg.1.measurable_mk hg'
  have hw : w g =ᵐ[volume] w g' := localizedTracePullback_congr_ae hN hQ hγ (ζ := ζ) he
  have hmodel : traceFlatModel i (w g) = traceFlatModel i (w g') := by
    unfold traceFlatModel
    rw [modelExt_congr_ae hw]
  have hlocal : IsW1p U (ENNReal.ofReal p) (traceLocalLift Q i γ θ (traceFlatModel i (w g)))
      (traceLocalLiftGrad Q i γ θ (traceFlatModel i (w g)) (gradient (traceFlatModel i (w g)))) := by
    rw [hmodel]
    exact h
  have hu : hlocal.toW1pFunction = h.toW1pFunction := by
    apply PDE.W1pFunction.ext
    · change traceLocalLift Q i γ θ (traceFlatModel i (w g)) = _
      rw [hmodel]
      rfl
    · change traceLocalLiftGrad Q i γ θ (traceFlatModel i (w g)) (gradient (traceFlatModel i (w g))) = _
      rw [hmodel]
      rfl
  refine ⟨hlocal,?_,?_⟩
  · rw [hu]
    exact isTraceOf_congr_boundary htr (he.symm.mono fun x hx => by simp [hx])
  · rw [hu,hnorm]
    exact hbd

end QSH
