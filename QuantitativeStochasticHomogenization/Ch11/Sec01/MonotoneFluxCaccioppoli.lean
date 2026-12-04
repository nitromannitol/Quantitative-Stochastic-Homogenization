import QuantitativeStochasticHomogenization.AppC.InteriorCaccioppoli

/-!
# Caccioppoli inequality for a monotone flux

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.1, Lemma 11.1 and (11.14): if `w = u - v` is the difference of two weak solutions of
`-∇·D_pL(∇·, x) = 0` in `B_r`, then `h = ∇w` and the flux difference `F = D_pL(∇u) - D_pL(∇v)`
satisfy `|h|² ≤ F · h` (11.6), `|F| ≤ Λ |h|` (11.7) and `∇·F = 0` weakly, and
`‖∇w‖_{L̲²(B_{r/2})} ≤ (C/r) ‖w - (w)_{B_r}‖_{L̲²(B_r)}` with `C(d, Λ)`.

This file proves the abstract core with the flux `F` given: the cutoff `φ` is supported in the
smaller ball `B_{3r/4}`, on which `w ∈ H¹`, and `φ² (w - (w)_{B_r})` is tested against the flux
(`integral_dot_flux_h10_eq_zero`), which is a limit of smooth tests since `F ∈ L²(B_{3r/4})`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A weakly divergence-free square-integrable flux is orthogonal to the gradient of every
element of `H¹₀(U)` when `U` carries an `H¹` function: the pairing `∫_U F · ∇v` vanishes. -/
theorem integral_dot_flux_h10_eq_zero {U : Set (Vec d)} {w : Vec d → ℝ} {h F : Vec d → Vec d}
    (hw : MemLp w 2 (volume.restrict U)) (hh : ∀ i, MemLp (fun x => h x i) 2 (volume.restrict U))
    (hweak : HasWeakGradient U w h) (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U F (fun _ => 0)) (v : PDE.H10Function U) :
    IntegrableOn (fun x => dot (F x) (v.toH1Function.grad x)) U ∧
      ∫ x in U, dot (F x) (v.toH1Function.grad x) = 0 := by
  have hsol : PDE.IsWeakDivergenceFormL2SolutionOn (fun _ => (0 : Mat d)) U
      (toH1FunctionOn hw hh hweak) (fun _ => 0) F :=
    { flux_memL2 := fun i => by
        have : (fun x => PDE.matVecMul (0 : Mat d) ((toH1FunctionOn hw hh hweak).grad x) i) =
            fun _ => (0 : ℝ) := by
          funext x
          simp [PDE.matVecMul]
        rw [this]
        exact MemLp.zero
      source_memL2 := MemLp.zero
      forcing_memL2 := hF
      identity := fun φ => by
        have htest : IsSpatialTest U φ.toFun := ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
        have h0 := hdiv.2.2 φ.toFun htest
        have e1 : (fun x => PDE.vecDot (PDE.matVecMul (0 : Mat d)
            ((toH1FunctionOn hw hh hweak).grad x)) (φ.grad x)) = fun _ => (0 : ℝ) := by
          funext x
          simp [PDE.matVecMul, PDE.vecDot]
        rw [e1]
        change _ = (∫ x in U, (0 : ℝ) * φ.toFun x) - ∫ x in U, dot (F x) (gradient φ.toFun x)
        rw [h0]
        simp }
  obtain ⟨ht, hid⟩ := hsol.toH10SolutionOn v
  refine ⟨ht.forcing_integrable, ?_⟩
  have e2 : (fun x => PDE.vecDot (PDE.matVecMul (0 : Mat d)
      ((toH1FunctionOn hw hh hweak).grad x)) (v.toH1Function.grad x)) = fun _ => (0 : ℝ) := by
    funext x
    simp [PDE.matVecMul, PDE.vecDot]
  rw [e2] at hid
  change ∫ x in U, dot (F x) (v.toH1Function.grad x) = 0
  simp only [integral_zero, zero_mul, zero_sub] at hid
  exact neg_eq_zero.mp hid.symm


/-- Restriction of a weak divergence to a smaller domain. -/
private theorem hasWeakDivergence_mono_set {U V : Set (Vec d)} (hVU : V ⊆ U) {F : Vec d → Vec d}
    {g : Vec d → ℝ} (H : HasWeakDivergence U F g) : HasWeakDivergence V F g := by
  refine ⟨fun i => (H.1 i).mono_set hVU, H.2.1.mono_set hVU, fun ψ hψ => ?_⟩
  have hψU : IsSpatialTest U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hVU⟩
  have h1 := H.2.2 ψ hψU
  have e : ∀ W : Set (Vec d), tsupport ψ ⊆ W →
      ∫ x in W, dot (F x) (gradient ψ x) = ∫ x, dot (F x) (gradient ψ x) := fun W hW => by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hx' => hx (hW hx'))
    unfold dot gradient coordinateDerivative
    exact Finset.sum_eq_zero fun k _ => by rw [hz]; simp
  have e' : ∀ W : Set (Vec d), tsupport ψ ⊆ W →
      ∫ x in W, g x * ψ x = ∫ x, g x * ψ x := fun W hW => by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hW hx'))
    rw [hz, mul_zero]
  rw [e U hψU.2.2, e' U hψU.2.2] at h1
  rw [e V hψ.2.2, e' V hψ.2.2]
  exact h1

/-- Cauchy–Schwarz in the form `|F · g| ≤ L |h| K` when `|F|² ≤ L² |h|²` and `|g|² ≤ K²`. -/
theorem abs_dot_le_of_euclideanSq_le {F g : Vec d} {N L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hN : 0 ≤ N) (hF : euclideanSq F ≤ L ^ 2 * N ^ 2) (hg : euclideanSq g ≤ K ^ 2) :
    |dot F g| ≤ L * N * K := by
  have hcs : dot F g ^ 2 ≤ euclideanSq F * euclideanSq g := by
    have hpos : ∀ t : ℝ, 0 ≤ euclideanSq g * (t * t) + 2 * dot F g * t + euclideanSq F := by
      intro t
      have h := PDE.vecNormSq_nonneg (F + t • g)
      have hexp : euclideanSq (F + t • g) =
          euclideanSq g * (t * t) + 2 * dot F g * t + euclideanSq F := by
        change dotProduct (F + t • g) (F + t • g) =
          dotProduct g g * (t * t) + 2 * dotProduct F g * t + dotProduct F F
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm g F]
        ring
      have h' : 0 ≤ euclideanSq (F + t • g) := h
      linarith
    have h := discrim_le_zero hpos
    unfold discrim at h
    nlinarith [h]
  have hF0 : 0 ≤ euclideanSq F := PDE.vecNormSq_nonneg F
  have hg0 : 0 ≤ euclideanSq g := PDE.vecNormSq_nonneg g
  have h2 : dot F g ^ 2 ≤ (L * N * K) ^ 2 := by
    calc dot F g ^ 2 ≤ euclideanSq F * euclideanSq g := hcs
      _ ≤ (L ^ 2 * N ^ 2) * K ^ 2 := mul_le_mul hF hg hg0 (by positivity)
      _ = (L * N * K) ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (by positivity))

/-- The pointwise inequality behind the Caccioppoli inequality for a monotone flux. -/
theorem monotoneFlux_pointwise {Λ K φ t S D G : ℝ} (hφ : 0 ≤ φ) {Fh : ℝ} (hmono : S ≤ Fh)
    {N : ℝ} (hNS : N ^ 2 = S)
    (hD : |D| ≤ Λ * N * K) (hG : G = φ ^ 2 * Fh + 2 * φ * t * D) :
    φ ^ 2 * S / 2 ≤ G + 2 * Λ ^ 2 * K ^ 2 * t ^ 2 := by
  have h1 : φ ^ 2 * S ≤ φ ^ 2 * Fh := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
  have h2 : -(2 * φ * t * D) ≤ 2 * φ * |t| * (Λ * N * K) := by
    have : -(2 * φ * t * D) ≤ |2 * φ * t * D| := neg_le_abs _
    refine this.trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg hφ]
    have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 * φ * |t|)
    linarith
  have h3 : 2 * φ * |t| * (Λ * N * K) ≤ φ ^ 2 * S / 2 + 2 * Λ ^ 2 * K ^ 2 * t ^ 2 := by
    rw [← hNS, ← sq_abs t]
    nlinarith [sq_nonneg (φ * N - 2 * Λ * K * |t|)]
  rw [hG]
  linarith


/-- **Lemma 11.1 (nonlinear Caccioppoli inequality), abstract form.** Let `w ∈ L²(B_r)` have weak
gradient `h`, square integrable on every `B_ρ`, `ρ < r`, and let `F` be a weakly divergence-free
flux in `B_r` with `|h|² ≤ F · h` and `|F| ≤ Λ |h|` (the properties (11.6) and (11.7) of the
difference of fluxes of two solutions). Then
`‖h‖_{L̲²(B_{r/2})} ≤ (C/r) ‖w - (w)_{B_r}‖_{L̲²(B_r)}` with `C(d, Λ)`. -/
theorem caccioppoli_of_monotoneFlux {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ (w : Vec d → ℝ) (h F : Vec d → Vec d),
      MemLp w 2 (volume.restrict (ball 0 r)) →
      (∀ ρ : ℝ, ρ < r → MemLp h 2 (volume.restrict (ball 0 ρ))) →
      HasWeakGradient (ball 0 r) w h →
      HasWeakDivergence (ball 0 r) F (fun _ => 0) →
      (∀ᵐ x ∂(volume.restrict (ball 0 r)), euclideanSq (h x) ≤ dot (F x) (h x)) →
      (∀ᵐ x ∂(volume.restrict (ball 0 r)), euclideanNorm (F x) ≤ Λ * euclideanNorm (h x)) →
      vectorRms volume (ball 0 (r / 2)) h ≤
        C / r * scalarRms volume (ball 0 r) (fun x => w x - ⨍ y in ball 0 r, w y ∂volume) := by
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨256 * Λ * Real.sqrt (2 ^ d), by positivity, ?_⟩
  intro r hr w h F hw hh hweak hdiv hmono hlip
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    have h0 : vectorRms volume (ball 0 (r / 2)) h = 0 := by
      simp [vectorRms, euclideanSq, dot]
    rw [h0]
    unfold scalarRms
    positivity
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 3 * r / 4 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρr : ρ < r := by rw [hρdef]; linarith
  have hr2 : 0 < r / 2 := by linarith
  have hr2ρ : r / 2 < ρ := by rw [hρdef]; linarith
  have hUe : ball (0 : Vec d) ρ = PDE.euclideanBall 0 ρ := ball_eq_euclideanBall (0 : Vec d) hρ
  have hVe : ball (0 : Vec d) r = PDE.euclideanBall 0 r := ball_eq_euclideanBall (0 : Vec d) hr
  have hV2e : ball (0 : Vec d) (r / 2) = PDE.euclideanBall 0 (r / 2) := ball_eq_euclideanBall (0 : Vec d) hr2
  have hUconv : PDE.IsOpenBoundedConvexDomain (ball (0 : Vec d) ρ) := by
    rw [hUe]
    exact PDE.isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hρ
  have hVvol : (volume (ball (0 : Vec d) r)).toReal = r ^ d * ω := by
    rw [hVe, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos (0 : Vec d) hr
  have hV2vol : (volume (ball (0 : Vec d) (r / 2))).toReal = (r / 2) ^ d * ω := by
    rw [hV2e, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos (0 : Vec d) hr2
  have hVfin : volume (ball (0 : Vec d) r) ≠ ⊤ := by
    rw [hVe]
    exact PDE.volume_euclideanBall_ne_top (0 : Vec d) hr.le
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) := isFiniteMeasure_restrict.mpr hVfin
  have hVreal : volume.real (ball (0 : Vec d) r) = r ^ d * ω := by rw [measureReal_def, hVvol]
  have hVpos : 0 < volume.real (ball (0 : Vec d) r) := by rw [hVreal]; positivity
  have hsubρ : ball (0 : Vec d) ρ ⊆ ball (0 : Vec d) r := by
    intro x hx
    change euclideanNorm (x - 0) < r
    have : euclideanNorm (x - 0) < ρ := hx
    linarith
  have hsub2 : ball (0 : Vec d) (r / 2) ⊆ ball (0 : Vec d) ρ := by
    intro x hx
    change euclideanNorm (x - 0) < ρ
    have : euclideanNorm (x - 0) < r / 2 := hx
    linarith
  -- the data on `B_ρ`
  have hmonoρ : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)), euclideanSq (h x) ≤ dot (F x) (h x) :=
    ae_restrict_of_ae_restrict_of_subset hsubρ hmono
  have hlipρ : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)),
      euclideanNorm (F x) ≤ Λ * euclideanNorm (h x) :=
    ae_restrict_of_ae_restrict_of_subset hsubρ hlip
  have hwρ : MemLp w 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
    hw.mono_measure (Measure.restrict_mono hsubρ le_rfl)
  have hhρ : ∀ i, MemLp (fun x => h x i) 2 (volume.restrict (ball (0 : Vec d) ρ)) :=
    fun i => (hh ρ hρr).eval i
  have hweakρ : HasWeakGradient (ball (0 : Vec d) ρ) w h := hasWeakGradient_mono hsubρ hweak
  have hdivρ : HasWeakDivergence (ball (0 : Vec d) ρ) F (fun _ => 0) := hasWeakDivergence_mono_set hsubρ hdiv
  have hh' : PDE.MemVectorL2On (ball (0 : Vec d) ρ) h := hhρ
  have hS_int : IntegrableOn (fun x => euclideanSq (h x)) (ball (0 : Vec d) ρ) :=
    PDE.integrableOn_vecDot_of_memVectorL2On hh' hh'
  have hFsq : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)),
      euclideanSq (F x) ≤ Λ ^ 2 * euclideanSq (h x) := by
    filter_upwards [hlipρ] with x hx
    have h1 : euclideanSq (F x) = euclideanNorm (F x) ^ 2 :=
      (Real.sq_sqrt (PDE.vecNormSq_nonneg _)).symm
    have h2 : euclideanSq (h x) = euclideanNorm (h x) ^ 2 :=
      (Real.sq_sqrt (PDE.vecNormSq_nonneg _)).symm
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  have hFi : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball (0 : Vec d) ρ)) := by
    intro i
    have hm : AEStronglyMeasurable (fun x => F x i) (volume.restrict (ball (0 : Vec d) ρ)) :=
      (hdiv.1 i).aestronglyMeasurable.mono_measure (Measure.restrict_mono hsubρ le_rfl)
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    refine (hS_int.const_mul (Λ ^ 2)).mono' (hm.pow 2) ?_
    filter_upwards [hFsq] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_apply_le_vecNormSq (F x) i).trans hx
  -- the test function
  obtain ⟨c, hcdef⟩ : ∃ c, c = ⨍ y in ball (0 : Vec d) r, w y ∂volume := ⟨_, rfl⟩
  have φ : PDE.QuantitativeSmoothCutoff (ball (0 : Vec d) (r / 2)) (ball (0 : Vec d) ρ) (128 / r) := by
    have h := PDE.quantitativeBallCutoff (0 : Vec d) hr2.le hr2ρ
    rw [← hV2e, ← hUe, show 32 / (ρ - r / 2) = 128 / r by rw [hρdef]; field_simp; norm_num] at h
    exact h
  obtain ⟨K, hK⟩ : ∃ K, K = 128 / r := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨gφ, hgφ⟩ : ∃ gφ : Vec d → Vec d, gφ = fun x => PDE.classicalGradient φ.toFun x :=
    ⟨_, rfl⟩
  have hgφ_bound : ∀ x, euclideanSq (gφ x) ≤ K ^ 2 := by
    intro x
    have h1 := φ.gradient_bound x
    have h2 : PDE.vecEuclideanNorm (gφ x) ^ 2 = PDE.vecNormSq (gφ x) :=
      Real.sq_sqrt (PDE.vecNormSq_nonneg _)
    change PDE.vecNormSq (gφ x) ≤ K ^ 2
    rw [← h2, hK]
    rw [hgφ]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hφ0 : ∀ x, 0 ≤ φ x := φ.nonneg
  have hφ1 : ∀ x, φ x ≤ 1 := φ.le_one
  have hφcont : Continuous φ.toFun := φ.smooth.continuous
  obtain ⟨v, hvfun, hvgrad⟩ := exists_h10_cutoff_sq_test hUconv
    (toH1FunctionOn hwρ hhρ hweakρ) c φ.smooth φ.hasCompactSupport φ.tsupport_subset
  simp only [toH1FunctionOn, ← hgφ] at hvfun hvgrad
  obtain ⟨hFv_int, hFv⟩ := integral_dot_flux_h10_eq_zero hwρ hhρ hweakρ hFi hdivρ v
  -- the energy inequality
  have hwm : MemLp (fun x => w x - c) 2 (volume.restrict (ball (0 : Vec d) r)) := hw.sub (memLp_const c)
  have hwV_int : IntegrableOn (fun x => (w x - c) ^ 2) (ball (0 : Vec d) r) := hwm.integrable_sq
  have hwU_int : IntegrableOn (fun x => (w x - c) ^ 2) (ball (0 : Vec d) ρ) := hwV_int.mono_set hsubρ
  have hφ2S_int : IntegrableOn (fun x => φ x ^ 2 * euclideanSq (h x)) (ball (0 : Vec d) ρ) := by
    refine hS_int.bdd_mul (c := 1) (hφcont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hφ0 x) (hφ1 x)
  have hpt : ∀ x, dot (F x) (v.toH1Function.grad x) =
      φ x ^ 2 * dot (F x) (h x) + 2 * φ x * (w x - c) * dot (F x) (gφ x) := by
    intro x
    rw [hvgrad x]
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hae : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)), φ x ^ 2 * euclideanSq (h x) / 2 ≤
      dot (F x) (v.toH1Function.grad x) + 2 * Λ ^ 2 * K ^ 2 * (w x - c) ^ 2 := by
    filter_upwards [hmonoρ, hFsq] with x hm hF2
    have hNS : euclideanNorm (h x) ^ 2 = euclideanSq (h x) :=
      Real.sq_sqrt (PDE.vecNormSq_nonneg _)
    refine monotoneFlux_pointwise (hφ0 x) hm hNS ?_ (hpt x)
    exact abs_dot_le_of_euclideanSq_le (N := euclideanNorm (h x)) hΛ0.le hK0 (Real.sqrt_nonneg _) (by
      rw [hNS]; exact hF2) (hgφ_bound x)
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ x in ball (0 : Vec d) ρ, φ x ^ 2 * euclideanSq (h x) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = ∫ x in ball (0 : Vec d) r, (w x - c) ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := hWdef ▸ integral_nonneg fun x => sq_nonneg _
  have hIW : I ≤ 4 * Λ ^ 2 * K ^ 2 * W := by
    have hrhs : IntegrableOn (fun x => dot (F x) (v.toH1Function.grad x) +
        2 * Λ ^ 2 * K ^ 2 * (w x - c) ^ 2) (ball (0 : Vec d) ρ) :=
      hFv_int.add (hwU_int.const_mul _)
    have h1 := integral_mono_ae (hφ2S_int.div_const 2) hrhs hae
    rw [integral_div, integral_add hFv_int (hwU_int.const_mul _), hFv, integral_const_mul,
      ← hIdef] at h1
    have h2 : ∫ x in ball (0 : Vec d) ρ, (w x - c) ^ 2 ≤ W := by
      rw [hWdef]
      exact setIntegral_mono_set hwV_int (Eventually.of_forall fun x => sq_nonneg _)
        (Eventually.of_forall hsubρ)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Λ ^ 2 * K ^ 2)
    linarith
  have hball : ∫ x in ball (0 : Vec d) (r / 2), euclideanSq (h x) ≤ I := by
    have hgsq_int : IntegrableOn (fun x => euclideanSq (h x)) (ball (0 : Vec d) (r / 2)) :=
      hS_int.mono_set hsub2
    rw [hIdef]
    calc ∫ x in ball (0 : Vec d) (r / 2), euclideanSq (h x)
        ≤ ∫ x in ball (0 : Vec d) (r / 2), φ x ^ 2 * euclideanSq (h x) := by
          refine setIntegral_mono_on hgsq_int (hφ2S_int.mono_set hsub2)
            (measurableSet_ball (0 : Vec d) (r / 2)) fun x hx => ?_
          rw [φ.eq_one_on_inner x hx, one_pow, one_mul]
      _ ≤ ∫ x in ball (0 : Vec d) ρ, φ x ^ 2 * euclideanSq (h x) := setIntegral_mono_set hφ2S_int
          (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (PDE.vecNormSq_nonneg _))
          (Eventually.of_forall hsub2)
  -- normalization
  obtain ⟨y, hydef⟩ : ∃ y, y = scalarRms volume (ball (0 : Vec d) r) (fun x => w x - c) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hydef ▸ Real.sqrt_nonneg _
  have hy2 : y ^ 2 = (volume.real (ball (0 : Vec d) r))⁻¹ * W := by
    rw [hydef, scalarRms, Real.sq_sqrt, setAverage_eq, smul_eq_mul, hWdef]
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (hWdef ▸ hW0)
  have hB : volume.real (ball (0 : Vec d) (r / 2)) = (r / 2) ^ d * ω := by
    rw [measureReal_def, hV2vol]
  have hBinv : (volume.real (ball (0 : Vec d) (r / 2)))⁻¹ = 2 ^ d * (volume.real (ball (0 : Vec d) r))⁻¹ := by
    rw [hB, hVreal, div_pow]
    field_simp
  have h1 : ⨍ x in ball (0 : Vec d) (r / 2), euclideanSq (h x) ∂volume ≤
      2 ^ d * (4 * Λ ^ 2 * K ^ 2 * y ^ 2) := by
    rw [setAverage_eq, smul_eq_mul, hBinv, hy2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (volume.real (ball (0 : Vec d) r))⁻¹ * ∫ x in ball (0 : Vec d) (r / 2), euclideanSq (h x)
        ≤ (volume.real (ball (0 : Vec d) r))⁻¹ * (4 * Λ ^ 2 * K ^ 2 * W) :=
          mul_le_mul_of_nonneg_left (hball.trans hIW) (inv_nonneg.mpr hVpos.le)
      _ = 4 * Λ ^ 2 * K ^ 2 * ((volume.real (ball (0 : Vec d) r))⁻¹ * W) := by ring
  have h2 : 2 ^ d * (4 * Λ ^ 2 * K ^ 2 * y ^ 2) =
      (256 * Λ * Real.sqrt (2 ^ d) / r * y) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hK]
    field_simp
    ring
  rw [vectorRms, ← hcdef, ← hydef]
  calc Real.sqrt (⨍ x in ball (0 : Vec d) (r / 2), euclideanSq (h x) ∂volume)
      ≤ Real.sqrt ((256 * Λ * Real.sqrt (2 ^ d) / r * y) ^ 2) :=
        Real.sqrt_le_sqrt (h1.trans_eq h2)
    _ = 256 * Λ * Real.sqrt (2 ^ d) / r * y := Real.sqrt_sq (by positivity)

end QSH
