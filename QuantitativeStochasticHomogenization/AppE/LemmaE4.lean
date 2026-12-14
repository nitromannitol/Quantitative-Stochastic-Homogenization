import QuantitativeStochasticHomogenization.AppE.EnergyEstimate

/-!
# Lemma E.4: the energy estimate

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix E, Lemma E.4, (E.13)–(E.14) (AKM.txt 30295-30347). For a weak solution `u` of
`(∂ₜ - ∇·a∇)u = 0` in `(t₁, t₂) × B_r` and `ψ` smooth with `uψ = 0` on `(t₁, t₂) × ∂B_r`,
for every `ε ∈ (0, ½)`,
`½ ∂ₜ ∫_{B_r} |uψ|² + ε ∫_{B_r} |∇u|² ψ² ≤ ∫_{B_r} |u|² (Λ/(1-ε) |∇ψ|² + ψ ∂ₜψ)`,
in the integrated form between almost every two times `s ≤ t`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

open EnergyE4 PDE.Parabolic.WeakSlice

variable {d : ℕ}

/-- The derivatives of `θ(t) ζ(x) ψ(x, t)` where `θ = 1` near `t`. -/
private theorem derivs_cutoff_prod {θ : ℝ → ℝ} {ζ : Vec d → ℝ} {ψ : Vec d × ℝ → ℝ}
    {z : Vec d × ℝ} (hθ : θ =ᶠ[𝓝 z.2] fun _ => 1) (hζ : Differentiable ℝ ζ)
    (hψ : DifferentiableAt ℝ ψ z) :
    PDE.parTimeDeriv (fun w => θ w.2 * ζ w.1 * ψ w) z = ζ z.1 * PDE.parTimeDeriv ψ z ∧
      ∀ i, PDE.parSpaceGrad (fun w => θ w.2 * ζ w.1 * ψ w) z i =
        ζ z.1 * PDE.parSpaceGrad ψ z i + ψ z * PDE.classicalGradient ζ z.1 i := by
  have hev : (fun w : Vec d × ℝ => θ w.2 * ζ w.1 * ψ w) =ᶠ[𝓝 z] fun w => ζ w.1 * ψ w :=
    (hθ.comp_tendsto continuous_snd.continuousAt).mono fun w hw => by
      simp only [Function.comp_apply] at hw
      show θ w.2 * ζ w.1 * ψ w = ζ w.1 * ψ w
      rw [hw, one_mul]
  have hd : HasFDerivAt (fun w : Vec d × ℝ => ζ w.1 * ψ w)
      (ζ z.1 • fderiv ℝ ψ z +
        ψ z • (fderiv ℝ ζ z.1).comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) z := by
    exact ((hζ z.1).hasFDerivAt.comp z hasFDerivAt_fst).fun_mul hψ.hasFDerivAt
  refine ⟨?_, fun i => ?_⟩
  · simp [PDE.parTimeDeriv, hev.fderiv_eq, hd.fderiv]
  · simp [PDE.parSpaceGrad, PDE.classicalGradient, hev.fderiv_eq, hd.fderiv]

/-- Square-integrable flux of a solution (with `u* = 0`). -/
private theorem memLp_flux_zero {Λ : ℝ} (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (i : Fin d) :
    MemLp (fun z => ((a z.1).mulVec (u.grad z) + (fun _ : Vec d × ℝ => (0 : Vec d)) z) i) 2
      (volume.restrict (U ×ˢ I)) := by
  have hd : 0 < d := Fin.pos i
  have hΛ : 1 ≤ Λ := by
    have h := (a.elliptic 0 (unitVector ⟨0, hd⟩))
    have e : euclideanSq (unitVector (d := d) ⟨0, hd⟩) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [e] at h
    linarith [h.1, h.2]
  exact memLp_parabolicFlux hΛ a u (F := fun _ => 0) (fun _ => by simp) i

/-- The compact set `B̄_r × [s, t]`. -/
private theorem isCompact_closedEuclidean_prod {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    IsCompact ({x : Vec d | euclideanSq x ≤ r ^ 2} ×ˢ Icc s t) := by
  refine IsCompact.prod ?_ isCompact_Icc
  refine (isCompact_closedBall (0 : Vec d) r).of_isClosed_subset
    (isClosed_le continuous_euclideanSq' continuous_const) fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs]
  exact (sq_apply_le_vecNormSq x i).trans hx

/-- The cutoff `θ(t) ζ(x) ψ(x, t)` of `U × I`, for smooth `θ`, `ζ` with compact supports in `I`,
`U`, and `ψ` smooth on an open set `O ⊇ U × I`. -/
private theorem exists_parCutoff_prod {U : Set (Vec d)} {I : Set ℝ} {O : Set (Vec d × ℝ)}
    {ψ : Vec d × ℝ → ℝ} (hO : IsOpen O) (hUIO : U ×ˢ I ⊆ O) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O)
    {θ : ℝ → ℝ} (hθs : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθI : tsupport θ ⊆ I)
    {ζ : Vec d → ℝ} (hζs : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζcs : HasCompactSupport ζ)
    (hζU : tsupport ζ ⊆ U) :
    ∃ φ : PDE.ParCutoff U I, φ.toFun = fun z => θ z.2 * ζ z.1 * ψ z := by
  set f : Vec d × ℝ → ℝ := fun z => θ z.2 * ζ z.1
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hθs.comp contDiff_snd).mul (hζs.comp contDiff_fst)
  set Z := tsupport ζ ×ˢ tsupport θ
  have hZc : IsCompact Z := hζcs.isCompact.prod hθc.isCompact
  have hZ : Z ⊆ U ×ˢ I := prod_mono hζU hθI
  have hf0 : ∀ z, z ∉ Z → f z = 0 := by
    rintro ⟨x, τ⟩ hz
    simp only [Z, mem_prod, not_and_or] at hz
    rcases hz with hx | hτ
    · simp [f, image_eq_zero_of_notMem_tsupport hx]
    · simp [f, image_eq_zero_of_notMem_tsupport hτ]
  have hfZ : tsupport f ⊆ Z :=
    closure_minimal (fun z hz => by_contra fun h => hz (hf0 z h)) hZc.isClosed
  refine ⟨⟨fun z => θ z.2 * ζ z.1 * ψ z,
    (contDiff_mul_of_tsupport_subset hO hfs (hfZ.trans (hZ.trans hUIO)) hψ).of_le
      (by exact_mod_cast le_top), ⟨Z, hZc, hZ, fun z _ hz => ?_⟩⟩, rfl⟩
  show f z * ψ z = 0
  rw [hf0 z hz, zero_mul]

/-- `|g|² c² ≤ 2 |c g + b w|² + 2 b² |w|²`: the domination of `|∇u|² ψ²` by the lateral condition
`|ψ∇u + u∇ψ|²` and by `u² |∇ψ|²`. -/
private theorem euclideanSq_mul_sq_le (g w : Vec d) (b c : ℝ) :
    euclideanSq g * c ^ 2 ≤ 2 * euclideanSq (c • g + b • w) + 2 * (b ^ 2 * euclideanSq w) := by
  simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (c * g i + 2 * (b * w i))]

/-- The energy estimate with the cutoffs `ζ_n` and the second Young split with parameter `κ > 0`,
between two times `s < t`, given the integrability on `B_r × (s, t]` of `|∇u|² ψ²`, of the right
side of (E.13) and of the boundary-layer terms `(uψ)² |∇ζ_n|²`. -/
private theorem energy_step {Λ : ℝ} (a : CoefficientField d Λ) {r t₁ t₂ : ℝ} (hr : 0 < r)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo t₁ t₂)) {ψ : Vec d × ℝ → ℝ}
    {O : Set (Vec d × ℝ)}
    (hu : IsParabolicSolution a (ball 0 r) (Ioo t₁ t₂) u (fun _ => 0))
    (hO : IsOpen O) (hOsub : ball (0 : Vec d) r ×ˢ Ioo t₁ t₂ ⊆ O)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {s t : ℝ} (hsI : s ∈ Ioo t₁ t₂) (htI : t ∈ Ioo t₁ t₂)
    (hst : s < t)
    (hDint : IntegrableOn (fun z => euclideanSq (u.grad z) * ψ z ^ 2) (ball 0 r ×ˢ Ioc s t))
    (hRint : IntegrableOn (fun z => u.toFun z ^ 2 *
      (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z))
      (ball 0 r ×ˢ Ioc s t))
    (hEint : ∀ n, IntegrableOn (fun z => (u.toFun z * ψ z) ^ 2 *
      PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r (layerScale r n)) z.1))
      (ball 0 r ×ˢ Ioc s t)) :
    ∀ κ : ℝ, 0 < κ → ∀ n : ℕ,
      (1 / 2) * (∫ x in ball 0 r, layerCutoff (d := d) r (layerScale r n) x ^ 2 *
          (u.toFun (x, t) * ψ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball 0 r, layerCutoff (d := d) r (layerScale r n) x ^ 2 *
          (u.toFun (x, s) * ψ (x, s)) ^ 2) +
        ε * (∫ z in ball 0 r ×ˢ Ioc s t, layerCutoff (d := d) r (layerScale r n) z.1 ^ 2 *
          (euclideanSq (u.grad z) * ψ z ^ 2)) ≤
      (∫ z in ball 0 r ×ˢ Ioc s t, layerCutoff (d := d) r (layerScale r n) z.1 ^ 2 *
          (u.toFun z ^ 2 * (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) +
            ψ z * PDE.parTimeDeriv ψ z))) +
        Λ * κ ^ 2 * (∫ z in ball 0 r ×ˢ Ioc s t,
          layerCutoff (d := d) r (layerScale r n) z.1 ^ 2 * (euclideanSq (u.grad z) * ψ z ^ 2)) +
        Λ / κ ^ 2 * ∫ z in ball 0 r ×ˢ Ioc s t, (u.toFun z * ψ z) ^ 2 *
          PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r (layerScale r n)) z.1) := by
  let U := ball (0 : Vec d) r
  let I := Ioo t₁ t₂
  obtain ⟨J, hJdef⟩ : ∃ J : Set ℝ, J = Ioc s t := ⟨_, rfl⟩
  rw [← hJdef] at hDint hRint hEint ⊢
  have hUo : IsOpen U := EnergyE4.isOpen_ball_zero hr
  have hUm : MeasurableSet U := hUo.measurableSet
  have hJm : MeasurableSet J := hJdef ▸ measurableSet_Ioc
  have hJIcc : ∀ τ ∈ J, τ ∈ Icc s t := fun τ hτ => by
    rw [hJdef] at hτ; exact ⟨hτ.1.le, hτ.2⟩
  have hUJm : MeasurableSet (U ×ˢ J) := hUm.prod hJm
  have hJI : J ⊆ I := fun τ hτ =>
    ⟨hsI.1.trans_le (hJIcc τ hτ).1, (hJIcc τ hτ).2.trans_lt htI.2⟩
  have hUJI : U ×ˢ J ⊆ U ×ˢ I := prod_mono subset_rfl hJI
  have hUJO : U ×ˢ J ⊆ O := hUJI.trans hOsub
  have hψd : ∀ z ∈ O, DifferentiableAt ℝ ψ z := fun z hz =>
    (hψ.differentiableOn (by simp) z hz).differentiableAt (hO.mem_nhds hz)
  -- bounded multipliers
  have hbdd : ∀ {F m : Vec d × ℝ → ℝ} (c : ℝ), IntegrableOn F (U ×ˢ J) →
      ContinuousOn m (U ×ˢ J) → (∀ z ∈ U ×ˢ J, |m z| ≤ c) →
      IntegrableOn (fun z => m z * F z) (U ×ˢ J) := fun {F m} c hF hm hmb =>
    Integrable.bdd_mul hF (hm.aestronglyMeasurable hUJm)
      ((ae_restrict_iff' hUJm).2 (Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs]; exact hmb z hz))
  -- the time cutoff
  obtain ⟨θ, hθs, hθc, hθI, hθ1⟩ := exists_timeCutoff hsI.1 hst.le htI.2
  have hθt : θ t = 1 := (hθ1 t ⟨hst.le, le_rfl⟩).eq_of_nhds
  have hθs' : θ s = 1 := (hθ1 s ⟨le_rfl, hst.le⟩).eq_of_nhds
  -- the cutoffs `ζ_n` and the cutoffs `φ_n = θ ζ_n ψ` of `U × I`
  set ζ : ℕ → Vec d → ℝ := fun n => layerCutoff (d := d) r (layerScale r n) with hζdef
  have hζ : ∀ n, _ := fun n => layerCutoff_spec (d := d) (layerScale_pos hr n)
    (layerScale_le hr n)
  have hζU : ∀ n, tsupport (ζ n) ⊆ U := fun n x hx => by
    obtain ⟨-, -, hts, -, -, -, -⟩ := hζ n
    have h1 := mem_euclideanBall_zero_iff.1 (hts hx)
    have hδ := layerScale_pos hr n
    have hδr := layerScale_le hr n
    refine (mem_ball_zero_iff_sq hr).2 (h1.trans ?_)
    nlinarith
  have hφ : ∀ n, ∃ φ : PDE.ParCutoff U I, φ.toFun = fun z => θ z.2 * ζ n z.1 * ψ z := fun n =>
    exists_parCutoff_prod hO hOsub hψ hθs hθc hθI (hζ n).1 (hζ n).2.1 (hζU n)
  -- the flux and the energy identity for each `n`
  set G : Vec d × ℝ → Vec d := fun z => (a z.1).mulVec (u.grad z) +
    (fun _ : Vec d × ℝ => (0 : Vec d)) z with hGdef
  have hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I)) := memLp_flux_zero a u
  have hu' : IsParabolicFluxSolution U I u G := hu
  have hGi : ∀ z i, G z i = (a z.1).mulVec (u.grad z) i := fun z i => by
    simp only [hGdef, add_zero]
  -- derivatives of `φ_n` on `U × J`
  have hder : ∀ n, ∀ z ∈ U ×ˢ J,
      PDE.parTimeDeriv (fun w => θ w.2 * ζ n w.1 * ψ w) z = ζ n z.1 * PDE.parTimeDeriv ψ z ∧
      ∀ i, PDE.parSpaceGrad (fun w => θ w.2 * ζ n w.1 * ψ w) z i =
        ζ n z.1 * PDE.parSpaceGrad ψ z i + ψ z * PDE.classicalGradient (ζ n) z.1 i := by
    intro n z hz
    obtain ⟨hζs, -⟩ := hζ n
    exact derivs_cutoff_prod (hθ1 z.2 (hJIcc z.2 hz.2))
      (hζs.differentiable (by simp)) (hψd z (hUJO hz))
  -- the gradient of `ζ_n`, squared
  set C : ℕ → Vec d → ℝ := fun n x => PDE.vecNormSq (PDE.classicalGradient (ζ n) x) with hCdef
  have hζ01 : ∀ n x, 0 ≤ ζ n x ∧ ζ n x ≤ 1 := fun n x => by
    obtain ⟨-, -, -, h0, h1, -, -⟩ := hζ n; exact ⟨h0 x, h1 x⟩
  have hζc : ∀ n, Continuous (ζ n) := fun n => (hζ n).1.continuous
  -- the integrands
  set D : Vec d × ℝ → ℝ := fun z => euclideanSq (u.grad z) * ψ z ^ 2 with hDdef
  set R : Vec d × ℝ → ℝ := fun z => u.toFun z ^ 2 *
    (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z) with hRdef
  set E : ℕ → Vec d × ℝ → ℝ := fun n z => (u.toFun z * ψ z) ^ 2 * C n z.1 with hEdef
  have hζint : ∀ n {F : Vec d × ℝ → ℝ}, IntegrableOn F (U ×ˢ J) →
      IntegrableOn (fun z => ζ n z.1 ^ 2 * F z) (U ×ˢ J) := fun n {F} hF =>
    hbdd 1 hF (((hζc n).comp continuous_fst).pow 2).continuousOn fun z _ => by
      rw [abs_pow, abs_of_nonneg (hζ01 n z.1).1]
      exact pow_le_one₀ (hζ01 n z.1).1 (hζ01 n z.1).2
  -- the estimate for each `n` and each `κ > 0`
  have hstep : ∀ κ : ℝ, 0 < κ → ∀ n,
      (1 / 2) * (∫ x in U, ζ n x ^ 2 * (u.toFun (x, t) * ψ (x, t)) ^ 2) -
          (1 / 2) * (∫ x in U, ζ n x ^ 2 * (u.toFun (x, s) * ψ (x, s)) ^ 2) +
          ε * (∫ z in U ×ˢ J, ζ n z.1 ^ 2 * D z) ≤
        (∫ z in U ×ˢ J, ζ n z.1 ^ 2 * R z) + Λ * κ ^ 2 * (∫ z in U ×ˢ J, ζ n z.1 ^ 2 * D z) +
          Λ / κ ^ 2 * ∫ z in U ×ˢ J, E n z := by
    intro κ hκ n
    obtain ⟨φ, hφe⟩ := hφ n
    obtain ⟨hAi, hBi, hid⟩ := fluxEnergyIdentity hUo ordConnected_Ioo u hG hu' φ hsI htI hst
    rw [← hJdef] at hAi hBi hid
    have e_t : ∫ x in U, φ.toFun (x, t) ^ 2 * u.toFun (x, t) ^ 2 =
        ∫ x in U, ζ n x ^ 2 * (u.toFun (x, t) * ψ (x, t)) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hφe, hθt, one_mul]; ring)
    have e_s : ∫ x in U, φ.toFun (x, s) ^ 2 * u.toFun (x, s) ^ 2 =
        ∫ x in U, ζ n x ^ 2 * (u.toFun (x, s) * ψ (x, s)) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only [hφe, hθs', one_mul]; ring)
    rw [e_t, e_s] at hid
    -- the pointwise inequality on `U × J`
    set Q : Vec d × ℝ → ℝ := fun z => ζ n z.1 ^ 2 * R z - ε * (ζ n z.1 ^ 2 * D z) +
      Λ * κ ^ 2 * (ζ n z.1 ^ 2 * D z) + Λ / κ ^ 2 * E n z with hQdef
    have hpt : ∀ z ∈ U ×ˢ J,
        u.toFun z ^ 2 * φ.toFun z * PDE.parTimeDeriv φ.toFun z -
          ∑ i, G z i * (φ.toFun z ^ 2 * u.grad z i +
            2 * φ.toFun z * u.toFun z * PDE.parSpaceGrad φ.toFun z i) ≤ Q z := by
      intro z hz
      have hθz : θ z.2 = 1 := (hθ1 z.2 (hJIcc z.2 hz.2)).eq_of_nhds
      obtain ⟨hdt, hdx⟩ := hder n z hz
      rw [← hφe] at hdt hdx
      have hφz : φ.toFun z = ζ n z.1 * ψ z := by rw [hφe]; simp only [hθz, one_mul]
      have hsplit : ∑ i, G z i * (φ.toFun z ^ 2 * u.grad z i +
            2 * φ.toFun z * u.toFun z * PDE.parSpaceGrad φ.toFun z i) =
          ζ n z.1 ^ 2 * ∑ i, ((a z.1).mulVec (u.grad z)) i * (ψ z ^ 2 * u.grad z i +
            2 * ψ z * u.toFun z * PDE.parSpaceGrad ψ z i) +
          2 * (ζ n z.1 * ψ z) * (ψ z * u.toFun z) * ∑ i, ((a z.1).mulVec (u.grad z)) i *
            PDE.classicalGradient (ζ n) z.1 i := by
        simp only [hGi, hdx, hφz, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hY := mul_le_mul_of_nonneg_left
        (young_flux_lower hε0 hε1 (a.symmetric z.1) (a.elliptic z.1) (u.grad z)
          (PDE.parSpaceGrad ψ z) (ψ z) (u.toFun z)) (sq_nonneg (ζ n z.1))
      have hX := neg_cross_le hκ (a.symmetric z.1) (a.elliptic z.1) (u.grad z)
        (PDE.classicalGradient (ζ n) z.1) (ζ n z.1 * ψ z) (ψ z * u.toFun z)
      rw [hsplit, hdt, hφz]
      simp only [hQdef, hRdef, hDdef, hEdef, hCdef]
      have e1 : euclideanSq (PDE.classicalGradient (ζ n) z.1) =
          PDE.vecNormSq (PDE.classicalGradient (ζ n) z.1) := rfl
      rw [e1] at hX
      linarith [hY, hX]
    have hQint : IntegrableOn Q (U ×ˢ J) :=
      (((hζint n hRint).sub ((hζint n hDint).const_mul ε)).add
        ((hζint n hDint).const_mul _)).add ((hEint n).const_mul _)
    have hmono : ∫ z in U ×ˢ J, (u.toFun z ^ 2 * φ.toFun z * PDE.parTimeDeriv φ.toFun z -
          ∑ i, G z i * (φ.toFun z ^ 2 * u.grad z i +
            2 * φ.toFun z * u.toFun z * PDE.parSpaceGrad φ.toFun z i)) ≤
        ∫ z in U ×ˢ J, Q z := setIntegral_mono_on (hAi.sub hBi) hQint hUJm hpt
    have hsub : ∫ z in U ×ˢ J, (u.toFun z ^ 2 * φ.toFun z * PDE.parTimeDeriv φ.toFun z -
          ∑ i, G z i * (φ.toFun z ^ 2 * u.grad z i +
            2 * φ.toFun z * u.toFun z * PDE.parSpaceGrad φ.toFun z i)) =
        (∫ z in U ×ˢ J, u.toFun z ^ 2 * φ.toFun z * PDE.parTimeDeriv φ.toFun z) -
          ∫ z in U ×ˢ J, ∑ i, G z i * (φ.toFun z ^ 2 * u.grad z i +
            2 * φ.toFun z * u.toFun z * PDE.parSpaceGrad φ.toFun z i) := integral_sub hAi hBi
    have q1 : ∫ z in U ×ˢ J, Q z = (∫ z in U ×ˢ J, (ζ n z.1 ^ 2 * R z -
          ε * (ζ n z.1 ^ 2 * D z) + Λ * κ ^ 2 * (ζ n z.1 ^ 2 * D z))) +
        ∫ z in U ×ˢ J, Λ / κ ^ 2 * E n z :=
      integral_add (((hζint n hRint).sub ((hζint n hDint).const_mul ε)).add
        ((hζint n hDint).const_mul _)) ((hEint n).const_mul _)
    have q2 : ∫ z in U ×ˢ J, (ζ n z.1 ^ 2 * R z -
          ε * (ζ n z.1 ^ 2 * D z) + Λ * κ ^ 2 * (ζ n z.1 ^ 2 * D z)) =
        (∫ z in U ×ˢ J, (ζ n z.1 ^ 2 * R z - ε * (ζ n z.1 ^ 2 * D z))) +
          ∫ z in U ×ˢ J, Λ * κ ^ 2 * (ζ n z.1 ^ 2 * D z) :=
      integral_add ((hζint n hRint).sub ((hζint n hDint).const_mul ε))
        ((hζint n hDint).const_mul _)
    have q3 : ∫ z in U ×ˢ J, (ζ n z.1 ^ 2 * R z - ε * (ζ n z.1 ^ 2 * D z)) =
        (∫ z in U ×ˢ J, ζ n z.1 ^ 2 * R z) - ∫ z in U ×ˢ J, ε * (ζ n z.1 ^ 2 * D z) :=
      integral_sub (hζint n hRint) ((hζint n hDint).const_mul ε)
    have q4 : ∫ z in U ×ˢ J, ε * (ζ n z.1 ^ 2 * D z) =
        ε * ∫ z in U ×ˢ J, ζ n z.1 ^ 2 * D z := integral_const_mul _ _
    have q5 : ∫ z in U ×ˢ J, Λ * κ ^ 2 * (ζ n z.1 ^ 2 * D z) =
        Λ * κ ^ 2 * ∫ z in U ×ˢ J, ζ n z.1 ^ 2 * D z := integral_const_mul _ _
    have q6 : ∫ z in U ×ˢ J, Λ / κ ^ 2 * E n z = Λ / κ ^ 2 * ∫ z in U ×ˢ J, E n z :=
      integral_const_mul _ _
    linarith
  exact hstep

/-- The limit `κ → 0`: `A ≤ B` if `A ≤ B + Λ κ² X` for every `κ > 0`. -/
private theorem le_of_forall_kappa {A B Λ X : ℝ} (h : ∀ κ : ℝ, 0 < κ → A ≤ B + Λ * κ ^ 2 * X) :
    A ≤ B := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hc0 : 0 ≤ |Λ| * |X| := by positivity
  obtain ⟨κ, hκ, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 = η / (|Λ| * |X| + 1) :=
    ⟨Real.sqrt _, Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have h2 : Λ * κ ^ 2 * X ≤ η := by
    have h3 : Λ * X ≤ |Λ| * |X| := by rw [← abs_mul]; exact le_abs_self _
    have h4 : Λ * κ ^ 2 * X ≤ |Λ| * |X| * κ ^ 2 := by
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg κ); linarith
    have h5 : |Λ| * |X| * κ ^ 2 ≤ η := by
      rw [hκ2, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  linarith [h κ hκ]

/-- The energy estimate between two times `s < t` at which `uψ ∈ H¹₀(B_r)`, `r > 0`, given the
integrability of `|ψ∇u + u∇ψ|²`, `u² |∇ψ|²` and `u² ψ ∂ₜψ` on `B_r × [s, t]`: the limits `n → ∞`
(the boundary layer) and `κ → 0` in `energy_step`. -/
private theorem energy_main {Λ : ℝ} (a : CoefficientField d Λ) {r t₁ t₂ : ℝ} (hr : 0 < r)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo t₁ t₂)) {ψ : Vec d × ℝ → ℝ}
    {O : Set (Vec d × ℝ)}
    (hu : IsParabolicSolution a (ball 0 r) (Ioo t₁ t₂) u (fun _ => 0))
    (hO : IsOpen O) (hOsub : ball (0 : Vec d) r ×ˢ Ioo t₁ t₂ ⊆ O)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O)
    (hH : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      H01 (ball 0 r) (fun x => u.toFun (x, t) * ψ (x, t))
        (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {s t : ℝ} (hsI : s ∈ Ioo t₁ t₂) (htI : t ∈ Ioo t₁ t₂)
    (hst : s < t)
    (hsH : H01 (ball 0 r) (fun x => u.toFun (x, s) * ψ (x, s))
        (fun x => ψ (x, s) • u.grad (x, s) + u.toFun (x, s) • PDE.parSpaceGrad ψ (x, s)))
    (htH : H01 (ball 0 r) (fun x => u.toFun (x, t) * ψ (x, t))
        (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)))
    (hW : IntegrableOn (fun z => euclideanSq (ψ z • u.grad z + u.toFun z • PDE.parSpaceGrad ψ z))
      (ball 0 r ×ˢ Icc s t))
    (hGr : IntegrableOn (fun z => u.toFun z ^ 2 * euclideanSq (PDE.parSpaceGrad ψ z))
      (ball 0 r ×ˢ Icc s t))
    (hTd : IntegrableOn (fun z => u.toFun z ^ 2 * (ψ z * PDE.parTimeDeriv ψ z))
      (ball 0 r ×ˢ Icc s t)) :
    (1 / 2) * (∫ x in ball 0 r, (u.toFun (x, t) * ψ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball 0 r, (u.toFun (x, s) * ψ (x, s)) ^ 2) +
        ε * (∫ z in ball 0 r ×ˢ Ioc s t, euclideanSq (u.grad z) * ψ z ^ 2) ≤
      ∫ z in ball 0 r ×ˢ Ioc s t, u.toFun z ^ 2 *
        (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z) := by
  let U := ball (0 : Vec d) r
  let I := Ioo t₁ t₂
  obtain ⟨J, hJdef⟩ : ∃ J : Set ℝ, J = Ioc s t := ⟨_, rfl⟩
  rw [← hJdef]
  have hUm : MeasurableSet U := (EnergyE4.isOpen_ball_zero hr).measurableSet
  have hJm : MeasurableSet J := hJdef ▸ measurableSet_Ioc
  have hJIcc : ∀ τ ∈ J, τ ∈ Icc s t := fun τ hτ => by
    rw [hJdef] at hτ; exact ⟨hτ.1.le, hτ.2⟩
  have hUJm : MeasurableSet (U ×ˢ J) := hUm.prod hJm
  have hJI : J ⊆ I := fun τ hτ =>
    ⟨hsI.1.trans_le (hJIcc τ hτ).1, (hJIcc τ hτ).2.trans_lt htI.2⟩
  have hUJI : U ×ˢ J ⊆ U ×ˢ I := prod_mono subset_rfl hJI
  have hle : volume.restrict (U ×ˢ J) ≤ volume.restrict (U ×ˢ I) :=
    Measure.restrict_mono hUJI le_rfl
  have hUJc : U ×ˢ J ⊆ ball 0 r ×ˢ Icc s t := prod_mono subset_rfl fun τ hτ => hJIcc τ hτ
  have hψc : ContinuousOn ψ O := hψ.continuousOn
  have hψcUJ : ContinuousOn ψ (U ×ˢ J) := hψc.mono (hUJI.trans hOsub)
  -- square integrability of `u`, `∇u` on `U × J`
  have hu2 : MemLp u.toFun 2 (volume.restrict (U ×ˢ J)) := u.memL2.mono_measure hle
  have hg2 : ∀ i, MemLp (fun z => u.grad z i) 2 (volume.restrict (U ×ˢ J)) := fun i =>
    (u.gradMemL2 i).mono_measure hle
  have hSint : IntegrableOn (fun z => u.toFun z ^ 2) (U ×ˢ J) := hu2.integrable_sq
  have hgsq : IntegrableOn (fun z => euclideanSq (u.grad z)) (U ×ˢ J) := by
    simp only [euclideanSq, dot]
    exact integrable_finsetSum _ fun i _ => (hg2 i).integrable_mul (hg2 i)
  -- the cutoffs `ζ_n` and their gradients, squared
  set ζ : ℕ → Vec d → ℝ := fun n => layerCutoff (d := d) r (layerScale r n) with hζdef
  have hζ : ∀ n, _ := fun n => layerCutoff_spec (d := d) (layerScale_pos hr n)
    (layerScale_le hr n)
  have hζU : ∀ n, tsupport (ζ n) ⊆ U := fun n x hx => by
    obtain ⟨-, -, hts, -, -, -, -⟩ := hζ n
    have h1 := mem_euclideanBall_zero_iff.1 (hts hx)
    have hδ := layerScale_pos hr n
    have hδr := layerScale_le hr n
    refine (mem_ball_zero_iff_sq hr).2 (h1.trans ?_)
    nlinarith
  set C : ℕ → Vec d → ℝ := fun n x => PDE.vecNormSq (PDE.classicalGradient (ζ n) x) with hCdef
  have hCc : ∀ n, Continuous (C n) := by
    intro n
    obtain ⟨hζs, -⟩ := hζ n
    simp only [hCdef, PDE.vecNormSq, PDE.vecDot, PDE.classicalGradient]
    exact continuous_finsetSum _ fun i _ =>
      (((hζs.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
        (((hζs.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hCb : ∀ n x, |C n x| ≤ (32 / layerScale r n) ^ 2 := fun n x => by
    obtain ⟨-, -, -, -, -, -, hg⟩ := hζ n
    show |PDE.vecNormSq (PDE.classicalGradient (ζ n) x)| ≤ _
    rw [abs_of_nonneg (PDE.vecNormSq_nonneg _)]; exact hg x
  have hζ01 : ∀ n x, 0 ≤ ζ n x ∧ ζ n x ≤ 1 := fun n x => by
    obtain ⟨-, -, -, h0, h1, -, -⟩ := hζ n; exact ⟨h0 x, h1 x⟩
  have hζc : ∀ n, Continuous (ζ n) := fun n => (hζ n).1.continuous
  -- the integrands and their integrability
  set D : Vec d × ℝ → ℝ := fun z => euclideanSq (u.grad z) * ψ z ^ 2 with hDdef
  set R : Vec d × ℝ → ℝ := fun z => u.toFun z ^ 2 *
    (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z) with hRdef
  set E : ℕ → Vec d × ℝ → ℝ := fun n z => (u.toFun z * ψ z) ^ 2 * C n z.1 with hEdef
  have hDint : IntegrableOn D (U ×ˢ J) := by
    have hB : IntegrableOn (fun z => 2 * euclideanSq (ψ z • u.grad z + u.toFun z •
        PDE.parSpaceGrad ψ z) + 2 * (u.toFun z ^ 2 * euclideanSq (PDE.parSpaceGrad ψ z)))
        (U ×ˢ J) := ((hW.mono_set hUJc).const_mul 2).add ((hGr.mono_set hUJc).const_mul 2)
    refine hB.mono' (hgsq.aestronglyMeasurable.mul ((hψcUJ.pow 2).aestronglyMeasurable hUJm))
      ((ae_restrict_iff' hUJm).2 (Eventually.of_forall fun z _ => ?_))
    refine (Real.norm_of_nonneg (mul_nonneg (euclideanSq_nonneg' _) (sq_nonneg _))).trans_le ?_
    exact euclideanSq_mul_sq_le (u.grad z) (PDE.parSpaceGrad ψ z) (u.toFun z) (ψ z)
  have hRint : IntegrableOn R (U ×ˢ J) := by
    have h : IntegrableOn (fun z => Λ / (1 - ε) * (u.toFun z ^ 2 *
        euclideanSq (PDE.parSpaceGrad ψ z)) + u.toFun z ^ 2 * (ψ z * PDE.parTimeDeriv ψ z))
        (U ×ˢ J) := ((hGr.mono_set hUJc).const_mul (Λ / (1 - ε))).add (hTd.mono_set hUJc)
    exact h.congr_fun (fun z _ => by simp only [hRdef]; ring) hUJm
  have hEint : ∀ n, IntegrableOn (E n) (U ×ˢ J) := by
    intro n
    have hKO : tsupport (ζ n) ×ˢ Icc s t ⊆ O := fun z hz =>
      hOsub ⟨hζU n hz.1, hsI.1.trans_le hz.2.1, hz.2.2.trans_lt htI.2⟩
    obtain ⟨M, hM⟩ := ((hζ n).2.1.isCompact.prod isCompact_Icc).exists_bound_of_continuousOn
      (hψc.mono hKO)
    have hb : ∀ z ∈ U ×ˢ J, |ψ z ^ 2 * C n z.1| ≤ M ^ 2 * (32 / layerScale r n) ^ 2 := by
      intro z hz
      rw [abs_mul, abs_pow]
      by_cases hz1 : z.1 ∈ tsupport (ζ n)
      · exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hM z ⟨hz1, hJIcc z.2 hz.2⟩) 2)
          (hCb n z.1) (abs_nonneg _) (by positivity)
      · have hg0 : PDE.classicalGradient (ζ n) z.1 = 0 := by
          funext i; simp [PDE.classicalGradient, fderiv_of_notMem_tsupport ℝ hz1]
        have h0 : C n z.1 = 0 := by
          show PDE.vecNormSq (PDE.classicalGradient (ζ n) z.1) = 0
          rw [hg0]; simp [PDE.vecNormSq, PDE.vecDot]
        rw [h0, abs_zero, mul_zero]; positivity
    have : IntegrableOn (fun z => ψ z ^ 2 * C n z.1 * u.toFun z ^ 2) (U ×ˢ J) :=
      Integrable.bdd_mul hSint
        (((hψcUJ.pow 2).mul ((hCc n).comp continuous_fst).continuousOn).aestronglyMeasurable hUJm)
        ((ae_restrict_iff' hUJm).2 (Eventually.of_forall fun z hz => by
          rw [Real.norm_eq_abs]; exact hb z hz))
    refine this.congr_fun (fun z _ => ?_) hUJm
    simp only [hEdef]; ring
  -- the estimate for each `n` and each `κ > 0`
  have hstep := energy_step a hr u hu hO hOsub hψ hε0 hε1 hsI htI hst
    (by rw [← hJdef]; exact hDint) (by rw [← hJdef]; exact hRint)
    fun n => by rw [← hJdef]; exact hEint n
  rw [← hJdef] at hstep
  -- the limit `n → ∞`
  have hζev : ∀ x ∈ U, ∀ᶠ n in atTop, ζ n x = 1 := fun x hx => layerCutoff_eventually_one hr hx
  have hζabs : ∀ n x, |ζ n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (hζ01 n x).1]; exact (hζ01 n x).2
  have T1 : ∀ τ : ℝ, IntegrableOn (fun x => (u.toFun (x, τ) * ψ (x, τ)) ^ 2) U →
      Tendsto (fun n => ∫ x in U, ζ n x ^ 2 * (u.toFun (x, τ) * ψ (x, τ)) ^ 2) atTop
        (𝓝 (∫ x in U, (u.toFun (x, τ) * ψ (x, τ)) ^ 2)) := fun τ hτ =>
    tendsto_setIntegral_sq_mul hUm hτ (fun n => (hζc n).aestronglyMeasurable) hζabs hζev
  have T2 : ∀ {F : Vec d × ℝ → ℝ}, IntegrableOn F (U ×ˢ J) →
      Tendsto (fun n => ∫ z in U ×ˢ J, ζ n z.1 ^ 2 * F z) atTop (𝓝 (∫ z in U ×ˢ J, F z)) :=
    fun {F} hF => tendsto_setIntegral_sq_mul hUJm hF
      (fun n => ((hζc n).comp continuous_fst).aestronglyMeasurable) (fun n z => hζabs n z.1)
      fun z hz => hζev z.1 hz.1
  -- the boundary layer term vanishes
  set gw : Vec d × ℝ → Vec d := fun z => ψ z • u.grad z + u.toFun z • PDE.parSpaceGrad ψ z
    with hgwdef
  have hgw : IntegrableOn (fun z => euclideanSq (gw z)) (U ×ˢ J) := hW.mono_set hUJc
  have hHJ : ∀ᵐ τ ∂(volume.restrict J), H01 U (fun x => u.toFun (x, τ) * ψ (x, τ))
      (fun x => ψ (x, τ) • u.grad (x, τ) + u.toFun (x, τ) • PDE.parSpaceGrad ψ (x, τ)) :=
    ae_restrict_of_ae_restrict_of_subset hJI hH
  have T4 : Tendsto (fun n => ∫ z in U ×ˢ J, E n z) atTop (𝓝 0) := by
    have e : ∀ n, ∫ z in U ×ˢ J, E n z = ∫ τ in J, ∫ x in U, E n (x, τ) := fun n =>
      (integral_prod_slices (hEint n)).2
    simp only [e]
    have hlim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict J) (F := fun n τ => ∫ x in U, E n (x, τ)) (f := fun _ => (0 : ℝ))
      (fun τ => 65536 * ∫ x in U, euclideanSq (gw (x, τ)))
      (fun n => (integral_prod_slices (hEint n)).1.aestronglyMeasurable)
      ((integral_prod_slices hgw).1.const_mul 65536) (fun n => ?_) ?_
    · simpa using hlim
    · filter_upwards [hHJ] with τ hτ
      rw [Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _)
        (PDE.vecNormSq_nonneg _))]
      exact integral_sq_mul_layer_le hr (layerScale_pos hr n) (layerScale_le hr n) hτ
    · filter_upwards [hHJ] with τ hτ
      exact tendsto_integral_sq_mul_layer hr hτ
  -- conclusion
  have hlimit : ∀ κ : ℝ, 0 < κ →
      (1 / 2) * (∫ x in U, (u.toFun (x, t) * ψ (x, t)) ^ 2) -
          (1 / 2) * (∫ x in U, (u.toFun (x, s) * ψ (x, s)) ^ 2) +
          ε * (∫ z in U ×ˢ J, D z) ≤
        (∫ z in U ×ˢ J, R z) + Λ * κ ^ 2 * (∫ z in U ×ˢ J, D z) := by
    intro κ hκ
    have hA := (((T1 t htH.1.integrable_sq).const_mul (1 / 2)).sub
      ((T1 s hsH.1.integrable_sq).const_mul (1 / 2))).add ((T2 hDint).const_mul ε)
    have hB := ((T2 hRint).add ((T2 hDint).const_mul (Λ * κ ^ 2))).add (T4.const_mul (Λ / κ ^ 2))
    rw [mul_zero, add_zero] at hB
    exact le_of_tendsto_of_tendsto' hA hB (hstep κ hκ)
  exact le_of_forall_kappa hlimit

/-- The statement of **Lemma E.4** (AKM.txt 30295-30347, (E.13)) for `ψ ∈ C^∞((t₁, t₂) × B_r)`,
smooth in the open cylinder only. Let `u ∈ H¹_par((t₁, t₂) × B_r)` solve `(∂ₜ - ∇·a∇)u = 0` in
`(t₁, t₂) × B_r`, and let `uψ = 0` on `(t₁, t₂) × ∂B_r`. For every `ε ∈ (0, ½]` and almost
every `t`, `½ ∂ₜ ∫_{B_r} |uψ|² + ε ∫_{B_r} |∇u|² ψ² ≤ ∫_{B_r} |u|² (Λ/(1-ε) |∇ψ|² + ψ ∂ₜψ)`,
stated in integrated form between almost every two times `s ≤ t`.

Reading: `B_r = ball 0 r` (Euclidean). `ψ ∈ C^∞((t₁, t₂) × B_r)` (AKM 30300): `ψ` is `C^∞` on
an open set `O ⊇ B_r × (t₁, t₂)` (the open cylinder); nothing is assumed on `∂B_r` or at `t₁`,
`t₂`. `u` is the representative of `H¹_par` weakly continuous in time.

Reading (lc-chk ruling, 14 Dec, option O2): the print defines a zero lateral trace inside
`H¹_par(I × U) ⊆ L²(I; H¹(U))` (AKM 18754-18763, (8.2)). So `uψ = 0` on `(t₁, t₂) × ∂B_r`
(AKM 30300) is read as `uψ ∈ L²_loc((t₁, t₂); H¹₀(B_r))`: for a.e. `t` the slice `uψ(·, t)` is
in `H¹₀(B_r)` with gradient `ψ∇u + u∇ψ`, and `|ψ∇u + u∇ψ|²` is integrable on `B_r × [s, t]`
for every `[s, t] ⊂ (t₁, t₂)`.

Reading: the integrated (E.13) has a real right side: `u² |∇ψ|²` and `u² ψ ∂ₜψ` are integrable
on `B_r × [s, t]` for every `[s, t] ⊂ (t₁, t₂)`. Both integrability conditions are local in
time, since `ψ` need not be smooth or integrable near `t₁` or `t₂`. The integrability of
`|∇u|² ψ²` on the left follows, by `|∇u|² ψ² ≤ 2 |ψ∇u + u∇ψ|² + 2 u² |∇ψ|²`.

Reading: the extraction of AKM ~30305 lost the interval delimiters; the wider reading `(0, ½]` is
taken (lc-coord2 ruling, 13 Dec). -/
def lemma_E_4_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (r t₁ t₂ : ℝ)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo t₁ t₂)) (ψ : Vec d × ℝ → ℝ)
    (O : Set (Vec d × ℝ)),
    IsParabolicSolution a (ball 0 r) (Ioo t₁ t₂) u (fun _ => 0) →
    IsOpen O → ball (0 : Vec d) r ×ˢ Ioo t₁ t₂ ⊆ O → ContDiffOn ℝ (⊤ : ℕ∞) ψ O →
    (∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      H01 (ball 0 r) (fun x => u.toFun (x, t) * ψ (x, t))
        (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t))) →
    (∀ s t, t₁ < s → t < t₂ → IntegrableOn
      (fun z => euclideanSq (ψ z • u.grad z + u.toFun z • PDE.parSpaceGrad ψ z))
      (ball 0 r ×ˢ Icc s t)) →
    (∀ s t, t₁ < s → t < t₂ → IntegrableOn
      (fun z => u.toFun z ^ 2 * euclideanSq (PDE.parSpaceGrad ψ z)) (ball 0 r ×ˢ Icc s t)) →
    (∀ s t, t₁ < s → t < t₂ → IntegrableOn
      (fun z => u.toFun z ^ 2 * (ψ z * PDE.parTimeDeriv ψ z)) (ball 0 r ×ˢ Icc s t)) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ T : Set ℝ, T ⊆ Ioo t₁ t₂ ∧ volume (Ioo t₁ t₂ \ T) = 0 ∧
        ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
          (1 / 2) * (∫ x in ball 0 r, (u.toFun (x, t) * ψ (x, t)) ^ 2) -
            (1 / 2) * (∫ x in ball 0 r, (u.toFun (x, s) * ψ (x, s)) ^ 2) +
            ε * (∫ z in ball 0 r ×ˢ Ioc s t, euclideanSq (u.grad z) * ψ z ^ 2) ≤
          ∫ z in ball 0 r ×ˢ Ioc s t, u.toFun z ^ 2 *
            (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z)

/-- **Lemma E.4** (AKM.txt 30295-30347, (E.13)). Let `u ∈ H¹_par((t₁, t₂) × B_r)` solve
`(∂ₜ - ∇·a∇)u = 0` in `(t₁, t₂) × B_r`, and let `ψ` be smooth with `uψ = 0` on
`(t₁, t₂) × ∂B_r`. For every `ε ∈ (0, ½]` and almost every `t`,
`½ ∂ₜ ∫_{B_r} |uψ|² + ε ∫_{B_r} |∇u|² ψ² ≤ ∫_{B_r} |u|² (Λ/(1-ε) |∇ψ|² + ψ ∂ₜψ)`,
stated in integrated form between almost every two times `s ≤ t`.

Reading: the extraction of AKM ~30305 lost the interval delimiters; the wider reading `(0, ½]` is
taken (lc-coord2 ruling, 13 Dec).

Reading: those of `lemma_E_4_statement`: `B_r = ball 0 r` (Euclidean); `ψ` is `C^∞` on an open
set `O ⊇ B_r × (t₁, t₂)` (the open cylinder); `uψ = 0` on the lateral boundary is read as
`uψ ∈ L²_loc((t₁, t₂); H¹₀(B_r))`; `u² |∇ψ|²` and `u² ψ ∂ₜψ` are integrable on `B_r × [s, t]` for
`[s, t] ⊂ (t₁, t₂)`; `u` is the representative of `H¹_par` weakly continuous in time.

Proof (the book's): test the equation with `uψ²` (E.14), apply Young's inequality
`ψ²∇u·a∇u + 2uψ∇ψ·a∇u ≥ εψ²∇u·a∇u - u²∇ψ·a∇ψ/(1-ε)` (`EnergyE4.young_flux_lower`) and (0.6),
and integrate over `B_r`, the divergence term vanishing since `uψ = 0` on `∂B_r`.
FILL (lc-coord ruling, 8 Dec): the book computes "formally". Here the testing is the energy
identity `fluxEnergyIdentity` for the cutoff `θ ζ_δ ψ`, with `θ` a time cutoff equal to `1` near
`[s, t]` and `ζ_δ` the cutoff of `B_{r-2δ}` in `B_{r-δ}`. The extra cross term
`-2ζ_δψ²u ∇ζ_δ·a∇u` is bounded by a second Young split with a parameter `κ > 0`
(`EnergyE4.neg_cross_le`): it is at most `Λκ² ζ_δ²ψ²|∇u|² + Λ/κ² (uψ)²|∇ζ_δ|²`. As `δ → 0` the
second part tends to `0` by the boundary-layer bound `∫_{B_r} (uψ)² |∇ζ_δ|² → 0` for
`uψ ∈ H¹₀(B_r)` (`EnergyE4.tendsto_integral_sq_mul_layer`, from the Hardy-type bound
`EnergyE4.hardy_test`), leaving `Λκ² ∫∫ ψ²|∇u|²`; then `κ → 0` removes it. This is the
integration over `B_r` with `uψ = 0` on `∂B_r`. -/
theorem lemma_E_4 (d : ℕ) (Λ : ℝ) : lemma_E_4_statement d Λ := by
  intro a r t₁ t₂ u ψ O hu hO hOsub hψ hH hW hG hT ε hε0 hε1
  refine ⟨{t | t ∈ Ioo t₁ t₂ ∧ H01 (ball 0 r) (fun x => u.toFun (x, t) * ψ (x, t))
      (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t))},
    fun t ht => ht.1, ?_, ?_⟩
  · have h := (ae_restrict_iff' measurableSet_Ioo).1 hH
    rw [ae_iff] at h
    refine measure_mono_null (fun t ht => ?_) h
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_imp] at ht ⊢
    exact ⟨ht.1, fun h' => ht.2 ht.1 h'⟩
  rintro s ⟨hsI, hsH⟩ t ⟨htI, htH⟩ hst
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp
  rcases le_or_gt r 0 with hr | hr
  · have hb : ball (0 : Vec d) r = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      simp only [ball, Set.mem_ofPred_eq, sub_zero, euclideanNorm] at hx
      linarith [Real.sqrt_nonneg (euclideanSq x)]
    simp [hb]
  exact energy_main a hr u hu hO hOsub hψ hH hε0 (by linarith) hsI htI hst' hsH htH
    (hW s t hsI.1 htI.2) (hG s t hsI.1 htI.2) (hT s t hsI.1 htI.2)

/-- For `ψ` smooth on an open set `O ⊇ B̄_r × (t₁, t₂)`, the integrability hypotheses of
`lemma_E_4_statement` on `B_r × [s, t]`, `t₁ < s`, `t < t₂`, from the bounds of `ψ`, `|∇ψ|²` and
`∂ₜψ` on the compact set `B̄_r × [s, t] ⊆ O`. -/
private theorem integrableOn_of_closedBall {r t₁ t₂ : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo t₁ t₂)) {ψ : Vec d × ℝ → ℝ}
    {O : Set (Vec d × ℝ)} (hO : IsOpen O)
    (hOsub : {x : Vec d | euclideanNorm x ≤ r} ×ˢ Ioo t₁ t₂ ⊆ O)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O) {s t : ℝ} (hs : t₁ < s) (ht : t < t₂) :
    IntegrableOn (fun z => euclideanSq (ψ z • u.grad z + u.toFun z • PDE.parSpaceGrad ψ z))
        (ball 0 r ×ˢ Icc s t) ∧
      IntegrableOn (fun z => u.toFun z ^ 2 * euclideanSq (PDE.parSpaceGrad ψ z))
        (ball 0 r ×ˢ Icc s t) ∧
      IntegrableOn (fun z => u.toFun z ^ 2 * (ψ z * PDE.parTimeDeriv ψ z))
        (ball 0 r ×ˢ Icc s t) := by
  rcases le_or_gt r 0 with hr | hr
  · have hb : ball (0 : Vec d) r = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      simp only [ball, Set.mem_ofPred_eq, sub_zero, euclideanNorm] at hx
      linarith [Real.sqrt_nonneg (euclideanSq x)]
    simp [hb]
  set S := ball (0 : Vec d) r ×ˢ Icc s t
  have hSm : MeasurableSet S :=
    (EnergyE4.isOpen_ball_zero hr).measurableSet.prod measurableSet_Icc
  have hle : volume.restrict S ≤ volume.restrict (ball 0 r ×ˢ Ioo t₁ t₂) :=
    Measure.restrict_mono (prod_mono subset_rfl (Icc_subset_Ioo hs ht)) le_rfl
  -- the compact set `K = B̄_r × [s, t] ⊆ O` and bounds of `ψ` and its derivatives on it
  set K := {x : Vec d | euclideanSq x ≤ r ^ 2} ×ˢ Icc s t
  have hK : IsCompact K := isCompact_closedEuclidean_prod hr s t
  have hKO : K ⊆ O := by
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩
    refine hOsub ⟨?_, hs.trans_le hτ.1, hτ.2.trans_lt ht⟩
    show Real.sqrt (euclideanSq x) ≤ r
    exact (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq hr.le)
  have hSK : S ⊆ K := by
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩
    exact ⟨((mem_ball_zero_iff_sq hr).1 hx).le, hτ⟩
  have hSO : S ⊆ O := hSK.trans hKO
  have hψc : ContinuousOn ψ O := hψ.continuousOn
  have hψ1 : ContinuousOn (fderiv ℝ ψ) O :=
    hψ.continuousOn_fderiv_of_isOpen hO (by exact_mod_cast le_top)
  have hψt : ContinuousOn (fun z => PDE.parTimeDeriv ψ z) O :=
    hψ1.clm_apply continuousOn_const
  have hψi : ∀ i, ContinuousOn (fun z => PDE.parSpaceGrad ψ z i) O := fun i =>
    hψ1.clm_apply continuousOn_const
  have hψx : ContinuousOn (fun z => euclideanSq (PDE.parSpaceGrad ψ z)) O := by
    simp only [euclideanSq, dot]
    exact continuousOn_finsetSum _ fun i _ => (hψi i).mul (hψi i)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hψc.mono hKO)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hψx.mono hKO)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hψt.mono hKO)
  -- square integrability of `u`, `∇u` on `S`, and bounded multipliers
  have hu2 : MemLp u.toFun 2 (volume.restrict S) := u.memL2.mono_measure hle
  have hg2 : ∀ i, MemLp (fun z => u.grad z i) 2 (volume.restrict S) := fun i =>
    (u.gradMemL2 i).mono_measure hle
  have hSint : IntegrableOn (fun z => u.toFun z ^ 2) S := hu2.integrable_sq
  have hgsq : IntegrableOn (fun z => euclideanSq (u.grad z)) S := by
    simp only [euclideanSq, dot]
    exact integrable_finsetSum _ fun i _ => (hg2 i).integrable_mul (hg2 i)
  have hbdd : ∀ {F m : Vec d × ℝ → ℝ} (c : ℝ), IntegrableOn F S →
      ContinuousOn m S → (∀ z ∈ S, |m z| ≤ c) →
      IntegrableOn (fun z => m z * F z) S := fun {F m} c hF hm hmb =>
    Integrable.bdd_mul hF (hm.aestronglyMeasurable hSm)
      ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs]; exact hmb z hz))
  have hG := hbdd M1 hSint (hψx.mono hSO) fun z hz => hM1 z (hSK hz)
  have hD := hbdd (M0 ^ 2) hgsq ((hψc.mono hSO).pow 2) fun z hz => by
    simp only [Pi.pow_apply]
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0 z (hSK hz)) 2
  refine ⟨?_, hG.congr_fun (fun z _ => mul_comm _ _) hSm, ?_⟩
  · have hB : IntegrableOn (fun z => 2 * (ψ z ^ 2 * euclideanSq (u.grad z)) +
        2 * (euclideanSq (PDE.parSpaceGrad ψ z) * u.toFun z ^ 2)) S :=
      (hD.const_mul 2).add (hG.const_mul 2)
    refine hB.mono' ?_ ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun z _ => ?_))
    · have e : (fun z => euclideanSq (ψ z • u.grad z + u.toFun z • PDE.parSpaceGrad ψ z)) =
          fun z => ∑ i, (ψ z * u.grad z i + u.toFun z * PDE.parSpaceGrad ψ z i) *
            (ψ z * u.grad z i + u.toFun z * PDE.parSpaceGrad ψ z i) := by
        funext z; simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [e]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      have h1 : AEStronglyMeasurable (fun z => ψ z * u.grad z i + u.toFun z *
          PDE.parSpaceGrad ψ z i) (volume.restrict S) :=
        (((hψc.mono hSO).aestronglyMeasurable hSm).mul (hg2 i).aestronglyMeasurable).add
          (hu2.aestronglyMeasurable.mul (((hψi i).mono hSO).aestronglyMeasurable hSm))
      exact h1.mul h1
    · rw [Real.norm_of_nonneg (euclideanSq_nonneg' _)]
      calc euclideanSq (ψ z • u.grad z + u.toFun z • PDE.parSpaceGrad ψ z)
          = ∑ i, (ψ z * u.grad z i + u.toFun z * PDE.parSpaceGrad ψ z i) ^ 2 := by
            simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
        _ ≤ ∑ i, (2 * (ψ z ^ 2 * (u.grad z i * u.grad z i)) +
              2 * (PDE.parSpaceGrad ψ z i * PDE.parSpaceGrad ψ z i * u.toFun z ^ 2)) :=
            Finset.sum_le_sum fun i _ => by
              nlinarith [sq_nonneg (ψ z * u.grad z i - u.toFun z * PDE.parSpaceGrad ψ z i)]
        _ = 2 * (ψ z ^ 2 * euclideanSq (u.grad z)) +
              2 * (euclideanSq (PDE.parSpaceGrad ψ z) * u.toFun z ^ 2) := by
            simp only [euclideanSq, dot, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_add_distrib]
  · have hT := hbdd (M0 * M2) hSint ((hψc.mono hSO).mul (hψt.mono hSO)) fun z hz => by
      simp only [Pi.mul_apply]; rw [abs_mul]
      exact mul_le_mul (hM0 z (hSK hz)) (hM2 z (hSK hz)) (abs_nonneg _)
        ((abs_nonneg _).trans (hM0 z (hSK hz)))
    exact hT.congr_fun (fun z _ => mul_comm _ _) hSm

/-- **Lemma E.4** in the closed-ball case (AKM.txt 30295-30347, (E.13)): `ψ` is `C^∞` on an open
set `O ⊇ B̄_r × (t₁, t₂)`, the case of every use in the book. A corollary of `lemma_E_4`: the
integrability hypotheses of `lemma_E_4_statement` follow from the bounds of `ψ`, `|∇ψ|²` and `∂ₜψ`
on the compact sets `B̄_r × [s, t] ⊆ O` (`integrableOn_of_closedBall`).

Reading: `B_r = ball 0 r` (Euclidean); `uψ = 0` on the lateral boundary means that for a.e. `t`
the slice `uψ(·, t)` is in `H¹₀(B_r)` with gradient `ψ∇u + u∇ψ`; `u` is the representative of
`H¹_par` weakly continuous in time. The extraction of AKM ~30305 lost the interval delimiters;
the wider reading `ε ∈ (0, ½]` is taken (lc-coord2 ruling, 13 Dec). -/
theorem lemma_E_4_closedBall (d : ℕ) (Λ : ℝ) :
    ∀ (a : CoefficientField d Λ) (r t₁ t₂ : ℝ)
      (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioo t₁ t₂)) (ψ : Vec d × ℝ → ℝ)
      (O : Set (Vec d × ℝ)),
      IsParabolicSolution a (ball 0 r) (Ioo t₁ t₂) u (fun _ => 0) →
      IsOpen O → {x : Vec d | euclideanNorm x ≤ r} ×ˢ Ioo t₁ t₂ ⊆ O → ContDiffOn ℝ (⊤ : ℕ∞) ψ O →
      (∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
        H01 (ball 0 r) (fun x => u.toFun (x, t) * ψ (x, t))
          (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ T : Set ℝ, T ⊆ Ioo t₁ t₂ ∧ volume (Ioo t₁ t₂ \ T) = 0 ∧
          ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
            (1 / 2) * (∫ x in ball 0 r, (u.toFun (x, t) * ψ (x, t)) ^ 2) -
              (1 / 2) * (∫ x in ball 0 r, (u.toFun (x, s) * ψ (x, s)) ^ 2) +
              ε * (∫ z in ball 0 r ×ˢ Ioc s t, euclideanSq (u.grad z) * ψ z ^ 2) ≤
            ∫ z in ball 0 r ×ˢ Ioc s t, u.toFun z ^ 2 *
              (Λ / (1 - ε) * euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z) := by
  intro a r t₁ t₂ u ψ O hu hO hOsub hψ hH ε hε0 hε1
  have hcyl : ball (0 : Vec d) r ×ˢ Ioo t₁ t₂ ⊆ O := fun z hz => hOsub ⟨by
    have hx := hz.1
    simp only [ball, Set.mem_ofPred_eq, sub_zero] at hx; exact hx.le, hz.2⟩
  exact lemma_E_4 d Λ a r t₁ t₂ u ψ O hu hO hcyl hψ hH
    (fun s t hs ht => (integrableOn_of_closedBall u hO hOsub hψ hs ht).1)
    (fun s t hs ht => (integrableOn_of_closedBall u hO hOsub hψ hs ht).2.1)
    (fun s t hs ht => (integrableOn_of_closedBall u hO hOsub hψ hs ht).2.2) ε hε0 hε1

end QSH
