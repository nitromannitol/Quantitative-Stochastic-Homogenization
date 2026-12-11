import QuantitativeStochasticHomogenization.AppE.WeakL2CompactnessGlue

/-!
# The slices of the glued limit (part 3 of the proof of `weakL2Compactness_statement`)

Library FILL (no book statement) for the limit `δ → 0` in the proof of Lemma E.8 (AKM.txt
30672–30676: "u_δ → u weakly in H¹par((ε², ∞) × Rd)").

If `u` is continuous on `ℝ^d × (0, ∞)` and `Du` is in `L²` of every cylinder and the spatial weak
gradient of `u` in every open cylinder (the output of `WeakL2Glue.exists_glued_gradient`), then
for almost every `t > 0`, `Du(·, t)` is the weak gradient of `u(·, t)` on `ℝ^d`
(`WeakL2Slices.ae_hasWeakGradient_slice`).

Route: for a fixed test `ψ`, the products `ψ(x)χ(t)` and Fubini give `∫ χ(t) A_ψ(t) dt = 0` for
every `χ ∈ C_c^∞((0, ∞))`, with `A_ψ(t) = ∫ u(x,t) ∂ᵢψ(x) dx + ∫ Duᵢ(x,t) ψ(x) dx`; so `A_ψ = 0`
for a.e. `t` (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` on `(0, ∞)`). A countable
family of tests, dense for the `C¹` topology on each closed ball, gives one null set of times
(as in `PDE.Parabolic.Lions.cauchyClosure_ae_sliceWeakGradient` of the parabolic library).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace WeakL2Slices

open WeakL2Interface WeakGradientLimit WeakL2Glue

variable {d : ℕ}

/-! ### Times and slabs -/

/-- A property of a.e. `t` in each `[1/(n+2), n+2]` holds for a.e. `t > 0`. -/
theorem ae_Ioi_of_forall_Icc {p : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2))), p t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), p t := by
  have hsub : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t t⁻¹)
    have h1 := le_max_left t t⁻¹
    have h2 := le_max_right t t⁻¹
    refine mem_iUnion.2 ⟨n, (inv_lt_of_inv_lt₀ ht0 (by linarith)).le, by linarith⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub ((ae_restrict_iUnion_iff _ _).2 h)

/-- The Lebesgue measure on the slab `ℝ^d × J` is the product measure. -/
theorem restrict_univ_prod (J : Set ℝ) :
    (volume.restrict ((univ : Set (Vec d)) ×ˢ J) : Measure (Vec d × ℝ)) =
      (volume : Measure (Vec d)).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod (Vec d) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

/-- `u(x, t) g(x)` is integrable on the slab `ℝ^d × [a, b]`, `0 < a`, for `u` continuous on
`ℝ^d × (0, ∞)` and `g` continuous with compact support. -/
theorem integrableOn_slab_of_continuousOn {u : Vec d × ℝ → ℝ}
    (hu : ContinuousOn u (univ ×ˢ Ioi 0)) {g : Vec d → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z => u z * g z.1) (univ ×ˢ Icc a b) := by
  have hK : IsCompact (tsupport g ×ˢ Icc a b) := hgc.isCompact.prod isCompact_Icc
  have hKsub : tsupport g ×ˢ Icc a b ⊆ univ ×ˢ Ioi (0 : ℝ) := fun z hz =>
    ⟨mem_univ _, lt_of_lt_of_le ha hz.2.1⟩
  have hc : ContinuousOn (fun z : Vec d × ℝ => u z * g z.1) (tsupport g ×ˢ Icc a b) :=
    (hu.mono hKsub).mul (hg.comp continuous_fst).continuousOn
  refine (hc.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (MeasurableSet.univ.prod measurableSet_Icc) fun z hz => ?_
  have : z.1 ∉ tsupport g := fun h => hz.2 ⟨h, hz.1.2⟩
  simp [image_eq_zero_of_notMem_tsupport this]

/-- `F(x, t) g(x)` is integrable on the slab `ℝ^d × [a, b]` for `F ∈ L²(B_R × [a, b])` and `g`
continuous with compact support in `B_R`. -/
theorem integrableOn_slab_of_memLp {F : Vec d × ℝ → ℝ} {R a b : ℝ}
    (hF : MemLp F 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc a b)))
    {g : Vec d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgR : tsupport g ⊆ ball (0 : Vec d) R) :
    IntegrableOn (fun z => F z * g z.1) (univ ×ˢ Icc a b) := by
  have hfin := isFiniteMeasure_cyl (d := d) R a b
  obtain ⟨C, -, hC⟩ := exists_abs_le_of_isCompact hg hgc.isCompact
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  have h1 : IntegrableOn (fun z => F z * g z.1) (ball (0 : Vec d) R ×ˢ Icc a b) :=
    integrable_mul_bdd (hF.integrable one_le_two) (hg.comp continuous_fst).aestronglyMeasurable
      fun z => hC z.1
  refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) fun z hz => ?_
  have : z.1 ∉ tsupport g := fun h => hz.2 ⟨hgR h, hz.1.2⟩
  simp [image_eq_zero_of_notMem_tsupport this]

/-- Fubini against a time test `χ` supported in `[a, b]`: for `F` integrable on `ℝ^d × [a, b]`,
`t ↦ (∫ F(x, t) dx) χ(t)` is integrable and `∫ F χ = ∫ (∫ F(x, t) dx) χ(t) dt`. -/
theorem integral_prod_test {F : Vec d × ℝ → ℝ} {χ : ℝ → ℝ} {a b : ℝ}
    (hF : IntegrableOn F (univ ×ˢ Icc a b)) (hχ : Continuous χ) (hχab : tsupport χ ⊆ Icc a b)
    (hχc : HasCompactSupport χ) :
    Integrable (fun t => (∫ x, F (x, t)) * χ t) ∧
      ∫ z, F z * χ z.2 = ∫ t, (∫ x, F (x, t)) * χ t := by
  obtain ⟨C, -, hC⟩ := exists_abs_le_of_isCompact hχ hχc.isCompact
    fun t ht => image_eq_zero_of_notMem_tsupport ht
  have h1 : IntegrableOn (fun z => F z * χ z.2) (univ ×ˢ Icc a b) :=
    integrable_mul_bdd hF (hχ.comp continuous_snd).aestronglyMeasurable fun z => hC z.2
  have h2 : Integrable (fun z => F z * χ z.2) :=
    h1.integrable_of_forall_notMem_eq_zero fun z hz => by
      have : z.2 ∉ tsupport χ := fun h => hz ⟨mem_univ _, hχab h⟩
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  rw [Measure.volume_eq_prod (Vec d) ℝ] at h2
  have e : ∀ t, ∫ x, F (x, t) * χ t = (∫ x, F (x, t)) * χ t := fun t =>
    integral_mul_const (χ t) (fun x => F (x, t))
  refine ⟨h2.integral_prod_right.congr (Eventually.of_forall e), ?_⟩
  rw [Measure.volume_eq_prod (Vec d) ℝ, integral_prod_symm _ h2]
  exact integral_congr_ae (Eventually.of_forall e)

/-- The spatial derivative of `ψ(x)χ(t)` is `∂ᵢψ(x) χ(t)`. -/
theorem parSpaceGrad_prod {ψ : Vec d → ℝ} {χ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (x : Vec d) (t : ℝ) (i : Fin d) :
    PDE.parSpaceGrad (fun z : Vec d × ℝ => ψ z.1 * χ z.2) (x, t) i =
      fderiv ℝ ψ x (Pi.single i 1) * χ t := by
  have hζ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ => ψ z.1 * χ z.2) :=
    (hψ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have h := fderiv_slice hζ x t (PDE.basisVec i)
  simp only [PDE.parSpaceGrad]
  rw [← h]
  show fderiv ℝ (fun y => ψ y * χ t) x (PDE.basisVec i) = _
  simp [fderiv_mul_const (hψ.differentiable (by simp) x), PDE.basisVec, mul_comm]

/-! ### One test function -/

/-- **The slice identity for one test.** Filled gap for AKM.txt 30672–30676: if `Du` is the
spatial weak gradient of `u` in every open cylinder, then for a fixed smooth `ψ` with compact
support, `∫ u(x, t) ∂ᵢψ(x) dx = -∫ Duᵢ(x, t) ψ(x) dx` for almost every `t > 0`. -/
theorem ae_slice_identity {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hDu : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
      MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      IsSpaceGradOn u Du (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (i : Fin d) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫ x, u (x, t) * fderiv ℝ ψ x (Pi.single i 1) = -∫ x, Du (x, t) i * ψ x := by
  -- a ball containing `tsupport ψ`
  obtain ⟨C, hC⟩ := hψc.isCompact.exists_bound_of_continuousOn
    (continuous_euclideanNorm (d := d)).continuousOn
  have hR : 0 < max C 0 + 1 := by
    have := le_max_right C 0
    linarith
  have hψR : tsupport ψ ⊆ ball (0 : Vec d) (max C 0 + 1) := fun x hx => by
    rw [mem_ball_zero]
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (euclideanNorm x), le_max_left C 0]
  set g1 : Vec d → ℝ := fun x => fderiv ℝ ψ x (Pi.single i 1) with hg1def
  have hg1 : Continuous g1 := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg1s : tsupport g1 ⊆ tsupport ψ :=
    (tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (Pi.single i 1)) (by simp) _).trans
      (tsupport_fderiv_subset ℝ)
  have hg1c : HasCompactSupport g1 :=
    hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) hg1s
  have hslab : ∀ a b : ℝ, 0 < a → a < b →
      IntegrableOn (fun z => u z * g1 z.1) (univ ×ˢ Icc a b) ∧
      IntegrableOn (fun z => Du z i * ψ z.1) (univ ×ˢ Icc a b) := fun a b ha hab =>
    ⟨integrableOn_slab_of_continuousOn hu hg1 hg1c ha,
      integrableOn_slab_of_memLp (memLp_pi_iff.1 (hDu _ hR a b ha hab).1 i) hψ.continuous hψc
        hψR⟩
  set A : ℝ → ℝ := fun t => (∫ x, u (x, t) * g1 x) + ∫ x, Du (x, t) i * ψ x with hAdef
  have hAint : ∀ a b : ℝ, 0 < a → a < b → IntegrableOn A (Icc a b) := by
    intro a b ha hab
    obtain ⟨h1, h2⟩ := hslab a b ha hab
    unfold IntegrableOn at h1 h2 ⊢
    rw [restrict_univ_prod] at h1 h2
    exact h1.integral_prod_right.add h2.integral_prod_right
  have hloc : LocallyIntegrableOn A (Ioi 0) := fun t ht => by
    have h0 : (0 : ℝ) < t := ht
    exact ⟨Icc (t / 2) (2 * t),
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      hAint _ _ (by linarith) (by linarith)⟩
  have hA0 : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → A t = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun χ hχ hχc hχU => ?_
    -- `tsupport χ ⊆ (a, b)` with `0 < a`
    obtain ⟨B, hB⟩ := hχc.isCompact.exists_bound_of_continuousOn continuous_id'.continuousOn
    obtain ⟨B', hB'⟩ := hχc.isCompact.exists_bound_of_continuousOn
      (continuousOn_inv₀.mono fun t ht => (hχU ht).ne')
    have ha : 0 < (max B' 0 + 1)⁻¹ := by positivity
    have ha1 : (max B' 0 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right B' 0])
    have hab : (max B' 0 + 1)⁻¹ < max B 0 + 2 := by linarith [le_max_right B 0]
    have hsub : tsupport χ ⊆ Ioo (max B' 0 + 1)⁻¹ (max B 0 + 2) := fun t ht => by
      have h0 : (0 : ℝ) < t := hχU ht
      have h1 := hB t ht
      have h2 := hB' t ht
      rw [Real.norm_eq_abs] at h1 h2
      refine ⟨inv_lt_of_inv_lt₀ h0 ?_, ?_⟩
      · linarith [le_abs_self t⁻¹, le_max_left B' 0]
      · linarith [le_abs_self t, le_max_left B 0]
    -- the product test `ζ(x, t) = ψ(x)χ(t)`
    have hζ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ => ψ z.1 * χ z.2) :=
      (hψ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
    have hts : tsupport (fun z : Vec d × ℝ => ψ z.1 * χ z.2) ⊆ tsupport ψ ×ˢ tsupport χ :=
      fun z hz => ⟨tsupport_comp_subset_preimage ψ continuous_fst (tsupport_mul_subset_left hz),
        tsupport_comp_subset_preimage χ continuous_snd (tsupport_mul_subset_right hz)⟩
    have hζc : HasCompactSupport (fun z : Vec d × ℝ => ψ z.1 * χ z.2) :=
      (hψc.isCompact.prod hχc.isCompact).of_isClosed_subset (isClosed_tsupport _) hts
    have hζO : tsupport (fun z : Vec d × ℝ => ψ z.1 * χ z.2) ⊆
        ball (0 : Vec d) (max C 0 + 1) ×ˢ Ioo (max B' 0 + 1)⁻¹ (max B 0 + 2) :=
      hts.trans (prod_mono hψR hsub)
    have heq := (hDu _ hR _ _ ha hab).2 i _ hζ hζc hζO
    -- Fubini on both sides
    have hsubI : tsupport χ ⊆ Icc (max B' 0 + 1)⁻¹ (max B 0 + 2) :=
      hsub.trans Ioo_subset_Icc_self
    obtain ⟨h1, h2⟩ := hslab _ _ ha hab
    obtain ⟨i1, e1⟩ := integral_prod_test h1 hχ.continuous hsubI hχc
    obtain ⟨i2, e2⟩ := integral_prod_test h2 hχ.continuous hsubI hχc
    have l1 : ∫ z, u z * PDE.parSpaceGrad (fun z : Vec d × ℝ => ψ z.1 * χ z.2) z i =
        ∫ z, u z * g1 z.1 * χ z.2 := by
      congr 1
      funext z
      obtain ⟨x, t⟩ := z
      simp only [parSpaceGrad_prod hψ hχ x t i, hg1def]
      ring
    have l2 : ∫ z, Du z i * (ψ z.1 * χ z.2) = ∫ z, Du z i * ψ z.1 * χ z.2 := by
      congr 1
      funext z
      ring
    have key : (∫ t, (∫ x, u (x, t) * g1 (x, t).1) * χ t) =
        -∫ t, (∫ x, Du (x, t) i * ψ (x, t).1) * χ t := by
      calc (∫ t, (∫ x, u (x, t) * g1 (x, t).1) * χ t)
          = ∫ z, u z * g1 z.1 * χ z.2 := e1.symm
        _ = ∫ z, u z * PDE.parSpaceGrad (fun z : Vec d × ℝ => ψ z.1 * χ z.2) z i := l1.symm
        _ = -∫ z, Du z i * (ψ z.1 * χ z.2) := heq
        _ = -∫ z, Du z i * ψ z.1 * χ z.2 := by rw [l2]
        _ = -∫ t, (∫ x, Du (x, t) i * ψ (x, t).1) * χ t := by rw [e2]
    have hsum : ∫ t, χ t • A t = (∫ t, (∫ x, u (x, t) * g1 (x, t).1) * χ t) +
        ∫ t, (∫ x, Du (x, t) i * ψ (x, t).1) * χ t := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hAdef, smul_eq_mul]
      ring
    rw [hsum, key]
    ring
  refine (ae_restrict_iff' measurableSet_Ioi).2 (hA0.mono fun t h ht => ?_)
  exact eq_neg_of_add_eq_zero_left (h ht)

/-! ### The slices are locally integrable -/

/-- For a.e. `t > 0`, the components of `Du(·, t)` are locally integrable. -/
theorem ae_locallyIntegrable_slice {Du : Vec d × ℝ → Vec d}
    (hDu : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
      MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin d,
      LocallyIntegrable (fun x => Du (x, t) i) volume := by
  have h : ∀ (n m : ℕ) (i : Fin d),
      ∀ᵐ t ∂(volume.restrict (Icc (((m : ℝ) + 2)⁻¹) ((m : ℝ) + 2))),
        IntegrableOn (fun x => Du (x, t) i) (ball (0 : Vec d) ((n : ℝ) + 1)) := by
    intro n m i
    obtain ⟨-, h2, h3⟩ := cyl_pos m
    have hn : (0 : ℝ) < (n : ℝ) + 1 := (cyl_pos n).1
    have := isFiniteMeasure_cyl (d := d) ((n : ℝ) + 1) (((m : ℝ) + 2)⁻¹) ((m : ℝ) + 2)
    have hint : Integrable (fun z => Du z i) (volume.restrict (ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ
        Icc (((m : ℝ) + 2)⁻¹) ((m : ℝ) + 2))) :=
      (memLp_pi_iff.1 (hDu _ hn _ _ h2 h3) i).integrable one_le_two
    rw [Measure.volume_eq_prod (Vec d) ℝ, ← Measure.prod_restrict] at hint
    exact hint.prod_left_ae
  refine ae_Ioi_of_forall_Icc fun m => ?_
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun i => h n m i] with t ht i
  intro x
  refine ⟨ball (0 : Vec d) ((⌈euclideanNorm x⌉₊ : ℝ) + 1), (isOpen_ball 0 _).mem_nhds ?_,
    ht _ i⟩
  rw [mem_ball_zero]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

/-! ### All tests at once -/

/-- The `C¹` jet of a smooth spatial test. -/
def smoothJet (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : C(Vec d, ℝ × Vec d) :=
  ⟨fun x => (ψ x, fun i => fderiv ℝ ψ x (Pi.single i 1)),
    hψ.continuous.prodMk (continuous_pi fun i =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)⟩

/-- The jets of the smooth tests with support in the closed ball of radius `R`. -/
def smoothJets (d : ℕ) (R : ℝ) : Set C(Vec d, ℝ × Vec d) :=
  {j | ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
    tsupport ψ ⊆ Metric.closedBall 0 R ∧
    ∀ x, j x = (ψ x, fun i => fderiv ℝ ψ x (Pi.single i 1))}

/-- A continuous multiplier with support in a compact `B` times a function integrable on `B` is
integrable, and its integral is the integral over `B`. -/
theorem integrable_mul_of_integrableOn {h b : Vec d → ℝ} {B : Set (Vec d)}
    (hB : IsCompact B) (hh : IntegrableOn h B) (hb : Continuous b) (hbB : tsupport b ⊆ B) :
    Integrable (fun x => h x * b x) (volume : Measure (Vec d)) ∧
      ∫ x, h x * b x = ∫ x in B, h x * b x := by
  have hon : IntegrableOn (fun x => h x * b x) B :=
    hh.mul_continuousOn hb.continuousOn hB
  have hzero : ∀ x ∉ B, h x * b x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun h' => hx (hbB h'))]
  exact ⟨hon.integrable_of_forall_notMem_eq_zero hzero,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm⟩

/-- **The slice weak gradient.** Filled gap for AKM.txt 30672–30676: if `u` is continuous on
`ℝ^d × (0, ∞)` and `Du` is in `L²` of every cylinder and the spatial weak gradient of `u` in every
open cylinder, then for almost every `t > 0`, `Du(·, t)` is the weak gradient of `u(·, t)` on
`ℝ^d`. -/
theorem ae_hasWeakGradient_slice {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hDu : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
      MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      IsSpaceGradOn u Du (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁)) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t) := by
  have hsep := fun R : ℕ => TopologicalSpace.exists_countable_dense (smoothJets d (R : ℝ))
  choose D hDc hDd using hsep
  have hDcount : ∀ R : ℕ, Countable (D R) := fun R => (hDc R).to_subtype
  let ψof : ∀ R : ℕ, smoothJets d (R : ℝ) → Vec d → ℝ := fun R j => Classical.choose j.2
  have hψof : ∀ (R : ℕ) (j : smoothJets d (R : ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) (ψof R j) ∧
      tsupport (ψof R j) ⊆ Metric.closedBall 0 (R : ℝ) ∧
      ∀ x, (j : C(Vec d, ℝ × Vec d)) x =
        (ψof R j x, fun i => fderiv ℝ (ψof R j) x (Pi.single i 1)) :=
    fun R j => Classical.choose_spec j.2
  have hgood : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ R : ℕ, ∀ j : D R, ∀ i : Fin d,
        ∫ x, u (x, t) * fderiv ℝ (ψof R (j : smoothJets d (R : ℝ))) x (Pi.single i 1) =
        -∫ x, Du (x, t) i * ψof R (j : smoothJets d (R : ℝ)) x := by
    rw [ae_all_iff]
    intro R
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro i
    have hs := hψof R (j : smoothJets d (R : ℝ))
    have hc : HasCompactSupport (ψof R (j : smoothJets d (R : ℝ))) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 (R : ℝ)) ((subset_tsupport _).trans hs.2.1)
    exact ae_slice_identity hu hDu hs.1 hc i
  have hloc := ae_locallyIntegrable_slice fun R hR t₀ t₁ h0 h1 => (hDu R hR t₀ t₁ h0 h1).1
  filter_upwards [hgood, hloc, ae_restrict_mem measurableSet_Ioi] with t htests hgLoc ht
  have ht0 : (0 : ℝ) < t := ht
  have hucont : Continuous fun x : Vec d => u (x, t) :=
    hu.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, ht0⟩
  intro i
  refine ⟨hucont.locallyIntegrable.locallyIntegrableOn _, (hgLoc i).locallyIntegrableOn _,
    fun ψ hψall => ?_⟩
  obtain ⟨hψ, hψc, -⟩ := hψall
  obtain ⟨r, hr⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨R, hR⟩ := exists_nat_ge r
  let B : Set (Vec d) := Metric.closedBall 0 (R : ℝ)
  have hBc : IsCompact B := isCompact_closedBall 0 (R : ℝ)
  have hψB : tsupport ψ ⊆ B := hr.trans (Metric.closedBall_subset_closedBall hR)
  have huB : IntegrableOn (fun x : Vec d => u (x, t)) B :=
    hucont.locallyIntegrable.integrableOn_isCompact hBc
  have hgB : IntegrableOn (fun x : Vec d => Du (x, t) i) B :=
    (hgLoc i).integrableOn_isCompact hBc
  let ψ' : Vec d → ℝ := fun x => fderiv ℝ ψ x (Pi.single i 1)
  have hψ'c : Continuous ψ' :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ'B : tsupport ψ' ⊆ B :=
    (tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (Pi.single i 1))
      (by simp) _).trans ((tsupport_fderiv_subset ℝ).trans hψB)
  obtain ⟨-, hE1⟩ := integrable_mul_of_integrableOn hBc huB hψ'c hψ'B
  obtain ⟨-, hE2⟩ := integrable_mul_of_integrableOn hBc hgB hψ.continuous hψB
  change (∫ x in (univ : Set (Vec d)), u (x, t) * fderiv ℝ ψ x (Pi.single i 1)) =
    -∫ x in (univ : Set (Vec d)), Du (x, t) i * ψ x
  rw [setIntegral_univ, setIntegral_univ]
  change (∫ x, u (x, t) * ψ' x) = -∫ x, Du (x, t) i * ψ x
  rw [hE1, hE2]
  let j₀ : smoothJets d (R : ℝ) := ⟨smoothJet ψ hψ, ψ, hψ, hψB, fun x => rfl⟩
  have hcl : j₀ ∈ closure (D R) := (hDd R).closure_eq ▸ Set.mem_univ _
  obtain ⟨js, hjsD, hjs⟩ := mem_closure_iff_seq_limit.1 hcl
  let ψs : ℕ → Vec d → ℝ := fun n => ψof R (js n)
  have hψs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψs n) ∧ tsupport (ψs n) ⊆ B ∧
      ∀ x, ((js n : smoothJets d (R : ℝ)) : C(Vec d, ℝ × Vec d)) x =
        (ψs n x, fun k => fderiv ℝ (ψs n) x (Pi.single k 1)) :=
    fun n => hψof R (js n)
  have hjsC : Tendsto (fun n =>
      ((js n : smoothJets d (R : ℝ)) : C(Vec d, ℝ × Vec d))) atTop
      (𝓝 (smoothJet ψ hψ)) :=
    (continuous_subtype_val.tendsto j₀).comp hjs
  have hpt : ∀ x, Tendsto (fun n =>
      ((js n : smoothJets d (R : ℝ)) : C(Vec d, ℝ × Vec d)) x) atTop
      (𝓝 (smoothJet ψ hψ x)) := fun x =>
    ((continuous_eval_const x).tendsto _).comp hjsC
  have hpt0 : ∀ x, Tendsto (fun n => ψs n x) atTop (𝓝 (ψ x)) := by
    intro x
    have hx := (continuous_fst.tendsto _).comp (hpt x)
    simpa [Function.comp_def, (hψs _).2.2 x, smoothJet] using hx
  have hpt1 : ∀ x, Tendsto (fun n => fderiv ℝ (ψs n) x (Pi.single i 1)) atTop
      (𝓝 (ψ' x)) := by
    intro x
    have hx := ((continuous_apply i).tendsto _).comp
      ((continuous_snd.tendsto _).comp (hpt x))
    simpa [Function.comp_def, (hψs _).2.2 x, smoothJet, ψ'] using hx
  obtain ⟨M, hM⟩ := hBc.exists_bound_of_continuousOn
    (smoothJet ψ hψ).continuous.continuousOn
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hjsC) B hBc
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hbd : ∀ᶠ n in atTop, ∀ x ∈ B,
      ‖((js n : smoothJets d (R : ℝ)) : C(Vec d, ℝ × Vec d)) x‖ ≤ M + 1 := by
    filter_upwards [hunif 1 one_pos] with n hn x hx
    have hn' := hn x hx
    rw [dist_comm, dist_eq_norm] at hn'
    calc
      _ = ‖(((js n : smoothJets d (R : ℝ)) : C(Vec d, ℝ × Vec d)) x -
          smoothJet ψ hψ x) + smoothJet ψ hψ x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add hn'.le (hM x hx)
      _ = M + 1 := add_comm _ _
  have hbd0 : ∀ᶠ n in atTop, ∀ x ∈ B, |ψs n x| ≤ M + 1 := by
    filter_upwards [hbd] with n hn x hx
    have hx' := (norm_fst_le _).trans (hn x hx)
    simpa [(hψs n).2.2 x] using hx'
  have hbd1 : ∀ᶠ n in atTop, ∀ x ∈ B,
      |fderiv ℝ (ψs n) x (Pi.single i 1)| ≤ M + 1 := by
    filter_upwards [hbd] with n hn x hx
    have hx' := ((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans (hn x hx)
    simpa [(hψs n).2.2 x] using hx'
  have hseq : ∀ n,
      (∫ x in B, u (x, t) * fderiv ℝ (ψs n) x (Pi.single i 1)) +
        ∫ x in B, Du (x, t) i * ψs n x = 0 := by
    intro n
    have hn := htests R (⟨js n, hjsD n⟩ : D R) i
    have hc' : Continuous (fun x => fderiv ℝ (ψs n) x (Pi.single i 1)) :=
      (hψs n).1.continuous_fderiv (by simp) |>.clm_apply continuous_const
    have hs' : tsupport (fun x => fderiv ℝ (ψs n) x (Pi.single i 1)) ⊆ B :=
      (tsupport_comp_subset (g := fun L : Vec d →L[ℝ] ℝ => L (Pi.single i 1))
        (by simp) _).trans ((tsupport_fderiv_subset ℝ).trans (hψs n).2.1)
    rw [← (integrable_mul_of_integrableOn hBc huB hc' hs').2,
      ← (integrable_mul_of_integrableOn hBc hgB (hψs n).1.continuous (hψs n).2.1).2]
    change (∫ x, u (x, t) * fderiv ℝ (ψof R (js n)) x (Pi.single i 1)) +
      ∫ x, Du (x, t) i * ψof R (js n) x = 0
    rw [hn]
    ring
  have hlim1 : Tendsto (fun n => ∫ x in B, u (x, t) *
      fderiv ℝ (ψs n) x (Pi.single i 1)) atTop
      (𝓝 (∫ x in B, u (x, t) * ψ' x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (M + 1) * ‖u (x, t)‖) ?_ ?_ (huB.norm.const_mul _) ?_
    · exact Eventually.of_forall fun n => huB.aestronglyMeasurable.mul
        ((hψs n).1.continuous_fderiv (by simp) |>.clm_apply continuous_const).aestronglyMeasurable
    · filter_upwards [hbd1] with n hn
      filter_upwards [ae_restrict_mem hBc.measurableSet] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using hn x hx) (norm_nonneg _)
    · exact Eventually.of_forall fun x => (hpt1 x).const_mul _
  have hlim2 : Tendsto (fun n => ∫ x in B, Du (x, t) i * ψs n x)
      atTop (𝓝 (∫ x in B, Du (x, t) i * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (M + 1) * ‖Du (x, t) i‖) ?_ ?_ (hgB.norm.const_mul _) ?_
    · exact Eventually.of_forall fun n => hgB.aestronglyMeasurable.mul
        (hψs n).1.continuous.aestronglyMeasurable
    · filter_upwards [hbd0] with n hn
      filter_upwards [ae_restrict_mem hBc.measurableSet] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using hn x hx) (norm_nonneg _)
    · exact Eventually.of_forall fun x => (hpt0 x).const_mul _
  have hsum := hlim1.add hlim2
  simp only [hseq] at hsum
  have hzero := tendsto_nhds_unique tendsto_const_nhds hsum
  linarith

/-- The slice weak gradient for the `Du` of `WeakL2Glue.exists_glued_gradient`. -/
example {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d} (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hDu : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
      MemLp Du 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) ∧
      IsSpaceGradOn u Du (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁)) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t) :=
  ae_hasWeakGradient_slice hu hDu

end WeakL2Slices

end QSH
