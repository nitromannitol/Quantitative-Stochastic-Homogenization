import EllipticRegularity.Parabolic.Cauchy.Duality.CauchyDuality

/-!
# The duality of two Cauchy solutions for two coefficient fields

Library FILL behind the Duhamel identity (9.16) (AKM.txt 21739-21748, batch b17): the book says
"This can be seen by computing the equation satisfied by `P(t, x, ·) − P_{x',r}(t, x, ·)` and
applying the Duhamel formula". The duality of the elliptic regularity library
(`PDE.Parabolic.Duality.cauchyDuality_core`) pairs a Cauchy solution `u` of `a` with a Cauchy
solution `w` of the time-reflected transpose of the same field `a`. Here `w` solves the reflected
transpose of a second field `b`, and the bulk terms of the product rule no longer cancel: they leave
the remainder (`TwoFieldDuality.remainder`)
`∑ᵢ ((a∇u)ᵢ (∇w)ᵢ(R z) − ((bᵀ ∘ R)∇w(R z))ᵢ (∇u)ᵢ)`, `R(x, τ) = (x, s + t − τ)`,
which is `∇w(R z) · (a − b)∇u` for time-independent fields.

`TwoFieldDuality.duality`: for `u` with datum `f` and `w` with datum `g` on `ℝ^d × [s, t]`,
`∫ g u(t) − ∫ f w(t) = −∫_{ℝ^d × (s, t]} remainder`.

The proof is that of `cauchyDuality_core`: the polarized energy identity
(`energyData_cross_identity`) with a time-independent cutoff on a compact collar, now keeping the
bulk term, then the exhaustion cutoffs `χₙ → 1`; the cutoff terms and the bulk term converge
together by dominated convergence, with the majorant built from the mixed products of fluxes and
solutions and from the remainder, both integrable on the slab since all of them are products of
two `L²` functions.
-/

open MeasureTheory Set Filter Topology
open PDE PDE.Parabolic.Energy PDE.Parabolic.Duality PDE.Parabolic.Cauchy.Energy

noncomputable section

namespace QSH.TwoFieldDuality

variable {d : ℕ}

/-- The bulk remainder of the product rule for a solution `u` of `a` and a solution `w` of the
reflected transpose of `b`, at the point `z` (with `w` read at the reflected time). -/
def remainder (a b : ParCoeffField d) {s t : ℝ}
    (u w : ParH1Function (univ : Set (Vec d)) (Icc s t)) (z : Vec d × ℝ) : ℝ :=
  ∑ i : Fin d,
    (flux a u z i * w.grad (z.1, s + t - z.2) i -
      flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.grad z i)

/-- The cutoff terms of the product rule. -/
def cutoffTerm (a b : ParCoeffField d) {s t : ℝ}
    (u w : ParH1Function (univ : Set (Vec d)) (Icc s t)) (φ : Vec d × ℝ → ℝ)
    (z : Vec d × ℝ) : ℝ :=
  ∑ i : Fin d,
    (flux a u z i * w.toFun (z.1, s + t - z.2) -
      flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z) *
        parSpaceGrad φ z i

/-- The majorant of the cutoff terms. -/
def mixedMajorant (a b : ParCoeffField d) {s t : ℝ}
    (u w : ParH1Function (univ : Set (Vec d)) (Icc s t)) (z : Vec d × ℝ) : ℝ :=
  ∑ i : Fin d,
    (|flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z| +
      |flux a u z i * w.toFun (z.1, s + t - z.2)|)

/-- The time reflection about the midpoint of `[s, t]` preserves the measure of the slab. -/
theorem timeReflection_measurePreserving (s t : ℝ) :
    MeasurePreserving (fun z : Vec d × ℝ => (z.1, s + t - z.2))
      (volume.restrict (univ ×ˢ Icc s t)) (volume.restrict (univ ×ˢ Icc s t)) := by
  let ρ : ℝ → ℝ := fun τ => s + t - τ
  have hneg : MeasurePreserving (fun τ : ℝ => -τ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hadd : MeasurePreserving (fun τ : ℝ => (s + t) + τ) volume volume :=
    measurePreserving_add_left volume (s + t)
  have htime : MeasurePreserving ρ volume volume := by
    convert hadd.comp hneg using 1
    ext τ
    simp [ρ, sub_eq_add_neg, add_assoc]
  have hprod : MeasurePreserving (fun z : Vec d × ℝ => (z.1, ρ z.2))
      ((volume : Measure (Vec d)).prod volume) ((volume : Measure (Vec d)).prod volume) := by
    convert (MeasurePreserving.id (volume : Measure (Vec d))).prod htime using 1
    rfl
  have hfull : MeasurePreserving (fun z : Vec d × ℝ => (z.1, s + t - z.2)) volume volume := by
    simpa only [Measure.volume_eq_prod] using hprod
  let S : Set (Vec d × ℝ) := univ ×ˢ Icc s t
  have hpre : (fun z : Vec d × ℝ => (z.1, s + t - z.2)) ⁻¹' S = S := by
    ext ⟨x, τ⟩
    simp only [S, mem_preimage, mem_prod, mem_univ, true_and, mem_Icc]
    constructor
    · intro h
      constructor <;> linarith
    · intro h
      constructor <;> linarith
  have hrestrict := hfull.restrict_preimage (s := S)
    (MeasurableSet.prod MeasurableSet.univ measurableSet_Icc)
  rw [hpre] at hrestrict
  simpa [S] using hrestrict

/-- A slice of a function of `H¹_par(ℝ^d × [s, T])` is a.e. strongly measurable on `ℝ^d`. -/
theorem slice_aestronglyMeasurable {s T : ℝ}
    (u : ParH1Function (univ : Set (Vec d)) (Icc s T)) {t : ℝ} (ht : t ∈ Icc s T) :
    AEStronglyMeasurable (fun x : Vec d => u.toFun (x, t)) (volume : Measure (Vec d)) := by
  let K : ℕ → Set (Vec d) := fun n => Metric.closedBall 0 ((n : ℝ) + 1)
  have hcover : (⋃ n, K n) = (univ : Set (Vec d)) := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact ⟨N, by simpa [K] using hN.le.trans (by linarith)⟩
  have hloc : ∀ n, AEStronglyMeasurable (fun x : Vec d => u.toFun (x, t))
      (volume.restrict (K n)) := fun n =>
    (u.sliceL2loc t ht (K n) (isCompact_closedBall 0 _) (subset_univ _)).aestronglyMeasurable
  have hmeas := AEStronglyMeasurable.iUnion hloc
  rwa [hcover, Measure.restrict_univ] at hmeas

/-- The terminal slice of an energy solution of the Cauchy problem is in `L²(ℝ^d)`. -/
theorem memLp_terminal_slice {lam Lam : ℝ} {a : ParCoeffField d} {s t : ℝ} (hst : s < t)
    (ha : IsParabolicCoeff lam Lam a univ (Icc s t)) {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    {u : ParH1Function (univ : Set (Vec d)) (Icc s t)} (hu : IsCauchySolution a s t f u) :
    MemLp (fun x : Vec d => u.toFun (x, t)) 2 volume :=
  (memLp_two_iff_integrable_sq (slice_aestronglyMeasurable u ⟨hst.le, le_rfl⟩)).2
    (cauchy_slice_square_integrable hst ha f hf u hu ⟨hst.le, le_rfl⟩)

/-- The remainder is integrable on the slab. -/
theorem remainder_integrableOn {lam Lam : ℝ} {a b : ParCoeffField d} {s t : ℝ}
    (ha : IsParabolicCoeff lam Lam a univ (Icc s t))
    (hb : IsParabolicCoeff lam Lam b univ (Icc s t))
    (u w : ParH1Function (univ : Set (Vec d)) (Icc s t)) :
    IntegrableOn (remainder a b u w) (univ ×ˢ Ioc s t) := by
  have hρ := timeReflection_measurePreserving (d := d) s t
  have hbAdj := parAdjCoeff_isParabolicCoeff_core d lam Lam b s t hb
  have hle : volume.restrict ((univ : Set (Vec d)) ×ˢ Ioc s t) ≤
      volume.restrict (univ ×ˢ Icc s t) :=
    Measure.restrict_mono (prod_mono subset_rfl Ioc_subset_Icc_self) le_rfl
  have hterm : ∀ i : Fin d, Integrable (fun z : Vec d × ℝ =>
      flux a u z i * w.grad (z.1, s + t - z.2) i -
        flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.grad z i)
      (volume.restrict (univ ×ˢ Icc s t)) := fun i => by
    have h1 : Integrable (fun z : Vec d × ℝ =>
        flux a u z i * w.grad (z.1, s + t - z.2) i) (volume.restrict (univ ×ˢ Icc s t)) :=
      (flux_memLp ha u i).integrable_mul ((w.gradMemL2 i).comp_measurePreserving hρ)
    have h2 : Integrable (fun z : Vec d × ℝ =>
        flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.grad z i)
        (volume.restrict (univ ×ˢ Icc s t)) :=
      ((flux_memLp hbAdj w i).comp_measurePreserving hρ).integrable_mul (u.gradMemL2 i)
    exact h1.sub h2
  exact (integrable_finsetSum _ fun i _ => hterm i).mono_measure hle

/-- The mixed majorant is integrable on the slab. -/
theorem mixedMajorant_integrableOn {lam Lam : ℝ} {a b : ParCoeffField d} {s t : ℝ}
    (ha : IsParabolicCoeff lam Lam a univ (Icc s t))
    (hb : IsParabolicCoeff lam Lam b univ (Icc s t))
    (u w : ParH1Function (univ : Set (Vec d)) (Icc s t)) :
    IntegrableOn (mixedMajorant a b u w) (univ ×ˢ Ioc s t) := by
  have hpa := cauchy_duality_mixed_flux_products_integrable ha u w
  have hpb := cauchy_duality_mixed_flux_products_integrable hb u w
  refine integrable_finsetSum _ fun i _ => ?_
  have h1 : Integrable (fun z : Vec d × ℝ =>
      |flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z|)
      (volume.restrict (univ ×ˢ Ioc s t)) :=
    (hpb i).1.abs.congr (Eventually.of_forall fun z => by simp only [mul_comm])
  have h2 : Integrable (fun z : Vec d × ℝ =>
      |flux a u z i * w.toFun (z.1, s + t - z.2)|) (volume.restrict (univ ×ˢ Ioc s t)) :=
    (hpa i).2.abs.congr (Eventually.of_forall fun z => by simp only [mul_comm])
  exact h1.add h2

/-- **The localized two-field identity.** For a time-independent cutoff `χ` there is a compact
`K` outside which `χ` vanishes, with
`∫_K χ(t)² u(t) w(s) − ∫_K χ(s)² u(s) w(t) = −∫_{K × (s, t]} (χ² remainder + 2χ cutoffTerm)`. -/
theorem compact_cutoff_identity {lam Lam : ℝ} {a b : ParCoeffField d} {s t : ℝ} (hst : s < t)
    (ha : IsParabolicCoeff lam Lam a univ (Icc s t))
    (hb : IsParabolicCoeff lam Lam b univ (Icc s t))
    (f g : Vec d → ℝ) (u w : ParH1Function (univ : Set (Vec d)) (Icc s t))
    (hu : IsCauchySolution a s t f u)
    (hw : IsCauchySolution (parAdjCoeff b (s + t)) s t g w)
    (χ : ParCutoff (univ : Set (Vec d)) (Icc s t))
    (hχt : ∀ z : Vec d × ℝ, parTimeDeriv χ.toFun z = 0) :
    ∃ K : Set (Vec d), IsCompact K ∧
      (∀ x τ, τ ∈ Icc s t → x ∉ K → χ.toFun (x, τ) = 0) ∧
      (∫ x in K, χ.toFun (x, t) ^ 2 * u.toFun (x, t) * w.toFun (x, s)) -
          ∫ x in K, χ.toFun (x, s) ^ 2 * u.toFun (x, s) * w.toFun (x, t) =
        -∫ z in K ×ˢ Ioc s t,
          (χ.toFun z ^ 2 * remainder a b u w z + 2 * χ.toFun z * cutoffTerm a b u w χ.toFun z) := by
  obtain ⟨K, δ0, hKc, -, hδ0, hδ1, -, hχzero⟩ :=
    PDE.Parabolic.Energy.exists_collar isOpen_univ χ
  have hχ : ContDiff ℝ 1 χ.toFun := χ.contDiff
  have hχK : ∀ x τ, τ ∈ Icc s t →
      x ∈ Metric.cthickening (2 * δ0) K → x ∉ K → χ.toFun (x, τ) = 0 :=
    fun x τ hτ _ hx => hχzero x (mem_univ x) hx τ hτ
  have hbAdj : IsParabolicCoeff lam Lam (parAdjCoeff b (s + t)) univ (Icc s t) :=
    parAdjCoeff_isParabolicCoeff_core d lam Lam b s t hb
  obtain ⟨D, hDK, hDδ, hDs, hDt, hDuFun, hDφ, hDfields⟩ :=
    cauchy_solution_energy_data_fixed_collar ordConnected_Icc ha u hu.1 hKc
      hδ0 hδ1 (by constructor <;> linarith) (by constructor <;> linarith) hst
      χ.toFun hχ hχK
  obtain ⟨W, hWK, hWδ, hWs, hWt, hWfun, hWφ, hWfields⟩ :=
    cauchy_solution_energy_data_fixed_collar ordConnected_Icc hbAdj w hw.1 hKc
      hδ0 hδ1 (by constructor <;> linarith) (by constructor <;> linarith) hst
      χ.toFun hχ hχK
  let E := reverseEnergyData W
  have hKE : D.K = E.K := by simp [E, hDK, hWK, reverseEnergyData]
  have hδE : D.δ0 = E.δ0 := by simp [E, hDδ, hWδ, reverseEnergyData]
  have hsE : D.s = E.s := by simp [E, hDs, hWs, reverseEnergyData]
  have htE : D.t = E.t := by simp [E, hDt, hWt, reverseEnergyData]
  have hid := energyData_cross_identity D E hKE hδE hsE htE
  have hsub : K ×ˢ Ioc s t ⊆ (univ : Set (Vec d)) ×ˢ Icc s t := by
    rintro ⟨x, τ⟩ ⟨-, hτ⟩
    exact ⟨mem_univ x, ⟨hτ.1.le, hτ.2⟩⟩
  have hDΩ : ∀ᵐ z ∂(volume.restrict (K ×ˢ Ioc s t)),
      D.Du z = u.grad z ∧ D.G z = flux a u z :=
    ae_restrict_of_ae_restrict_of_subset hsub hDfields
  let R : Vec d × ℝ → Vec d × ℝ := fun z => (z.1, s + t - z.2)
  have hWref : ∀ᵐ z ∂(volume.restrict (K ×ˢ Ioc s t)),
      W.Du (R z) = w.grad (R z) ∧ W.G (R z) = flux (parAdjCoeff b (s + t)) w (R z) :=
    ae_restrict_of_ae_restrict_of_subset hsub
      ((time_reflection_quasi_measure_preserving d s t).ae hWfields)
  have hEu : ∀ z, E.u z = w.toFun (R z) := fun z => by
    simp [E, R, reverseEnergyData, hWfun, hWs, hWt]
  have hEDu : ∀ z, E.Du z = W.Du (R z) := fun z => by
    simp [E, R, reverseEnergyData, hWs, hWt]
  have hEG : ∀ z, E.G z = -W.G (R z) := fun z => by
    simp [E, R, reverseEnergyData, hWs, hWt]
  have hpoint : ∀ᵐ z ∂(volume.restrict (K ×ˢ Ioc s t)),
      2 * D.u z * E.u z * D.φ z * parTimeDeriv D.φ z -
          ∑ i, (D.G z i * (D.φ z ^ 2 * E.Du z i + 2 * D.φ z * E.u z * parSpaceGrad D.φ z i) +
            E.G z i * (D.φ z ^ 2 * D.Du z i + 2 * D.φ z * D.u z * parSpaceGrad D.φ z i)) =
        -(χ.toFun z ^ 2 * remainder a b u w z + 2 * χ.toFun z * cutoffTerm a b u w χ.toFun z) := by
    filter_upwards [hDΩ, hWref] with z hd hwz
    rw [hDφ, hχt z, hDuFun, hEu z, hEDu z, hEG z, hd.1, hd.2, hwz.1, hwz.2]
    simp only [remainder, cutoffTerm, Pi.neg_apply, mul_zero, zero_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [R]
    ring
  have hts : s + t - t = s := by ring
  have hss : s + t - s = t := by ring
  have hlhs : ∀ τ : ℝ, (∫ x in D.K, D.φ (x, τ) ^ 2 * D.u (x, τ) * E.u (x, τ)) =
      ∫ x in K, χ.toFun (x, τ) ^ 2 * u.toFun (x, τ) * w.toFun (x, s + t - τ) := by
    intro τ
    rw [hDK, hDφ, hDuFun]
    exact setIntegral_congr_fun hKc.measurableSet fun x _ => by rw [hEu]
  rw [hlhs, hlhs, hDs, hDt, hts, hss] at hid
  refine ⟨K, hKc, fun x τ hτ hx => hχzero x (mem_univ x) hx τ hτ, ?_⟩
  rw [hid, hDK, ← integral_neg]
  exact integral_congr_ae hpoint

/-- **The duality of two Cauchy solutions for two coefficient fields.** For a Cauchy solution `u`
of `a` with datum `f` and a Cauchy solution `w` of the reflected transpose of `b` with datum `g`
on `ℝ^d × [s, t]`, `∫ g u(t) − ∫ f w(t) = −∫_{ℝ^d × (s, t]} remainder a b u w`. -/
theorem duality {lam Lam : ℝ} {a b : ParCoeffField d} {s t : ℝ} (hst : s < t)
    (ha : IsParabolicCoeff lam Lam a univ (Icc s t))
    (hb : IsParabolicCoeff lam Lam b univ (Icc s t)) (f g : Vec d → ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (u : ParH1Function (univ : Set (Vec d)) (Icc s t)) (hu : IsCauchySolution a s t f u)
    (w : ParH1Function (univ : Set (Vec d)) (Icc s t))
    (hw : IsCauchySolution (parAdjCoeff b (s + t)) s t g w) :
    Integrable (fun x => g x * u.toFun (x, t)) volume ∧
      Integrable (fun x => f x * w.toFun (x, t)) volume ∧
      IntegrableOn (remainder a b u w) (univ ×ˢ Ioc s t) ∧
      (∫ x, g x * u.toFun (x, t)) - ∫ x, f x * w.toFun (x, t) =
        -∫ z in univ ×ˢ Ioc s t, remainder a b u w z := by
  have hbAdj := parAdjCoeff_isParabolicCoeff_core d lam Lam b s t hb
  have hgu : Integrable (fun x => g x * u.toFun (x, t)) volume :=
    hg.integrable_mul (memLp_terminal_slice hst ha hf hu)
  have hfw : Integrable (fun x => f x * w.toFun (x, t)) volume :=
    hf.integrable_mul (memLp_terminal_slice hst hbAdj hg hw)
  have hrem := remainder_integrableOn ha hb u w
  refine ⟨hgu, hfw, hrem, ?_⟩
  let χ : ℕ → ParCutoff (univ : Set (Vec d)) (Icc s t) := fun n => cauchyExhaustionCutoff s t n
  have hχtime (n : ℕ) (z : Vec d × ℝ) : parTimeDeriv (χ n).toFun z = 0 := by
    dsimp [χ, cauchyExhaustionCutoff]
    exact cauchyParabolicCutoff_timeDeriv_eq_zero s t ((n : ℝ) + 2) (by positivity) z.1 z.2
  have hχindep (n : ℕ) (x : Vec d) (τ₁ τ₂ : ℝ) :
      (χ n).toFun (x, τ₁) = (χ n).toFun (x, τ₂) := by
    simp [χ, cauchyExhaustionCutoff, cauchyParabolicCutoff]
  have hχbound (n : ℕ) (z : Vec d × ℝ) : |(χ n).toFun z| ≤ 1 := by
    have hcut := cauchyParabolicCutoff_nonneg_le_one s t ((n : ℝ) + 2) (by positivity) z
    simpa [χ, cauchyExhaustionCutoff] using abs_le.mpr ⟨by linarith [hcut.1], hcut.2⟩
  have hgrad (n : ℕ) (z : Vec d × ℝ) (i : Fin d) :
      |parSpaceGrad (χ n).toFun z i| ≤ 32 / ((n : ℝ) + 2) := by
    have hcoord := abs_apply_le_vecEuclideanNorm (parSpaceGrad (χ n).toFun z) i
    have hnorm := cauchyParabolicCutoff_spatialGrad_bound s t ((n : ℝ) + 2) (by positivity)
      z.1 z.2
    simpa [χ, cauchyExhaustionCutoff] using hcoord.trans hnorm
  have hloc (n : ℕ) :=
    compact_cutoff_identity hst ha hb f g u w hu hw (χ n) (hχtime n)
  choose K hKc hχsupport hlocal using hloc
  let φ : ℕ → Vec d → ℝ := fun n x => (χ n).toFun (x, t)
  have hφcont : ∀ n, Continuous (φ n) := fun n =>
    (χ n).contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hφbound : ∀ n x, |φ n x| ≤ 1 := fun n x => hχbound n (x, t)
  have hφtendsto : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 1) := by
    intro x
    have hev : ∀ᶠ n : ℕ in atTop, φ n x = 1 := by
      simpa [φ, χ] using cauchyExhaustionCutoff_eventually_one s t x t
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  let A : ℕ → ℝ := fun n => ∫ x : Vec d, (φ n x) ^ 2 * (g x * u.toFun (x, t))
  let B : ℕ → ℝ := fun n => ∫ x : Vec d, (φ n x) ^ 2 * (f x * w.toFun (x, t))
  have hA : Tendsto A atTop (𝓝 (∫ x : Vec d, g x * u.toFun (x, t))) :=
    cauchy_duality_endpoint_cutoff_tendsto hgu φ hφcont hφbound hφtendsto
  have hB : Tendsto B atTop (𝓝 (∫ x : Vec d, f x * w.toFun (x, t))) :=
    cauchy_duality_endpoint_cutoff_tendsto hfw φ hφcont hφbound hφtendsto
  have hfirst (n : ℕ) :
      (∫ x in K n, (χ n).toFun (x, t) ^ 2 * u.toFun (x, t) * w.toFun (x, s)) = A n := by
    rw [← integral_indicator (hKc n).measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hw.2] with x hx
    by_cases hKx : x ∈ K n
    · simp only [indicator_of_mem hKx, hx, φ]
      ring
    · have hzero := hχsupport n x t ⟨hst.le, le_rfl⟩ hKx
      simp [indicator_of_notMem hKx, φ, hzero]
  have hsecond (n : ℕ) :
      (∫ x in K n, (χ n).toFun (x, s) ^ 2 * u.toFun (x, s) * w.toFun (x, t)) = B n := by
    rw [← integral_indicator (hKc n).measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hu.2] with x hx
    by_cases hKx : x ∈ K n
    · simp only [indicator_of_mem hKx, hx, φ, hχindep n x s t]
      ring
    · have hzero := hχsupport n x t ⟨hst.le, le_rfl⟩ hKx
      simp [indicator_of_notMem hKx, φ, hzero]
  -- the right side on the whole slab
  let Ω : Set (Vec d × ℝ) := (univ : Set (Vec d)) ×ˢ Ioc s t
  let F : ℕ → Vec d × ℝ → ℝ := fun n z =>
    (χ n).toFun z ^ 2 * remainder a b u w z + 2 * (χ n).toFun z * cutoffTerm a b u w (χ n).toFun z
  have hΩK (n : ℕ) : (∫ z in K n ×ˢ Ioc s t, F n z) = ∫ z in Ω, F n z := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Ioc) (prod_mono (subset_univ _) subset_rfl)
      fun z hz => ?_).symm
    have hz1 : z.1 ∉ K n := fun h => hz.2 ⟨h, hz.1.2⟩
    have hzero := hχsupport n z.1 z.2 ⟨hz.1.2.1.le, hz.1.2.2⟩ hz1
    simp [F, hzero]
  have hsequence (n : ℕ) : A n - B n = -∫ z in Ω, F n z := by
    rw [← hfirst n, ← hsecond n, ← hΩK n]
    exact hlocal n
  -- dominated convergence
  have hmaj := mixedMajorant_integrableOn ha hb u w
  have hpa := cauchy_duality_mixed_flux_products_integrable ha u w
  have hpb := cauchy_duality_mixed_flux_products_integrable hb u w
  have hcutMeas (n : ℕ) : AEStronglyMeasurable (cutoffTerm a b u w (χ n).toFun)
      (volume.restrict Ω) := by
    have hgradCont : Continuous (parSpaceGrad (χ n).toFun) :=
      PDE.ParabCaccioppoli.continuous_parSpaceGrad (χ n)
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    have h1 : AEStronglyMeasurable (fun z : Vec d × ℝ =>
        flux a u z i * w.toFun (z.1, s + t - z.2)) (volume.restrict Ω) :=
      (hpa i).2.aestronglyMeasurable.congr (Eventually.of_forall fun z => by
        simp only [mul_comm])
    have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ =>
        flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z)
        (volume.restrict Ω) :=
      (hpb i).1.aestronglyMeasurable.congr (Eventually.of_forall fun z => by
        simp only [mul_comm])
    exact (h1.sub h2).mul ((continuous_apply i).comp hgradCont).aestronglyMeasurable
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict Ω) := by
    have hχc : Continuous (χ n).toFun := (χ n).contDiff.continuous
    exact ((hχc.pow 2).aestronglyMeasurable.mul hrem.aestronglyMeasurable).add
      ((hχc.aestronglyMeasurable.const_mul 2).mul (hcutMeas n))
  have hcutBound (n : ℕ) (z : Vec d × ℝ) :
      |cutoffTerm a b u w (χ n).toFun z| ≤ 16 * mixedMajorant a b u w z := by
    unfold cutoffTerm mixedMajorant
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have hdiff := abs_sub (flux a u z i * w.toFun (z.1, s + t - z.2))
      (flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z)
    have hg16 : |parSpaceGrad (χ n).toFun z i| ≤ 16 := by
      refine (hgrad n z i).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    calc _ ≤ (|flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z| +
          |flux a u z i * w.toFun (z.1, s + t - z.2)|) * 16 :=
          mul_le_mul (by linarith) hg16 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hbound (n : ℕ) : ∀ᵐ z ∂(volume.restrict Ω),
      ‖F n z‖ ≤ |remainder a b u w z| + 32 * mixedMajorant a b u w z := by
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    have hχ1 := hχbound n z
    have hχsq : |(χ n).toFun z ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hχ1
    have h2χ : |2 * (χ n).toFun z| ≤ 2 := by
      rw [abs_mul, abs_two]; linarith
    calc |F n z| ≤ |(χ n).toFun z ^ 2 * remainder a b u w z| +
          |2 * (χ n).toFun z * cutoffTerm a b u w (χ n).toFun z| := abs_add_le _ _
      _ ≤ 1 * |remainder a b u w z| + 2 * (16 * mixedMajorant a b u w z) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hχsq (abs_nonneg _))
            (mul_le_mul h2χ (hcutBound n z) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hlim : ∀ᵐ z ∂(volume.restrict Ω),
      Tendsto (fun n => F n z) atTop (𝓝 (remainder a b u w z)) := by
    filter_upwards [] with z
    have hχlim : Tendsto (fun n => (χ n).toFun z) atTop (𝓝 1) := by
      have hev : ∀ᶠ n : ℕ in atTop, (χ n).toFun z = 1 := by
        simpa [χ] using cauchyExhaustionCutoff_eventually_one s t z.1 z.2
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    have hinv : Tendsto (fun n : ℕ => 32 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hgradlim : ∀ i : Fin d,
        Tendsto (fun n => parSpaceGrad (χ n).toFun z i) atTop (𝓝 0) := fun i =>
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hgrad n z i) hinv
    have hcutlim : Tendsto (fun n => cutoffTerm a b u w (χ n).toFun z) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
        (hgradlim i).const_mul (flux a u z i * w.toFun (z.1, s + t - z.2) -
          flux (parAdjCoeff b (s + t)) w (z.1, s + t - z.2) i * u.toFun z)
      simpa [cutoffTerm] using h
    have h := ((hχlim.pow 2).mul_const (remainder a b u w z)).add
      ((hχlim.const_mul 2).mul hcutlim)
    simpa [F] using h
  have hconv : Tendsto (fun n => ∫ z in Ω, F n z) atTop (𝓝 (∫ z in Ω, remainder a b u w z)) :=
    tendsto_integral_of_dominated_convergence _ hFmeas
      (hrem.abs.add (hmaj.const_mul 32)) hbound hlim
  have hleft := hA.sub hB
  have hright : Tendsto (fun n => A n - B n) atTop
      (𝓝 (-∫ z in Ω, remainder a b u w z)) :=
    hconv.neg.congr' (Eventually.of_forall fun n => (hsequence n).symm)
  exact tendsto_nhds_unique hleft hright

end QSH.TwoFieldDuality
