import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorPotentialTranslate
import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectors
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62PlanarOscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPotentialTranslation
import QuantitativeStochasticHomogenization.Ch06.Sec04.PlanarRandomInputs
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomCorrectorData

/-!
# Section 6.4, `d = 2`: the corrector bounds at the lattice centres (part 1)

Armstrong–Kuusi–Mourrat, Remark 6.5, (6.25) in `d = 2` ("By Theorem 4.1, Proposition 6.2 and
Lemma A.4", AKM 15718-15726). The per-cube bound behind (6.25) at the cube `εn + 2ε□₀` uses (4.6)
and (6.15) at the lattice centre `n` (AKM 8281-8284, 15600-15609); the print states them at the
centre `0` only.

The fill of FILL CHECK fc-rd2asm (marked on the per-cube bound of (6.25) at `d = 2`, card R2'):
(4.6) and (6.15) are printed at centre `0` and are used at the lattice centre `n` through the
`ℤ²`-stationarity of the gradient. Almost surely `φ_e(τ_n a) = φ_e(a)(· + n) − κ(a)`, and the
quantity `‖φ_e − (φ_e ∗ Φ_r)(n)‖_{L̲²(B_r(n))}` does not see the additive constant (`∫ Φ_r = 1`),
so the quantity at `n` is the quantity at `0` composed with the measure-preserving `τ_n`.
The same holds for the flux corrector `S_e`, entrywise, with the Frobenius norm.

* `integral_heatKernel_mul_eq_of_ae_eq_translate`, `ballOscillation_eq_of_ae_eq_translate`,
  `ballFrobeniusOscillation_eq_of_ae_eq_translate`: the deterministic identities.
* `measurable_ballOscillation`, `measurable_abs_heatAverage_sub`,
  `measurable_ballFrobeniusOscillation`, `measurable_frobeniusNorm_heatAverage_sub`: the random
  variables of (4.6), (4.7), (6.15) and (6.16) are measurable for jointly measurable potentials.
* `osBound_corrector_ballOscillation_latticeShift`,
  `osBound_fluxCorrector_ballOscillation_latticeShift`: the transport from `0` to `n`.
* `theorem_4_1_oscillation_ball_latticeShift`, `proposition_6_2_planar_oscillation_latticeShift`:
  (4.6) and (6.15) at every lattice centre, `d = 2`.
* `log_div_le_mul_abs_log`, `sqrt_log_le_mul_sqrt_abs_log`: `log(A/ε) ≤ (1 + log A / log 2)|log ε|`
  for `ε ≤ 1/2`, which turns the factor of (4.7) and (6.16) into `C |log ε|^{1/2}`.

Part 2 (card R1'b):
* `PlanarCorrectorFields P δ s C`: one jointly measurable choice of `φ_{e_k}`, `∇φ_{e_k}`,
  `S_{e_k}`, `∇S_{e_k}` at `d = 2`, almost surely `CorrectorData a ā`, with (3.87), (4.6) and
  (6.15) at the lattice centres, (4.7) and (6.16).
* `exists_planarCorrectorFields`: these fields exist for `Λ ≥ 1`, given (4.7) with `log^{1/2}` and
  (6.16) (`PlanarRandomInputs`). For `Λ > 1`, `φ_{e_k}` is twice the jointly measurable potential
  (`exists_continuousPotentials`) of the linearized data at `e_k / 2` and `S_{e_k}` is the skew part
  of a flux corrector of the coordinate corrector; for `Λ = 1` all fields vanish.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The deterministic identities -/

/-- **Translating a Gaussian average.** If `g = f(· + v) − κ` almost everywhere and `Φ_r g` is
integrable, then `(f ∗ Φ_r)(v) = (g ∗ Φ_r)(0) + κ`. -/
theorem integral_heatKernel_mul_eq_of_ae_eq_translate {f g : Vec d → ℝ} {v : Vec d} {r κ : ℝ}
    (hr : 0 < r) (hg : Integrable (fun z => heatKernel 0 r z * g z))
    (hfg : g =ᵐ[volume] fun x => f (x + v) - κ) :
    ∫ z, heatKernel v r z * f z = (∫ z, heatKernel 0 r z * g z) + κ := by
  have h1 : ∫ z, heatKernel v r z * f z = ∫ z, heatKernel 0 r z * f (z + v) := by
    have h := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun z => heatKernel v r z * f z) v
    simp only [heatKernel_add_right] at h
    exact h.symm
  have h2 : (fun z => heatKernel 0 r z * f (z + v)) =ᵐ[volume]
      fun z => heatKernel 0 r z * g z + κ * heatKernel 0 r z := by
    filter_upwards [hfg] with z hz
    rw [hz]
    ring
  rw [h1, integral_congr_ae h2, integral_add hg ((integrable_heatKernel 0 hr).const_mul κ),
    integral_const_mul, integral_heatKernel 0 hr, mul_one]

/-- **The oscillation of (4.6) does not see the additive constant.** If `g = f(· + v) − κ`
almost everywhere, the oscillation of `f` on `B_r(v)` around `(f ∗ Φ_r)(v)` equals that of `g` on
`B_r` around `(g ∗ Φ_r)(0)`. -/
theorem ballOscillation_eq_of_ae_eq_translate {f g : Vec d → ℝ} {v : Vec d} {r κ : ℝ}
    (hr : 0 < r) (hg : Integrable (fun z => heatKernel 0 r z * g z))
    (hfg : g =ᵐ[volume] fun x => f (x + v) - κ) :
    (⨍ x in ball v r, (f x - ∫ y, heatKernel v r y * f y) ^ 2) =
      ⨍ x in ball 0 r, (g x - ∫ y, heatKernel 0 r y * g y) ^ 2 := by
  rw [integral_heatKernel_mul_eq_of_ae_eq_translate hr hg hfg]
  refine (setAverage_ball_add (add_zero v) r
    (fun x => (f x - ((∫ y, heatKernel 0 r y * g y) + κ)) ^ 2)).symm.trans ?_
  refine average_congr (ae_restrict_of_ae ?_)
  filter_upwards [hfg] with x hx
  simp only [hx, add_comm v x]
  ring

/-- **The oscillation of (6.15) does not see the additive constant.** If
`G = F(· + v) − M` almost everywhere (entrywise) and the entries of `Φ_r G` are integrable, the
Frobenius oscillation of `F` on `B_r(v)` around its Gaussian average at `v` equals that of `G` on
`B_r` around its Gaussian average at `0`. -/
theorem ballFrobeniusOscillation_eq_of_ae_eq_translate {F G : Vec d → Mat d} {v : Vec d} {r : ℝ}
    {M : Mat d} (hr : 0 < r) (hG : ∀ j k, Integrable (fun z => heatKernel 0 r z * G z j k))
    (hFG : ∀ᵐ x ∂volume, ∀ j k, G x j k = F (x + v) j k - M j k) :
    (⨍ x in ball v r, frobeniusNorm (F x -
        Matrix.of fun j k => ∫ y, heatKernel v r y * F y j k) ^ 2) =
      ⨍ x in ball 0 r, frobeniusNorm (G x -
        Matrix.of fun j k => ∫ y, heatKernel 0 r y * G y j k) ^ 2 := by
  have hI : ∀ j k, ∫ y, heatKernel v r y * F y j k =
      (∫ y, heatKernel 0 r y * G y j k) + M j k := fun j k =>
    integral_heatKernel_mul_eq_of_ae_eq_translate (f := fun x => F x j k)
      (g := fun x => G x j k) hr (hG j k) (hFG.mono fun x hx => hx j k)
  simp only [hI]
  refine (setAverage_ball_add (add_zero v) r (fun x => frobeniusNorm (F x -
    Matrix.of fun j k => (∫ y, heatKernel 0 r y * G y j k) + M j k) ^ 2)).symm.trans ?_
  refine average_congr (ae_restrict_of_ae ?_)
  filter_upwards [hFG] with x hx
  refine congrArg (fun A : Mat d => frobeniusNorm A ^ 2) ?_
  ext j k
  simp only [Matrix.sub_apply, Matrix.of_apply, hx j k, add_comm v x]
  ring

/-! ## Measurability of the random variables -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The random variable of (4.6) at the centre `x` is measurable. -/
theorem measurable_ballOscillation {f : Ω → Vec d → ℝ}
    (hf : Measurable (fun p : Ω × Vec d => f p.1 p.2)) (x : Vec d) (r : ℝ) :
    Measurable (fun a => Real.sqrt (⨍ z in ball x r,
      (f a z - ∫ y, heatKernel x r y * f a y) ^ 2)) := by
  have hF : Measurable (fun p : Ω × Vec d =>
      (f p.1 p.2 - ∫ y, heatKernel x r y * f p.1 y) ^ 2) :=
    (hf.sub ((measurable_integral_heatKernel_mul (F := f) hf (X := fun _ => x) measurable_const
      (ρ := fun _ => r) measurable_const).comp measurable_fst)).pow_const 2
  have hm := (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)).restrict (ball x r))).measurable
  simp_rw [setAverage_eq, smul_eq_mul]
  exact (measurable_const.mul hm).sqrt

/-- The Frobenius norm is continuous. -/
theorem continuous_frobeniusNorm : Continuous (fun M : Mat d => frobeniusNorm M) := by
  have hent : ∀ i j : Fin d, Continuous (fun M : Mat d => M i j) := fun i j => by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  show Continuous (fun M : Mat d => Real.sqrt (∑ i, ∑ j, M i j * M i j))
  exact (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hent i j).mul (hent i j)).sqrt

/-- A matrix-valued map with measurable entries is measurable (`Mat d` carries the Borel
structure). -/
theorem measurable_mat_of_entries {f : Ω → Mat d} (h : ∀ i j, Measurable fun x => f x i j) :
    Measurable f := by
  have hp : @Measurable Ω (Fin d → Fin d → ℝ) _ MeasurableSpace.pi f :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => h i j
  rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq] at hp
  exact hp

/-- The entries of a jointly measurable matrix family are jointly measurable. -/
theorem measurable_entry_of_measurable {F : Ω → Vec d → Mat d}
    (hF : Measurable (fun p : Ω × Vec d => F p.1 p.2)) (j k : Fin d) :
    Measurable (fun p : Ω × Vec d => F p.1 p.2 j k) := by
  have hent : Continuous (fun M : Mat d => M j k) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M j k)
    exact (continuous_apply k).comp (continuous_apply j)
  exact hent.measurable.comp hF

/-- The random variable of (6.15) at the centre `x` is measurable. -/
theorem measurable_ballFrobeniusOscillation {F : Ω → Vec d → Mat d}
    (hF : Measurable (fun p : Ω × Vec d => F p.1 p.2)) (x : Vec d) (r : ℝ) :
    Measurable (fun a => Real.sqrt (⨍ z in ball x r, frobeniusNorm (F a z -
      Matrix.of fun j k => ∫ y, heatKernel x r y * F a y j k) ^ 2)) := by
  have hc : Continuous (fun M : Mat d => frobeniusNorm M ^ 2) :=
    continuous_frobeniusNorm.pow 2
  have hG : Measurable (fun p : Ω × Vec d => frobeniusNorm (F p.1 p.2 -
      Matrix.of fun j k => ∫ y, heatKernel x r y * F p.1 y j k) ^ 2) :=
    hc.measurable.comp (measurable_mat_of_entries fun j k =>
      (measurable_entry_of_measurable hF j k).sub
        ((measurable_integral_heatKernel_mul (F := fun a z => F a z j k)
          (measurable_entry_of_measurable hF j k) (X := fun _ => x) measurable_const
          (ρ := fun _ => r) measurable_const).comp measurable_fst))
  have hm := (hG.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)).restrict (ball x r))).measurable
  simp_rw [setAverage_eq, smul_eq_mul]
  exact (measurable_const.mul hm).sqrt

/-- The random variable of (4.7) is measurable. -/
theorem measurable_abs_heatAverage_sub {f : Ω → Vec d → ℝ}
    (hf : Measurable (fun p : Ω × Vec d => f p.1 p.2)) (x y : Vec d) (r R : ℝ) :
    Measurable (fun a => |(∫ z, heatKernel x r z * f a z) - ∫ z, heatKernel y R z * f a z|) :=
  ((measurable_integral_heatKernel_mul (F := f) hf (X := fun _ => x) measurable_const
    (ρ := fun _ => r) measurable_const).sub (measurable_integral_heatKernel_mul (F := f) hf
      (X := fun _ => y) measurable_const (ρ := fun _ => R) measurable_const)).abs

/-- The random variable of (6.16) is measurable. -/
theorem measurable_frobeniusNorm_heatAverage_sub {F : Ω → Vec d → Mat d}
    (hF : Measurable (fun p : Ω × Vec d => F p.1 p.2)) (x y : Vec d) (r R : ℝ) :
    Measurable (fun a => frobeniusNorm (Matrix.of fun j k =>
      (∫ z, heatKernel x r z * F a z j k) - ∫ z, heatKernel y R z * F a z j k)) := by
  refine continuous_frobeniusNorm.measurable.comp (measurable_mat_of_entries fun j k => ?_)
  exact (measurable_integral_heatKernel_mul (F := fun a z => F a z j k)
    (measurable_entry_of_measurable hF j k) (X := fun _ => x) measurable_const
    (ρ := fun _ => r) measurable_const).sub
    (measurable_integral_heatKernel_mul (F := fun a z => F a z j k)
      (measurable_entry_of_measurable hF j k) (X := fun _ => y) measurable_const
      (ρ := fun _ => R) measurable_const)

end Measurability

/-! ## The transport from the centre `0` to a lattice centre -/

/-- **(4.6) at a lattice centre, by stationarity.** The fill of the module docstring: a bound
`O_s(θ)` of the oscillation of `φ_e` on `B_r` around `(φ_e ∗ Φ_r)(0)` gives the same bound on
`B_r(n)` around `(φ_e ∗ Φ_r)(n)`, for every `n ∈ ℤ^d`. -/
theorem osBound_corrector_ballOscillation_latticeShift (hd : 0 < d)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) {e : Vec d} (φ : Corrector P e)
    (hφm : Measurable (fun p : CoefficientField d Λ × Vec d => φ.potential p.1 p.2))
    {r s θ : ℝ} (hr : 0 < r)
    (hint : ∀ᵐ a ∂P, Integrable (fun y => heatKernel 0 r y * φ.potential a y))
    (hO : AEOsBound P (fun a => Real.sqrt (⨍ x in ball (0 : Vec d) r,
      (φ.potential a x - ∫ y, heatKernel 0 r y * φ.potential a y) ^ 2)) s θ)
    (n : LatticeIndex d) :
    OsBound P (fun a => Real.sqrt (⨍ x in ball (latticeShift n) r,
      (φ.potential a x - ∫ y, heatKernel (latticeShift n) r y * φ.potential a y) ^ 2)) s θ := by
  have hT : MeasurePreserving (translate (latticeShift n)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 n⟩
  have h0 := (hO.osBound_of_measurable
    (measurable_ballOscillation hφm 0 r)).comp_measurePreserving hT
  refine h0.of_le_ae (measurable_ballOscillation hφm _ r) ?_
  filter_upwards [CorrectorRepresentation.corrector_ae_exists_potential_translate hd hP φ n,
    hT.quasiMeasurePreserving.ae hint] with a hκ ha
  obtain ⟨κ, hκ⟩ := hκ
  exact (congrArg Real.sqrt (ballOscillation_eq_of_ae_eq_translate hr ha hκ)).le

/-- **(6.15) at a lattice centre, by stationarity.** The fill of the module docstring, through
`FluxCorrector.ae_potential_add_latticeShift`. -/
theorem osBound_fluxCorrector_ballOscillation_latticeShift (hd : 1 ≤ d)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) {e : Vec d} {φ : Corrector P e}
    (S : FluxCorrector φ) {r s θ : ℝ} (hr : 0 < r)
    (hint : ∀ᵐ a ∂P, ∀ j k : Fin d, Integrable (fun y => heatKernel 0 r y * S.potential a y j k))
    (hO : OsBound P (fun a => Real.sqrt (⨍ x in ball (0 : Vec d) r, frobeniusNorm (S.potential a x -
      Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2)) s θ)
    (n : LatticeIndex d) :
    OsBound P (fun a => Real.sqrt (⨍ x in ball (latticeShift n) r, frobeniusNorm (S.potential a x -
      Matrix.of fun j k => ∫ y, heatKernel (latticeShift n) r y * S.potential a y j k) ^ 2))
      s θ := by
  have hT : MeasurePreserving (translate (latticeShift n)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 n⟩
  refine (hO.comp_measurePreserving hT).of_le_ae
    (measurable_ballFrobeniusOscillation S.measurable_potential _ r) ?_
  filter_upwards [S.ae_potential_add_latticeShift hd hP,
    hT.quasiMeasurePreserving.ae hint] with a hsh ha
  have hFG : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j k,
      S.potential (translate (latticeShift n) a) x j k = S.potential a (x + latticeShift n) j k -
        (Matrix.of fun i l => S.latticePotentialOffset n i l a : Mat d) j k := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    filter_upwards [hsh n j k] with x hx
    rw [Matrix.of_apply, hx]
    ring
  exact (congrArg Real.sqrt (ballFrobeniusOscillation_eq_of_ae_eq_translate hr ha hFG)).le

/-- **Theorem 4.1, (4.6), at every lattice centre** (`d = 2`): for homogenization data with
jointly measurable potentials, `‖φ_e − (φ_e ∗ Φ_r)(n)‖_{L̲²(B_r(n))} ≤ O_s(C log^{1/2} r)` for
`e ∈ B₁`, `r ≥ 2` and every `n ∈ ℤ²`. From `theorem_4_1_oscillation_ball` and the transport
`osBound_corrector_ballOscillation_latticeShift` (the fill of the module docstring). -/
theorem theorem_4_1_oscillation_ball_latticeShift (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, HasContinuousPotentials S → ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ r : ℝ, 2 ≤ r → ∀ n : LatticeIndex 2,
          OsBound P (fun a => Real.sqrt (⨍ x in ball (latticeShift n) r,
            ((S.corrector e).potential a x -
              ∫ y, heatKernel (latticeShift n) r y * (S.corrector e).potential a y) ^ 2))
            s (C * Real.sqrt (Real.log r)) := by
  obtain ⟨C, hC, h⟩ := theorem_4_1_oscillation_ball hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S hS e he r hr n => ?_⟩
  obtain ⟨hint, hO⟩ := h P hP S e he r hr
  exact osBound_corrector_ballOscillation_latticeShift two_pos hP (S.corrector e) (hS e).1
    (by linarith) hint hO n

/-- **Proposition 6.2, (6.15) (erratum form), at every lattice centre** (`d = 2`): for `|e| = 1`,
`r ≥ 1` and every `n ∈ ℤ²`, `‖S_e − (S_e ∗ Φ_r)(n)‖_{L̲²(B_r(n))} ≤ O_s(C log^{1/2}(1 + r))`.
From `proposition_6_2_planar_oscillation` and the transport
`osBound_fluxCorrector_ballOscillation_latticeShift` (the fill of the module docstring). -/
theorem proposition_6_2_planar_oscillation_latticeShift (K s : ℝ) (hK : 1 ≤ K) (hs : 0 < s)
    (hs₂ : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 K), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ) (r : ℝ),
        1 ≤ r → ∀ n : LatticeIndex 2,
          OsBound P (fun a => Real.sqrt (⨍ x in ball (latticeShift n) r,
            frobeniusNorm (S.potential a x -
              Matrix.of fun j k => ∫ y, heatKernel (latticeShift n) r y * S.potential a y j k) ^ 2))
            s (C * Real.sqrt (Real.log (1 + r))) := by
  obtain ⟨C, hC, h⟩ := proposition_6_2_planar_oscillation K s hK hs hs₂
  refine ⟨C, hC, fun P hP e he φ S r hr n => ?_⟩
  obtain ⟨hint, hO⟩ := h P hP e he φ S r hr
  exact osBound_fluxCorrector_ballOscillation_latticeShift one_le_two hP S (by linarith)
    (hint.mono fun _ ha => ha.1) hO n

/-! ## The logarithm at the scale `1/ε` -/

/-- `log(A/ε) ≤ (1 + log A / log 2)|log ε|` for `A ≥ 1` and `0 < ε ≤ 1/2`: the factor
`log^{1/2}(2 + (1/ε + |n|)/r)` of (4.7) and (6.16), with `|n| ≤ C/ε`, is at most
`C' |log ε|^{1/2}`. -/
theorem log_div_le_mul_abs_log {A ε : ℝ} (hA : 1 ≤ A) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    Real.log (A / ε) ≤ (1 + Real.log A / Real.log 2) * |Real.log ε| := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogε : Real.log ε ≤ -Real.log 2 := by
    have := Real.log_le_log hε0 hε
    rwa [one_div, Real.log_inv] at this
  have habs : |Real.log ε| = -Real.log ε := abs_of_neg (by linarith)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  rw [Real.log_div (zero_lt_one.trans_le hA).ne' hε0.ne', habs, add_mul, one_mul]
  have h : Real.log A ≤ Real.log A / Real.log 2 * -Real.log ε := by
    calc Real.log A = Real.log A / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hl2.ne').symm
      _ ≤ Real.log A / Real.log 2 * -Real.log ε :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hlA hl2.le)
  linarith

/-- The square-root form of `log_div_le_mul_abs_log`: for `0 < B ≤ A/ε`, `A ≥ 1` and
`0 < ε ≤ 1/2`, `log^{1/2} B ≤ (1 + log A / log 2)^{1/2} |log ε|^{1/2}`. -/
theorem sqrt_log_le_mul_sqrt_abs_log {A B ε : ℝ} (hA : 1 ≤ A) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hB : 0 < B) (hBA : B ≤ A / ε) :
    Real.sqrt (Real.log B) ≤
      Real.sqrt (1 + Real.log A / Real.log 2) * Real.sqrt |Real.log ε| := by
  rw [← Real.sqrt_mul (x := 1 + Real.log A / Real.log 2)
    (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hA) (Real.log_pos one_lt_two).le))]
  exact Real.sqrt_le_sqrt ((Real.log_le_log hB hBA).trans (log_div_le_mul_abs_log hA hε0 hε))


/-! ## Part 2: the planar corrector fields -/

/-- **Integrability of a heat average at a smaller scale**: `Φ_{x,r} ≤ (R/r)^d Φ_{x,R}` for
`r ≤ R`. -/
theorem integrable_heatKernel_mul_of_le {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (x : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (h : Integrable (fun y => heatKernel x R y * f y)) :
    Integrable (fun y => heatKernel x r y * f y) := by
  refine (h.norm.const_mul ((R / r) ^ d)).mono'
    ((measurable_heatKernel_right x r).aestronglyMeasurable.mul hf)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg x r y),
    abs_of_nonneg (heatKernel_nonneg x R y), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_mul x hr hrR y) (abs_nonneg _)

/-- A heat average of `c f` is `c` times the heat average of `f`. -/
theorem integral_heatKernel_mul_const_mul (x : Vec d) (r c : ℝ) (f : Vec d → ℝ) :
    ∫ z, heatKernel x r z * (c * f z) = c * ∫ z, heatKernel x r z * f z := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)

/-- The ball oscillation of (4.6) of `c f` is `|c|` times that of `f`. -/
theorem ballOscillation_const_mul (x : Vec d) (r c : ℝ) (f : Vec d → ℝ) :
    Real.sqrt (⨍ z in ball x r, (c * f z - ∫ y, heatKernel x r y * (c * f y)) ^ 2) =
      |c| * Real.sqrt (⨍ z in ball x r, (f z - ∫ y, heatKernel x r y * f y) ^ 2) := by
  have h : ∀ z, (c * f z - ∫ y, heatKernel x r y * (c * f y)) ^ 2 =
      c ^ 2 * (f z - ∫ y, heatKernel x r y * f y) ^ 2 := fun z => by
    rw [integral_heatKernel_mul_const_mul]; ring
  simp_rw [h]
  rw [average, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

/-- **The corrector fields of `d = 2`** (card R1'b), indexed by the coordinate slopes `e_k`:
correctors `φ k`, gradients `Dφ k`, skew flux correctors `S k`, gradients `DS k` of their
entries. The potentials are jointly measurable but not stationary; the gradient `Dφ k` is
`ℤ²`-stationary. Almost surely the linear combinations form `CorrectorData a ā` (as in
`StationaryCorrectorFields`). The bounds, at the exponent `s` (`2 + δ` for (3.87)):
* (3.87) on the unit cell for `∇φ_{e_k}` (AKM (3.87));
* (4.6) at `r = 2` and (6.15) at `r = 2` at every lattice centre `n` (AKM 8281-8284,
  15600-15606; printed at the centre `0`, used at `n` through the stationarity of the gradients:
  the fill of the module docstring);
* (4.7) for `φ_{e_k}` and (6.16) for `S_{e_k}`, in the printed ranges (AKM 8285-8292,
  15607-15609);
* one event on which the potentials are locally square integrable and every heat average at a
  lattice centre and a scale `r ≥ 1` exists. -/
structure PlanarCorrectorFields (P : Measure (CoefficientField 2 Λ)) (δ s C : ℝ) where
  /-- The correctors `φ_{e_k}`. -/
  φ : Fin 2 → CoefficientField 2 Λ → Vec 2 → ℝ
  /-- Their gradients `∇φ_{e_k}`. -/
  Dφ : Fin 2 → CoefficientField 2 Λ → Vec 2 → Vec 2
  /-- The skew-symmetric flux correctors `S_{e_k}`. -/
  S : Fin 2 → CoefficientField 2 Λ → Vec 2 → Mat 2
  /-- The gradients of the entries of `S_{e_k}`. -/
  DS : Fin 2 → CoefficientField 2 Λ → Fin 2 → Fin 2 → Vec 2 → Vec 2
  measurable_φ : ∀ k, Measurable (fun p : CoefficientField 2 Λ × Vec 2 => φ k p.1 p.2)
  measurable_S : ∀ k, Measurable (fun p : CoefficientField 2 Λ × Vec 2 => S k p.1 p.2)
  stationary_Dφ : ∀ k, IsStationaryRandomField P (Dφ k)
  ae_correctorData : ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P),
    (∀ e x, D.φ e x = ∑ k, e k * φ k a x) ∧ (∀ e x, D.Dφ e x = ∑ k, e k • Dφ k a x) ∧
      (∀ e x, D.S e x = ∑ k, e k • S k a x) ∧
      ∀ e i j x, D.DS e i j x = ∑ k, e k • DS k a i j x
  ae_memLp_ball : ∀ᵐ a ∂P, ∀ (k : Fin 2) (R : ℝ), 0 < R →
    MemLp (φ k a) 2 (volume.restrict (ball 0 R)) ∧
      ∀ i j, MemLp (fun x => S k a x i j) 2 (volume.restrict (ball 0 R))
  integrableOn_Dφ : ∀ k, ∀ᵐ a ∂P, IntegrableOn (fun x => euclideanSq (Dφ k a x)) (unitCell 2)
  osBound_Dφ : ∀ k,
    OsBound P (fun a => Real.sqrt (∫ x in unitCell 2, euclideanSq (Dφ k a x))) (2 + δ) C
  ae_integrable_heat : ∀ᵐ a ∂P, ∀ (k : Fin 2) (n : LatticeIndex 2) (r : ℝ), 1 ≤ r →
    Integrable (fun y => heatKernel (latticeShift n) r y * φ k a y) ∧
      ∀ i j, Integrable (fun y => heatKernel (latticeShift n) r y * S k a y i j)
  osBound_φ_ball : ∀ (k : Fin 2) (n : LatticeIndex 2),
    OsBound P (fun a => Real.sqrt (⨍ x in ball (latticeShift n) 2,
      (φ k a x - ∫ y, heatKernel (latticeShift n) 2 y * φ k a y) ^ 2 ∂volume)) s C
  osBound_S_ball : ∀ (k : Fin 2) (n : LatticeIndex 2),
    OsBound P (fun a => Real.sqrt (⨍ x in ball (latticeShift n) 2, frobeniusNorm (S k a x -
      Matrix.of fun i j => ∫ y, heatKernel (latticeShift n) 2 y * S k a y i j) ^ 2 ∂volume)) s C
  osBound_φ_heat : ∀ (k : Fin 2) (r R : ℝ), 2 ≤ r → r ≤ R → ∀ x y : Vec 2,
    OsBound P (fun a => |(∫ z, heatKernel x r z * φ k a z) - ∫ z, heatKernel y R z * φ k a z|)
      s (C * Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r)))
  osBound_S_heat : ∀ (k : Fin 2) (r R : ℝ), 1 ≤ r → r < R / Real.sqrt 2 → ∀ x y : Vec 2,
    OsBound P (fun a => frobeniusNorm (Matrix.of fun i j =>
        (∫ z, heatKernel x r z * S k a z i j) - ∫ z, heatKernel y R z * S k a z i j))
      s (C * Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r)))

/-- **The planar corrector fields for `Λ > 1`** (AKM 8281-8292, 15600-15609, (3.87)):
`φ_{e_k}` is twice the jointly measurable potential (`exists_continuousPotentials`) of the
linearized data at `e_k / 2`, `S_{e_k}` the skew part of a flux corrector of the coordinate
corrector; (3.87) on the unit cell, (4.6) and (6.15) at the lattice centres (card R1'a), (4.7)
and (6.16) from the inputs. -/
theorem exists_planarCorrectorFields_of_one_lt (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        Nonempty (PlanarCorrectorFields P δ s C) := by
  classical
  obtain ⟨δ, C₃, hδ, hC₃, h387⟩ := exists_corrector_grad_lattice_cell_tail 2 le_rfl Λ hΛ
  refine ⟨δ, hδ, fun s hs0 hs2 => ?_⟩
  obtain ⟨C₁, hC₁, h46⟩ := theorem_4_1_oscillation_ball_latticeShift hΛ hs0 hs2
  obtain ⟨C₂, hC₂, h615⟩ := proposition_6_2_planar_oscillation_latticeShift Λ s hΛ.le hs0 hs2
  obtain ⟨C₄, hC₄, h47'⟩ := h47 Λ s hΛ.le hs0 hs2
  obtain ⟨C₅, hC₅, h616'⟩ := h616 Λ s hΛ.le hs0 hs2
  set A : ℝ := C₁ * Real.sqrt (Real.log 2)
  set B : ℝ := C₂ * Real.sqrt (Real.log (1 + 2))
  have hA : 0 ≤ A := mul_nonneg hC₁.le (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hC₂.le (Real.sqrt_nonneg _)
  refine ⟨C₃ + 2 * A + B + 2 * C₄ + C₅, by linarith, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨H⟩ := homogenizationDataExists 2 le_rfl Λ hΛ P hP
  have hH : H.homogenized = homogenizedMatrix P :=
    H.homogenized_eq_homogenizedMatrix hP (by linarith)
  obtain ⟨H', hH', -, hgrad⟩ := exists_continuousPotentials le_rfl hΛ.le H.linearize
  have hunit (i : Fin 2) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  have hhalf (i : Fin 2) : euclideanNorm ((1 / 2 : ℝ) • unitVector i) < 1 := by
    have hsq : euclideanSq ((1 / 2 : ℝ) • unitVector i) = (1 / 2) ^ 2 := by
      simp only [euclideanSq, dot, unitVector, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      norm_num
    rw [euclideanNorm, hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  -- `ψ k` is the potential of `H'` at `e_k / 2`; `φ_{e_k} = 2 ψ k`.
  set ψ : Fin 2 → CoefficientField 2 Λ → Vec 2 → ℝ :=
    fun k => (H'.corrector ((1 / 2 : ℝ) • unitVector k)).potential with hψdef
  have hψm (k : Fin 2) : Measurable (fun p : CoefficientField 2 Λ × Vec 2 => ψ k p.1 p.2) :=
    (hH' _).1
  have hφm (k : Fin 2) :
      Measurable (fun p : CoefficientField 2 Λ × Vec 2 => 2 * ψ k p.1 p.2) :=
    (hψm k).const_mul 2
  obtain ⟨T⟩ : Nonempty (∀ i : Fin 2, FluxCorrector (H.corrector (unitVector i))) :=
    ⟨fun i => Classical.choice
      (nonempty_fluxCorrector le_rfl hΛ hP (hunit i) (H.corrector (unitVector i)))⟩
  obtain ⟨W, -, hWos, hWcell⟩ := h387 P hP
  have hφw : ∀ᵐ a ∂P, ∀ k : Fin 2, HasWeakGradient Set.univ (fun x => 2 * ψ k a x)
      ((H.corrector (unitVector k)).grad a) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [(H'.corrector ((1 / 2 : ℝ) • unitVector k)).weak_gradient] with a ha
    rw [(hgrad _).1, linearize_grad_half_unitVector_rcd] at ha
    convert ha.const_mul 2 using 1
    funext x
    simp only [smul_smul]
    norm_num
  have hdiv : ∀ᵐ a ∂P, ∀ i j : Fin 2,
      HasWeakDivergence Set.univ (fun x k => (T i).skew.potential a x j k)
        (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
          (H.homogenized.mulVec (unitVector i)) j) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(T i).ae_hasWeakDivergence_homogenized_all_slopes le_rfl hΛ hP H,
      (T i).ae_add_transpose_eq_const] with a ha hsym j
    exact hasWeakDivergence_skew_row (σ := fun x => (T i).potential a x)
      (f := fun j x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j) ha hsym j
  have hgradm : ∀ i : Fin 2, Measurable (fun p : CoefficientField 2 Λ × Vec 2 =>
      euclideanSq ((H.corrector (unitVector i)).grad p.1 p.2)) :=
    fun i => continuous_euclideanSq.measurable.comp (H.corrector (unitVector i)).measurable_grad
  have hmem : ∀ᵐ a ∂P, ∀ (k : Fin 2) (R : ℝ), 0 < R →
      MemLp (fun x => 2 * ψ k a x) 2 (volume.restrict (ball 0 R)) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [(H'.corrector ((1 / 2 : ℝ) • unitVector k)).locally_square_integrable]
      with a ha R hR
    exact (ha R hR).1.const_mul 2
  -- The heat averages at the lattice centres, from the first conjuncts of (4.7) and (6.16).
  have hI47 : ∀ᵐ a ∂P, ∀ (k : Fin 2) (n : LatticeIndex 2) (N : ℕ),
      Integrable (fun y => heatKernel (latticeShift n) ((N : ℝ) + 2) y * ψ k a y) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => ae_all_iff.mpr fun N => ?_
    have hN : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [N.cast_nonneg (α := ℝ)]
    exact (h47' P hP H' _ (hhalf k) _ _ hN le_rfl (latticeShift n) (latticeShift n)).1.mono
      fun a ha => ha.1
  have hI616 : ∀ᵐ a ∂P, ∀ (k : Fin 2) (n : LatticeIndex 2) (N : ℕ) (i j : Fin 2),
      Integrable (fun y => heatKernel (latticeShift n) ((N : ℝ) + 1) y *
        (T k).skew.potential a y i j) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => ae_all_iff.mpr fun N => ?_
    have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [N.cast_nonneg (α := ℝ)]
    have hs2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' two_pos]; norm_num
    have hlt : (N : ℝ) + 1 < 2 * ((N : ℝ) + 1) / Real.sqrt 2 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
      nlinarith
    exact (h616' P hP _ (hunit k) _ (T k).skew _ _ hN hlt (latticeShift n)
      (latticeShift n)).1.mono fun a ha i j => (ha i j).1
  refine ⟨{
    φ := fun k a x => 2 * ψ k a x
    Dφ := fun k => (H.corrector (unitVector k)).grad
    S := fun k => (T k).skew.potential
    DS := fun k => (T k).skew.grad
    measurable_φ := hφm
    measurable_S := fun k => (T k).skew.measurable_potential
    stationary_Dφ := fun k =>
      ⟨(H.corrector (unitVector k)).measurable_grad, (H.corrector (unitVector k)).stationary⟩
    ae_correctorData := ?_
    ae_memLp_ball := by
      filter_upwards [hmem, ae_all_iff.mpr fun k => (T k).skew.locally_square_integrable]
        with a h1 h2 k R hR
      exact ⟨h1 k R hR, fun i j => (h2 k R hR i j).1⟩
    integrableOn_Dφ := fun k => by
      filter_upwards [hWcell (unitVector k) (hunit k) (H.corrector (unitVector k))] with a ha
      simpa only [latticeCell_one_zero_eq_unitCell] using (ha 0).1
    osBound_Dφ := fun k => by
      have hW0 := hWos 0
      simp only [translate_latticeShift_zero] at hW0
      refine (hW0.of_le_ae (measurable_sqrt_setIntegral_of_measurable
        (g := fun a x => euclideanSq ((H.corrector (unitVector k)).grad a x)) (hgradm k)
        (unitCell 2)) ?_).mono_scale (by linarith)
      filter_upwards [hWcell (unitVector k) (hunit k) (H.corrector (unitVector k))] with a ha
      simpa only [latticeCell_one_zero_eq_unitCell, translate_latticeShift_zero] using (ha 0).2
    ae_integrable_heat := by
      filter_upwards [hI47, hI616] with a h1 h2 k n r hr
      have hr0 : 0 < r := by linarith
      have hrN : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
      refine ⟨integrable_heatKernel_mul_of_le
        (((hφm k).comp measurable_prodMk_left).aestronglyMeasurable) _ hr0
        (by linarith : r ≤ (⌈r⌉₊ : ℝ) + 2)
        (((h1 k n ⌈r⌉₊).const_mul 2).congr
          (Eventually.of_forall fun y => mul_left_comm _ _ _)), fun i j => ?_⟩
      exact integrable_heatKernel_mul_of_le
        (((measurable_entry_of_measurable (T k).skew.measurable_potential i j).comp
          measurable_prodMk_left).aestronglyMeasurable) _ hr0
        (by linarith : r ≤ (⌈r⌉₊ : ℝ) + 1) (h2 k n ⌈r⌉₊ i j)
    osBound_φ_ball := fun k n => by
      refine (((h46 P hP H' hH' _ (hhalf k) 2 le_rfl n).const_mul two_pos).mono_scale
        (by linarith)).of_le (measurable_ballOscillation (f := fun a x => 2 * ψ k a x)
          (hφm k) _ 2) fun a => le_of_eq ?_
      rw [ballOscillation_const_mul, abs_two]
    osBound_S_ball := fun k n =>
      (h615 P hP _ (hunit k) _ (T k).skew 2 one_le_two n).mono_scale (by linarith)
    osBound_φ_heat := fun k r R hr hrR x y => by
      refine (((h47' P hP H' _ (hhalf k) r R hr hrR x y).2.osBound_of_measurable
        (measurable_abs_heatAverage_sub (hψm k) x y r R)).const_mul two_pos).mono_scale
        (θ' := (C₃ + 2 * A + B + 2 * C₄ + C₅) *
          Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r))) ?_ |>.of_le
        (measurable_abs_heatAverage_sub (f := fun a x => 2 * ψ k a x) (hφm k) x y r R)
        fun a => le_of_eq ?_
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      · rw [integral_heatKernel_mul_const_mul, integral_heatKernel_mul_const_mul, ← mul_sub,
          abs_mul, abs_two]
    osBound_S_heat := fun k r R hr hrR x y =>
      ((h616' P hP _ (hunit k) _ (T k).skew r R hr hrR x y).2.osBound_of_measurable
        (measurable_frobeniusNorm_heatAverage_sub (T k).skew.measurable_potential x y r R))
        |>.mono_scale
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) }⟩
  -- Lemma 6.1 almost surely, as in `Bridge.lean` and `RandomCorrectorData.lean`.
  rw [← hH]
  filter_upwards [H.linearize_weak_data, H.ae_linearizedFluxCorrector fun i => (T i).skew,
    hdiv, hφw, hmem] with a hlin hfl hdv hw hm
  refine ⟨{
    φ := fun e x => ∑ k, e k * (2 * ψ k a x)
    Dφ := fun e => (H.linearize.corrector e).grad a
    S := fun e => (H.linearizedFluxCorrector (fun i => (T i).skew) e).potential a
    DS := fun e i j => (H.linearizedFluxCorrector (fun i => (T i).skew) e).grad a i j
    corrector_h1 := fun e _ => ⟨fun R hR => ⟨memLp_finsetSum Finset.univ fun k _ =>
        (hm k R hR).const_mul (e k), ((hlin e).2.1 R hR).2⟩, by
      exact (HasWeakGradient.finsetSum Finset.univ (fun k => e k) fun k _ => hw k :)⟩
    corrector_divergence := fun e _ => (hlin e).2.2
    flux_h1 := fun e _ i j => ⟨fun R hR => (hfl e).2.1 R hR i j, (hfl e).1 i j⟩
    flux_skew := fun e _ x i j =>
      linearizedFluxCorrector_potential_swap_rcd H (fun i => (T i).skew)
        (fun i a x j k => (T i).skew_potential_apply_swap a x j k) e a x i j
    flux_divergence := fun e _ j =>
      hasWeakDivergence_linearizedFluxCorrector_row_rcd H (fun i => (T i).skew) a hdv e j },
    fun e x => rfl, fun e x => HomogenizationData.linearize_grad H e a x,
    fun e x => rfl, fun e i j x => rfl⟩

/-- The factor `log^{1/2}(2 + (R + |x − y|)/r)` of (4.7) and (6.16) is positive for `0 < r`,
`0 ≤ R`. -/
theorem sqrt_log_two_add_pos {x y : Vec d} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    0 < Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r)) := by
  have h : 0 ≤ (R + euclideanNorm (x - y)) / r :=
    div_nonneg (add_nonneg hR (Real.sqrt_nonneg _)) hr.le
  exact Real.sqrt_pos.mpr (Real.log_pos (by linarith))

/-- **The planar corrector fields at `Λ = 1`**: the field is the identity, `ā = 1`, and the zero
fields satisfy every requirement. -/
theorem planarCorrectorFields_of_unit {P : Measure (CoefficientField 2 1)}
    (hP : LawHypotheses P) {δ s C : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hC : 0 < C) :
    Nonempty (PlanarCorrectorFields P δ s C) := by
  have : IsProbabilityMeasure P := hP.1
  have h0 : ∀ {s' θ : ℝ}, 0 < s' → 0 < θ → OsBound P (fun _ => (0 : ℝ)) s' θ :=
    fun hs' hθ => osBound_zero hs' hθ
  refine ⟨{
    φ := fun _ _ _ => 0
    Dφ := fun _ _ _ => 0
    S := fun _ _ _ => 0
    DS := fun _ _ _ _ _ => 0
    measurable_φ := fun _ => measurable_const
    measurable_S := fun _ => measurable_const
    stationary_Dφ := fun _ => ⟨measurable_const, fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl⟩
    ae_correctorData := Eventually.of_forall fun a => ?_
    ae_memLp_ball := Eventually.of_forall fun _ _ _ _ => ⟨MemLp.zero, fun _ _ => MemLp.zero⟩
    integrableOn_Dφ := fun _ => Eventually.of_forall fun _ => by simp [euclideanSq, dot]
    osBound_Dφ := fun _ => by simpa [euclideanSq, dot] using h0 (by linarith) hC
    ae_integrable_heat := Eventually.of_forall fun _ _ _ _ _ => by simp
    osBound_φ_ball := fun _ _ => by simpa using h0 hs hC
    osBound_S_ball := fun _ _ => by simpa [frobeniusNorm, frobeniusSq] using h0 hs hC
    osBound_φ_heat := fun _ r R hr hrR x y => by
      simpa using h0 hs (mul_pos hC (sqrt_log_two_add_pos (x := x) (y := y) (by linarith)
        (by linarith)))
    osBound_S_heat := fun _ r R hr hrR x y => by
      have hR : 0 ≤ R := by
        exact ((div_pos_iff_of_pos_right (Real.sqrt_pos.mpr two_pos)).mp
          ((by linarith : (0 : ℝ) < r).trans hrR)).le
      simpa [frobeniusNorm, frobeniusSq] using
        h0 hs (mul_pos hC (sqrt_log_two_add_pos (x := x) (y := y) (by linarith) hR)) }⟩
  rw [homogenizedMatrix_eq_one_rcd hP]
  exact ⟨{
    φ := fun _ _ => 0
    Dφ := fun _ _ => 0
    S := fun _ _ => 0
    DS := fun _ _ _ _ => 0
    corrector_h1 := fun _ _ => ⟨fun _ _ => ⟨MemLp.zero, MemLp.zero⟩, hasWeakGradient_const 0⟩
    corrector_divergence := fun e _ =>
      (hasWeakDivergence_const e).congr_ae (Eventually.of_forall fun x => by
        simp [a.eq_one_of_unit_ellipticity x]) (ae_eq_refl _)
    flux_h1 := fun _ _ _ _ => ⟨fun _ _ => ⟨MemLp.zero, MemLp.zero⟩, hasWeakGradient_const 0⟩
    flux_skew := fun _ _ _ _ _ => by simp
    flux_divergence := fun e _ j =>
      (hasWeakDivergence_const (0 : Vec 2)).congr_ae (Eventually.of_forall fun x => by
        funext k; simp) (Eventually.of_forall fun x => by
          simp [a.eq_one_of_unit_ellipticity x]) },
    fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ _ => by simp⟩

/-- **Card R1'b**: from (4.7) with `log^{1/2}` and (6.16), for `Λ ≥ 1` there is `δ(Λ) > 0`
(from (3.87)) and, for `s ∈ (0, 2)`, `C(s, Λ)` such that every law satisfying (0.10)-(0.11) has
planar corrector fields. -/
theorem exists_planarCorrectorFields (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        Nonempty (PlanarCorrectorFields P δ s C) := by
  rcases hΛ.eq_or_lt with rfl | hlt
  · exact ⟨1, one_pos, fun s hs _ => ⟨1, one_pos, fun P hP =>
      planarCorrectorFields_of_unit hP one_pos hs one_pos⟩⟩
  · exact exists_planarCorrectorFields_of_one_lt h47 h616 hlt

end QSH
