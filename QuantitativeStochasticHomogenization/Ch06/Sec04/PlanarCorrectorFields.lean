import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorPotentialTranslate
import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectors
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62PlanarOscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPotentialTranslation

/-!
# Section 6.4, `d = 2`: the corrector bounds at the lattice centres (part 1)

Armstrong–Kuusi–Mourrat, Remark 6.5, (6.25) in `d = 2` ("By Theorem 4.1, Proposition 6.2 and
Lemma A.4", AKM 15718-15726). The per-cube bound behind (6.25) at the cube `εn + 2ε□₀` uses (4.6)
and (6.15) at the lattice centre `n` (AKM 8281-8284, 15600-15609); the print states them at the
centre `0` only.

Filled gap (FILL CHECK fc-rd2asm; the mark is on the per-cube bound of (6.25) at `d = 2`):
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

/-- **(4.6) at a lattice centre, by stationarity.** Filled gap (see the module docstring): a bound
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

/-- **(6.15) at a lattice centre, by stationarity.** Filled gap (see the module docstring), through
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
`osBound_corrector_ballOscillation_latticeShift` (filled gap). -/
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
`osBound_fluxCorrector_ballOscillation_latticeShift` (filled gap). -/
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

end QSH
