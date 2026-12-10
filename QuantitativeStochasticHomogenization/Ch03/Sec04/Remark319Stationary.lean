import QuantitativeStochasticHomogenization.Ch03.Sec04.Remark319
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataExistence
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Remark 3.19 at every centre: the stationary extension of the scale

Armstrong–Kuusi–Mourrat, Remark 3.19, (3.94) (AKM.txt 7082-7103), is stated at the centre `0`
(`remark_3_19`). Its uses take it at every centre `y` above the stationary extension `X_s(y)` of
the scale, "its stationary extension (X_σ(x), x ∈ Rd)" (Section 8.6, AKM.txt 19937; Section 9.1,
AKM.txt 22431; Lemma 9.15, AKM.txt 23291-23318).

Filled gap: `remark_3_19_stationary`, proved from `remark_3_19`.
* For an arbitrary family of correctors `φ_k` of slopes `e_k`, the gradient of `φ_k(a)` at
  `x + k` is that of `φ_k(T_k a)` at `x` (`Corrector.stationary`), which is that of the corrector
  of the homogenization data at `T_k a` (`Corrector.ae_grad_eq`). So `φ_k(a)` is, up to an
  additive constant, the translate by `k` of a corrector covered by `remark_3_19` at `T_k a`
  (`exists_ae_eq_comp_sub_add_const`), and (3.94) holds on `B_r(k)` for `r ≥ X₀(T_k a)`.
* The scale at `y` is the lattice infimum `X(y) = inf_k (3 + 2|y − k| + max(X₀(T_k a), 1))`, as
  for Remark 3.13 (`lipschitzScale_exists`, Ch07/Sec01/LipschitzScale.lean). For `r ≥ X(y)` there
  is `k` with `|y − k| < r` and `X₀(T_k a) ≤ 2r`, so `B_r(y) ⊆ B_{2r}(k)`; a bound `|φ − K| ⩽ M`
  on `B_r(y)` gives `|φ − (φ)_{B_r(y)}| ⩽ 2M` (`abs_sub_average_ball_le`). The constant is `4C`.
* `Λ = 1`: the corrector gradients vanish (`Corrector.ae_grad_eq_zero_of_unit_ellipticity`), so the
  potentials are constant, and `X ≡ 1`.
* `remark_3_19_stationary_oscillationAbove`: the specialization to the correctors of homogenization
  data, in the form `CorrectorOscillationAbove` used in Section 8.6.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **(3.94) of Remark 3.19 at `y`** above the scale `X`: for `r ≥ X` and every `k`,
`|φ_{e_k} - (φ_{e_k})_{B_r(y)}| ≤ K r^{1-θ}` almost everywhere in `B_r(y)`.

This definition is a verbatim copy of team B's `CorrectorOscillationAbove`
(Ch08/Sec06/Statements.lean, branch of team B, not on main); the lead coordinates with team B
which of the two copies remains at landing. -/
def CorrectorOscillationAbove (φ : Vec d → Vec d → ℝ) (y : Vec d) (X θ K : ℝ) : Prop :=
  ∀ r : ℝ, X ≤ r → ∀ k : Fin d, IntegrableOn (φ (unitVector k)) (ball y r) ∧
    ∀ᵐ z ∂(volume.restrict (ball y r)),
      |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w| ≤ K * r ^ (1 - θ)

namespace Remark319Stationary

/-- An almost-everywhere bound `|φ - k| ≤ M` on `B_r(y)` gives `|φ - (φ)_{B_r(y)}| ≤ 2M` there. -/
theorem abs_sub_average_ball_le {φ : Vec d → ℝ} {y : Vec d} {k M r : ℝ} (hr : 0 < r)
    (hφ : IntegrableOn φ (ball y r))
    (hM : ∀ᵐ x ∂(volume.restrict (ball y r)), |φ x - k| ≤ M) :
    ∀ᵐ x ∂(volume.restrict (ball y r)), |φ x - ⨍ w in ball y r, φ w| ≤ 2 * M := by
  have hB0 : volume (ball y r) ≠ 0 := volume_ball_ne_zero' y hr
  have hBt : volume (ball y r) ≠ ⊤ := volume_ball_ne_top' y r
  have hBpos : 0 < volume.real (ball y r) := ENNReal.toReal_pos hB0 hBt
  have hMr : ∀ᵐ x ∂(volume.restrict (ball y r)), ‖φ x - k‖ ≤ M :=
    hM.mono fun x hx => by rwa [Real.norm_eq_abs]
  have hint := norm_setIntegral_le_of_norm_le_const_ae hBt.lt_top hMr
  have heq : ∫ w in ball y r, (φ w - k) = (∫ w in ball y r, φ w) - volume.real (ball y r) * k := by
    rw [integral_sub hφ (integrableOn_const hBt), setIntegral_const, smul_eq_mul]
  have havg : |(⨍ w in ball y r, φ w) - k| ≤ M := by
    have h1 : (⨍ w in ball y r, φ w) - k =
        (volume.real (ball y r))⁻¹ * ∫ w in ball y r, (φ w - k) := by
      rw [setAverage_eq, smul_eq_mul, heq]
      field_simp
    rw [h1, abs_mul, abs_inv, abs_of_pos hBpos, inv_mul_le_iff₀ hBpos, mul_comm]
    rw [Real.norm_eq_abs] at hint
    exact hint
  filter_upwards [hM] with x hx
  calc |φ x - ⨍ w in ball y r, φ w|
      = |(φ x - k) - ((⨍ w in ball y r, φ w) - k)| := by ring_nf
    _ ≤ |φ x - k| + |(⨍ w in ball y r, φ w) - k| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- A bound on `B_R(0)` for `g` gives the bound on `B_R(v)` for `f = g(· - v) + c`. -/
theorem ae_ball_shift {f g : Vec d → ℝ} {v : Vec d} {R c K M : ℝ}
    (hfg : f =ᵐ[volume] fun x => g (x - v) + c)
    (hg : ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) R → |g x - K| ≤ M) :
    ∀ᵐ x ∂volume, x ∈ ball v R → |f x - (K + c)| ≤ M := by
  have hT :=
    (measurePreserving_sub_right (volume : Measure (Vec d)) v).quasiMeasurePreserving.ae hg
  filter_upwards [hT, hfg] with x hx hfx hxB
  have hxB' : x - v ∈ ball (0 : Vec d) R := by
    show euclideanNorm (x - v - 0) < R
    rw [sub_zero]
    exact hxB
  rw [hfx]
  calc |g (x - v) + c - (K + c)| = |g (x - v) - K| := by congr 1; ring
    _ ≤ M := hx hxB'

/-- A function locally in `L²` around `0` is integrable on every ball. -/
theorem integrableOn_ball_of_memLp {f : Vec d → ℝ}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) (y : Vec d) {r : ℝ}
    (hr : 0 < r) : IntegrableOn f (ball y r) := by
  have hn : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  have hR : 0 < euclideanNorm y + r := by linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (euclideanNorm y + r))) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 _)
  have hI : IntegrableOn f (ball (0 : Vec d) (euclideanNorm y + r)) :=
    (hf _ hR).integrable one_le_two
  refine hI.mono_set fun x hx => ?_
  show euclideanNorm (x - 0) < euclideanNorm y + r
  have h := euclideanNorm_add_le (x - y) y
  rw [sub_add_cancel] at h
  have hx' : euclideanNorm (x - y) < r := hx
  rw [sub_zero]
  linarith

theorem hasWeakGradient_zero : HasWeakGradient univ (fun _ : Vec d => (0 : ℝ)) (fun _ => 0) := by
  intro i
  have h : LocallyIntegrableOn (fun _ : Vec d => (0 : ℝ)) univ volume :=
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _
  exact ⟨h, h, fun φ _ => by simp⟩

theorem continuous_euclideanNorm_sub (v : Vec d) :
    Continuous fun x : Vec d => euclideanNorm (x - v) := by
  have h : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact h.comp (continuous_id.sub continuous_const)

/-- The statement of `remark_3_19_stationary` for one `Λ`. -/
def Statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
    ∃ X : Vec d → CoefficientField d Λ → ℝ,
      Measurable (fun p : Vec d × CoefficientField d Λ => X p.1 p.2) ∧
      (∀ y : Vec d, OsBound P (X y) s Cs) ∧
      ∀ᵐ a ∂P, ∀ y : Vec d, 1 ≤ X y a ∧ ∀ r : ℝ, X y a ≤ r → ∀ k : Fin d,
        IntegrableOn ((φ k).potential a) (ball y r) ∧
        ∀ᵐ z ∂(volume.restrict (ball y r)),
          |(φ k).potential a z - ⨍ w in ball y r, (φ k).potential a w| ≤
            C * r ^ (1 - β * ((d : ℝ) - s))

/-- `Λ = 1`: the correctors are constant and `X ≡ 1`. -/
theorem statement_one (hd : 2 ≤ d) : Statement d 1 := by
  refine ⟨1, 1, one_pos, one_pos, fun s hs _ => ?_⟩
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨1 / Real.log 2 ^ s⁻¹, by positivity, fun P hP φ => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  refine ⟨fun _ _ => 1, measurable_const, fun _ =>
    osBound_of_le_const measurable_const hs one_pos (Eventually.of_forall fun _ => le_rfl), ?_⟩
  have hall : ∀ᵐ a ∂P, ∀ k : Fin d, (∀ᵐ x ∂volume, (φ k).grad a x = 0) ∧
      HasWeakGradient univ ((φ k).potential a) ((φ k).grad a) ∧
      ∀ R : ℝ, 0 < R → MemLp ((φ k).potential a) 2 (volume.restrict (ball 0 R)) :=
    ae_all_iff.2 fun k => by
      filter_upwards [(φ k).ae_grad_eq_zero_of_unit_ellipticity hd, (φ k).weak_gradient,
        (φ k).locally_square_integrable] with a h1 h2 h3
      exact ⟨h1, h2, fun R hR => (h3 R hR).1⟩
  filter_upwards [hall] with a ha y
  refine ⟨le_rfl, fun r hr k => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2, h3⟩ := ha k
  have hint := integrableOn_ball_of_memLp h3 y hr0
  obtain ⟨c, hc⟩ := exists_ae_eq_comp_sub_add_const (by omega) h2 hasWeakGradient_zero 0
    (h1.mono fun x hx => by simp [hx])
  refine ⟨hint, ?_⟩
  have hb : ∀ᵐ x ∂(volume.restrict (ball y r)), |(φ k).potential a x - c| ≤ 0 :=
    ae_restrict_of_ae (hc.mono fun x hx => by rw [hx]; simp)
  filter_upwards [abs_sub_average_ball_le hr0 hint hb] with z hz
  have : 0 ≤ (1 : ℝ) * r ^ (1 - 1 * ((d : ℝ) - s)) := by positivity
  linarith

/-- `Λ > 1`: from `remark_3_19` by lattice translation and the comparison of balls. -/
theorem statement_of_one_lt (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : Statement d Λ := by
  obtain ⟨β, C, hβ, hC, hR⟩ := remark_3_19 d hd Λ hΛ
  refine ⟨β, 4 * C, hβ, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, hRs⟩ := hR s hs hsd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 + 2 * Real.sqrt d := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : 1 ≤ c := by rw [hc]; have := Real.sqrt_nonneg (d : ℝ); linarith
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hmx : 0 < max Cs (c / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCs
  refine ⟨2 * (2 ^ s⁻¹ * max Cs (c / Real.log 2 ^ s⁻¹)), by positivity, fun P hP φ => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨S⟩ := homogenizationDataExists d hd Λ hΛ P hP
  obtain ⟨X₀, hX₀m, hX₀os, hX₀ae⟩ := hRs P hP S
  have hTmp : ∀ k : LatticeIndex d, MeasurePreserving (translate (latticeShift k)) P P :=
    fun k => ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  obtain ⟨F, hFe⟩ : ∃ F : Vec d → CoefficientField d Λ → LatticeIndex d → ℝ, ∀ y a k,
      F y a k = 3 + 2 * euclideanNorm (y - latticeShift k) +
        max (X₀ (translate (latticeShift k) a)) 1 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hF1 : ∀ y a k, 4 ≤ F y a k := fun y a k => by
    have h1 := le_max_right (X₀ (translate (latticeShift k) a)) 1
    have h2 : 0 ≤ euclideanNorm (y - latticeShift k) := Real.sqrt_nonneg _
    rw [hFe]
    linarith
  have hbdd : ∀ y a, BddBelow (Set.range (F y a)) := fun y a =>
    ⟨4, by rintro _ ⟨k, rfl⟩; exact hF1 y a k⟩
  have hmeas : Measurable (fun p : Vec d × CoefficientField d Λ => ⨅ k, F p.1 p.2 k) := by
    refine Measurable.iInf fun k => ?_
    simp only [hFe]
    have h1 : Measurable fun p : Vec d × CoefficientField d Λ =>
        euclideanNorm (p.1 - latticeShift k) :=
      (continuous_euclideanNorm_sub (latticeShift k)).measurable.comp measurable_fst
    have h2 : Measurable fun p : Vec d × CoefficientField d Λ =>
        max (X₀ (translate (latticeShift k) p.2)) 1 :=
      ((hX₀m.comp (measurable_translateCoefficient _)).comp measurable_snd).max measurable_const
    exact (measurable_const.add (h1.const_mul 2)).add h2
  refine ⟨fun y a => ⨅ k, F y a k, hmeas, fun y => ?_, ?_⟩
  · -- the `O_s` bound at `y`, from `X(y) ≤ 3 + 2√d + max(X₀(T_{⌊y⌉} a), 1)`
    have h2 : OsBound P (fun _ : CoefficientField d Λ => c) s (c / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc0 (Eventually.of_forall fun _ => le_rfl)
    have hmax := ((osBound_max hX₀os h2).comp_measurePreserving
      (hTmp (latticeRound y))).const_mul two_pos
    refine hmax.of_le (hmeas.comp (measurable_const.prodMk measurable_id)) fun a => ?_
    have hk := ciInf_le (hbdd y a) (latticeRound y)
    rw [hFe] at hk
    have hr := euclideanNorm_sub_latticeRound_le y
    have hm2 := le_max_right (X₀ (translate (latticeShift (latticeRound y)) a)) c
    have hm3 : max (X₀ (translate (latticeShift (latticeRound y)) a)) 1 ≤
        max (X₀ (translate (latticeShift (latticeRound y)) a)) c := max_le_max le_rfl hc1
    show (⨅ k, F y a k) ≤ 2 * max (X₀ (translate (latticeShift (latticeRound y)) a)) c
    linarith
  · have hall : ∀ᵐ a ∂P, ∀ k : LatticeIndex d, ∀ j : Fin d,
        (∀ r : ℝ, X₀ (translate (latticeShift k) a) ≤ r → ∀ᵐ x ∂volume,
          x ∈ ball (0 : Vec d) r →
            |(S.linearize.corrector (unitVector j)).potential (translate (latticeShift k) a) x -
              ⨍ w in ball (0 : Vec d) r,
                (S.linearize.corrector (unitVector j)).potential (translate (latticeShift k) a) w| ≤
              C * r ^ (1 - β * ((d : ℝ) - s))) ∧
        (φ j).grad (translate (latticeShift k) a) =ᵐ[volume]
          (S.linearize.corrector (unitVector j)).grad (translate (latticeShift k) a) ∧
        HasWeakGradient univ
          ((S.linearize.corrector (unitVector j)).potential (translate (latticeShift k) a))
          ((S.linearize.corrector (unitVector j)).grad (translate (latticeShift k) a)) ∧
        (∀ᵐ x ∂(volume : Measure (Vec d)),
          (φ j).grad a (x + latticeShift k) = (φ j).grad (translate (latticeShift k) a) x) := by
      refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
      have hq := (hTmp k).quasiMeasurePreserving
      filter_upwards [hq.ae hX₀ae,
        hq.ae (Corrector.ae_grad_eq hd hΛ.le hP (φ j) (S.linearize.corrector (unitVector j))),
        hq.ae (S.linearize.corrector (unitVector j)).weak_gradient, (φ j).stationary k]
        with a h1 h2 h3 h4
      exact ⟨fun r hr => (h1.2 (unitVector j) (euclideanNorm_unitVector j) r hr).2, h2, h3, h4⟩
    have hφ : ∀ᵐ a ∂P, ∀ j : Fin d,
        HasWeakGradient univ ((φ j).potential a) ((φ j).grad a) ∧
        ∀ R : ℝ, 0 < R → MemLp ((φ j).potential a) 2 (volume.restrict (ball 0 R)) :=
      ae_all_iff.2 fun j => by
        filter_upwards [(φ j).weak_gradient, (φ j).locally_square_integrable] with a h1 h2
        exact ⟨h1, fun R hR => (h2 R hR).1⟩
    filter_upwards [hall, hφ] with a ha hφa y
    have hX4 : 4 ≤ ⨅ k, F y a k := le_ciInf fun k => hF1 y a k
    refine ⟨by linarith, fun r hr j => ?_⟩
    have hr' : (⨅ k, F y a k) ≤ r := hr
    have hr0 : 0 < r := by linarith
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ k, F y a k))
    rw [hFe] at hk
    have hmx1 := le_max_left (X₀ (translate (latticeShift k) a)) 1
    have hmx2 := le_max_right (X₀ (translate (latticeShift k) a)) 1
    have hn0 : 0 ≤ euclideanNorm (y - latticeShift k) := Real.sqrt_nonneg _
    have hyk : euclideanNorm (y - latticeShift k) < r := by linarith
    have hXk : X₀ (translate (latticeShift k) a) ≤ 2 * r := by linarith
    obtain ⟨hA, hgr, hwψ, hst⟩ := ha k j
    obtain ⟨hwφ, hL2⟩ := hφa j
    have hint := integrableOn_ball_of_memLp hL2 y hr0
    have hmp := (measurePreserving_sub_right (volume : Measure (Vec d))
      (latticeShift k)).quasiMeasurePreserving
    have hG : ∀ᵐ x ∂volume, (φ j).grad a x =
        (S.linearize.corrector (unitVector j)).grad (translate (latticeShift k) a)
          (x - latticeShift k) := by
      filter_upwards [hmp.ae hst, hmp.ae hgr] with x hx1 hx2
      simp only [sub_add_cancel] at hx1
      exact hx1.trans hx2
    obtain ⟨cc, hcc⟩ := exists_ae_eq_comp_sub_add_const (by omega) hwφ hwψ _ hG
    have hB := ae_ball_shift hcc (hA (2 * r) hXk)
    have hb : ∀ᵐ x ∂(volume.restrict (ball y r)), |(φ j).potential a x -
        ((⨍ w in ball (0 : Vec d) (2 * r),
          (S.linearize.corrector (unitVector j)).potential (translate (latticeShift k) a) w) +
            cc)| ≤ C * (2 * r) ^ (1 - β * ((d : ℝ) - s)) := by
      rw [ae_restrict_iff' (measurableSet_ball' y r)]
      filter_upwards [hB] with x hx hxB
      refine hx ?_
      show euclideanNorm (x - latticeShift k) < 2 * r
      have h := euclideanNorm_add_le (x - y) (y - latticeShift k)
      rw [sub_add_sub_cancel] at h
      have hxB' : euclideanNorm (x - y) < r := hxB
      linarith
    refine ⟨hint, ?_⟩
    filter_upwards [abs_sub_average_ball_le hr0 hint hb] with z hz
    refine hz.trans ?_
    have hθ0 : 0 ≤ β * ((d : ℝ) - s) := mul_nonneg hβ.le (by linarith)
    have hθ : (2 * r) ^ (1 - β * ((d : ℝ) - s)) ≤ 2 * r ^ (1 - β * ((d : ℝ) - s)) := by
      rw [Real.mul_rpow (by norm_num) hr0.le]
      have h2 : (2 : ℝ) ^ (1 - β * ((d : ℝ) - s)) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show 1 - β * ((d : ℝ) - s) ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)
    nlinarith [Real.rpow_nonneg hr0.le (1 - β * ((d : ℝ) - s))]

end Remark319Stationary

open Remark319Stationary

/-- **Remark 3.19 at every centre**, (3.94) above the stationary extension of the scale: there are
`β(d, Λ) > 0` and `C(d, Λ)` such that for every `s ∈ (0, d)` there is `C_s` such that, for every
law satisfying (0.10)-(0.11) and every family of first-order correctors `φ_k` of slopes `e_k`, there
is a jointly measurable field of scales `X(y) ≥ 1` with `X(y) ≤ O_s(C_s)` at every `y` and, almost
surely, for every `y`, `r ≥ X(y)` and `k`, `|φ_k − (φ_k)_{B_r(y)}| ≤ C r^{1−β(d−s)}` almost
everywhere in `B_r(y)`.

Filled gap: the book states (3.94) at the centre 0 and uses it at every centre above the stationary
extension X_s(y) (AKM 19937, 22431); proved from `remark_3_19` by lattice translation
(`Corrector.stationary`), the comparison of balls, and the uniqueness of the corrector gradient
(`Corrector.ae_grad_eq`). Λ = 1 separately (`Corrector.ae_grad_eq_zero_of_unit_ellipticity`). The
bound is a.e. in z, so it does not depend on the representative of the potentials. -/
theorem remark_3_19_stationary (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
    ∃ X : Vec d → CoefficientField d Λ → ℝ,
      Measurable (fun p : Vec d × CoefficientField d Λ => X p.1 p.2) ∧
      (∀ y : Vec d, OsBound P (X y) s Cs) ∧
      ∀ᵐ a ∂P, ∀ y : Vec d, 1 ≤ X y a ∧ ∀ r : ℝ, X y a ≤ r → ∀ k : Fin d,
        IntegrableOn ((φ k).potential a) (ball y r) ∧
        ∀ᵐ z ∂(volume.restrict (ball y r)),
          |(φ k).potential a z - ⨍ w in ball y r, (φ k).potential a w| ≤
            C * r ^ (1 - β * ((d : ℝ) - s)) := by
  rcases hΛ.eq_or_lt with hΛ1 | hΛ1
  · subst hΛ1
    exact statement_one hd
  · exact statement_of_one_lt hd hΛ1

/-- **Remark 3.19 at every centre for the correctors of homogenization data**, in the form
`CorrectorOscillationAbove` of Section 8.6 (team B's Lemmas 8.23, 8.24 and Theorem 8.20): the
specialization of `remark_3_19_stationary` to `φ_k = S.corrector e_k`, with `θ = β(d − s)`. -/
theorem remark_3_19_stationary_oscillationAbove (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ S : HomogenizationData P,
    ∃ X : Vec d → CoefficientField d Λ → ℝ,
      Measurable (fun p : Vec d × CoefficientField d Λ => X p.1 p.2) ∧
      (∀ y : Vec d, OsBound P (X y) s Cs) ∧
      ∀ᵐ a ∂P, ∀ y : Vec d, 1 ≤ X y a ∧
        CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y a)
          (β * ((d : ℝ) - s)) C := by
  obtain ⟨β, C, hβ, hC, h⟩ := remark_3_19_stationary d hd Λ hΛ
  refine ⟨β, C, hβ, hC, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, h'⟩ := h s hs hsd
  refine ⟨Cs, hCs, fun P hP S => ?_⟩
  obtain ⟨X, hXm, hXos, hXae⟩ := h' P hP (fun k => S.corrector (unitVector k))
  refine ⟨X, hXm, hXos, ?_⟩
  filter_upwards [hXae] with a ha y
  exact ⟨(ha y).1, fun r hr k => (ha y).2 r hr k⟩

end QSH
