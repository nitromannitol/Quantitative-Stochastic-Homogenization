import QuantitativeStochasticHomogenization.Ch03.Sec04.Proposition321Printed2
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatGram
import QuantitativeStochasticHomogenization.Ch04.Sec01.GaussianAverageBasis
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarseFluxDefectMeasurability

/-!
# Proposition 3.21 by the printed proof, third part: (3.101)–(3.103) and the proposition

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 3.21 and its proof (AKM 7163-7203).

* `p321_heatKernel_pairing_le`: Lemma 3.22 with `β = 2d`, `k = 1`, `ψ = exp(−|x|²/4)` and the
  computation of AKM 7189-7197, written for the mask `Φ_{c,r}`, `|c| ≤ r`: if
  `‖f‖_{W̲^{-1,p}(B_{tr})} ≤ K (tr)^{1−γ}` for `t > 1`, then `|∫ Φ_{c,r} f| ≤ C K/(d + γ) r^{-γ}`;
  (3.104) is `p321Gauss_decay`, uniform in the centre `c/r`.
* `p321_unit_bounds`: (3.101), (3.102), (3.103) for a unit direction `e`, from the three norms of
  (3.85): (3.101) and (3.102) at `p = 2` (the `Ĥ⁻¹` norms, componentwise), (3.103) at `p = 1` (the
  `W^{-1,1}` norm). The printed (3.103) uses `p = 1` as here; the printed `k = 2` is not used
  (ruling qa-228, item 2).
* `p321_gaussianAverageBounds`: the bounds for every `ξ`, by `G(tξ) = t G(ξ)` (fill F2), with the
  integrability of the three averages (fill I1: the energy of the corrector columns against every
  mask, `ae_integrable_heatKernel_mul_euclideanSq_correctorColumn`).
* `proposition_3_21_printed`: Proposition 3.21 with constants chosen before the law, at every centre
  `z` (fills F3/F4: the bounds at `z` are transported from the lattice point nearest to `z` by
  stationarity, with the jointly measurable scale `max(X(T_k a), √d)`, as in Definition 4.5); the
  rate is the printed `δ = β(d − τ)` of (3.85) at `s = τ`, and `ā = S.homogenized`
  (`p321_homogenized_eq_homogenizedMatrix`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem p321_ball_volume_ne {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball (0 : Vec d) ρ) ≠ 0 ∧ volume (ball (0 : Vec d) ρ) ≠ ⊤ := by
  have h := ball_volume_pos_finite d ρ hρ
  rw [Measure.real] at h
  exact ⟨fun h0 => by simp [h0] at h, fun ht => by simp [ht] at h⟩

/-! ## Steps 1-2: Lemma 3.22 at the mask `Φ_{c,r}` -/

/-- **Lemma 3.22 at the mask `Φ_{c,r}`, `|c| ≤ r`** (AKM 7186-7197): with `β = 2d`, `k = 1` and the
Gaussian `ψ_b`, `b = c/r`, for which (3.104) holds with `A(d)` (`p321Gauss_decay`): if
`‖f‖_{W̲^{-1,p}(B_{tr})} ≤ K (tr)^{1−γ}` for every `t > 1`, then
`|∫ Φ_{c,r} f| ≤ C K/(d + γ) r^{-γ}`. -/
theorem p321_heatKernel_pairing_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (c : Vec d) (r K γ : ℝ), 0 < r →
      euclideanNorm c ≤ r → 0 ≤ K → 0 < γ → ∀ f : Vec d → ℝ,
        Integrable (fun x => heatKernel c r x * f x) →
        (∀ t : ℝ, 1 < t →
          negativeSobolevNormK 1 p (ball 0 (t * r)) f ≤ ENNReal.ofReal (K * (t * r) ^ (1 - γ))) →
        |∫ x, heatKernel c r x * f x| ≤ C * K / ((d : ℝ) + γ) * r ^ (-γ) := by
  obtain ⟨Cp, hCp, hpair⟩ := p321_pairing_le hd
  obtain ⟨A, hA, hdec⟩ := p321Gauss_decay hd
  set κ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨κ * Cp * A, by positivity, ?_⟩
  intro p hp c r K γ hr hc hK hγ f hf hN
  set b : Vec d := r⁻¹ • c with hb
  have hb1 : euclideanNorm b ≤ 1 := by
    rw [hb, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr)]
    calc r⁻¹ * euclideanNorm c ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hc (inv_pos.mpr hr).le
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hrd : 0 < r ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hr _
  have hΦ : ∀ x, heatKernel c r x * f x =
      κ * (f x * (r ^ (-(d : ℝ)) * p321Gauss b (r⁻¹ • x))) := by
    intro x
    rw [heatKernel_eq_p321Gauss c hr x]
    ring
  have hint : Integrable (fun x => f x * p321Gauss b (r⁻¹ • x)) := by
    refine (hf.const_mul (κ * r ^ (-(d : ℝ)))⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [hΦ x]
    field_simp
  have h := hpair p hp r A K γ hr hA hK hγ (p321Gauss b) f (contDiff_p321Gauss b)
    (hdec p.conjExponent b hb1) hint hN
  have heq : ∫ x, heatKernel c r x * f x =
      κ * ∫ x, f x * (r ^ (-(d : ℝ)) * p321Gauss b (r⁻¹ • x)) := by
    simp_rw [hΦ]
    exact integral_const_mul _ _
  rw [heq, abs_mul, abs_of_pos hκ0]
  calc κ * |∫ x, f x * (r ^ (-(d : ℝ)) * p321Gauss b (r⁻¹ • x))|
      ≤ κ * (Cp * A * K / ((d : ℝ) + γ) * r ^ (-γ)) := mul_le_mul_of_nonneg_left h hκ0.le
    _ = κ * Cp * A * K / ((d : ℝ) + γ) * r ^ (-γ) := by ring

/-! ## Steps 3-5: (3.101), (3.102), (3.103) for a unit direction -/

/-- **(3.101)–(3.103) for one direction `e`** (AKM 7189-7203): if the three norms of (3.85) for
`G − e`, `aG − Ae` and `½G·aG − ½e·Ae` on `B_{tr}` are at most `K (tr)^{1−γ}` for every `t > 1`,
then at the mask `Φ_{c,r}`, `|c| ≤ r`, the averages of `G`, `aG` and `G·aG` are within
`E = C K/(d + γ) r^{-γ}`, `E` and `2E` of `e`, `Ae` and `e·Ae`. (3.101) and (3.102) use Lemma 3.22
at `p = 2` for each component (the `Ĥ⁻¹` norm bounds the norm of Lemma 3.22,
`negativeSobolevNormK_two_le_vectorHat`); (3.103) uses it at `p = 1`
(`negativeSobolevNormK_one_le_endpoint`), as printed. -/
theorem p321_unit_bounds (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (G : Vec d → Vec d)
      (e c : Vec d) (r K γ : ℝ), 0 < r → euclideanNorm c ≤ r → 0 ≤ K → 0 < γ →
      Integrable (fun x => heatKernel c r x • G x) →
      Integrable (fun x => heatKernel c r x • (a x).mulVec (G x)) →
      Integrable (fun x => heatKernel c r x * dot (G x) ((a x).mulVec (G x))) →
      (∀ t : ℝ, 1 < t →
        vectorHatNegativeSobolevNorm (ball 0 (t * r)) (fun x => G x - e) +
          vectorHatNegativeSobolevNorm (ball 0 (t * r))
            (fun x => (a x).mulVec (G x) - A.mulVec e) +
          negativeSobolevOneEndpointNorm (ball 0 (t * r)) (fun x =>
            (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) - (1 / 2 : ℝ) * dot e (A.mulVec e)) ≤
          ENNReal.ofReal (K * (t * r) ^ (1 - γ))) →
      euclideanNorm ((∫ x, heatKernel c r x • G x) - e) ≤
          C * K / ((d : ℝ) + γ) * r ^ (-γ) ∧
        euclideanNorm ((∫ x, heatKernel c r x • (a x).mulVec (G x)) - A.mulVec e) ≤
          C * K / ((d : ℝ) + γ) * r ^ (-γ) ∧
        |(∫ x, heatKernel c r x * dot (G x) ((a x).mulVec (G x))) - dot e (A.mulVec e)| ≤
          2 * (C * K / ((d : ℝ) + γ) * r ^ (-γ)) := by
  obtain ⟨C₁, hC₁, hB⟩ := p321_heatKernel_pairing_le hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d * (1 + d) * C₁, by positivity, ?_⟩
  intro a A G e c r K γ hr hc hK hγ hiG hiq hiE hN
  have hγd : 0 < (d : ℝ) + γ := by linarith
  have hrγ : 0 ≤ r ^ (-γ) := Real.rpow_nonneg hr.le _
  set B : ℝ := C₁ * ((1 + d) * K) / ((d : ℝ) + γ) * r ^ (-γ) with hBdef
  have hK' : 0 ≤ (1 + (d : ℝ)) * K := by positivity
  have hB0 : 0 ≤ B := mul_nonneg (div_nonneg (mul_nonneg hC₁.le hK') hγd.le) hrγ
  have hdB : (d : ℝ) * B = d * (1 + d) * C₁ * K / ((d : ℝ) + γ) * r ^ (-γ) := by
    rw [hBdef]
    ring
  have hΦ := integrable_heatKernel c hr
  -- the bound of (3.85) at the radius `tr`, enlarged by `1 + d`
  have hNt : ∀ t : ℝ, 1 < t →
      ENNReal.ofReal (K * (t * r) ^ (1 - γ)) ≤
        ENNReal.ofReal ((1 + d) * K * (t * r) ^ (1 - γ)) := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by nlinarith) _))
    nlinarith
  have hvec : ∀ (F : Vec d → Vec d) (v : Vec d),
      Integrable (fun x => heatKernel c r x • F x) →
      (∀ t : ℝ, 1 < t → vectorHatNegativeSobolevNorm (ball 0 (t * r)) (fun x => F x - v) ≤
        ENNReal.ofReal (K * (t * r) ^ (1 - γ))) →
      euclideanNorm ((∫ x, heatKernel c r x • F x) - v) ≤ d * B := by
    intro F v hiF hNF
    have hiFk : ∀ k, Integrable fun x => (heatKernel c r x • F x) k :=
      fun k => integrable_pi_iff.mp hiF k
    refine euclideanNorm_le_natCast_mul_of_abs_le hB0 fun k => ?_
    have hik : Integrable fun x => heatKernel c r x * (F x - v) k := by
      refine ((hiFk k).sub (hΦ.mul_const (v k))).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have heq : ((∫ x, heatKernel c r x • F x) - v) k = ∫ x, heatKernel c r x * (F x - v) k := by
      rw [Pi.sub_apply, eval_integral hiFk k]
      have h1 : (fun x => heatKernel c r x * (F x - v) k) =
          fun x => (heatKernel c r x • F x) k - heatKernel c r x * v k := by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        ring
      rw [h1, integral_sub (hiFk k) (hΦ.mul_const _), integral_mul_const, integral_heatKernel c hr,
        one_mul]
    rw [heq]
    refine hB 2 one_le_two c r ((1 + d) * K) γ hr hc hK' hγ _ hik fun t ht => ?_
    have htr : 0 < t * r := mul_pos (by linarith) hr
    obtain ⟨h0, htop⟩ := p321_ball_volume_ne (d := d) htr
    exact ((negativeSobolevNormK_two_le_vectorHat h0 htop (fun x => F x - v) k).trans
      (hNF t ht)).trans (hNt t ht)
  refine ⟨?_, ?_, ?_⟩
  · -- (3.101)
    refine (hvec G e hiG fun t ht => ?_).trans hdB.le
    exact (le_add_right (le_add_right le_rfl)).trans (hN t ht)
  · -- (3.102)
    refine (hvec (fun x => (a x).mulVec (G x)) (A.mulVec e) hiq fun t ht => ?_).trans hdB.le
    exact (le_add_right (le_add_left le_rfl)).trans (hN t ht)
  · -- (3.103), at `p = 1`
    set f : Vec d → ℝ := fun x =>
      (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) - (1 / 2 : ℝ) * dot e (A.mulVec e) with hf
    have hif : Integrable fun x => heatKernel c r x * f x := by
      refine ((hiE.const_mul (1 / 2 : ℝ)).sub
        (hΦ.mul_const ((1 / 2 : ℝ) * dot e (A.mulVec e)))).congr (Eventually.of_forall fun x => ?_)
      simp only [hf, Pi.sub_apply]
      ring
    have heq : (∫ x, heatKernel c r x * dot (G x) ((a x).mulVec (G x))) - dot e (A.mulVec e) =
        2 * ∫ x, heatKernel c r x * f x := by
      have h1 : (fun x => heatKernel c r x * f x) = fun x =>
          (1 / 2 : ℝ) * (heatKernel c r x * dot (G x) ((a x).mulVec (G x))) -
            heatKernel c r x * ((1 / 2 : ℝ) * dot e (A.mulVec e)) := by
        funext x
        simp only [hf]
        ring
      rw [h1, integral_sub (hiE.const_mul _) (hΦ.mul_const _), integral_const_mul,
        integral_mul_const, integral_heatKernel c hr]
      ring
    have hbd : |∫ x, heatKernel c r x * f x| ≤ B := by
      refine hB 1 le_rfl c r ((1 + d) * K) γ hr hc hK' hγ f hif fun t ht => ?_
      calc negativeSobolevNormK 1 1 (ball 0 (t * r)) f
          ≤ ENNReal.ofReal (1 + d) * negativeSobolevOneEndpointNorm (ball 0 (t * r)) f :=
            negativeSobolevNormK_one_le_endpoint f
        _ ≤ ENNReal.ofReal (1 + d) * ENNReal.ofReal (K * (t * r) ^ (1 - γ)) := by
            gcongr
            exact (le_add_left le_rfl).trans (hN t ht)
        _ = ENNReal.ofReal ((1 + d) * K * (t * r) ^ (1 - γ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    rw [heq, abs_mul, abs_two]
    have hBd : B ≤ d * B := le_mul_of_one_le_left hB0 hd1
    rw [← hdB]
    linarith

/-! ## Fill F2: every `ξ`, and fill I1: the integrability of the averages -/

theorem p321_correctedField_smul {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (a : CoefficientField d Λ) (t : ℝ) (e x : Vec d) :
    correctedField S a (t • e) x = t • correctedField S a e x := by
  unfold correctedField
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem p321_dot_smul (t : ℝ) (u v : Vec d) : dot (t • u) (t • v) = t ^ 2 * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem p321_exists_unit (hd : 1 ≤ d) (ξ : Vec d) :
    ∃ e : Vec d, euclideanNorm e = 1 ∧ ξ = euclideanNorm ξ • e := by
  by_cases h0 : ξ = 0
  · refine ⟨unitVector ⟨0, by omega⟩, ?_, ?_⟩
    · rw [euclideanNorm, euclideanSq_unitVector, Real.sqrt_one]
    · subst h0
      simp [euclideanNorm, euclideanSq, dot]
  · have hpos : 0 < euclideanNorm ξ := by
      obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (funext h)
      have h1 : 0 < ξ i * ξ i := mul_self_pos.mpr hi
      have h2 : ξ i * ξ i ≤ euclideanSq ξ := by
        unfold euclideanSq dot
        exact Finset.single_le_sum (f := fun j => ξ j * ξ j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      exact Real.sqrt_pos.mpr (h1.trans_le h2)
    refine ⟨(euclideanNorm ξ)⁻¹ • ξ, ?_, ?_⟩
    · rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **(3.101)–(3.103) for every `ξ`**, above the scale `R` of (3.85): if almost surely the energy
of the corrector columns is integrable against every mask (fill I1) and the sum in (3.85) for
`S.linearize` is at most `C r^{1−γ}` for `r ≥ R` and every unit `e`, then the bounds hold at every
mask `Φ_{c,r}`, `r ≥ R`, `|c| ≤ r`, with error `C' C/(d + γ) r^{-γ}`. -/
theorem p321_gaussianAverageBounds (hd : 1 ≤ d) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
      (a : CoefficientField d Λ) (A : Mat d) (R C γ : ℝ), 0 ≤ C → 0 < γ → 0 < R →
      (∀ (i : Fin d) (z : Vec d) (r : ℝ), 0 < r →
        Integrable (fun x => heatKernel z r x * euclideanSq (correctorColumn S a i x))) →
      (∀ r : ℝ, R ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
        ENNReal.ofReal (Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r)) +
          vectorHatNegativeSobolevNorm (ball 0 r) ((S.linearize.corrector e).grad a) +
          vectorHatNegativeSobolevNorm (ball 0 r)
            (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) - A.mulVec e) +
          negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
            (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
              (1 / 2 : ℝ) * dot e (A.mulVec e)) ≤
          ENNReal.ofReal (C * r ^ (1 - γ))) →
      ∀ (c : Vec d) (r : ℝ), R ≤ r → euclideanNorm c ≤ r →
        GaussianAverageBounds a A (correctedField S a) c r (C' * C / ((d : ℝ) + γ) * r ^ (-γ)) := by
  obtain ⟨C', hC', hU⟩ := p321_unit_bounds (Λ := Λ) hd
  refine ⟨C', hC', ?_⟩
  intro P S a A R C γ hC hγ hR hint h85 c r hRr hc ξ
  have hr : 0 < r := hR.trans_le hRr
  have hΦ := integrable_heatKernel c hr
  have hint' : ∀ i : Fin d, Integrable (fun x => heatKernel c r x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)) :=
    fun i => hint i c r hr
  -- fill I1: the three integrabilities for every direction
  have hI : ∀ η : Vec d,
      Integrable (fun x => heatKernel c r x • correctedField S a η x) ∧
      Integrable (fun x => heatKernel c r x • (a x).mulVec (correctedField S a η x)) ∧
      Integrable (fun x => heatKernel c r x *
        dot (correctedField S a η x) ((a x).mulVec (correctedField S a η x))) := by
    intro η
    have hGm : AEMeasurable (correctedField S a η) volume := by
      unfold correctedField
      exact Finset.aemeasurable_fun_sum _ fun i _ =>
        (aemeasurable_correctedCoordinate S (a := a) i).const_smul (η i)
    have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S c hr hint' η
    exact ⟨integrable_mask_smul (heatKernel_nonneg c r) hΦ hGm hG2,
      integrable_mask_smul (heatKernel_nonneg c r) hΦ (aemeasurable_mulVec a hGm)
        (integrable_mask_mul_euclideanSq_mulVec a (heatKernel_nonneg c r) hΦ hGm hG2),
      integrable_mask_mul_dot_mulVec a (heatKernel_nonneg c r) hΦ hGm hGm hG2 hG2⟩
  obtain ⟨e, he, hξ⟩ := p321_exists_unit hd ξ
  set t := euclideanNorm ξ with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  obtain ⟨i1, i2, i3⟩ := hI ξ
  obtain ⟨j1, j2, j3⟩ := hI e
  -- steps 3-5 for the unit direction `e`
  have hgrad : ∀ x, (S.linearize.corrector e).grad a x = correctedField S a e x - e := fun x => by
    rw [correctedField_eq_linearize]
    abel
  have hadd : ∀ x, e + (S.linearize.corrector e).grad a x = correctedField S a e x := fun x => by
    rw [correctedField_eq_linearize]
  obtain ⟨u1, u2, u3⟩ := hU a A (correctedField S a e) e c r C γ hr hc hC hγ j1 j2 j3
    fun s hs => by
      have hsr : R ≤ s * r := hRr.trans (le_mul_of_one_le_left (hR.trans_le hRr).le hs.le)
      have h := h85 (s * r) hsr e he
      simp only [hadd] at h
      rw [show (S.linearize.corrector e).grad a = fun x => correctedField S a e x - e from
        funext hgrad] at h
      refine le_trans ?_ h
      gcongr
      exact le_add_self
  set E := C' * C / ((d : ℝ) + γ) * r ^ (-γ) with hE
  refine ⟨i1, i2, i3, ?_, ?_, ?_⟩
  · rw [hξ]
    simp only [p321_correctedField_smul, smul_comm (heatKernel c r _) t]
    rw [integral_smul, ← smul_sub, euclideanNorm_smul_eq_abs_mul, abs_of_nonneg ht0]
    nlinarith [mul_le_mul_of_nonneg_left u1 ht0, mul_le_mul_of_nonneg_left u2 ht0]
  · rw [hξ]
    simp only [p321_correctedField_smul, Matrix.mulVec_smul, smul_comm (heatKernel c r _) t]
    rw [integral_smul, ← smul_sub, euclideanNorm_smul_eq_abs_mul, abs_of_nonneg ht0]
    nlinarith [mul_le_mul_of_nonneg_left u1 ht0, mul_le_mul_of_nonneg_left u2 ht0]
  · rw [hξ]
    simp only [p321_correctedField_smul, Matrix.mulVec_smul, p321_dot_smul]
    have h1 : (fun x => heatKernel c r x * (t ^ 2 *
        dot (correctedField S a e x) ((a x).mulVec (correctedField S a e x)))) =
        fun x => t ^ 2 * (heatKernel c r x *
          dot (correctedField S a e x) ((a x).mulVec (correctedField S a e x))) := by
      funext x
      ring
    rw [h1, integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
    have := mul_le_mul_of_nonneg_left u3 (sq_nonneg t)
    linarith

/-! ## Step 6: Proposition 3.21 -/

/-- **Proposition 3.21 by the printed proof**, for `d ≥ 2` and `Λ > 1`, with constants chosen
before the law (AKM 7163-7203): for `τ ∈ (0, d)`, Lemma 3.17 at `s = τ` gives (3.85) above the
scale `X_τ ≤ O_τ(C)` with exponent `1 − β(d − τ)`; Lemma 3.22 with `β = 2d`, `k = 1` and the
Gaussian `ψ`, for which (3.104) holds with `A(d)`, gives (3.101)–(3.103) at `Φ_{c,r}`, `|c| ≤ r`,
`r ≥ X_τ`, with error `C r^{-δ}`, `δ = β(d − τ)`. At a centre `z`, the bounds are those at
`z − k`, `k` the lattice point nearest to `z`, for the translated field `T_k a`, by stationarity,
above the scale `max(X_τ(T_k a), √d)` (fills F3/F4).

This form states the exponent of the proof, `μ(τ) = β(d − τ)` with `β > 0` the exponent constant
of Lemma 3.17 (AKM 7163-7203); `proposition_3_21_printed` below is the same result with `μ` left
existential. The bounds hold for every homogenization datum `S`: this form is
`proposition_3_21_printed_rate_forall`, and `proposition_3_21_printed_rate` below takes the datum
of `homogenizationDataExists`. -/
theorem proposition_3_21_printed_rate_forall (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (β * ((d : ℝ) - τ)) := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨β, C, ε, D, α, hβ, hC, -, -, -, h317⟩ := lemma_3_17 d hd Λ hΛ
  choose! δf Af Cαf Csf hprop using h317
  obtain ⟨C', hC', hD⟩ := p321_gaussianAverageBounds (Λ := Λ) hd1
  refine ⟨β, hβ, fun τ => max ((2 : ℝ) ^ τ⁻¹ * max (Csf τ) (Real.sqrt d / Real.log 2 ^ τ⁻¹))
      (C' * C / ((d : ℝ) + β * ((d : ℝ) - τ))), ?_, ?_⟩
  · intro τ hτ hτd
    have hγ : 0 < β * ((d : ℝ) - τ) := mul_pos hβ (sub_pos.mpr hτd)
    exact lt_max_of_lt_right (div_pos (mul_pos hC' hC) (by linarith))
  intro P hP
  have : IsProbabilityMeasure P := hP.1
  intro S τ hτ hτd
  obtain ⟨-, -, -, -, -, hlaw⟩ := hprop τ hτ hτd
  obtain ⟨X, Y, hXos, hX1, -, hev⟩ := hlaw P hP S
  set γ := β * ((d : ℝ) - τ) with hγdef
  have hγ : 0 < γ := mul_pos hβ (sub_pos.mpr hτd)
  have hid := p321_homogenized_eq_homogenizedMatrix hP (by linarith) S
  -- steps 1-5 above the scale `X_τ`
  have hgood : ∀ᵐ a ∂P, ∀ (c : Vec d) (r : ℝ), X a ≤ r → euclideanNorm c ≤ r →
      GaussianAverageBounds a S.homogenized (correctedField S a) c r
        (C' * C / ((d : ℝ) + γ) * r ^ (-γ)) := by
    filter_upwards [hev, ae_integrable_heatKernel_mul_euclideanSq_correctorColumn hd hΛ hP S]
      with a ha hia
    rw [hid]
    exact hD S a (homogenizedMatrix P) (X a) C γ hC.le hγ (one_pos.trans_le (hX1 a)) hia
      fun r hr e he => (ha.2.2.1 r hr e he).1
  -- fills F3/F4: every centre, by stationarity
  have hTmp : ∀ k : LatticeIndex d, MeasurePreserving (translate (latticeShift k)) P P :=
    fun k => ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  have hXm : Measurable X := hXos.1
  refine ⟨fun a z => max (X (translate (latticeShift (latticeRound z)) a)) (Real.sqrt d),
    ?_, fun z => ⟨?_, ?_⟩⟩
  · -- joint measurability
    have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        max (X (translate (latticeShift q.2) q.1)) (Real.sqrt d) :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          max (X (translate (latticeShift q.2) q.1)) (Real.sqrt d)) fun k =>
        (hXm.comp (measurable_translateCoefficient (latticeShift k))).max measurable_const
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · -- the stochastic integrability of the scale
    have hconst : OsBound P (fun _ : CoefficientField d Λ => Real.sqrt d) τ
        (Real.sqrt d / Real.log 2 ^ τ⁻¹) :=
      osBound_of_le_const measurable_const hτ (Real.sqrt_pos.mpr hdpos)
        (Eventually.of_forall fun _ => le_rfl)
    exact (osBound_max (hXos.comp_measurePreserving (hTmp (latticeRound z))) hconst).mono_scale
      (le_max_left _ _)
  · -- the bounds
    set k := latticeRound z with hk
    filter_upwards [(hTmp k).quasiMeasurePreserving.ae hgood,
      ae_correctedField_add_latticeShift_all S k] with a ha hst
    intro r hr1 hXr
    set a' := translate (latticeShift k) a with ha'
    have hr0 : 0 < r := one_pos.trans_le hr1
    have hx : euclideanNorm (z - latticeShift k) ≤ r :=
      (euclideanNorm_sub_latticeRound_le z).trans ((le_max_right _ _).trans hXr)
    have hg := ha (z - latticeShift k) r ((le_max_left _ _).trans hXr) hx
    have htr := gaussianAverageBounds_of_translate (G := correctedField S a)
      (G' := correctedField S a') (latticeShift k) hst hg
    exact htr.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))


/-- **Proposition 3.21 by the printed proof**, with the exponent `μ(τ) = β(d − τ)` of the proof:
`proposition_3_21_printed_rate_forall` at the homogenization datum of `homogenizationDataExists`. -/
theorem proposition_3_21_printed_rate (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (β * ((d : ℝ) - τ)) := by
  obtain ⟨β, hβ, C, hC, h⟩ := proposition_3_21_printed_rate_forall d hd Λ hΛ
  refine ⟨β, hβ, C, hC, fun P hP => ?_⟩
  obtain ⟨S⟩ := homogenizationDataExists d hd Λ hΛ P hP
  exact ⟨S, h P hP S⟩

/-- **Proposition 3.21 by the printed proof**, with the exponent left existential: the
statement of `proposition_3_21_printed_rate` with `μ(τ) = β(d − τ)`. -/
theorem proposition_3_21_printed (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ C μ : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ) := by
  obtain ⟨β, hβ, C, hC, h⟩ := proposition_3_21_printed_rate d hd Λ hΛ
  exact ⟨C, fun τ => β * ((d : ℝ) - τ),
    fun τ hτ hτd => ⟨hC τ hτ hτd, mul_pos hβ (sub_pos.mpr hτd)⟩, h⟩

end QSH
