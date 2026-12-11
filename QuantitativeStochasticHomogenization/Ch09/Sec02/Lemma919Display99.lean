import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display101
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorStationaryUniqueness
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellIntegration
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPotentialTranslation
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62PlanarOscillation

/-!
# Lemma 9.19, Step 1: (9.99), the flux correctors on the balls `E_{t′,r}`, `d > 2`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23967-23996:

"Next, Proposition 6.2 for the flux correctors and Lemma A.4 yield, for t′ ⩽ t + s − 1,
(∫_1^∞ r^{d+1} exp(−2(β − α) r²/4) ‖f(t′, ·, y)‖²_{L̲²(E_{t′,r})} dr)^{1/2}
⩽ O_{2+δ}(C) if d > 2, O_σ(C log^{1/2}(1 + t′)) if d = 2, (9.99)
where E_{t′,r} := B_{r√(t+s−t′)}(x) if t + s − t′ ⩽ t′, B_{r√t′}(y) if t + s − t′ > t′."

Here `f(t′, z, y) = Σ_{k,i,j} |S_{e_k,ij}(z) − (S_{e_k,ij})_{E_{t′}}|` (the flux correctors centred at their
averages over `E_{t′} = E_{t′,1}`, `fluxAverage919`), with the weight of `Γ₂` (`greenTailLpNorm 2`,
RULING c95e Q4), in the form of the hypothesis `h99` of `display_9_100` / `display_9_101`.

The case `d > 2` (`Λ > 1`): Proposition 6.2 (`proposition_6_2_stationary`) gives the stationary flux
correctors `S_{e_k}` with `‖S_{e_k}‖_{L²(□₀)} ⩽ O_{2+δ}(C)`. By stationarity the cell norms over the
cells `z + □₀` have the law of the one over `□₀`, and Lemma A.4 (in the form of the series of
`osBound_tsum_of_summable_scale`) bounds the Gaussian-weighted energy
`∫ Φ(λ²ρ², z − c)|S_{e_k}(z)|² dz ⩽ O_{1+δ/2}(C)` (`aeOsBound_gaussEnergy_stationary`). The weight of the
tail and the centring at the averages over `B_ρ(c)` are bounded by that Gaussian deterministically
(`greenTailLpNorm_flux_le`).

* `greenTailLpNorm_flux_le`: the deterministic bound of the tail by the Gaussian energies.
* `aeOsBound_gaussEnergy_stationary`: the Gaussian energy of a stationary flux corrector.
* `display_9_99_three`: (9.99) for `d > 2`, `Λ > 1`, at every exponent `σ ⩽ 2`, on every ball
  `B_ρ(c)`, `ρ ⩾ 1`.
* `h99_three`: (9.99) in the form of the hypothesis `h99` of `display_9_101`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## Deterministic part -/

/-- Jensen for the set average, in `ℝ≥0∞`: `((f)_B)² ⩽ |B|⁻¹ ∫_B f²`. -/
theorem ofReal_sq_setAverage_le {B : Set (Vec d)} (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    {f : Vec d → ℝ} (hf : Measurable f) :
    ENNReal.ofReal ((⨍ w in B, f w) ^ 2) ≤
      (volume B)⁻¹ * ∫⁻ w in B, ENNReal.ofReal (f w ^ 2) := by
  by_cases hi : IntegrableOn (fun w => f w ^ 2) B
  · have hL2 : MemLp f 2 (volume.restrict B) :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi
    have : IsFiniteMeasure (volume.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hBt⟩
    have hfi : IntegrableOn f B := hL2.integrable (by norm_num)
    have hJ : (⨍ w in B, f w) ^ 2 ≤ ⨍ w in B, f w ^ 2 :=
      (Even.convexOn_pow (n := 2) even_two).map_set_average_le
        (continuous_pow 2).continuousOn isClosed_univ hB0 hBt
        (ae_of_all _ fun _ => mem_univ _) hfi hi
    calc ENNReal.ofReal ((⨍ w in B, f w) ^ 2) ≤ ENNReal.ofReal (⨍ w in B, f w ^ 2) :=
          ENNReal.ofReal_le_ofReal hJ
      _ = (volume B)⁻¹ * ∫⁻ w in B, ENNReal.ofReal (f w ^ 2) := by
          rw [setAverage_eq, smul_eq_mul, measureReal_def,
            ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
            ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
            ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBt), ENNReal.ofReal_toReal hBt]
  · have htop : ∫⁻ w in B, ENNReal.ofReal (f w ^ 2) = ⊤ := by
      by_contra h
      exact hi ⟨(hf.pow_const 2).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
        exact lt_top_iff_ne_top.2 h⟩
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hBt)]
    exact le_top

/-- `(Σ_{k,i,j} |u_{kij} − v_{kij}|)² ⩽ 2d³ Σ_k (Σ_{ij} u_{kij}² + Σ_{ij} v_{kij}²)`. -/
theorem sq_sum_abs_sub_le (u v : Fin d → Fin d → Fin d → ℝ) :
    (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |u k i j - v k i j|) ^ 2 ≤
      2 * (d : ℝ) ^ 3 * ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d, u k i j * u k i j +
        ∑ i : Fin d, ∑ j : Fin d, v k i j * v k i j) := by
  have cs : ∀ (g : Fin d → ℝ), (∑ i : Fin d, g i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, g i ^ 2 := by
    intro g
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := g)
    simpa using h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |u k i j - v k i j|) ^ 2
      ≤ (d : ℝ) * ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d, |u k i j - v k i j|) ^ 2 := cs _
    _ ≤ (d : ℝ) * ∑ k : Fin d, ((d : ℝ) * ∑ i : Fin d, (∑ j : Fin d, |u k i j - v k i j|) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => cs _) hd0
    _ ≤ (d : ℝ) * ∑ k : Fin d, ((d : ℝ) * ∑ i : Fin d,
          ((d : ℝ) * ∑ j : Fin d, |u k i j - v k i j| ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => cs _) hd0) hd0
    _ ≤ (d : ℝ) * ∑ k : Fin d, ((d : ℝ) * ∑ i : Fin d,
          ((d : ℝ) * ∑ j : Fin d, (2 * (u k i j * u k i j) + 2 * (v k i j * v k i j)))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hd0) hd0) hd0
        rw [sq_abs]
        nlinarith [sq_nonneg (u k i j + v k i j)]
    _ = 2 * (d : ℝ) ^ 3 * ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d, u k i j * u k i j +
        ∑ i : Fin d, ∑ j : Fin d, v k i j * v k i j) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;>
        · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_
          ring

/-- On `B_{rρ}(c)`: `1 ⩽ e^{γr²} e^{−γ|z − c|²/ρ²}`. -/
theorem one_le_exp_ball {γ r ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) {c z : Vec d}
    (hz : z ∈ ball c (r * ρ)) :
    1 ≤ Real.exp (γ * r ^ 2) * Real.exp (-(γ * euclideanSq (z - c)) / ρ ^ 2) := by
  rw [← Real.exp_add, Real.one_le_exp_iff]
  have hz' : euclideanNorm (z - c) < r * ρ := hz
  have hn0 : 0 ≤ euclideanNorm (z - c) := Real.sqrt_nonneg _
  have hsq : euclideanSq (z - c) ≤ (r * ρ) ^ 2 := by
    rw [euclideanSq_eq_euclideanNorm_sq]
    exact pow_le_pow_left₀ hn0 hz'.le 2
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have : γ * euclideanSq (z - c) / ρ ^ 2 ≤ γ * r ^ 2 := by
    rw [div_le_iff₀ hρ2]
    nlinarith [mul_le_mul_of_nonneg_left hsq hγ]
  rw [neg_div]
  linarith

/-- The Gaussian majorant: with `λ = 1 + γ⁻¹`,
`e^{−γ|z − c|²/ρ²} ⩽ (4πλ²ρ²)^{d/2} Φ(λ²ρ², z − c)` (`heatKernel c (λρ)`). -/
theorem exp_le_heatKernel {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (c z : Vec d) :
    Real.exp (-(γ * euclideanSq (z - c)) / ρ ^ 2) ≤
      (4 * Real.pi * ((1 + γ⁻¹) * ρ) ^ 2) ^ ((d : ℝ) / 2) * heatKernel c ((1 + γ⁻¹) * ρ) z := by
  set l := 1 + γ⁻¹ with hl
  have hl1 : 1 ≤ l := by rw [hl]; linarith [inv_pos.2 hγ]
  have hlγ : 1 ≤ l * γ := by rw [hl, add_mul, inv_mul_cancel₀ hγ.ne']; linarith
  have hA : 0 < 4 * Real.pi * (l * ρ) ^ 2 := by positivity
  unfold heatKernel euclideanHeatKernel
  rw [← mul_assoc, ← Real.rpow_add hA, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_mul]
  refine Real.exp_le_exp.2 ?_
  have hs : 0 ≤ euclideanSq (z - c) := euclideanSq_nonneg _
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h4 : 1 ≤ 4 * l ^ 2 * γ := by nlinarith
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hρ2]
  have : euclideanSq (z - c) * ρ ^ 2 ≤ γ * euclideanSq (z - c) * (4 * (l * ρ) ^ 2) := by
    have : euclideanSq (z - c) * ρ ^ 2 * 1 ≤ euclideanSq (z - c) * ρ ^ 2 * (4 * l ^ 2 * γ) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith
  linarith

/-- The scale factor `λ = 1 + (κ/8)⁻¹` of the Gaussian majorant of the tail of `Γ₂`. -/
def tailScale (κ : ℝ) : ℝ := 1 + (κ / 8)⁻¹

/-- The constant of `greenTailLpNorm_flux_le`:
`4d³|B_1|⁻¹(4πλ²)^{d/2} ∫_0^∞ r^{d+1}e^{−κr²/8} dr`. -/
def tailFluxConst (d : ℕ) (κ : ℝ) : ℝ :=
  4 * (d : ℝ) ^ 3 * ((volume (ball (0 : Vec d) 1)).toReal)⁻¹ *
    (4 * Real.pi * tailScale κ ^ 2) ^ ((d : ℝ) / 2) *
    ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2)

theorem tailFluxConst_nonneg (d : ℕ) (κ : ℝ) : 0 ≤ tailFluxConst d κ := by
  unfold tailFluxConst
  have hI : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  have : 0 ≤ ((volume (ball (0 : Vec d) 1)).toReal)⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  positivity

theorem continuous_entry_mat (i j : Fin d) : Continuous (fun M : Mat d => M i j) := by
  change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
  exact (continuous_apply j).comp (continuous_apply i)

/-- `Σ_{ij} f_{ij}²` in `ℝ≥0∞`. -/
theorem ofReal_sum_sum_mul_self (f : Fin d → Fin d → ℝ) :
    ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d, f i j * f i j) =
      ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal (f i j ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (f i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_self_nonneg (f i j))]
  exact Finset.sum_congr rfl fun j _ => by rw [sq]

theorem measurable_frobeniusSq_comp {α : Type*} [MeasurableSpace α] {U : α → Mat d}
    (hU : Measurable U) : Measurable fun x => frobeniusSq (U x) := by
  unfold frobeniusSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable fun x => U x i j := (continuous_entry_mat i j).measurable.comp hU
  exact h.mul h

/-- **The tail of `Γ₂` of the centred flux correctors, deterministically.** For matrix fields `U_k`
and `f = Σ_{k,i,j} |U_{k,ij} − (U_{k,ij})_{B_ρ(c)}|`, `ρ ⩾ 1`:
`greenTailLpNorm 2 κ ρ c f ⩽ (C(d, κ) Σ_k ∫ Φ(λ²ρ², z − c)|U_k(z)|² dz)^{1/2}`. -/
theorem greenTailLpNorm_flux_le {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) (c : Vec d)
    (U : Fin d → Vec d → Mat d) (hU : ∀ k, Measurable (U k))
    (hi : ∀ k, Integrable (fun x => heatKernel c (tailScale κ * ρ) x * frobeniusSq (U k x))) :
    greenTailLpNorm 2 κ ρ c
        (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |U k z i j - ⨍ w in ball c ρ, U k w i j|) ≤
      ENNReal.ofReal (Real.sqrt (tailFluxConst d κ *
        ∑ k : Fin d, ∫ x, heatKernel c (tailScale κ * ρ) x * frobeniusSq (U k x))) := by
  set l := tailScale κ with hl
  set γ := κ / 8 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hρ0 : 0 < ρ := by linarith
  set h : Vec d → ℝ := heatKernel c (l * ρ) with hh
  set g : Fin d → Vec d → ℝ := fun k z => frobeniusSq (U k z) with hg
  set G : Fin d → ℝ := fun k => ∫ x, h x * g k x with hG
  set A : Fin d → Fin d → Fin d → ℝ := fun k i j => ⨍ w in ball c ρ, U k w i j with hA
  set a : Fin d → ℝ := fun k => ∑ i : Fin d, ∑ j : Fin d, A k i j * A k i j with ha
  set F : Vec d → ℝ := fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |U k z i j - A k i j|
    with hF
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos)
    (volume_ball_ne_top' 0 1)
  set V := ρ ^ d * ω with hV
  have hV0 : 0 < V := by positivity
  set I := ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2) with hI
  have hl0 : 0 < l := by rw [hl, tailScale]; positivity
  set P4 := (4 * Real.pi * l ^ 2) ^ ((d : ℝ) / 2) with hP4
  have hP40 : 0 < P4 := by rw [hP4]; positivity
  have hg0 : ∀ k z, 0 ≤ g k z := fun k z => by
    simp only [hg, frobeniusSq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hh0 : ∀ z, 0 ≤ h z := fun z => (heatKernel_pos c (by rw [hl, tailScale]; positivity) z).le
  have hG0 : ∀ k, 0 ≤ G k := fun k => integral_nonneg fun z => mul_nonneg (hh0 z) (hg0 k z)
  have hgm : ∀ k, Measurable (g k) := fun k => measurable_frobeniusSq_comp (hU k)
  have hUm : ∀ k i j, Measurable fun z => U k z i j := fun k i j =>
    (continuous_entry_mat i j).measurable.comp (hU k)
  have hFm : Measurable F := Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ((hUm k i j).sub measurable_const).abs
  have hBρ0 := volume_ball_ne_zero' c hρ0
  have hBρt := volume_ball_ne_top' c ρ
  have hvolρ : (volume (ball c ρ))⁻¹ = ENNReal.ofReal V⁻¹ := by
    rw [volume_ball_eq_ofReal_pow_mul c hρ0, ENNReal.ofReal_inv_of_pos hV0, hV,
      ENNReal.ofReal_mul (by positivity), hω, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 1)]
  -- (c) the averages
  have hav : ∀ k, ENNReal.ofReal (a k) ≤
      (volume (ball c ρ))⁻¹ * ∫⁻ z in ball c ρ, ENNReal.ofReal (g k z) := by
    intro k
    have e1 : ENNReal.ofReal (a k) = ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal ((A k i j) ^ 2) :=
      ofReal_sum_sum_mul_self (A k)
    have e2 : ∫⁻ z in ball c ρ, ENNReal.ofReal (g k z) =
        ∑ i : Fin d, ∑ j : Fin d, ∫⁻ z in ball c ρ, ENNReal.ofReal (U k z i j ^ 2) := by
      have : ∀ z, ENNReal.ofReal (g k z) =
          ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal (U k z i j ^ 2) := fun z =>
        ofReal_sum_sum_mul_self (fun i j => U k z i j)
      simp only [this]
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        ((hUm k i j).pow_const 2).ennreal_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact lintegral_finsetSum _ fun j _ =>
        ((hUm k i j).pow_const 2).ennreal_ofReal
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ofReal_sq_setAverage_le hBρ0 hBρt (hUm k i j)
  -- (e) the Gaussian majorant on `B_{rρ}(c)`
  have hgauss : ∀ k, ∀ r : ℝ, 0 < r → ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (g k z) ≤
      ENNReal.ofReal (Real.exp (γ * r ^ 2) * (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * G k) := by
    intro k r hr
    set E := Real.exp (γ * r ^ 2) * (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) with hE
    have hE0 : 0 ≤ E := by positivity
    calc ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (g k z)
        ≤ ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (E * (h z * g k z)) := by
          refine setLIntegral_mono' (measurableSet_ball c (r * ρ)) fun z hz => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := one_le_exp_ball (d := d) hγ0.le hρ0 hz
          have h2 := exp_le_heatKernel (d := d) hγ0 hρ0 c z
          have h2' : Real.exp (-(γ * euclideanSq (z - c)) / ρ ^ 2) ≤
              (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * h z := by
            rw [hh, hl, tailScale, ← hγ]; exact h2
          have h3 : 1 ≤ E * h z := by
            rw [hE, mul_assoc]
            exact h1.trans (mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le)
          nlinarith [hg0 k z]
      _ ≤ ∫⁻ z, ENNReal.ofReal (E * (h z * g k z)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (E * G k) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hi k).const_mul E)
            (ae_of_all _ fun z => mul_nonneg hE0 (mul_nonneg (hh0 z) (hg0 k z))),
            integral_const_mul]
  -- the scalar identity `V⁻¹(4πλ²ρ²)^{d/2} = |B_1|⁻¹(4πλ²)^{d/2}`
  have hscal : V⁻¹ * (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) = ω⁻¹ * P4 := by
    have h1 : (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) =
        P4 * (ρ ^ 2) ^ ((d : ℝ) / 2) := by
      rw [hP4, ← Real.mul_rpow (by positivity) (by positivity)]
      ring_nf
    have h2 : (ρ ^ 2) ^ ((d : ℝ) / 2) = ρ ^ d := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast ρ d]
      congr 1
      push_cast
      ring
    rw [h1, h2, hV]
    field_simp
  -- the bound at one radius `r > 1`
  have hrad : ∀ r : ℝ, 1 < r → (volume (ball c (r * ρ)))⁻¹ *
      ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (F z ^ 2) ≤
      ENNReal.ofReal (4 * (d : ℝ) ^ 3 * ω⁻¹ * P4 * Real.exp (γ * r ^ 2) * ∑ k : Fin d, G k) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hrρ : 0 < r * ρ := mul_pos hr0 hρ0
    have hB0 := volume_ball_ne_zero' c hrρ
    have hBt := volume_ball_ne_top' c (r * ρ)
    have hsub : ball c ρ ⊆ ball c (r * ρ) := fun z hz =>
      lt_of_lt_of_le hz (le_mul_of_one_le_left hρ0.le hr.le)
    have hinv : (volume (ball c (r * ρ)))⁻¹ ≤ (volume (ball c ρ))⁻¹ :=
      ENNReal.inv_le_inv.2 (measure_mono hsub)
    set X : Fin d → ℝ≥0∞ := fun k => ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (g k z) with hX
    -- pointwise
    have hpt : ∀ z, ENNReal.ofReal (F z ^ 2) ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
        ∑ k : Fin d, (ENNReal.ofReal (g k z) + ENNReal.ofReal (a k)) := by
      intro z
      have h := sq_sum_abs_sub_le (fun k i j => U k z i j) A
      have ha0 : ∀ k, 0 ≤ a k := fun k =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
      calc ENNReal.ofReal (F z ^ 2)
          ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 3 * ∑ k : Fin d, (g k z + a k)) :=
            ENNReal.ofReal_le_ofReal h
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ =>
              add_nonneg (hg0 k z) (ha0 k)]
            congr 1
            exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_add (hg0 k z) (ha0 k)
    have hint : ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (F z ^ 2) ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
          ∑ k : Fin d, (X k + ENNReal.ofReal (a k) * volume (ball c (r * ρ))) := by
      calc ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (F z ^ 2)
          ≤ ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
              ∑ k : Fin d, (ENNReal.ofReal (g k z) + ENNReal.ofReal (a k)) :=
            setLIntegral_mono' (measurableSet_ball c (r * ρ)) fun z _ => hpt z
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum _ fun k _ => (hgm k).ennreal_ofReal.add_const _]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    have hXk : ∀ k, X k ≤ ENNReal.ofReal (Real.exp (γ * r ^ 2) *
        (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * G k) := fun k => hgauss k r hr0
    have hak : ∀ k, ENNReal.ofReal (a k) ≤ (volume (ball c ρ))⁻¹ * X k := fun k =>
      (hav k).trans (mul_le_mul' le_rfl (lintegral_mono_set hsub))
    calc (volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (F z ^ 2)
        ≤ (volume (ball c (r * ρ)))⁻¹ * (ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
          ∑ k : Fin d, (X k + ENNReal.ofReal (a k) * volume (ball c (r * ρ)))) :=
          mul_le_mul' le_rfl hint
      _ = ENNReal.ofReal (2 * (d : ℝ) ^ 3) * ∑ k : Fin d,
            ((volume (ball c (r * ρ)))⁻¹ * X k + ENNReal.ofReal (a k)) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add, mul_comm (ENNReal.ofReal (a k)), ← mul_assoc,
            ENNReal.inv_mul_cancel hB0 hBt, one_mul]
      _ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 3) * ∑ k : Fin d,
            (2 * (ENNReal.ofReal V⁻¹ * ENNReal.ofReal (Real.exp (γ * r ^ 2) *
              (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * G k))) := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => ?_)
          rw [two_mul, ← hvolρ]
          exact add_le_add (mul_le_mul' hinv (hXk k))
            ((hak k).trans (mul_le_mul' le_rfl (hXk k)))
      _ = ENNReal.ofReal (4 * (d : ℝ) ^ 3 * ω⁻¹ * P4 * Real.exp (γ * r ^ 2) *
            ∑ k : Fin d, G k) := by
          have e : ∀ k : Fin d, 2 * (ENNReal.ofReal V⁻¹ * ENNReal.ofReal (Real.exp (γ * r ^ 2) *
              (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * G k)) =
              ENNReal.ofReal (2 * (V⁻¹ * (Real.exp (γ * r ^ 2) *
                (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * G k))) := by
            intro k
            rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
              ENNReal.ofReal_mul (show (0 : ℝ) ≤ V⁻¹ by positivity), ENNReal.ofReal_ofNat]
          simp only [e]
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by have := hG0 k; positivity,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have := hscal
          calc 2 * (d : ℝ) ^ 3 * (2 * (V⁻¹ * (Real.exp (γ * r ^ 2) *
                (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2) * G k)))
              = 4 * (d : ℝ) ^ 3 * (V⁻¹ * (4 * Real.pi * (l * ρ) ^ 2) ^ ((d : ℝ) / 2)) *
                  Real.exp (γ * r ^ 2) * G k := by ring
            _ = _ := by rw [this]; ring
  -- the integral over `r`
  have hIi : IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2))
      (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by positivity)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  set K1 := 4 * (d : ℝ) ^ 3 * ω⁻¹ * P4 * ∑ k : Fin d, G k with hK1
  have hK10 : 0 ≤ K1 := by
    rw [hK1]; have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hG0 k; positivity
  have htail : ∫⁻ q, ENNReal.ofReal (F q.2 ^ 2) ∂(tailMeasure κ ρ c) ≤
      ENNReal.ofReal (K1 * I) := by
    rw [lintegral_tailMeasure hρ0 c (hFm.pow_const 2).ennreal_ofReal]
    calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (tailW d κ r) *
          ((volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (F z ^ 2))
        ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal
            (K1 * (r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
          have hr1 : 1 < r := hr
          have hr0 : 0 < r := by linarith
          have hW0 : 0 ≤ tailW d κ r := by unfold tailW; positivity
          calc ENNReal.ofReal (tailW d κ r) * ((volume (ball c (r * ρ)))⁻¹ *
                ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (F z ^ 2))
              ≤ ENNReal.ofReal (tailW d κ r) * ENNReal.ofReal (4 * (d : ℝ) ^ 3 * ω⁻¹ * P4 *
                  Real.exp (γ * r ^ 2) * ∑ k : Fin d, G k) := mul_le_mul' le_rfl (hrad r hr1)
            _ = ENNReal.ofReal (K1 * (r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2))) := by
                rw [← ENNReal.ofReal_mul hW0]
                congr 1
                have hp : r ^ ((d : ℝ) + 1) = r ^ (d + 1) := by
                  rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
                have hexp : Real.exp (-(2 * κ * r ^ 2) / 8) * Real.exp (γ * r ^ 2) =
                    Real.exp (-(κ / 8) * r ^ 2) := by
                  rw [← Real.exp_add, hγ]; congr 1; ring
                rw [hp, hK1, tailW, ← hexp]
                ring
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
            (K1 * (r ^ ((d : ℝ) + 1) * Real.exp (-(κ / 8) * r ^ 2))) :=
          lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
      _ = ENNReal.ofReal (K1 * I) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hIi.const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr =>
              mul_nonneg hK10 (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _)
                (Real.exp_pos _).le))), integral_const_mul]
  have hconst : K1 * I = tailFluxConst d κ * ∑ k : Fin d, G k := by
    rw [hK1, tailFluxConst, ← hl, ← hω, ← hP4, ← hI]; ring
  rw [greenTailLpNorm_two_eq hρ0 c hFm]
  calc (∫⁻ q, ENNReal.ofReal (F q.2 ^ 2) ∂(tailMeasure κ ρ c)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (K1 * I)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow htail (by norm_num)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK10 hI0) (by norm_num),
          ← Real.sqrt_eq_rpow, hconst]

/-! ## Stochastic part, `d > 2`: Proposition 6.2, stationarity and Lemma A.4 -/

/-- **The Gaussian energy of a stationary flux corrector** (Proposition 6.2 and Lemma A.4): if the
potential of `T` is stationary, square integrable on `□₀` almost surely, and
`‖T‖_{L²(□₀)} ⩽ O_s(C)`, `s ⩾ 2`, then for every `y` and `r ⩾ 1`,
`∫ Φ(r², x − y)|T(x)|² dx ⩽ O_{s/2}(C_d C²)`: by stationarity the norm over the cell `z + □₀` is the
norm over `□₀` of the translated field, which has the same law, and the cells are summed with the
Gaussian weights (`osBound_tsum_of_summable_scale`, Lemma A.4 for a series). -/
theorem aeOsBound_gaussEnergy_stationary {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {e : Vec d} {φ : Corrector P e} (T : FluxCorrector φ) {s C : ℝ}
    (hs : 2 ≤ s) (hC : 0 < C)
    (hst : ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x)
    (hint : ∀ᵐ a ∂P, IntegrableOn (fun x => frobeniusSq (T.potential a x)) (unitCell d) volume)
    (hW : OsBound P (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x))) s C)
    (y : Vec d) {r : ℝ} (hr : 1 ≤ r) :
    (∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x * frobeniusSq (T.potential a x))) ∧
      OsBound P (fun a => ∫ x, heatKernel y r x * frobeniusSq (T.potential a x)) (s / 2)
        (gaussianLatticeCellSumBound d * C ^ 2) := by
  have : IsProbabilityMeasure P := hP.1
  set W : CoefficientField d Λ → ℝ :=
    fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x)) with hWdef
  have hmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hWz : ∀ z : LatticeIndex d, OsBound P (fun a => W (translate (latticeShift z) a)) s C :=
    fun z => hW.comp_measurePreserving (hmp z)
  have hW0 : ∀ a, 0 ≤ W a := fun a => Real.sqrt_nonneg _
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hwpos (z : LatticeIndex d) : 0 < gaussianLatticeCellWeight y r z := by
    unfold gaussianLatticeCellWeight
    exact mul_pos (gaussianLatticeCellFactor_pos d)
      (heatKernel_pos y (show 0 < 2 * r by positivity) (latticeShift z))
  have hscales : Summable (fun z => gaussianLatticeCellWeight y r z * C ^ 2) :=
    (summable_gaussianLatticeCellWeight y hr0).mul_right (C ^ 2)
  have hscalespos : 0 < ∑' z, gaussianLatticeCellWeight y r z * C ^ 2 :=
    hscales.tsum_pos (fun z => (mul_pos (hwpos z) (sq_pos_of_pos hC)).le) 0
      (mul_pos (hwpos 0) (sq_pos_of_pos hC))
  have hseries := osBound_tsum_of_summable_scale (P := P)
    (X := fun z a => gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) ^ 2)
    (θ := fun z => gaussianLatticeCellWeight y r z * C ^ 2)
    (s := s / 2) (by linarith)
    (fun z a => mul_nonneg (hwpos z).le (sq_nonneg _)) hscales hscalespos
    (fun z => by
      have h := ((hWz z).rpow (fun a => hW0 _) (by norm_num : (0 : ℝ) < 2)).const_mul (hwpos z)
      convert h using 1 <;> norm_num [Real.rpow_two])
  -- the cells
  have hintz : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, IntegrableOn
      (fun x => frobeniusSq (T.potential (translate (latticeShift z) a) x)) (unitCell d) volume :=
    ae_all_iff.2 fun z => ae_of_ae_map (measurable_translateCoefficient _).aemeasurable
      (by rw [hP.2.1 z]; exact hint)
  have hgm : ∀ a, Measurable (fun x => frobeniusSq (T.potential a x)) := fun a =>
    measurable_frobeniusSq_comp (T.measurable_potential.comp (measurable_const.prodMk measurable_id))
  have hpoint : ∀ᵐ a ∂P,
      Integrable (fun x => heatKernel y r x * frobeniusSq (T.potential a x)) ∧
      (∫ x, heatKernel y r x * frobeniusSq (T.potential a x)) ≤
        ∑' z, gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) ^ 2 := by
    filter_upwards [hseries.1, hst, hintz] with a ha hsta hia
    have hfi (z : LatticeIndex d) :
        IntegrableOn (fun x => frobeniusSq (T.potential a x)) (latticeCell 1 z) ∧
          (∫ x in latticeCell 1 z, frobeniusSq (T.potential a x)) ≤
            W (translate (latticeShift z) a) ^ 2 := by
      set v := latticeShift z with hv
      have hmpv := measurePreserving_add_right (volume : Measure (Vec d)) v
      have hemb : MeasurableEmbedding (fun x : Vec d => x + v) := measurableEmbedding_addRight v
      have hpre : (fun x : Vec d => x + v) ⁻¹' latticeCell 1 z = unitCell d := by
        ext x
        rw [mem_preimage, latticeCell_one_eq_translate_unitCell, mem_setOf_eq, ← hv,
          add_sub_cancel_right]
      have hcomp : (fun x => frobeniusSq (T.potential a x)) ∘ (fun x : Vec d => x + v) =
          fun x => frobeniusSq (T.potential (translate (latticeShift z) a) x) := by
        funext x
        simp only [Function.comp_apply, hv, hsta z x]
      have hI1 : IntegrableOn (fun x => frobeniusSq (T.potential a x)) (latticeCell 1 z) := by
        rw [← hmpv.integrableOn_comp_preimage hemb, hpre, hcomp]
        exact hia z
      refine ⟨hI1, le_of_eq ?_⟩
      have h := hmpv.setIntegral_preimage_emb hemb (fun x => frobeniusSq (T.potential a x))
        (latticeCell 1 z)
      rw [hpre] at h
      rw [← h, hWdef]
      simp only [hv, hsta z]
      rw [Real.sq_sqrt (setIntegral_nonneg_of_ae_restrict
        (ae_of_all _ fun x => ?_))]
      simp only [frobeniusSq]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    exact integrable_heatKernel_mul_and_integral_le_tsum y hr (hgm a)
      (fun x => by
        simp only [frobeniusSq]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
      (fun z => W (translate (latticeShift z) a) ^ 2)
      (fun z => sq_nonneg _) (fun z => (hfi z).1) (fun z => (hfi z).2) ha
  have hmeas : Measurable (fun a => ∫ x, heatKernel y r x * frobeniusSq (T.potential a x)) := by
    have hg : Measurable (fun p : CoefficientField d Λ × Vec d =>
        frobeniusSq (T.potential p.1 p.2)) := measurable_frobeniusSq_comp T.measurable_potential
    have hm := ((measurable_heatKernel_fixed y r).comp measurable_snd).mul hg
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  refine ⟨hpoint.mono fun a ha => ha.1, ?_⟩
  apply (hseries.2.of_le_ae hmeas (hpoint.mono fun a ha => ha.2)).mono_scale
  calc
    (∑' z, gaussianLatticeCellWeight y r z * C ^ 2) =
        (∑' z, gaussianLatticeCellWeight y r z) * C ^ 2 := by rw [tsum_mul_right]
    _ ≤ gaussianLatticeCellSumBound d * C ^ 2 :=
      mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le y hr) (sq_nonneg C)

theorem one_le_tailScale {κ : ℝ} (hκ : 0 < κ) : 1 ≤ tailScale κ := by
  unfold tailScale
  have : 0 < (κ / 8)⁻¹ := by positivity
  linarith

/-- **(9.99) for `d > 2`** (AKM.txt 23967-23996), `Λ > 1`: "Proposition 6.2 for the flux correctors
and Lemma A.4 yield" the bound `O_{2+δ}(C)` of the `Γ₂`-weighted tail of
`f = Σ_{k,i,j} |S_{e_k,ij} − (S_{e_k,ij})_{B_ρ(c)}|` on the balls `B_{rρ}(c)`, here at every exponent
`σ ⩽ 2 < 2 + δ`, on every ball with `ρ ⩾ 1`. The flux correctors `S_{e_k}` are the stationary
ones of Proposition 6.2 (`proposition_6_2_stationary`), with the same gradients as any flux
correctors of `φ_{e_k}`. -/
theorem display_9_99_three (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ2 : σ ≤ 2) :
    ∃ C99 : ℝ → ℝ, ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ φ : (k : Fin d) → Corrector P (unitVector k),
      ∃ T : (k : Fin d) → FluxCorrector (φ k),
        ∀ κ : ℝ, 0 < κ → ∀ (ρ : ℝ) (c : Vec d), 1 ≤ ρ →
          ∃ Yf : CoefficientField d Λ → ℝ,
            (∀ᵐ a ∂P, greenTailLpNorm 2 κ ρ c
                (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                  |(T k).potential a z i j -
                    fluxAverage919 (fun a k => (T k).potential a) a c ρ k i j|) ≤
                ENNReal.ofReal (Yf a)) ∧
            AEOsBound P Yf σ (C99 κ) := by
  obtain ⟨s, C, hs, hC, H⟩ := proposition_6_2_stationary d hd Λ hΛ
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set B := gaussianLatticeCellSumBound d with hB
  have hB0 : 0 < B := gaussianLatticeCellSumBound_pos d
  refine ⟨fun κ => (2 * Real.exp 1 - 1) ^ σ⁻¹ *
    (((tailFluxConst d κ + 1) * ((d : ℝ) * (B * C ^ 2))) ^ (1 / 2 : ℝ)), ?_⟩
  intro P hP φ
  have : IsProbabilityMeasure P := hP.1
  have Sk : ∀ k : Fin d, FluxCorrector (φ k) := fun k =>
    (nonempty_fluxCorrector (by omega) hΛ hP (euclideanNorm_unitVector k) (φ k)).some
  have HT := fun k : Fin d => H P hP (unitVector k) (euclideanNorm_unitVector k) (φ k) (Sk k)
  choose T _ hst hmean hint hW _ using HT
  refine ⟨T, fun κ hκ ρ c hρ => ?_⟩
  set l := tailScale κ with hl
  have hlρ : 1 ≤ l * ρ := one_le_mul_of_one_le_of_one_le (one_le_tailScale hκ) hρ
  set G : Fin d → CoefficientField d Λ → ℝ :=
    fun k a => ∫ x, heatKernel c (l * ρ) x * frobeniusSq ((T k).potential a x) with hG
  have hE := fun k : Fin d => aeOsBound_gaussEnergy_stationary hP (T k) hs.le hC (hst k)
    (hint k) (hW k) c hlρ
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum : OsBound P (fun a => ∑ k ∈ Finset.univ, G k a) (s / 2)
      (∑ k ∈ (Finset.univ : Finset (Fin d)), B * C ^ 2) :=
    osBound_finset_sum Finset.univ hne (by linarith) fun k _ => (hE k).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hG0 : ∀ k a, 0 ≤ G k a := fun k a => integral_nonneg fun x =>
    mul_nonneg (heatKernel_pos c (by linarith) x).le (by
      simp only [frobeniusSq]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  set K := tailFluxConst d κ + 1 with hK
  have hK0 : 0 < K := by rw [hK]; linarith [tailFluxConst_nonneg d κ]
  refine ⟨fun a => Real.sqrt (K * ∑ k : Fin d, G k a), ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 fun k => (hE k).1] with a ha
    have h := greenTailLpNorm_flux_le hκ hρ c (fun k => (T k).potential a)
      (fun k => (T k).measurable_potential.comp (measurable_const.prodMk measurable_id)) ha
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    have : 0 ≤ ∑ k : Fin d, G k a := Finset.sum_nonneg fun k _ => hG0 k a
    exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) this
  · have h1 : OsBound P (fun a => K * ∑ k ∈ Finset.univ, G k a) (s / 2)
        (K * ((d : ℝ) * (B * C ^ 2))) := hsum.const_mul hK0
    have h2 := Lemma919.aeOsBound_rpow (h1.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl))
      (Eventually.of_forall fun a => mul_nonneg hK0.le
        (Finset.sum_nonneg fun k _ => hG0 k a)) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show s / 2 / (1 / 2) = s by ring] at h2
    have h3 := h2.mono_exponent hσ0 (by linarith)
    convert h3 using 2
    rw [Real.sqrt_eq_rpow]

theorem one_le_sqrt_side {t' T : ℝ} (ht' : 1 ≤ t') (htT : t' + 1 ≤ T) :
    1 ≤ (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) := by
  split_ifs
  · exact Real.one_le_sqrt.2 ht'
  · exact Real.one_le_sqrt.2 (by linarith)

/-- **(9.99) for `d > 2`, in the form of the hypothesis `h99` of `display_9_100` /
`display_9_101`**: the balls `E_{t′,r} = B_{r√t′}(y)` if `t′ < T − t′`, `B_{r√(T−t′)}(x)` else (the
book's `E_{t′,r}` with `T = t + s`), the flux correctors of Proposition 6.2 centred at their averages
over `E_{t′}` (`fluxAverage919`), `dimLog d (1 + t′) = 1`. -/
theorem h99_three (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) :
    ∃ C99 : ℝ → ℝ, ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ φ : (k : Fin d) → Corrector P (unitVector k),
      ∃ Sf : (k : Fin d) → FluxCorrector (φ k),
        ∀ κ : ℝ, 0 < κ → ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
          ∃ Yf : CoefficientField d Λ → ℝ,
            (∀ᵐ a ∂P, greenTailLpNorm 2 κ
                (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t'))
                (if t' < T - t' then y else x)
                (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                  |(fun a k => (Sf k).potential a) a k z i j -
                    fluxAverage919 (fun a k => (Sf k).potential a) a
                      (if t' < T - t' then y else x)
                      (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) ≤
                ENNReal.ofReal (Yf a)) ∧
            AEOsBound P Yf σ (C99 κ * dimLog d (1 + t')) := by
  obtain ⟨C99, h⟩ := display_9_99_three hd hΛ hσ0 hσ2
  refine ⟨C99, fun P hP φ => ?_⟩
  obtain ⟨Sf, hS⟩ := h P hP φ
  refine ⟨Sf, fun κ hκ x y T t' ht' htT => ?_⟩
  have hdl : dimLog d (1 + t') = 1 := by
    unfold dimLog; rw [if_pos (by exact_mod_cast (show 2 < d by omega))]
  rw [hdl, mul_one]
  exact hS κ hκ _ _ (one_le_sqrt_side ht' htT)

/-- **(9.99) for `Λ = 1`**: the flux correctors are `0` (`ae_fluxHyps_unit`), so the tail is `0`. -/
theorem h99_unit {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) {σ : ℝ}
    (hσ0 : 0 < σ) (C99 : ℝ → ℝ) (hC99 : ∀ κ, 0 < C99 κ) :
    ∀ κ : ℝ, 0 < κ → ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
      ∃ Yf : CoefficientField d 1 → ℝ,
        (∀ᵐ a ∂P, greenTailLpNorm 2 κ
            (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t'))
            (if t' < T - t' then y else x)
            (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
              |(fun (_ : CoefficientField d 1) (_ : Fin d) (_ : Vec d) => (0 : Mat d)) a k z i j -
                fluxAverage919 (fun (_ : CoefficientField d 1) (_ : Fin d) (_ : Vec d) => (0 : Mat d))
                  a (if t' < T - t' then y else x)
                  (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) ≤
            ENNReal.ofReal (Yf a)) ∧
        AEOsBound P Yf σ (C99 κ * dimLog d (1 + t')) := by
  intro κ hκ x y T t' ht' htT
  have : IsProbabilityMeasure P := hP.1
  have hdl : 0 < dimLog d (1 + t') := by
    unfold dimLog
    split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  refine ⟨fun _ => 0, Eventually.of_forall fun a => ?_,
    Lemma915.aeOsBound_of_ae_eq_zero (Eventually.of_forall fun _ => rfl) hσ0
      (mul_pos (hC99 κ) hdl)⟩
  have h0 : (fun z : Vec d => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      |(fun (_ : CoefficientField d 1) (_ : Fin d) (_ : Vec d) => (0 : Mat d)) a k z i j -
        fluxAverage919 (fun (_ : CoefficientField d 1) (_ : Fin d) (_ : Vec d) => (0 : Mat d))
          a (if t' < T - t' then y else x)
          (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) = fun _ => 0 := by
    funext z
    simp [fluxAverage919]
  rw [h0]
  have hρ : 0 < (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) :=
    zero_lt_one.trans_le (one_le_sqrt_side ht' htT)
  rw [greenTailLpNorm_two_eq hρ _ measurable_const]
  simp

/-! ## The case `d = 2`: oscillations on balls -/

/-- Centring at a constant matrix: `(U_{ij} − M_{ij})_{B} = (U_{ij})_B − M_{ij}` for `U_{ij}`
integrable on `B`, `0 < |B| < ∞`. -/
theorem setAverage_sub_const' {B : Set (Vec d)} (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    {f : Vec d → ℝ} (hf : IntegrableOn f B) (m : ℝ) :
    (⨍ w in B, f w) - m = ⨍ w in B, (f w - m) := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hBt⟩
  rw [setAverage_eq, setAverage_eq, integral_sub hf (integrable_const m), setIntegral_const,
    smul_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul, measureReal_def, ← mul_assoc,
    inv_mul_cancel₀ (ENNReal.toReal_pos hB0 hBt).ne', one_mul]

/-- **The normalized `L²` norm of `f` on one ball `B_{rρ}(c)` by oscillations on a larger ball**:
for constant matrices `M_k`, a point `z` with `|c − z| ⩽ δ` and `R ⩾ rρ + δ`, `r ⩾ 1`,
`‖f‖²_{L̲²(B_{rρ}(c))} ⩽ 4d³(R/ρ)^d Σ_k ‖U_k − M_k‖²_{L̲²(B_R(z))}`, where
`f = Σ_{k,i,j} |U_{k,ij} − (U_{k,ij})_{B_ρ(c)}|`. -/
theorem normSq_flux_le_ball {ρ r R δ : ℝ} (hρ : 0 < ρ) (hr : 1 ≤ r) {c z : Vec d}
    (hcz : euclideanNorm (c - z) ≤ δ) (hR : r * ρ + δ ≤ R)
    (U : Fin d → Vec d → Mat d) (hU : ∀ k, Measurable (U k))
    (hUi : ∀ k i j, IntegrableOn (fun w => U k w i j) (ball c ρ)) (M : Fin d → Mat d) :
    (volume (ball c (r * ρ)))⁻¹ * ∫⁻ x in ball c (r * ρ), ENNReal.ofReal
        ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |U k x i j - ⨍ w in ball c ρ, U k w i j|) ^ 2) ≤
      ENNReal.ofReal (4 * (d : ℝ) ^ 3 * (R / ρ) ^ d) * ∑ k : Fin d,
        ((volume (ball z R))⁻¹ * ∫⁻ x in ball z R, ENNReal.ofReal (frobeniusSq (U k x - M k))) := by
  have hrρ : 0 < r * ρ := mul_pos (by linarith) hρ
  have hδ : 0 ≤ δ := (Real.sqrt_nonneg _).trans hcz
  have hR0 : 0 < R := by linarith
  have hBρ0 := volume_ball_ne_zero' c hρ
  have hBρt := volume_ball_ne_top' c ρ
  have hB0 := volume_ball_ne_zero' c hrρ
  have hBt := volume_ball_ne_top' c (r * ρ)
  have hBR0 := volume_ball_ne_zero' z hR0
  have hBRt := volume_ball_ne_top' z R
  have hsub1 : ball c ρ ⊆ ball c (r * ρ) := fun x hx =>
    lt_of_lt_of_le hx (le_mul_of_one_le_left hρ.le hr)
  have hsubR : ball c (r * ρ) ⊆ ball z R := by
    intro x hx
    have hx' : euclideanNorm (x - c) < r * ρ := hx
    show euclideanNorm (x - z) < R
    have htri := euclideanNorm_add_le (x - c) (c - z)
    rw [show x - c + (c - z) = x - z by abel] at htri
    linarith
  set D : Fin d → Vec d → Mat d := fun k x => U k x - M k with hD
  have hDm : ∀ k i j, Measurable fun x => D k x i j := fun k i j =>
    ((continuous_entry_mat i j).measurable.comp (hU k)).sub measurable_const
  have hgm : ∀ k, Measurable fun x => frobeniusSq (D k x) := fun k =>
    measurable_frobeniusSq_comp ((hU k).sub measurable_const)
  set J : Fin d → ℝ≥0∞ := fun k => ∫⁻ x in ball z R, ENNReal.ofReal (frobeniusSq (D k x)) with hJ
  set a : Fin d → ℝ := fun k => ∑ i : Fin d, ∑ j : Fin d,
    (⨍ w in ball c ρ, D k w i j) * (⨍ w in ball c ρ, D k w i j) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  -- the averages
  have hav : ∀ k, ENNReal.ofReal (a k) ≤ (volume (ball c ρ))⁻¹ * J k := by
    intro k
    rw [ha, ofReal_sum_sum_mul_self (fun i j => ⨍ w in ball c ρ, D k w i j)]
    have e2 : ∫⁻ x in ball c ρ, ENNReal.ofReal (frobeniusSq (D k x)) =
        ∑ i : Fin d, ∑ j : Fin d, ∫⁻ x in ball c ρ, ENNReal.ofReal (D k x i j ^ 2) := by
      have : ∀ x, ENNReal.ofReal (frobeniusSq (D k x)) =
          ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal (D k x i j ^ 2) := fun x =>
        ofReal_sum_sum_mul_self (fun i j => D k x i j)
      simp only [this]
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        ((hDm k i j).pow_const 2).ennreal_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact lintegral_finsetSum _ fun j _ => ((hDm k i j).pow_const 2).ennreal_ofReal
    calc ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal ((⨍ w in ball c ρ, D k w i j) ^ 2)
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            (volume (ball c ρ))⁻¹ * ∫⁻ x in ball c ρ, ENNReal.ofReal (D k x i j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            ofReal_sq_setAverage_le hBρ0 hBρt (hDm k i j)
      _ = (volume (ball c ρ))⁻¹ * ∫⁻ x in ball c ρ, ENNReal.ofReal (frobeniusSq (D k x)) := by
          rw [e2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (volume (ball c ρ))⁻¹ * J k :=
          mul_le_mul' le_rfl (lintegral_mono_set (hsub1.trans hsubR))
  -- pointwise
  have hpt : ∀ x, ENNReal.ofReal
      ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |U k x i j - ⨍ w in ball c ρ, U k w i j|) ^ 2) ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
        ∑ k : Fin d, (ENNReal.ofReal (frobeniusSq (D k x)) + ENNReal.ofReal (a k)) := by
    intro x
    have e : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |U k x i j - ⨍ w in ball c ρ, U k w i j|) =
        ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |D k x i j - ⨍ w in ball c ρ, D k w i j| := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      have h := setAverage_sub_const' hBρ0 hBρt (hUi k i j) (M k i j)
      simp only [hD, Matrix.sub_apply]
      rw [← h]
      congr 1
      ring
    have h := sq_sum_abs_sub_le (fun k i j => D k x i j) (fun k i j => ⨍ w in ball c ρ, D k w i j)
    rw [e]
    calc _ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 3 * ∑ k : Fin d, (frobeniusSq (D k x) + a k)) :=
          ENNReal.ofReal_le_ofReal h
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ =>
            add_nonneg (frobeniusSq_nonneg _) (ha0 k)]
          congr 1
          exact Finset.sum_congr rfl fun k _ =>
            ENNReal.ofReal_add (frobeniusSq_nonneg _) (ha0 k)
  have hint : ∫⁻ x in ball c (r * ρ), ENNReal.ofReal
      ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |U k x i j - ⨍ w in ball c ρ, U k w i j|) ^ 2) ≤
      ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
        ∑ k : Fin d, (J k + ENNReal.ofReal (a k) * volume (ball c (r * ρ))) := by
    calc _ ≤ ∫⁻ x in ball c (r * ρ), ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
              ∑ k : Fin d, (ENNReal.ofReal (frobeniusSq (D k x)) + ENNReal.ofReal (a k)) :=
          setLIntegral_mono' (measurableSet_ball c (r * ρ)) fun x _ => hpt x
      _ = ENNReal.ofReal (2 * (d : ℝ) ^ 3) * ∑ k : Fin d,
            ((∫⁻ x in ball c (r * ρ), ENNReal.ofReal (frobeniusSq (D k x))) +
              ENNReal.ofReal (a k) * volume (ball c (r * ρ))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun k _ => (hgm k).ennreal_ofReal.add_const _]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ =>
          add_le_add (lintegral_mono_set hsubR) le_rfl)
  have hinv : (volume (ball c (r * ρ)))⁻¹ ≤ (volume (ball c ρ))⁻¹ :=
    ENNReal.inv_le_inv.2 (measure_mono hsub1)
  -- `|B_ρ|⁻¹ = (R/ρ)^d |B_R|⁻¹`
  have hvol : (volume (ball c ρ))⁻¹ = ENNReal.ofReal ((R / ρ) ^ d) * (volume (ball z R))⁻¹ := by
    have hωt := volume_ball_ne_top' (0 : Vec d) 1
    have hω0 : 0 < (volume (ball (0 : Vec d) 1)).toReal :=
      ENNReal.toReal_pos (volume_ball_ne_zero' (0 : Vec d) one_pos) hωt
    rw [volume_ball_eq_ofReal_pow_mul c hρ, volume_ball_eq_ofReal_pow_mul z hR0,
      ← ENNReal.ofReal_toReal hωt, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
  calc (volume (ball c (r * ρ)))⁻¹ * ∫⁻ x in ball c (r * ρ), ENNReal.ofReal
        ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |U k x i j - ⨍ w in ball c ρ, U k w i j|) ^ 2)
      ≤ (volume (ball c (r * ρ)))⁻¹ * (ENNReal.ofReal (2 * (d : ℝ) ^ 3) *
          ∑ k : Fin d, (J k + ENNReal.ofReal (a k) * volume (ball c (r * ρ)))) :=
        mul_le_mul' le_rfl hint
    _ = ENNReal.ofReal (2 * (d : ℝ) ^ 3) * ∑ k : Fin d,
          ((volume (ball c (r * ρ)))⁻¹ * J k + ENNReal.ofReal (a k)) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_add, mul_comm (ENNReal.ofReal (a k)), ← mul_assoc,
          ENNReal.inv_mul_cancel hB0 hBt, one_mul]
    _ ≤ ENNReal.ofReal (2 * (d : ℝ) ^ 3) * ∑ k : Fin d,
          (2 * ((volume (ball c ρ))⁻¹ * J k)) := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => ?_)
        rw [two_mul]
        exact add_le_add (mul_le_mul' hinv le_rfl) (hav k)
    _ = ENNReal.ofReal (4 * (d : ℝ) ^ 3 * (R / ρ) ^ d) * ∑ k : Fin d,
          ((volume (ball z R))⁻¹ * J k) := by
        rw [hvol, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 3),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_ofNat]
        ring

/-- A lattice point within distance `√d` of `c`: the centre of the unit cell of `c`. -/
theorem euclideanSq_sub_cellIndex_le (c : Vec d) :
    euclideanSq (c - latticeShift (cellIndex 1 c)) ≤ d := by
  have hc : c ∈ latticeCell 1 (cellIndex 1 c) := (mem_latticeCell_iff one_pos).2 rfl
  have hi : ∀ i, (c i - (cellIndex 1 c i : ℝ)) * (c i - (cellIndex 1 c i : ℝ)) ≤ 1 := by
    intro i
    have h := hc i
    simp only [one_mul] at h
    nlinarith [h.1, h.2]
  unfold euclideanSq dot
  calc ∑ i, (c - latticeShift (cellIndex 1 c)) i * (c - latticeShift (cellIndex 1 c)) i
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simp only [Pi.sub_apply, latticeShift]; exact hi i
    _ = d := by simp

/-- **The flux corrector on a shifted ball**: almost surely, for every lattice point `z`, radius
`R` and matrix `G`, `∫_{B_R(z)} |S(x) − G − o_z|² dx = ∫_{B_R(0)} |S[a(· + z)](x) − G|² dx`, with the
offset `o_z` of `FluxCorrector.ae_potential_add_latticeShift` (`S(x + z) = S[a(· + z)](x) + o_z`
almost everywhere: the gradients are stationary). -/
theorem ae_lintegral_ball_shift {Λ : ℝ} {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hd : 1 ≤ d) {e : Vec d} {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (R : ℝ) (G : Mat d),
      ∫⁻ x in ball (latticeShift z) R, ENNReal.ofReal (frobeniusSq (S.potential a x -
          (G + Matrix.of fun i j => S.latticePotentialOffset z i j a))) =
        ∫⁻ x in ball 0 R, ENNReal.ofReal
          (frobeniusSq (S.potential (translate (latticeShift z) a) x - G)) := by
  filter_upwards [S.ae_potential_add_latticeShift hd hP] with a ha z R G
  set v := latticeShift z with hv
  have hmpv := measurePreserving_add_right (volume : Measure (Vec d)) v
  have hemb : MeasurableEmbedding (fun x : Vec d => x + v) := measurableEmbedding_addRight v
  have hpre : (fun x : Vec d => x + v) ⁻¹' ball v R = ball 0 R := by
    ext x
    simp only [Set.mem_preimage, ball, Set.mem_setOf_eq, add_sub_cancel_right, sub_zero]
  rw [← hmpv.setLIntegral_comp_preimage_emb hemb, hpre]
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), S.potential a (x + v) -
      (G + Matrix.of fun i j => S.latticePotentialOffset z i j a) =
      S.potential (translate v a) x - G := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => ha z i j] with x hx
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
    rw [hv, hx i j]
    ring
  refine setLIntegral_congr_fun_ae (measurableSet_ball 0 R) ?_
  filter_upwards [hae] with x hx _
  rw [hx]

/-- `|B_R|⁻¹ ∫_{B_R} |S − (S ∗ Φ_R)(0)|² = (planar oscillation)²`, given the integrability of
Proposition 6.2 (6.15). -/
theorem lintegral_eq_planarOscillation_sq {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)}
    {e : Vec 2} {φ : Corrector P e} (S : FluxCorrector φ) {R : ℝ} (hR : 0 < R)
    (a : CoefficientField 2 Λ)
    (hi : IntegrableOn (fun x => frobeniusNorm (S.potential a x -
      Matrix.of fun j k => ∫ y, heatKernel 0 R y * S.potential a y j k) ^ 2) (ball 0 R)) :
    (volume (ball (0 : Vec 2) R))⁻¹ * ∫⁻ x in ball 0 R, ENNReal.ofReal (frobeniusSq
        (S.potential a x - Matrix.of fun j k => ∫ y, heatKernel 0 R y * S.potential a y j k)) =
      ENNReal.ofReal (planarOscillation S R a ^ 2) := by
  have hB0 := volume_ball_ne_zero' (0 : Vec 2) hR
  have hBt := volume_ball_ne_top' (0 : Vec 2) R
  have e1 : ∀ A : Mat 2, frobeniusSq A = frobeniusNorm A ^ 2 := fun A => by
    rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg A)]
  simp only [e1]
  have hav0 : 0 ≤ ⨍ x in ball 0 R, frobeniusNorm (S.potential a x -
      Matrix.of fun j k => ∫ y, heatKernel 0 R y * S.potential a y j k) ^ 2 :=
    by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (setIntegral_nonneg (measurableSet_ball 0 R) fun x _ => sq_nonneg _)
  rw [planarOscillation, Real.sq_sqrt hav0, setAverage_eq, smul_eq_mul, measureReal_def,
    ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBt), ENNReal.ofReal_toReal hBt]

/-- The radius `R(r) = (⌊r⌋ + 1)ρ + 2` of the oscillation used for the ball `B_{rρ}(c)`. -/
def radius99 (ρ r : ℝ) : ℝ := ((⌊r⌋₊ : ℝ) + 1) * ρ + 2

theorem radius99_ge {ρ r : ℝ} (hρ : 0 < ρ) : r * ρ + 2 ≤ radius99 ρ r := by
  unfold radius99
  have := Nat.lt_floor_add_one r
  nlinarith

theorem radius99_le {ρ r : ℝ} (hρ : 1 ≤ ρ) (hr : 0 ≤ r) : radius99 ρ r ≤ (r + 1) * ρ + 2 := by
  unfold radius99
  have := Nat.floor_le hr
  nlinarith

/-- The weight of the `d = 2` series, bounded by `K r⁶ e^{−κr²/4} log(1 + ρ)` for `r > 1`. -/
theorem theta99_le {κ ρ r C c2 : ℝ} (hρ : 1 ≤ ρ) (hr : 1 < r) (hC : 0 < C) (hc2 : 0 ≤ c2) :
    tailW 2 κ r * (32 * (radius99 ρ r / ρ) ^ 2) *
        (c2 * (C * Real.sqrt (Real.log (1 + radius99 ρ r))) ^ (2 : ℝ)) ≤
      (512 * c2 * C ^ 2 * (5 / Real.log 2)) *
        (r ^ (6 : ℝ) * Real.exp (-(κ / 4) * r ^ 2)) * Real.log (1 + ρ) := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  set R := radius99 ρ r with hRdef
  have hR1 := radius99_ge (r := r) hρ0
  have hR2 := radius99_le hρ hr0.le
  have hR0 : 0 < R := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlρ : Real.log 2 ≤ Real.log (1 + ρ) := Real.log_le_log (by norm_num) (by linarith)
  have hLR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  -- `(R/ρ)² ≤ 16r²`
  have hq : R / ρ ≤ 4 * r := by
    rw [div_le_iff₀ hρ0]; nlinarith
  have hq0 : 0 ≤ R / ρ := by positivity
  have hq2 : (R / ρ) ^ 2 ≤ 16 * r ^ 2 := by nlinarith
  -- `log(1 + R) ≤ (5r/log 2) log(1 + ρ)`
  have hL : Real.log (1 + R) ≤ 5 * r / Real.log 2 * Real.log (1 + ρ) := by
    have h1 : 1 + R ≤ (r + 4) * (1 + ρ) := by nlinarith
    have h2 : Real.log (1 + R) ≤ Real.log (r + 4) + Real.log (1 + ρ) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) h1
    have h3 : Real.log (r + 4) ≤ r + 3 := by
      have := Real.log_le_sub_one_of_pos (show 0 < r + 4 by linarith); linarith
    have h4 : r + 3 ≤ 4 * r / Real.log 2 * Real.log (1 + ρ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith [mul_le_mul_of_nonneg_left hlρ (show (0 : ℝ) ≤ 4 * r by linarith)]
    have h5 : Real.log (1 + ρ) ≤ r / Real.log 2 * Real.log (1 + ρ) := by
      have : 1 ≤ r / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
      nlinarith
    have : 5 * r / Real.log 2 * Real.log (1 + ρ) =
        4 * r / Real.log 2 * Real.log (1 + ρ) + r / Real.log 2 * Real.log (1 + ρ) := by ring
    linarith
  have hsq : (C * Real.sqrt (Real.log (1 + R))) ^ (2 : ℝ) = C ^ 2 * Real.log (1 + R) := by
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt hLR]
  have hW : tailW 2 κ r = r ^ 3 * Real.exp (-(κ / 4) * r ^ 2) := by
    unfold tailW; congr 1; congr 1; ring
  have h6 : r ^ (6 : ℝ) = r ^ 3 * r ^ 2 * r := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [hsq, hW, h6]
  have hE : 0 < Real.exp (-(κ / 4) * r ^ 2) := Real.exp_pos _
  have hA : 0 ≤ r ^ 3 * Real.exp (-(κ / 4) * r ^ 2) := by positivity
  have hB : 0 ≤ c2 * C ^ 2 := by positivity
  calc r ^ 3 * Real.exp (-(κ / 4) * r ^ 2) * (32 * (R / ρ) ^ 2) * (c2 * (C ^ 2 * Real.log (1 + R)))
      = (r ^ 3 * Real.exp (-(κ / 4) * r ^ 2)) * (32 * (c2 * C ^ 2)) *
          ((R / ρ) ^ 2 * Real.log (1 + R)) := by ring
    _ ≤ (r ^ 3 * Real.exp (-(κ / 4) * r ^ 2)) * (32 * (c2 * C ^ 2)) *
          ((16 * r ^ 2) * (5 * r / Real.log 2 * Real.log (1 + ρ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hq2 hL hLR (by positivity)
    _ = _ := by field_simp; ring

end Lemma919

end QSH
