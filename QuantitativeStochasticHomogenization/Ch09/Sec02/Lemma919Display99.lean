import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display101
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorStationaryUniqueness
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellIntegration
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal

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

end Lemma919

end QSH
