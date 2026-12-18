import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedCorrectorLp
import QuantitativeStochasticHomogenization.Ch05.Sec04.MollifiedEnergyInputs

/-!
# Section 4.6: the `L^p(Ψ)` bound (4.143) for the mollified energy density

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24, (4.143) for the energy density
`E = ½(e + ∇φ_e)·a(e + ∇φ_e) − ½ e·āe` (erratum E-4.125-energy:
`|f^E_ε(x)| ≤ C(1 + ‖∇φ‖²_{L²(B₁(x/ε))})` gives `O_{1+δ/2}(C)`), with `Ψ(x) = exp(-|x|)`,
`p ∈ [2, ∞)` and the mollified field `f^E_ε = E(·/ε) ∗ ζ_ε`, `E` the jointly measurable version
`energyVersion`.

* `abs_mollifierConv_le_unitBall`: `|g ∗ ζ_ε (x)| ≤ A (1 + C(d) ∫_{B₁(x/ε)} U)` when
  `|g| ≤ A (1 + U(·/ε))`, the linear analogue of `ofReal_mollifierConv_sq_le` (no Jensen step).
* `mollifiedEnergy_expWeight_Lp_osBound`: (4.143) for the energy, `t ∈ (0, 1]`: one
  `Z ≤ O_{(2+δ)/2}(C)` with `∫ Ψ |f^E_ε|^p ≤ Z^p` and `∫ Ψ |f^E_ε ∗ Φ(t)|^p ≤ Z^p`.
  Lemma A.4 against `Ψ(x) dx` is `exists_osBound_expWeight_Lp_of_unitBall` at the exponent `2p`
  applied to `|f^E_ε|^{1/2}` (whose square is linear in the unit-ball energy), then the square;
  the heat part is Young's inequality with the weight (`lintegral_expWeight_heatAverage_rpow_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The mollified field at a point, linear form**: if `|g| ≤ A (1 + U(·/ε))` almost everywhere,
then for every `x`, `|(g ∗ ζ_ε)(x)| ≤ A (1 + C(d) ∫_{B₁(x/ε)} U)`, `C(d) = mollifierSup d`.
Proof: `|∫ g ζ_ε(x - ·)| ≤ ∫ |g| ζ_ε(x - ·)`, `∫ ζ_ε = 1`, the change of variables `y = εz`,
and `ε^d ζ_ε ≤ C(d)` on `B_ε` (as `ofReal_mollifierConv_sq_le`, without Jensen's inequality). -/
theorem abs_mollifierConv_le_unitBall {ε : ℝ} (hε : 0 < ε) {g : Vec d → ℝ} {U : Vec d → ℝ}
    (hU0 : ∀ y, 0 ≤ U y) {A : ℝ} (hA : 0 ≤ A)
    (hgU : ∀ᵐ y ∂(volume : Measure (Vec d)), |g y| ≤ A * (1 + U (ε⁻¹ • y))) (x : Vec d) :
    ENNReal.ofReal |mollifierConv ε g x| ≤
      ENNReal.ofReal A * (1 + ENNReal.ofReal (mollifierSup d) *
        ∫⁻ z in ball (ε⁻¹ • x) 1, ENNReal.ofReal (U z)) := by
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  have hζm : Measurable fun y : Vec d => scaledMollifier ε (x - y) :=
    hζc.measurable.comp (measurable_const.sub measurable_id)
  have hk1 : ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier_sub hε x)
      (Eventually.of_forall fun y => scaledMollifier_nonneg hε _),
      integral_scaledMollifier_sub hε x, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal |mollifierConv ε g x| ≤
      ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ENNReal.ofReal |g y| := by
    unfold mollifierConv
    refine (ofReal_abs_integral_le_lintegral _).trans_eq (lintegral_congr fun y => ?_)
    rw [abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε _),
      ENNReal.ofReal_mul (scaledMollifier_nonneg hε _)]
  have hrw := lintegral_weight_rescaled_eq hζm hε hU0 hA
  beta_reduce at hrw
  have hin : ∀ z : Vec d,
      ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) * ENNReal.ofReal (U z) ≤
        (ball (ε⁻¹ • x) 1).indicator
          (fun z => ENNReal.ofReal (mollifierSup d) * ENNReal.ofReal (U z)) z := by
    intro z
    have he : ε • z - x = ε • (z - ε⁻¹ • x) := by rw [smul_sub, smul_inv_smul₀ hε.ne']
    have hnorm : euclideanNorm (ε • z - x) = ε * euclideanNorm (z - ε⁻¹ • x) := by
      rw [he, euclideanNorm_smul, abs_of_pos hε]
    by_cases hz : euclideanNorm (z - ε⁻¹ • x) < 1
    · have hmem : z ∈ ball (ε⁻¹ • x) 1 := hz
      rw [Set.indicator_of_mem hmem]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hM : scaledMollifier ε (x - ε • z) ≤ mollifierSup d * (ε ^ d)⁻¹ :=
        scaledMollifier_le hε _
      have h := mul_le_mul_of_nonneg_left hM (pow_nonneg hε.le d)
      have e : ε ^ d * (mollifierSup d * (ε ^ d)⁻¹) = mollifierSup d := by
        field_simp
      rwa [e] at h
    · have hmem : z ∉ ball (ε⁻¹ • x) 1 := hz
      have hz' : ε ≤ euclideanNorm (ε • z - x) := by
        rw [hnorm]
        nlinarith [not_lt.mp hz]
      have h0 := scaledMollifier_sub_eq_zero_of_le hε hz'
      rw [Set.indicator_of_notMem hmem]
      simp [h0]
  have hI : ∫⁻ z, ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) * ENNReal.ofReal (U z) ≤
      ENNReal.ofReal (mollifierSup d) * ∫⁻ z in ball (ε⁻¹ • x) 1, ENNReal.ofReal (U z) := by
    calc ∫⁻ z, ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) * ENNReal.ofReal (U z)
        ≤ ∫⁻ z, (ball (ε⁻¹ • x) 1).indicator
            (fun z => ENNReal.ofReal (mollifierSup d) * ENNReal.ofReal (U z)) z :=
          lintegral_mono hin
      _ = ∫⁻ z in ball (ε⁻¹ • x) 1, ENNReal.ofReal (mollifierSup d) * ENNReal.ofReal (U z) :=
          lintegral_indicator (QSH.measurableSet_ball _ 1) _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ENNReal.ofReal |mollifierConv ε g x|
      ≤ ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ENNReal.ofReal |g y| := hle
    _ ≤ ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) *
          ENNReal.ofReal (A * (1 + U (ε⁻¹ • y))) :=
        lintegral_mono_ae (hgU.mono fun y hy => mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _)
    _ = ENNReal.ofReal A * (1 + ∫⁻ z, ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) *
          ENNReal.ofReal (U z)) := by rw [hrw, hk1]
    _ ≤ _ := mul_le_mul_right (add_le_add_right hI _) _

/-- The constant of (4.143) for the energy: `K^{1/p} C₀²`, `K = 2^{d/2} e²` the Young constant and
`C₀` the constant of `exists_osBound_expWeight_Lp_of_unitBall` at the exponent `2p`. -/
def mollifiedEnergyLpConst (d : ℕ) (s CE A p : ℝ) : ℝ :=
  heatExpWeightConst d ^ p⁻¹ * mollifiedLpConst d s CE A (2 * p) ^ (2 : ℝ)

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.4 and the `p`-th root, linear form**: if the energies `E(z)` are `O_{s/2}(C_E)` at
every centre (`s ≥ 2`), there is `Z ≤ O_{s/2}(C)` such that, almost surely, every measurable `f`
with `|f(x)| ≤ A (1 + C(d) E(x/ε))` for every `x` has `∫ Ψ |f|^p ≤ Z^p` and
`∫ Ψ |f ∗ Φ(t)|^p ≤ Z^p` for every `t ∈ (0, 1]`, `p ≥ 2`. Proof:
`exists_osBound_expWeight_Lp_of_unitBall` at the exponent `2p` applied to `|f|^{1/2}`, whose
square is `|f|`, then `Z = K^{1/p} Z₀²` and Young's inequality with the weight. -/
theorem exists_osBound_expWeight_Lp_of_unitBall_abs [IsProbabilityMeasure P]
    {E : Vec d → Ω → ℝ} (hEm : Measurable (Function.uncurry E)) (hE0 : ∀ z ω, 0 ≤ E z ω)
    {s CE : ℝ} (hs : 2 ≤ s) (hE : ∀ z, OsBound P (E z) (s / 2) CE) {A : ℝ} (hA : 0 < A)
    {p : ℝ} (hp : 2 ≤ p) {ε : ℝ} :
    ∃ Z : Ω → ℝ, OsBound P Z (s / 2) (mollifiedEnergyLpConst d s CE A p) ∧ (∀ ω, 0 ≤ Z ω) ∧
      ∀ᵐ ω ∂P, ∀ f : Vec d → ℝ, Measurable f →
        (∀ x, |f x| ≤ A * (1 + mollifierSup d * E (ε⁻¹ • x) ω)) →
        ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|f x| ^ p) ≤
            ENNReal.ofReal (Z ω ^ p) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 →
            ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t f x| ^ p) ≤
              ENNReal.ofReal (Z ω ^ p) := by
  have hp0 : 0 < p := by linarith
  have hK1 : 1 ≤ heatExpWeightConst d := one_le_heatExpWeightConst
  have hK : 0 < heatExpWeightConst d := lt_of_lt_of_le one_pos hK1
  obtain ⟨Z₀, hZ₀, hZ₀0, hZae⟩ := exists_osBound_expWeight_Lp_of_unitBall (P := P) (ε := ε)
    hEm hE0 hs hE hA (by linarith : (2 : ℝ) ≤ 2 * p)
  have hc : 0 < heatExpWeightConst d ^ p⁻¹ := Real.rpow_pos_of_pos hK _
  have hZo : OsBound P (fun ω => heatExpWeightConst d ^ p⁻¹ * Z₀ ω ^ (2 : ℝ)) (s / 2)
      (mollifiedEnergyLpConst d s CE A p) := (hZ₀.rpow hZ₀0 two_pos).const_mul hc
  refine ⟨_, hZo, fun ω => mul_nonneg hc.le (Real.rpow_nonneg (hZ₀0 ω) _), ?_⟩
  filter_upwards [hZae] with ω hgen f hfm hpt
  have hsq : ∀ x, Real.sqrt |f x| ^ 2 = |f x| := fun x => Real.sq_sqrt (abs_nonneg _)
  have hbase0 := (hgen (fun x => Real.sqrt |f x|) hfm.abs.sqrt
    (fun x => by rw [hsq]; exact hpt x)).1
  have hpow : ∀ x, abs (Real.sqrt |f x|) ^ (2 * p) = |f x| ^ p := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_mul (Real.sqrt_nonneg _),
      Real.rpow_two, hsq]
  have hbase : ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|f x| ^ p) ≤
      ENNReal.ofReal (Z₀ ω ^ (2 * p)) := by
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) hbase0
    rw [hpow]
  have hZp : (heatExpWeightConst d ^ p⁻¹ * Z₀ ω ^ (2 : ℝ)) ^ p =
      heatExpWeightConst d * Z₀ ω ^ (2 * p) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (hZ₀0 ω) _), ← Real.rpow_mul hK.le,
      inv_mul_cancel₀ hp0.ne', Real.rpow_one, ← Real.rpow_mul (hZ₀0 ω)]
  refine ⟨?_, fun t ht ht1 => ?_⟩
  · rw [hZp]
    exact hbase.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (Real.rpow_nonneg (hZ₀0 ω) _) hK1))
  · rw [hZp, ENNReal.ofReal_mul hK.le]
    exact (lintegral_expWeight_heatAverage_rpow_le ht ht1 (by linarith) hfm).trans
      (mul_le_mul_right hbase _)

end Stochastic

section Estimate

variable {Λ : ℝ}

/-- Departure from the printed proof (erratum E-4.143-t1): p. 178 prints
‖f_ε ∗ Φ(t)‖_{L^p(Ψ)} ≤ ‖f_ε‖_{L^p(Ψ)}‖Φ(t)‖_{L^1(Ψ)} for every t > 0; the weight on the kernel
must be e^{|y|} = 1/Ψ, bounded for t ≤ 1, which is every use.

**(4.143) for the energy density, Theorem 4.24** (erratum E-4.125-energy), for `t ∈ (0, 1]`:
there is `δ(d, Λ) > 0` such that, for every `p ∈ [2, ∞)`, there is `C(d, Λ, p)` such that, for
any homogenization data of any law, `|e| < 1` and `ε > 0`, the mollified energy density
`f^E_ε = E(·/ε) ∗ ζ_ε` (`E = energyVersion`) satisfies `‖f^E_ε‖_{L^p(Ψ)} ≤ O_{(2+δ)/2}(C)` and
`‖f^E_ε ∗ Φ(t)‖_{L^p(Ψ)} ≤ O_{(2+δ)/2}(C)` for every `t ∈ (0, 1]`, with one random variable `Z`.
Following the corrected route: `|E| ≤ Λ(1 + U)` (`ae_abs_energyVersion_le`), the linear mollifier
bound (`abs_mollifierConv_le_unitBall`), (3.87) on the unit balls (`unitBallColumnEnergy_osBound`),
Lemma A.4 against `Ψ(x) dx` and Young's inequality with the weight. The hypothesis is `1 < Λ`,
as for the inputs (3.87) and P3 (the Λ = 1 landing weakens it). -/
theorem mollifiedEnergy_expWeight_Lp_osBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε →
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z ((2 + δ) / 2) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P,
            ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal
                (|mollifierConv ε (fun y => energyVersion S e a (ε⁻¹ • y)) x| ^ p) ≤
                ENNReal.ofReal (Z a ^ p) ∧
              ∀ t : ℝ, 0 < t → t ≤ 1 →
                ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal
                  (|heatAverage t (mollifierConv ε (fun y => energyVersion S e a (ε⁻¹ • y))) x|
                    ^ p) ≤ ENNReal.ofReal (Z a ^ p) := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound (d := d) (Λ := Λ) hd hΛ
  have hA : (0 : ℝ) < Λ := by linarith
  refine ⟨δ, hδ, fun p hp => ⟨mollifiedEnergyLpConst d (2 + δ) CE Λ p, ?_,
    fun P hP S e he ε hε => ?_⟩⟩
  · unfold mollifiedEnergyLpConst
    have := mollifiedLpConst_pos (d := d) (by linarith : (0 : ℝ) < 2 + δ) hCE hA
      (by linarith : (0 : ℝ) < 2 * p)
    have hK : 0 < heatExpWeightConst d := lt_of_lt_of_le one_pos one_le_heatExpWeightConst
    exact mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos this _)
  have := hP.1
  obtain ⟨hEo, hEae⟩ := hE P hP S
  obtain ⟨Z, hZ, hZ0, hZae⟩ := exists_osBound_expWeight_Lp_of_unitBall_abs (P := P) (ε := ε)
    (measurable_unitBallColumnEnergy S) (unitBallColumnEnergy_nonneg S)
    (by linarith : (2 : ℝ) ≤ 2 + δ) hEo hA hp
  refine ⟨Z, hZ, hZ0, ?_⟩
  filter_upwards [hZae, hEae, ae_abs_energyVersion_le hd hΛ.le hP S he] with a hgen h1 h2
  have h2' : ∀ᵐ y ∂(volume : Measure (Vec d)),
      |energyVersion S e a (ε⁻¹ • y)| ≤ Λ * (1 + columnEnergy S a (ε⁻¹ • y)) :=
    (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure (Vec d)))
      (inv_ne_zero hε.ne')).ae h2
  have hsm : Measurable fun y : Vec d => (a, ε⁻¹ • y) :=
    measurable_const.prodMk (measurable_id.const_smul ε⁻¹)
  have hvm : Measurable fun y : Vec d => energyVersion S e a (ε⁻¹ • y) := by
    have h0 := (measurable_energyVersion S e).comp hsm
    exact h0
  have hfm : Measurable (mollifierConv ε (fun y => energyVersion S e a (ε⁻¹ • y))) :=
    measurable_mollifierConv ε hvm
  refine hgen _ hfm fun x => ?_
  -- the pointwise bound, linear in the unit-ball energy
  have h := abs_mollifierConv_le_unitBall hε (columnEnergy_nonneg S a) hA.le h2' x
  have hE0 := unitBallColumnEnergy_nonneg S (ε⁻¹ • x) a
  have e : ENNReal.ofReal Λ * (1 + ENNReal.ofReal (mollifierSup d) *
      ENNReal.ofReal (unitBallColumnEnergy S (ε⁻¹ • x) a)) =
      ENNReal.ofReal (Λ * (1 + mollifierSup d * unitBallColumnEnergy S (ε⁻¹ • x) a)) := by
    rw [ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_add zero_le_one (mul_nonneg mollifierSup_pos.le hE0), ENNReal.ofReal_one,
      ENNReal.ofReal_mul mollifierSup_pos.le]
  rw [h1 (ε⁻¹ • x), e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA.le (add_nonneg zero_le_one
    (mul_nonneg mollifierSup_pos.le hE0)))).mp h

end Estimate

end QSH
