import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317UnitGradient
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatFormula
import QuantitativeStochasticHomogenization.Ch04.Sec01.GaussianAverageBasis
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBoundsFromMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSublinear
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion
import QuantitativeStochasticHomogenization.AppD.HeatSmoothing

/-!
# Section 4.6: the Meyers inputs of (4.143)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24, (4.143), without the mollifier `ζ_ε`: the interior Meyers estimate (3.87)
in its place. Constants depend only on `d` and `Λ` and are chosen before the law; every statement
holds for every `S : HomogenizationData P`.

* `unitBallColumnEnergy_osBound`, `unitBall_gradient_osBound`: (3.87) on `B₁(z)` at every centre
  (Meyers on `B_{1+d}` and the `ℤ^d`-stationarity of `∇φ_e`).
* `weightedEnergy_rescaled_osBound`: `∫ Ψ(x - x₀) |F_ε|² ≤ O_{(2+δ)/2}(C)`, `0 < ε < 1/2`
  (cover by unit balls at the scale of the correctors, Lemma A.4).
* `heatSmooth_rescaled_osBound`: `|(Φ(t) ∗ F_ε)(x)| ≤ O_{2+δ}(C)` for `t ≥ ε²` (Jensen, Lemma A.4).
* `lintegral_expWeight_smallScales_le`: `∫ Ψ ∫₀^τ t^{m-1} (Φ(t) ∗ F)² ≤ C(d) τ^m/m ∫ Ψ F²`,
  `0 < τ ≤ 1`, from `Ψ ∗ Φ(t) ≤ 2^{d/2} e² Ψ`.
* `measurable_heatSmooth_rescaledGradient`, `measurable_heatSmooth_rescaledFlux`: joint
  measurability in `(a, t, x)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Meyers estimate on the ball `B_ρ`, `ρ ≥ 1` -/

/-- Restriction from `B_r` to `B_ρ`, `1 ≤ ρ ≤ r`, followed by the comparison of `L²` and `L^p` on
the probability space `B_ρ`. -/
theorem eLpMeanNormOn_ball_two_le {ρ r p : ℝ} (hρ : 1 ≤ ρ) (hρr : ρ ≤ r) (hp : 2 ≤ p)
    (f : Vec d → ℝ) :
    PDE.eLpMeanNormOn (ball 0 ρ) 2 f ≤
      ENNReal.ofReal (r ^ ((d : ℝ) / p)) *
        PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) f := by
  have hr : 1 ≤ r := hρ.trans hρr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hp0 : 0 < p := by linarith
  have h10 : volume (ball (0 : Vec d) 1) ≠ 0 :=
    (volume_ball_pos 0 zero_lt_one).ne'
  have h1t : volume (ball (0 : Vec d) 1) ≠ ⊤ := (volume_ball_lt_top 0 1).ne
  have hρ0' : volume (ball (0 : Vec d) ρ) ≠ 0 := (volume_ball_pos 0 hρ0).ne'
  have hρt : volume (ball (0 : Vec d) ρ) ≠ ⊤ := (volume_ball_lt_top 0 ρ).ne
  have hrt : volume (ball (0 : Vec d) r) ≠ ⊤ := (volume_ball_lt_top 0 r).ne
  have hsub : ball (0 : Vec d) ρ ⊆ ball 0 r := fun _ hx => lt_of_lt_of_le hx hρr
  have hsub1 : ball (0 : Vec d) 1 ⊆ ball 0 ρ := fun _ hx => lt_of_lt_of_le hx hρ
  have hvol : volume (ball (0 : Vec d) r) =
      ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
    have hs : r • ball (0 : Vec d) 1 = ball (0 : Vec d) r := by
      rw [← Set.preimage_smul_inv₀ hr0.ne']
      ext x
      simp only [Set.mem_preimage, ball, Set.mem_ofPred_eq, sub_zero,
        euclideanNorm_smul_of_zero_le _ (inv_nonneg.mpr hr0.le)]
      rw [inv_mul_lt_iff₀ hr0, mul_one]
    rw [← hs, Measure.addHaar_smul_of_nonneg volume hr0.le, Module.finrank_fin_fun]
  have hratio : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) 1) =
      ENNReal.ofReal (r ^ d) := by
    rw [hvol, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel h10 h1t, mul_one]
  have hrestrict : PDE.eLpMeanNormOn (ball (0 : Vec d) ρ) (ENNReal.ofReal p) f ≤
      (volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ)) ^
        (1 / ENNReal.ofReal p).toReal *
          PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) f := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hρt.lt_top,
      PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hrt.lt_top, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    have hrvol : volume (ball (0 : Vec d) r) ≠ 0 :=
      fun h => hρ0' (measure_mono_null hsub h)
    have e : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ) *
        (volume (ball (0 : Vec d) r))⁻¹ = (volume (ball (0 : Vec d) ρ))⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (volume (ball (0 : Vec d) r)), mul_assoc,
        ENNReal.mul_inv_cancel hrvol hrt, mul_one]
    rw [e]
    exact mul_le_mul_right (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)) _
  have hfactor : (volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ)) ^
      (1 / ENNReal.ofReal p).toReal ≤ ENNReal.ofReal (r ^ ((d : ℝ) / p)) := by
    have hle : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ) ≤
        volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) 1) :=
      ENNReal.div_le_div_left (measure_mono hsub1) _
    refine (ENNReal.rpow_le_rpow hle ENNReal.toReal_nonneg).trans (le_of_eq ?_)
    rw [hratio, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr0.le _) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    ring_nf
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) ρ)) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.mpr hρ0')
      hρt.lt_top
  have hmono : PDE.eLpMeanNormOn (ball (0 : Vec d) ρ) 2 f ≤
      PDE.eLpMeanNormOn (ball 0 ρ) (ENNReal.ofReal p) f := by
    apply eLpNorm_le_eLpNorm_of_exponent_le
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  exact hmono.trans (hrestrict.trans (mul_le_mul_left hfactor _))

/-- **The interior Meyers estimate on `B_ρ`**, `1 ≤ ρ ≤ r`: for an `a`-harmonic Sobolev function on
`B_{2r}`, `‖g‖_{L̲²(B_ρ)} ≤ C r^{d/(2+δ)} ‖g‖_{L̲²(B_{2r})}`. -/
theorem ball_gradient_meyers (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (ρ r : ℝ), 1 ≤ ρ → ρ ≤ r →
      ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 (2 * r))) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 (2 * r)))) →
      HasWeakGradient (ball 0 (2 * r)) u g →
      HasWeakDivergence (ball 0 (2 * r)) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      vectorRms volume (ball 0 ρ) g ≤
        C * r ^ ((d : ℝ) / (2 + δ)) * vectorRms volume (ball 0 (2 * r)) g := by
  obtain ⟨δ, C, hδ, _, hC, hM⟩ := theorem_C_1_divergence hd hΛ
  refine ⟨δ, C + 1, hδ, by linarith, ?_⟩
  intro ρ r hρ hρr a u g hu hg hw hdiv
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (hρ.trans hρr)
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hsub : ball (0 : Vec d) ρ ⊆ ball 0 (2 * r) := fun x hx => by
    have hx' : euclideanNorm (x - (0 : Vec d)) < ρ := hx
    change euclideanNorm (x - (0 : Vec d)) < 2 * r
    linarith
  have hg1 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 ρ)) := fun i =>
    (hg i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hzero : PDE.eLpMeanNormOn (ball (0 : Vec d) (2 * r))
      (ENNReal.ofReal (2 + δ)) (fun _ => euclideanNorm (0 : Vec d)) = 0 := by
    simp [PDE.eLpMeanNormOn, euclideanNorm, euclideanSq, dot]
  have hdiv' : HasWeakDivergence (ball 0 (2 * r))
      (fun x => (a x).mulVec (g x) + (0 : Vec d)) (fun _ => 0) := by
    simpa only [add_zero] using hdiv
  have hm := hM (3 + δ) (2 * r) (by linarith) (by positivity) a u g
    (fun _ => 0) hu hg hw (fun _ => MemLp.zero) hdiv'
  have hm' : PDE.eLpMeanNormOn (ball (0 : Vec d) r) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal C * PDE.eLpMeanNormOn (ball 0 (2 * r)) 2
        (fun x => euclideanNorm (g x)) := by
    simpa only [show (2 * r) / 2 = r by ring,
      min_eq_left (show 2 + δ ≤ 3 + δ by linarith), hzero, add_zero] using hm
  have hrestrict := eLpMeanNormOn_ball_two_le hρ hρr (show 2 ≤ 2 + δ by linarith)
    (fun x => euclideanNorm (g x))
  have hmain := hrestrict.trans (mul_le_mul_right hm' _)
  rw [eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' 0 hρ0) hg1,
    eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' 0 (by positivity)) hg] at hmain
  have hC' : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hmain' : ENNReal.ofReal (vectorRms volume (ball (0 : Vec d) ρ) g) ≤
      ENNReal.ofReal (r ^ ((d : ℝ) / (2 + δ))) *
        (ENNReal.ofReal (C + 1) * ENNReal.ofReal (vectorRms volume (ball 0 (2 * r)) g)) :=
    hmain.trans (mul_le_mul_right (mul_le_mul_left hC' _) _)
  have hRg : 0 ≤ vectorRms volume (ball (0 : Vec d) (2 * r)) g := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C + 1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain'
  nlinarith

/-! ## (3.87) on `B_ρ` for the corrected coordinates -/

section Coordinates

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- **(3.87) on the ball `B_ρ`, `ρ ≥ 1`**: a common majorant `Y = O_{2+δ}(C)` of the normalized
`L²(B_ρ)` norms of the corrected coordinates `eᵢ + ∇φ_{eᵢ}` of any homogenization data of any law,
with `δ` depending only on `d` and `Λ` and `C` on `d`, `Λ` and `ρ`. -/
theorem correctorColumn_ball_meyers (hd : 2 ≤ d) (hΛ : 1 < Λ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ S : HomogenizationData P, ∃ Y : CoefficientField d Λ → ℝ,
        OsBound P Y (2 + δ) C ∧ (∀ a, 0 ≤ Y a) ∧
        ∀ᵐ a ∂P, ∀ i : Fin d, vectorRms volume (ball 0 ρ) (correctorColumn S a i) ≤ Y a := by
  obtain ⟨δ, M, hδ, hM, hMeyers⟩ := ball_gradient_meyers hd hΛ.le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  let q := (d : ℝ) / (2 + δ)
  let s := q * (2 + δ / 2)
  have hq : 0 < q := div_pos hdpos (by linarith)
  have hs : 0 < s := mul_pos hq (by linarith)
  have hsd : s < d := by
    dsimp only [s, q]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 + δ)]
    nlinarith [mul_pos hdpos hδ]
  have hsdiv : s / q = 2 + δ / 2 := (div_eq_iff hq.ne').2 (by unfold s; ring)
  obtain ⟨β, C₀, -, hC₀, hc⟩ := lemma_3_17_oscillation_gradient d hd Λ hΛ
  obtain ⟨Cs, hCs, hc⟩ := hc s hs hsd
  let A := M * (1 + C₀) * ρ ^ q
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨δ / 2, A * Cs ^ q, by positivity, by positivity, ?_⟩
  intro P hP S
  obtain ⟨X, hXm, hX, hgood⟩ := hc P hP S
  let R := fun a => max (X a) 1
  have hRm : Measurable R := hXm.max measurable_const
  have hR : OsBound P R s Cs := hX.of_le_ae hRm
    (hgood.mono fun a ha => by dsimp [R]; simp [max_eq_left ha.1])
  have hR0 : ∀ a, 0 ≤ R a := fun a => zero_le_one.trans (le_max_right _ _)
  refine ⟨fun a => A * R a ^ q, ?_, fun a => mul_nonneg hA.le (Real.rpow_nonneg (hR0 a) _), ?_⟩
  · rw [← hsdiv]
    exact (hR.rpow hR0 hq).const_mul hA
  filter_upwards [hgood,
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).weak_gradient),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).harmonic)]
    with a ha hloc hweak hdiv
  intro i
  have hR1 : 1 ≤ R a := le_max_right _ _
  set r := ρ * R a with hrdef
  have hρr : ρ ≤ r := le_mul_of_one_le_right hρ0.le hR1
  have hr0 : 0 < r := hρ0.trans_le hρr
  have hXr : X a ≤ r := (le_max_left _ _ : X a ≤ R a).trans (le_mul_of_one_le_left (hR0 a) hρ)
  have hX2r : X a ≤ 2 * r := hXr.trans (by linarith)
  have hunit : euclideanNorm (unitVector i : Vec d) = 1 := by
    change Real.sqrt (dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1)) = 1
    rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]
  have hv2 : volume (ball (0 : Vec d) (2 * r)) ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hv2t : volume (ball (0 : Vec d) (2 * r)) ≠ ⊤ := (volume_ball_lt_top 0 _).ne
  let e : Vec d := unitVector i
  let φ := S.corrector e
  let V := ball (0 : Vec d) (2 * r)
  let G := fun x => e + φ.grad a x
  have hV : 0 < 2 * r := by positivity
  have hloc2 := hloc i (2 * r) hV
  have hg2 : MemLp G 2 (volume.restrict V) := (memLp_const e).add hloc2.2
  have hw2 : HasWeakGradient V (fun x => dot e x + φ.potential a x) G :=
    hasWeakGradient_add (hasWeakGradient_mono (Set.subset_univ V) (hasWeakGradient_dot e))
      (hasWeakGradient_mono (Set.subset_univ V) (hweak i))
  have hdiv2 : HasWeakDivergence V (fun x => (a x).mulVec (G x)) (fun _ => 0) :=
    (hdiv i).mono' (Set.subset_univ V)
  have hφ2 : vectorRms volume V (φ.grad a) ≤ C₀ := by
    have hh := (ha.2 (unitVector i) hunit (2 * r) hX2r).2
    simpa only [vectorRms, HomogenizationData.linearize_grad_unitVector] using hh
  have hconst : vectorRms volume V (fun _ => e) = 1 := by
    rw [vectorRms, setAverage_const hv2 hv2t]
    change euclideanNorm e = 1
    exact hunit
  have hG2 : vectorRms volume V G ≤ 1 + C₀ := by
    have hh := Lemma415Iteration.vectorRms_add_le hv2 hv2t (memLp_const e) hloc2.2
    rw [hconst] at hh
    exact hh.trans (add_le_add (le_refl 1) hφ2)
  have hG1 := hMeyers ρ r hρ hρr a (fun x => dot e x + φ.potential a x) G
    ((memLp_dot_ball e (2 * r)).add hloc2.1) (fun i => hg2.eval i) hw2 hdiv2
  have hcol : correctorColumn S a i = G := rfl
  rw [hcol]
  refine hG1.trans ?_
  have hrq : r ^ q = ρ ^ q * R a ^ q := Real.mul_rpow hρ0.le (hR0 a)
  have hmono := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ M * r ^ q)
  calc M * r ^ q * vectorRms volume V G ≤ M * r ^ q * (1 + C₀) := hmono
    _ = A * R a ^ q := by rw [hrq]; dsimp only [A]; ring

end Coordinates

/-! ## (3.87) at every centre, by stationarity -/

section Centres

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- The energy density `U(a, y) = ∑ᵢ |eᵢ + ∇φ_{eᵢ}(a, y)|²` of the corrected coordinates. -/
def columnEnergy (S : HomogenizationData P) (a : CoefficientField d Λ) (y : Vec d) : ℝ :=
  ∑ i, euclideanSq (correctorColumn S a i y)

theorem columnEnergy_nonneg (S : HomogenizationData P) (a : CoefficientField d Λ) (y : Vec d) :
    0 ≤ columnEnergy S a y :=
  Finset.sum_nonneg fun _ _ => euclideanSq_nonneg _

theorem measurable_columnEnergy (S : HomogenizationData P) :
    Measurable (fun p : CoefficientField d Λ × Vec d => columnEnergy S p.1 p.2) := by
  unfold columnEnergy correctorColumn
  exact Finset.measurable_sum _ fun i _ => measurable_euclideanSq.comp
    (measurable_const.add (S.corrector (unitVector i)).measurable_grad)

theorem measurable_columnEnergy_apply (S : HomogenizationData P) (a : CoefficientField d Λ) :
    Measurable (columnEnergy S a) := by
  have h : Measurable fun y : Vec d =>
      (fun p : CoefficientField d Λ × Vec d => columnEnergy S p.1 p.2) (a, y) :=
    (measurable_columnEnergy S).comp measurable_prodMk_left
  exact h

theorem integrable_columnEnergy (S : HomogenizationData P) {a : CoefficientField d Λ} {R : ℝ}
    (hg : ∀ i : Fin d, MemLp ((S.corrector (unitVector i)).grad a) 2 (volume.restrict (ball 0 R))) :
    Integrable (columnEnergy S a) (volume.restrict (ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_lt_top 0 R).ne
  have hi : ∀ i : Fin d, Integrable (fun y => euclideanSq (correctorColumn S a i y))
      (volume.restrict (ball 0 R)) := fun i =>
    integrable_euclideanSq_of_memLp ((memLp_const (unitVector i)).add (hg i))
  exact integrable_finsetSum _ fun i _ => hi i

/-- The energy `∫_{B₁(z)} U(a, ·)` of the corrected coordinates on the unit ball at `z`. -/
def unitBallColumnEnergy (S : HomogenizationData P) (z : Vec d) (a : CoefficientField d Λ) : ℝ :=
  (∫⁻ y in ball z 1, ENNReal.ofReal (columnEnergy S a y)).toReal

theorem unitBallColumnEnergy_nonneg (S : HomogenizationData P) (z : Vec d)
    (a : CoefficientField d Λ) : 0 ≤ unitBallColumnEnergy S z a :=
  ENNReal.toReal_nonneg

/-- The joint measurability of `(z, a) ↦ ∫_{B₁(z)} U(a, ·)`. -/
theorem measurable_unitBallColumnEnergy (S : HomogenizationData P) :
    Measurable (Function.uncurry (unitBallColumnEnergy S)) := by
  let A : Set ((Vec d × CoefficientField d Λ) × Vec d) :=
    {q | euclideanNorm (q.2 - q.1.1) < 1}
  have hA : MeasurableSet A :=
    measurableSet_lt (continuous_euclideanNorm'.measurable.comp
      (measurable_snd.sub (measurable_fst.comp measurable_fst))) measurable_const
  let f : (Vec d × CoefficientField d Λ) × Vec d → ℝ≥0∞ :=
    A.indicator fun q => ENNReal.ofReal (columnEnergy S q.1.2 q.2)
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp ((measurable_columnEnergy S).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).indicator hA
  have heq : Function.uncurry (unitBallColumnEnergy S) = fun p => (∫⁻ y, f (p, y)).toReal := by
    funext p
    change (∫⁻ y in ball p.1 1, ENNReal.ofReal (columnEnergy S p.2 y)).toReal = _
    rw [← lintegral_indicator (QSH.measurableSet_ball p.1 1)]
    congr 1
  rw [heq]
  exact hf.lintegral_prod_right'.ennreal_toReal

/-- `∫_{B_R(c)} g = ∫_{B_R} g(· + c)`. -/
theorem setLIntegral_ball_translate (g : Vec d → ℝ≥0∞) (c : Vec d) (R : ℝ) :
    ∫⁻ y in ball c R, g y = ∫⁻ x in ball 0 R, g (x + c) := by
  rw [← lintegral_indicator (QSH.measurableSet_ball c R),
    ← lintegral_indicator (QSH.measurableSet_ball 0 R),
    ← lintegral_add_right_eq_self (fun y => (ball c R).indicator g y) c]
  refine lintegral_congr fun x => ?_
  simp only [Set.indicator, ball, Set.mem_ofPred_eq, add_sub_cancel_right, sub_zero]

/-- `∫_U |g|² = |U| ‖g‖²_{L̲²(U)}`. -/
theorem setIntegral_euclideanSq_eq {U : Set (Vec d)} (hU : 0 < volume.real U)
    (g : Vec d → Vec d) :
    ∫ x in U, euclideanSq (g x) = volume.real U * vectorRms volume U g ^ 2 := by
  have h0 : 0 ≤ ⨍ x in U, euclideanSq (g x) :=
    setAverage_nonneg_of_nonneg fun x => euclideanSq_nonneg _
  rw [vectorRms, Real.sq_sqrt h0, setAverage_eq, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hU.ne', one_mul]

theorem measurable_unitBallColumnEnergy_apply (S : HomogenizationData P) (z : Vec d) :
    Measurable (unitBallColumnEnergy S z) := by
  have h : Measurable (fun a => Function.uncurry (unitBallColumnEnergy S) (z, a)) :=
    (measurable_unitBallColumnEnergy S).comp measurable_prodMk_left
  exact h

/-- The energy on `B₁(z)` from the energy on `B_ρ` of the translated field, when
`B₁(z) ⊆ B_ρ(k)`, `k ∈ ℤ^d`, by the stationarity of `∇φ_{eᵢ}`. -/
theorem unitBallColumnEnergy_le_of_lattice (S : HomogenizationData P) (k : LatticeIndex d)
    (z : Vec d) {ρ : ℝ} (hρ0 : 0 < ρ) (hsub : ball z 1 ⊆ ball (latticeShift k) ρ)
    (a : CoefficientField d Λ)
    (hst : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i : Fin d,
      (S.corrector (unitVector i)).grad a (x + latticeShift k) =
        (S.corrector (unitVector i)).grad (translate (latticeShift k) a) x)
    (hloc : ∀ i : Fin d, MemLp ((S.corrector (unitVector i)).grad (translate (latticeShift k) a)) 2
      (volume.restrict (ball 0 ρ)))
    {Y : ℝ} (hY : ∀ i : Fin d,
      vectorRms volume (ball 0 ρ) (correctorColumn S (translate (latticeShift k) a) i) ≤ Y) :
    unitBallColumnEnergy S z a ≤ d * volume.real (ball (0 : Vec d) ρ) * Y ^ 2 := by
  set b := translate (latticeShift k) a with hb
  set V : ℝ := volume.real (ball (0 : Vec d) ρ) with hVdef
  have hV : 0 < V := ball_volume_pos_finite d ρ hρ0
  have hint := integrable_columnEnergy S (a := b) (R := ρ) hloc
  have h1 : ∫⁻ y in ball z 1, ENNReal.ofReal (columnEnergy S a y) ≤
      ENNReal.ofReal (∫ x in ball 0 ρ, columnEnergy S b x) := by
    calc ∫⁻ y in ball z 1, ENNReal.ofReal (columnEnergy S a y)
        ≤ ∫⁻ y in ball (latticeShift k) ρ, ENNReal.ofReal (columnEnergy S a y) :=
          lintegral_mono_set hsub
      _ = ∫⁻ x in ball 0 ρ, ENNReal.ofReal (columnEnergy S a (x + latticeShift k)) :=
          setLIntegral_ball_translate _ _ _
      _ = ∫⁻ x in ball 0 ρ, ENNReal.ofReal (columnEnergy S b x) := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hst] with x hx
          simp only [columnEnergy, correctorColumn, hx]
      _ = ENNReal.ofReal (∫ x in ball 0 ρ, columnEnergy S b x) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => columnEnergy_nonneg S _ x)).symm
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.2 (volume_ball_lt_top 0 ρ).ne
  have h2 : ∫ x in ball 0 ρ, columnEnergy S b x ≤ d * V * Y ^ 2 := by
    have hi : ∀ i : Fin d, Integrable (fun x => euclideanSq (correctorColumn S b i x))
        (volume.restrict (ball 0 ρ)) := fun i =>
      integrable_euclideanSq_of_memLp ((memLp_const (unitVector i)).add (hloc i))
    have hsum : ∫ x in ball 0 ρ, columnEnergy S b x =
        ∑ i, ∫ x in ball 0 ρ, euclideanSq (correctorColumn S b i x) :=
      integral_finsetSum _ fun i _ => hi i
    rw [hsum]
    calc ∑ i, ∫ x in ball 0 ρ, euclideanSq (correctorColumn S b i x)
        ≤ ∑ _i : Fin d, V * Y ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [setIntegral_euclideanSq_eq hV]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hY i) 2)
            hV.le
      _ = d * V * Y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc unitBallColumnEnergy S z a
      ≤ (ENNReal.ofReal (∫ x in ball 0 ρ, columnEnergy S b x)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = ∫ x in ball 0 ρ, columnEnergy S b x :=
        ENNReal.toReal_ofReal (integral_nonneg fun x => columnEnergy_nonneg S _ x)
    _ ≤ d * V * Y ^ 2 := h2

/-- `B₁(z) ⊆ B_{1+d}(⌊z⌋)`. -/
theorem ball_one_subset_ball_floor (z : Vec d) :
    ball z 1 ⊆ ball (latticeShift (fun i => ⌊z i⌋)) (1 + d) := by
  have hzk : euclideanNorm (z - latticeShift (fun i => ⌊z i⌋)) ≤ d * 1 :=
    euclideanNorm_le_natCast_mul_of_abs_le zero_le_one fun i => by
      have h1 : (⌊z i⌋ : ℝ) ≤ z i := Int.floor_le _
      have h2 : z i < ⌊z i⌋ + 1 := Int.lt_floor_add_one _
      change |z i - (⌊z i⌋ : ℝ)| ≤ 1
      rw [abs_le]
      constructor <;> linarith
  intro y hy
  change euclideanNorm (y - z) < 1 at hy
  change euclideanNorm (y - latticeShift (fun i => ⌊z i⌋)) < 1 + d
  have h := euclideanNorm_add_le (y - z) (z - latticeShift (fun i => ⌊z i⌋))
  rw [sub_add_sub_cancel] at h
  linarith

/-- Almost surely, the energies on the unit balls are finite at every centre. -/
theorem ae_lintegral_ball_columnEnergy_eq (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ z : Vec d,
      ∫⁻ y in ball z 1, ENNReal.ofReal (columnEnergy S a y) =
        ENNReal.ofReal (unitBallColumnEnergy S z a) := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d =>
    (S.corrector (unitVector i)).locally_square_integrable] with a ha z
  have hR : 0 < euclideanNorm z + 1 := by
    have := euclideanNorm_nonneg z
    linarith
  have hsub : ball z 1 ⊆ ball 0 (euclideanNorm z + 1) := fun y hy => by
    change euclideanNorm (y - z) < 1 at hy
    change euclideanNorm (y - 0) < euclideanNorm z + 1
    have h := euclideanNorm_add_le (y - z) z
    rw [sub_add_cancel] at h
    rw [sub_zero]
    linarith
  have hint := integrable_columnEnergy S (a := a) (R := euclideanNorm z + 1)
    fun i => (ha i _ hR).2
  rw [unitBallColumnEnergy, ENNReal.ofReal_toReal]
  exact ne_of_lt ((lintegral_mono_set hsub).trans_lt hint.lintegral_lt_top)

/-- **(3.87) at every centre**: the energies `∫_{B₁(z)} ∑ᵢ |eᵢ + ∇φ_{eᵢ}|²` of the corrected
coordinates on the unit balls are `O_{(2+δ)/2}(C)` at every centre `z`, for any homogenization data
of any law, with `δ` and `C` depending only on `d` and `Λ`; almost surely they are finite at every
centre. The centre `z` is moved to the lattice point `⌊z⌋` by the stationarity of `∇φ_{eᵢ}`, and
`B₁(z) ⊆ B_{1+d}(⌊z⌋)`. -/
theorem unitBallColumnEnergy_osBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        (∀ z : Vec d, OsBound P (unitBallColumnEnergy S z) ((2 + δ) / 2) C) ∧
        ∀ᵐ a ∂P, ∀ z : Vec d,
          ∫⁻ y in ball z 1, ENNReal.ofReal (columnEnergy S a y) =
            ENNReal.ofReal (unitBallColumnEnergy S z a) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hρ : (1 : ℝ) ≤ 1 + d := by linarith
  have hρ0 : (0 : ℝ) < 1 + d := by linarith
  obtain ⟨δ, C, hδ, hC, hY⟩ := correctorColumn_ball_meyers hd hΛ hρ
  have hV : 0 < volume.real (ball (0 : Vec d) (1 + d)) := ball_volume_pos_finite d _ hρ0
  refine ⟨δ, d * volume.real (ball (0 : Vec d) (1 + d)) * C ^ 2, hδ, by positivity,
    fun P hP S => ⟨fun z => ?_, ae_lintegral_ball_columnEnergy_eq S⟩⟩
  let k : LatticeIndex d := fun i => ⌊z i⌋
  have hT : MeasurePreserving (translate (latticeShift k)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  obtain ⟨Y, hYo, hY0, hYa⟩ := hY P hP S
  have hYT : OsBound P (fun a => d * volume.real (ball (0 : Vec d) (1 + d)) *
      Y (translate (latticeShift k) a) ^ 2) ((2 + δ) / 2)
      (d * volume.real (ball (0 : Vec d) (1 + d)) * C ^ 2) := by
    have h1 := (hYo.comp_measurePreserving hT).rpow (fun a => hY0 _) two_pos
    simp only [Real.rpow_two] at h1
    exact h1.const_mul (by positivity)
  refine hYT.of_le_ae (measurable_unitBallColumnEnergy_apply S z) ?_
  filter_upwards [hT.quasiMeasurePreserving.ae hYa,
    hT.quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable),
    ae_all_iff.mpr fun i : Fin d => (S.corrector (unitVector i)).stationary k] with a hYa' hloc hst
  exact unitBallColumnEnergy_le_of_lattice S k z hρ0 (ball_one_subset_ball_floor z) a
    (ae_all_iff.mpr hst) (fun i => (hloc i _ hρ0).2) hYa'

end Centres

/-! ## Lemma A.4 on unit balls -/

section Covering

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `|B_R(c)| = |B_R|`. -/
theorem volume_ball_eq_volume_ball_zero (c : Vec d) (R : ℝ) :
    volume (ball c R) = volume (ball (0 : Vec d) R) := by
  have h : ball c R = (fun x => x + -c) ⁻¹' ball (0 : Vec d) R := by
    ext x
    simp only [ball, Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg, neg_zero, add_zero]
  rw [h, measure_preimage_add_right]

/-- **Lemma A.4 on unit balls**: if the energies `E(z) ≥ ∫_{B₁(z)} U` on the unit balls are
`O_σ(C)` at every centre (`σ ≥ 1`), then `∫ w U ≤ O_σ(C ∫ W / |B₁|)` for every weight `w` dominated
on unit balls by an integrable `W > 0`: `w(y) ≤ W(z)` for `|y - z| < 1`. -/
theorem osBound_lintegral_weight_of_unitBall [IsProbabilityMeasure P] {U : Ω → Vec d → ℝ}
    (hUm : ∀ ω, Measurable (U ω)) {E : Vec d → Ω → ℝ} {σ C : ℝ} (hσ : 1 ≤ σ)
    (hEm : Measurable (Function.uncurry E)) (hE0 : ∀ z ω, 0 ≤ E z ω)
    (hE : ∀ z, OsBound P (E z) σ C)
    (hUE : ∀ᵐ ω ∂P, ∀ z, ∫⁻ y in ball z 1, ENNReal.ofReal (U ω y) ≤ ENNReal.ofReal (E z ω))
    {w W : Vec d → ℝ} (hWm : Measurable W) (hW0 : ∀ z, 0 < W z) (hWi : Integrable W)
    (hwW : ∀ y z, euclideanNorm (y - z) < 1 → w y ≤ W z) :
    ∃ Z : Ω → ℝ, OsBound P Z σ (C * (∫ z, W z) / volume.real (ball (0 : Vec d) 1)) ∧
      (∀ ω, 0 ≤ Z ω) ∧
      ∀ᵐ ω ∂P, ∫⁻ y, ENNReal.ofReal (w y) * ENNReal.ofReal (U ω y) ≤ ENNReal.ofReal (Z ω) := by
  set B : ℝ := volume.real (ball (0 : Vec d) 1) with hBdef
  have hB : 0 < B := ball_volume_pos_finite d 1 one_pos
  have hC : 0 < C := (hE 0).scale_pos
  have hWpos : 0 < ∫ z, W z := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hW0 z).le) hWi]
    have : Function.support W = Set.univ := Set.eq_univ_of_forall fun z => (hW0 z).ne'
    rw [this]
    simpa using NeZero.ne (volume : Measure (Vec d))
  let X : Vec d → Ω → ℝ := fun z ω => W z * E z ω
  have hXm : Measurable (Function.uncurry X) :=
    (hWm.comp measurable_fst).mul hEm
  have hX0 : ∀ z ω, 0 ≤ X z ω := fun z ω => mul_nonneg (hW0 z).le (hE0 z ω)
  have hθpos : 0 < ∫ z, W z * C := by rw [integral_mul_const]; positivity
  obtain ⟨hint, hO⟩ := osBound_integral hσ hXm hX0 (hWm.mul_const C) (hWi.mul_const C) hθpos
    fun z => (hE z).const_mul (hW0 z)
  refine ⟨fun ω => B⁻¹ * ∫ z, X z ω, ?_, fun ω => mul_nonneg (inv_nonneg.2 hB.le)
    (integral_nonneg fun z => hX0 z ω), ?_⟩
  · refine (hO.const_mul (inv_pos.2 hB)).mono_scale (le_of_eq ?_)
    rw [integral_mul_const]
    field_simp
  filter_upwards [hUE, hint] with ω hω hiω
  set f : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (U ω y) with hfdef
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (hUm ω)
  let A : Set (Vec d × Vec d) := {p | euclideanNorm (p.1 - p.2) < 1}
  have hA : MeasurableSet A :=
    measurableSet_lt (continuous_euclideanNorm'.measurable.comp
      (measurable_fst.sub measurable_snd)) measurable_const
  let G : Vec d × Vec d → ℝ≥0∞ := A.indicator fun p => ENNReal.ofReal (W p.2) * f p.1
  have hGm : Measurable G :=
    ((ENNReal.measurable_ofReal.comp (hWm.comp measurable_snd)).mul
      (hfm.comp measurable_fst)).indicator hA
  have hV1 : volume (ball (0 : Vec d) 1) = ENNReal.ofReal B := by
    rw [hBdef, Measure.real, ENNReal.ofReal_toReal (volume_ball_lt_top 0 1).ne]
  have hstep1 : ∀ y, ENNReal.ofReal B * (ENNReal.ofReal (w y) * f y) ≤ ∫⁻ z, G (y, z) := by
    intro y
    calc ENNReal.ofReal B * (ENNReal.ofReal (w y) * f y)
        = ∫⁻ z in ball y 1, ENNReal.ofReal (w y) * f y := by
          rw [setLIntegral_const, volume_ball_eq_volume_ball_zero, hV1, mul_comm]
      _ = ∫⁻ z, (ball y 1).indicator (fun _ => ENNReal.ofReal (w y) * f y) z :=
          (lintegral_indicator (QSH.measurableSet_ball y 1) _).symm
      _ ≤ ∫⁻ z, G (y, z) := lintegral_mono fun z => by
          by_cases hz : euclideanNorm (z - y) < 1
          · have hz' : euclideanNorm (y - z) < 1 := by rwa [euclideanNorm_sub_comm]
            have hmem : z ∈ ball y 1 := hz
            have hmemA : (y, z) ∈ A := hz'
            rw [Set.indicator_of_mem hmem]
            change _ ≤ A.indicator (fun p => ENNReal.ofReal (W p.2) * f p.1) (y, z)
            rw [Set.indicator_of_mem hmemA]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hwW y z hz')) _
          · have hmem : z ∉ ball y 1 := hz
            rw [Set.indicator_of_notMem hmem]
            exact zero_le
  have hstep3 : ∀ z, ∫⁻ y, G (y, z) = ENNReal.ofReal (W z) * ∫⁻ y in ball z 1, f y := by
    intro z
    rw [← lintegral_const_mul _ hfm, ← lintegral_indicator (QSH.measurableSet_ball z 1)]
    refine lintegral_congr fun y => ?_
    simp only [G, A, Set.indicator, ball, Set.mem_ofPred_eq]
    by_cases h : euclideanNorm (y - z) < 1 <;> simp [h]
  have key : ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (w y) * f y ≤
      ENNReal.ofReal (∫ z, X z ω) := by
    calc ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (w y) * f y
        = ∫⁻ y, ENNReal.ofReal B * (ENNReal.ofReal (w y) * f y) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ y, ∫⁻ z, G (y, z) := lintegral_mono hstep1
      _ = ∫⁻ z, ∫⁻ y, G (y, z) :=
          lintegral_lintegral_swap (f := fun y z => G (y, z)) hGm.aemeasurable
      _ = ∫⁻ z, ENNReal.ofReal (W z) * ∫⁻ y in ball z 1, f y := lintegral_congr hstep3
      _ ≤ ∫⁻ z, ENNReal.ofReal (W z) * ENNReal.ofReal (E z ω) :=
          lintegral_mono fun z => mul_le_mul_right (hω z) _
      _ = ∫⁻ z, ENNReal.ofReal (X z ω) :=
          lintegral_congr fun z => (ENNReal.ofReal_mul (hW0 z).le).symm
      _ = ENNReal.ofReal (∫ z, X z ω) :=
          (ofReal_integral_eq_lintegral_ofReal hiω (Eventually.of_forall fun z => hX0 z ω)).symm
  calc ∫⁻ y, ENNReal.ofReal (w y) * f y
      = ENNReal.ofReal B⁻¹ * (ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (w y) * f y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hB.le), inv_mul_cancel₀ hB.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal (∫ z, X z ω) := mul_le_mul_right key _
    _ = ENNReal.ofReal (B⁻¹ * ∫ z, X z ω) := (ENNReal.ofReal_mul (inv_nonneg.2 hB.le)).symm

end Covering

/-! ## The weights -/

/-- The weight `Ψ(x) = exp(-|x|)` of the proof of Theorem 4.24. -/
def expWeight (x : Vec d) : ℝ := Real.exp (-euclideanNorm x)

theorem expWeight_pos (x : Vec d) : 0 < expWeight x := Real.exp_pos _

theorem continuous_expWeight : Continuous (expWeight (d := d)) :=
  (continuous_euclideanNorm'.neg).rexp

theorem measurable_expWeight : Measurable (expWeight (d := d)) :=
  continuous_expWeight.measurable

/-- `Ψ(y) ≤ Ψ(x) e^{|x - y|}`. -/
theorem expWeight_le_mul_exp (x y : Vec d) :
    expWeight y ≤ expWeight x * Real.exp (euclideanNorm (x - y)) := by
  unfold expWeight
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := euclideanNorm_add_le (x - y) y
  rw [sub_add_cancel] at h
  linarith

/-- `e^{-t} ≤ n^n (1 + t)^{-n}` for `t ≥ 0`, `n ≥ 1`. -/
theorem exp_neg_le_mul_rpow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ (n : ℝ) ^ n * (1 + t) ^ (-(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 + t ≤ n * Real.exp (t / n) := by
    have := Real.add_one_le_exp (t / n)
    calc 1 + t ≤ n + t := by linarith
      _ = n * (t / n + 1) := by field_simp; ring
      _ ≤ n * Real.exp (t / n) := mul_le_mul_of_nonneg_left this hn0.le
  have h2 : (1 + t) ^ n ≤ (n : ℝ) ^ n * Real.exp t := by
    calc (1 + t) ^ n ≤ (n * Real.exp (t / n)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = (n : ℝ) ^ n * Real.exp t := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne']
  have hp : 0 < (1 + t) ^ n := by positivity
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ hp]
  calc (Real.exp t)⁻¹ * (1 + t) ^ n ≤ (Real.exp t)⁻¹ * ((n : ℝ) ^ n * Real.exp t) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Real.exp_pos t).le)
    _ = (n : ℝ) ^ n := by field_simp

theorem integrable_expWeight : Integrable (expWeight (d := d)) := by
  have hr : ((Module.finrank ℝ (Vec d) : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [Module.finrank_fin_fun]
    exact_mod_cast Nat.lt_succ_self d
  refine ((integrable_one_add_norm (μ := (volume : Measure (Vec d))) hr).const_mul
    (((d + 1 : ℕ) : ℝ) ^ (d + 1))).mono' continuous_expWeight.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (expWeight_pos x)]
  have h1 := exp_neg_le_mul_rpow (n := d + 1) (by omega) (euclideanNorm_nonneg x)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [norm_le_euclideanNorm' x]) (neg_nonpos.2 (by positivity))

theorem integral_expWeight_pos : 0 < ∫ x, expWeight (d := d) x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (expWeight_pos x).le) integrable_expWeight]
  have : Function.support (expWeight (d := d)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (expWeight_pos x).ne'
  rw [this]
  simpa using NeZero.ne (volume : Measure (Vec d))

theorem euclideanSq_neg (v : Vec d) : euclideanSq (-v) = euclideanSq v := by
  simp [euclideanSq, dot]

theorem euclideanHeatKernel_sub_comm (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  unfold euclideanHeatKernel
  rw [← neg_sub, euclideanSq_neg]

theorem euclideanHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : Vec d) : 0 < euclideanHeatKernel t x := by
  unfold euclideanHeatKernel
  have : 0 < 4 * Real.pi * t := by positivity
  positivity

/-- **The Gaussian weight on balls of radius `ε`**: for `t ≥ ε²` and `|y - z| < ε`,
`Φ(t, y - c) ≤ e^{1/4} 2^{d/2} Φ(2t, z - c)`. -/
theorem euclideanHeatKernel_le_of_lt {t ε : ℝ} (ht0 : 0 < t) (ht : ε ^ 2 ≤ t) (c y z : Vec d)
    (hyz : euclideanNorm (y - z) < ε) :
    euclideanHeatKernel t (y - c) ≤
      Real.exp (1 / 4) * 2 ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) (z - c) := by
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have htwo : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num) hpos.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hyz2 : euclideanSq (y - z) ≤ ε ^ 2 := by
    have h0 := euclideanSq_nonneg (y - z)
    have hn : euclideanNorm (y - z) ^ 2 = euclideanSq (y - z) := Real.sq_sqrt h0
    have hn0 : 0 ≤ euclideanNorm (y - z) := euclideanNorm_nonneg _
    nlinarith
  have hge := euclideanSq_sub_ge (z - c) (z - y)
  rw [sub_sub_sub_cancel_left] at hge
  have hzy : euclideanSq (z - y) = euclideanSq (y - z) := by rw [← neg_sub, euclideanSq_neg]
  rw [hzy] at hge
  have hexp : -euclideanSq (y - c) / (4 * t) ≤ 1 / 4 + -euclideanSq (z - c) / (4 * (2 * t)) := by
    have key : -euclideanSq (y - c) / (4 * t) ≤ -(euclideanSq (z - c) / 2 - ε ^ 2) / (4 * t) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have e1 : -(euclideanSq (z - c) / 2 - ε ^ 2) / (4 * t) =
        ε ^ 2 / (4 * t) + -euclideanSq (z - c) / (4 * (2 * t)) := by
      field_simp
      ring
    have e2 : ε ^ 2 / (4 * t) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  unfold euclideanHeatKernel
  rw [← htwo]
  calc (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq (y - c) / (4 * t))
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (1 / 4 + -euclideanSq (z - c) / (4 * (2 * t))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-! ## The heat smoothing -/

section Heat

theorem heatSmooth_apply (t : ℝ) (ψ : Vec d → ℝ) (x : Vec d) :
    heatSmooth t ψ x = ∫ y, euclideanHeatKernel t y * ψ (x - y) := by
  simp only [heatSmooth, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem heatSmooth_eq_integral_kernel_sub (t : ℝ) (ψ : Vec d → ℝ) (x : Vec d) :
    heatSmooth t ψ x = ∫ y, euclideanHeatKernel t (y - x) * ψ y := by
  rw [heatSmooth_apply, ← integral_sub_left_eq_self
    (fun y => euclideanHeatKernel t (y - x) * ψ y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel_left]
  rw [show euclideanHeatKernel t (-y) = euclideanHeatKernel t y by
    unfold euclideanHeatKernel; rw [euclideanSq_neg]]

theorem heatSmooth_congr_ae {t : ℝ} {F G : Vec d → ℝ} (h : F =ᵐ[volume] G) :
    heatSmooth t F = heatSmooth t G := by
  funext x
  rw [heatSmooth_eq_integral_kernel_sub, heatSmooth_eq_integral_kernel_sub]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- **Joint measurability of the heat smoothing** `(ω, t, x) ↦ (Φ(t) ∗ F(ω, ·))(x)` of a jointly
measurable family. -/
theorem measurable_heatSmooth_uncurry {α : Type*} [MeasurableSpace α] {F : α → Vec d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : α × ℝ × Vec d => heatSmooth p.2.1 (F p.1) p.2.2) := by
  have hf : StronglyMeasurable (Function.uncurry fun (p : α × ℝ × Vec d) (y : Vec d) =>
      euclideanHeatKernel p.2.1 y * F p.1 (p.2.2 - y)) := by
    have hK : Measurable (fun q : ℝ × Vec d => euclideanHeatKernel q.1 q.2) := by
      unfold euclideanHeatKernel euclideanSq dot
      fun_prop
    refine Measurable.stronglyMeasurable ?_
    exact (hK.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd)))
  have h := hf.integral_prod_right (ν := volume)
  have heq : (fun p : α × ℝ × Vec d => heatSmooth p.2.1 (F p.1) p.2.2) =
      fun p => ∫ y, euclideanHeatKernel p.2.1 y * F p.1 (p.2.2 - y) :=
    funext fun p => heatSmooth_apply _ _ _
  rw [heq]
  exact h.measurable

theorem measurable_heatSmooth_prod {F : Vec d → ℝ} (hF : Measurable F) :
    Measurable (fun p : ℝ × Vec d => heatSmooth p.1 F p.2) := by
  have hK : Measurable (fun q : ℝ × Vec d => euclideanHeatKernel q.1 q.2) := by
    unfold euclideanHeatKernel euclideanSq dot
    fun_prop
  have hf : StronglyMeasurable (Function.uncurry fun (p : ℝ × Vec d) (y : Vec d) =>
      euclideanHeatKernel p.1 y * F (p.2 - y)) := by
    refine Measurable.stronglyMeasurable ?_
    exact (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hF.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  have heq : (fun p : ℝ × Vec d => heatSmooth p.1 F p.2) =
      fun p => ∫ y, euclideanHeatKernel p.1 y * F (p.2 - y) :=
    funext fun p => heatSmooth_apply _ _ _
  rw [heq]
  exact (hf.integral_prod_right (ν := volume)).measurable

/-- **Jensen's inequality for the heat smoothing**:
`(Φ(t) ∗ F)(x)² ≤ ∫ Φ(t, y - x) F(y)² dy`. -/
theorem ofReal_heatSmooth_sq_le_lintegral {t : ℝ} (ht : 0 < t) {F : Vec d → ℝ}
    (hF : AEStronglyMeasurable F volume) (x : Vec d) :
    ENNReal.ofReal (heatSmooth t F x ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) * ENNReal.ofReal (F y ^ 2) := by
  by_cases htop : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) *
      ENNReal.ofReal (F y ^ 2) = ⊤
  · rw [htop]
    exact le_top
  have hnn : ∀ y, 0 ≤ euclideanHeatKernel t (y - x) * F y ^ 2 := fun y =>
    mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (sq_nonneg _)
  have hlin : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x) * F y ^ 2) =
      ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) * ENNReal.ofReal (F y ^ 2) :=
    lintegral_congr fun y => ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ht.le _)
  have hcont : Continuous fun y => euclideanHeatKernel t (y - x) :=
    (contDiff_euclideanHeatKernel t).continuous.comp (continuous_id.sub continuous_const)
  have hi : Integrable (fun y => euclideanHeatKernel t (y - x) * F y ^ 2) := by
    refine ⟨hcont.aestronglyMeasurable.mul (hF.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlin]
    exact lt_top_iff_ne_top.2 htop
  obtain ⟨-, hJ⟩ := integrable_and_abs_integral_heat_le ht x hF hi
  have habs : |heatSmooth t F x| ≤ Real.sqrt (∫ y, euclideanHeatKernel t (y - x) * F y ^ 2) := by
    rw [heatSmooth_eq_integral_kernel_sub]
    refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) hJ)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le (y - x))]
  have hsq : heatSmooth t F x ^ 2 ≤ ∫ y, euclideanHeatKernel t (y - x) * F y ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, Real.sq_sqrt (integral_nonneg hnn)] at h
  calc ENNReal.ofReal (heatSmooth t F x ^ 2)
      ≤ ENNReal.ofReal (∫ y, euclideanHeatKernel t (y - x) * F y ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
    _ = ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x) * F y ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)
    _ = _ := hlin

end Heat

/-! ## Small scales: the weight under the heat flow -/

section SmallScales

/-- `Φ(t, z) e^{|z|} ≤ 2^{d/2} e^{2t} Φ(2t, z)`, from `|z| ≤ |z|²/(8t) + 2t`. -/
theorem euclideanHeatKernel_mul_exp_norm_le {t : ℝ} (ht : 0 < t) (z : Vec d) :
    euclideanHeatKernel t z * Real.exp (euclideanNorm z) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) * euclideanHeatKernel (2 * t) z := by
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have htwo : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num) hpos.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hsq : euclideanNorm z ^ 2 = euclideanSq z := Real.sq_sqrt (euclideanSq_nonneg z)
  have hexp : -euclideanSq z / (4 * t) + euclideanNorm z ≤
      2 * t + -euclideanSq z / (4 * (2 * t)) := by
    rw [← hsq]
    set n := euclideanNorm z
    have key : 0 ≤ (n - 4 * t) ^ 2 / (8 * t) := by positivity
    have e : (n - 4 * t) ^ 2 / (8 * t) = n ^ 2 / (8 * t) - n + 2 * t := by
      field_simp
      ring
    have e1 : -n ^ 2 / (4 * t) = -(n ^ 2 / (8 * t)) - n ^ 2 / (8 * t) := by field_simp; ring
    have e2 : -n ^ 2 / (4 * (2 * t)) = -(n ^ 2 / (8 * t)) := by field_simp; ring
    rw [e1, e2]
    linarith
  unfold euclideanHeatKernel
  rw [← htwo]
  have hc : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
    positivity
  calc 2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq z / (4 * t)) * Real.exp (euclideanNorm z)
      = 2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq z / (4 * t) + euclideanNorm z) := by
        rw [Real.exp_add]; ring
    _ ≤ 2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (2 * t + -euclideanSq z / (4 * (2 * t))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc
    _ = _ := by rw [Real.exp_add]; ring

/-- **The weight `Ψ` under the heat flow**: `∫ Ψ(x) Φ(t, y - x) dx ≤ 2^{d/2} e^{2t} Ψ(y)`. -/
theorem lintegral_expWeight_mul_heatKernel_le {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (euclideanHeatKernel t (y - x)) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) * expWeight y) := by
  have hpt : ∀ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (euclideanHeatKernel t (y - x)) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) * expWeight y) *
        ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) := fun x => by
    rw [← ENNReal.ofReal_mul (expWeight_pos x).le,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (expWeight_pos y).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := expWeight_le_mul_exp y x
    have h2 := euclideanHeatKernel_mul_exp_norm_le ht (y - x)
    have hk := euclideanHeatKernel_nonneg ht.le (y - x)
    rw [euclideanHeatKernel_sub_comm (2 * t) x y]
    calc expWeight x * euclideanHeatKernel t (y - x)
        ≤ expWeight y * Real.exp (euclideanNorm (y - x)) * euclideanHeatKernel t (y - x) :=
          mul_le_mul_of_nonneg_right h1 hk
      _ = expWeight y * (euclideanHeatKernel t (y - x) * Real.exp (euclideanNorm (y - x))) := by
          ring
      _ ≤ expWeight y * (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) *
            euclideanHeatKernel (2 * t) (y - x)) :=
          mul_le_mul_of_nonneg_left h2 (expWeight_pos y).le
      _ = _ := by ring
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (euclideanHeatKernel t (y - x))
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) * expWeight y) *
          ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) * expWeight y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_euclideanHeatKernel_sub (by positivity) y, mul_one]

/-- **Small scales, one time** (the book's Jensen step in the proof of Theorem 4.24, with `Ψ`):
`∫ Ψ (Φ(t) ∗ F)² ≤ 2^{d/2} e² ∫ Ψ F²` for `0 < t ≤ 1` and a measurable `F`. -/
theorem lintegral_expWeight_heatSmooth_sq_le_of_measurable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {F : Vec d → ℝ} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (heatSmooth t F x ^ 2) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F y ^ 2) := by
  have hK : 2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) ≤ 2 ^ ((d : ℝ) / 2) * Real.exp 2 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hm : Measurable fun p : Vec d × Vec d => ENNReal.ofReal (expWeight p.1) *
      (ENNReal.ofReal (euclideanHeatKernel t (p.2 - p.1)) * ENNReal.ofReal (F p.2 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_expWeight.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp ((contDiff_euclideanHeatKernel t).continuous.measurable.comp
        (measurable_snd.sub measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp ((hF.comp measurable_snd).pow_const 2)))
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (heatSmooth t F x ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (expWeight x) * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) *
          ENNReal.ofReal (F y ^ 2) :=
        lintegral_mono fun x => mul_le_mul_right
          (ofReal_heatSmooth_sq_le_lintegral ht hF.aestronglyMeasurable x) _
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (euclideanHeatKernel t (y - x)) * ENNReal.ofReal (F y ^ 2)) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (euclideanHeatKernel t (y - x)) * ENNReal.ofReal (F y ^ 2)) :=
        lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (euclideanHeatKernel t (y - x)) * ENNReal.ofReal (F y ^ 2)))
          hm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (F y ^ 2) * ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ENNReal.ofReal (euclideanHeatKernel t (y - x)) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        ring
    _ ≤ ∫⁻ y, ENNReal.ofReal (F y ^ 2) *
          ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2 * expWeight y) :=
        lintegral_mono fun y => mul_le_mul_right ((lintegral_expWeight_mul_heatKernel_le ht y).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (expWeight_pos y).le))) _
    _ = ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
          ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F y ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- **Small scales, one time**, for an almost everywhere strongly measurable `F`. -/
theorem lintegral_expWeight_heatSmooth_sq_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {F : Vec d → ℝ} (hF : AEStronglyMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (heatSmooth t F x ^ 2) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F y ^ 2) := by
  have h := lintegral_expWeight_heatSmooth_sq_le_of_measurable ht ht1
    hF.stronglyMeasurable_mk.measurable
  rw [heatSmooth_congr_ae hF.ae_eq_mk]
  refine h.trans_eq ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hF.ae_eq_mk] with y hy
  rw [hy]

/-- **(4.143) at the small scales** (the book's second term, with `Ψ`): for `0 < τ ≤ 1` and an
integer `m ≥ 1`,
`∫ Ψ(x) ∫₀^τ t^{m-1} (Φ(t) ∗ F)(x)² dt dx ≤ 2^{d/2} e² (τ^m/m) ∫ Ψ F²`; with `τ = ε²` this is
`C(d) ε^{2m}/m ∫ Ψ F²`. -/
theorem lintegral_expWeight_smallScales_le {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) {F : Vec d → ℝ} (hF : AEStronglyMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ∫⁻ t in Ioc 0 τ,
        ENNReal.ofReal (t ^ (m - 1)) * ENNReal.ofReal (heatSmooth t F x ^ 2) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2 * (τ ^ m / m)) *
        ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F y ^ 2) := by
  obtain ⟨F', hF'm, hFF'⟩ : ∃ F' : Vec d → ℝ, Measurable F' ∧ F =ᵐ[volume] F' :=
    ⟨hF.mk F, hF.stronglyMeasurable_mk.measurable, hF.ae_eq_mk⟩
  have hHeq : ∀ t, heatSmooth t F = heatSmooth t F' := fun t => heatSmooth_congr_ae hFF'
  have hIeq : ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F y ^ 2) =
      ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F' y ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hFF'] with y hy
    rw [hy]
  simp only [hHeq, hIeq]
  set I := ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F' y ^ 2) with hI
  set K : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hK
  have hHm : Measurable fun p : ℝ × Vec d => heatSmooth p.1 F' p.2 :=
    measurable_heatSmooth_prod hF'm
  have hmeas : Measurable fun p : Vec d × ℝ => ENNReal.ofReal (expWeight p.1) *
      (ENNReal.ofReal (p.2 ^ (m - 1)) * ENNReal.ofReal (heatSmooth p.2 F' p.1 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_expWeight.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
        (ENNReal.measurable_ofReal.comp ((hHm.comp (measurable_snd.prodMk measurable_fst)).pow_const
          2)))
  have hpow : ∫⁻ t in Ioc 0 τ, ENNReal.ofReal (t ^ (m - 1)) = ENNReal.ofReal (τ ^ m / m) := by
    have hint : IntegrableOn (fun t : ℝ => t ^ (m - 1)) (Ioc 0 τ) :=
      (continuous_pow (m - 1)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => pow_nonneg ht.1.le _),
      ← intervalIntegral.integral_of_le hτ.le, integral_pow]
    congr 1
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hc : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub (show 1 ≤ m from hm)]
      push_cast
      ring
    rw [hm1, hc, zero_pow hm.ne', sub_zero]
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ∫⁻ t in Ioc 0 τ,
        ENNReal.ofReal (t ^ (m - 1)) * ENNReal.ofReal (heatSmooth t F' x ^ 2)
      = ∫⁻ x, ∫⁻ t in Ioc 0 τ, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (t ^ (m - 1)) * ENNReal.ofReal (heatSmooth t F' x ^ 2)) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Ioc 0 τ, ∫⁻ x, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (t ^ (m - 1)) * ENNReal.ofReal (heatSmooth t F' x ^ 2)) :=
        lintegral_lintegral_swap (f := fun x t => ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (t ^ (m - 1)) * ENNReal.ofReal (heatSmooth t F' x ^ 2)))
          hmeas.aemeasurable
    _ = ∫⁻ t in Ioc 0 τ, ENNReal.ofReal (t ^ (m - 1)) * ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ENNReal.ofReal (heatSmooth t F' x ^ 2) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        ring
    _ ≤ ∫⁻ t in Ioc 0 τ, ENNReal.ofReal (t ^ (m - 1)) * (ENNReal.ofReal K * I) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
        exact mul_le_mul_right (lintegral_expWeight_heatSmooth_sq_le_of_measurable ht.1
          (ht.2.trans hτ1) hF'm) _
    _ = ENNReal.ofReal (τ ^ m / m) * (ENNReal.ofReal K * I) := by
        rw [lintegral_mul_const (f := fun t : ℝ => ENNReal.ofReal (t ^ (m - 1))) _
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)), hpow]
    _ = ENNReal.ofReal (K * (τ ^ m / m)) * I := by
        rw [ENNReal.ofReal_mul (p := K) (q := τ ^ m / m) (by positivity)]
        ring

end SmallScales

/-! ## The corrector fields against the corrected coordinates -/

section Fields

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- **Pointwise bounds by the corrected coordinates**: almost surely, for almost every `y`,
`|∇φ_e(y)|² ≤ 2Λ²(1 + U(y))`, and the squares of the components of `∇φ_e(y)` and of
`a(y)(e + ∇φ_e(y)) - āe` are at most `2Λ²(1 + U(y))`, for every corrector `φ_e` of `S`
(uniqueness of corrector gradients, `Corrector.ae_grad_eq`). -/
theorem ae_sq_le_columnEnergy (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) {e : Vec d} (he : euclideanNorm e < 1) :
    ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      euclideanSq ((S.corrector e).grad a y) ≤ 2 * Λ ^ 2 * (1 + columnEnergy S a y) ∧
      ∀ j : Fin d,
        ((S.corrector e).grad a y j) ^ 2 ≤ 2 * Λ ^ 2 * (1 + columnEnergy S a y) ∧
        (((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j) ^ 2 ≤
          2 * Λ ^ 2 * (1 + columnEnergy S a y) := by
  have := hP.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ1 : 1 ≤ Λ ^ 2 := by nlinarith
  have hA := S.homogenizedMatrixBounds hΛ0
  have he1 := euclideanSq_le_one_of_euclideanNorm_lt_one he
  have he0 := euclideanSq_nonneg e
  have hAe : euclideanSq (S.homogenized.mulVec e) ≤ Λ ^ 2 :=
    (euclideanSq_mulVec_le_of_bounds S.symmetric hA e).trans (by nlinarith)
  filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) (S.linearize.corrector e)]
    with a ha
  filter_upwards [ha] with y hy
  have hcf : e + (S.corrector e).grad a y = correctedField S a e y := by
    rw [hy, S.add_linearize_grad]
  have hU0 := columnEnergy_nonneg S a y
  have hcfU : euclideanSq (correctedField S a e y) ≤ columnEnergy S a y := by
    have h := euclideanSq_correctedField_le S a e y
    change _ ≤ euclideanSq e * columnEnergy S a y at h
    nlinarith
  have hg : (S.corrector e).grad a y = correctedField S a e y - e := by
    rw [← hcf]
    abel
  have hgrad : euclideanSq ((S.corrector e).grad a y) ≤ 2 * Λ ^ 2 * (1 + columnEnergy S a y) := by
    rw [hg]
    have h := euclideanSq_sub_le_two (correctedField S a e y) e
    nlinarith [mul_nonneg (sub_nonneg.2 hΛ1) (add_nonneg zero_le_one hU0)]
  refine ⟨hgrad, fun j => ⟨(sq_apply_le_euclideanSq _ j).trans hgrad, ?_⟩⟩
  have hbd : HomogenizedMatrixBounds (a y) Λ := fun ξ => a.elliptic y ξ
  have h1 := euclideanSq_mulVec_le_of_bounds (a.symmetric y) hbd (correctedField S a e y)
  have h2 := euclideanSq_sub_le_two ((a y).mulVec (e + (S.corrector e).grad a y))
    (S.homogenized.mulVec e)
  rw [hcf] at h2 ⊢
  refine (sq_apply_le_euclideanSq _ j).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hcfU (sq_nonneg Λ)]

/-- `F_ε(x) = ∂ⱼφ_e(x/ε)`. -/
def rescaledGradient (S : HomogenizationData P) (e : Vec d) (ε : ℝ) (j : Fin d)
    (a : CoefficientField d Λ) (x : Vec d) : ℝ :=
  (S.corrector e).grad a (ε⁻¹ • x) j

/-- `F_ε(x) = (a(x/ε)(e + ∇φ_e(x/ε)) - āe)_j`. -/
def rescaledFlux (S : HomogenizationData P) (e : Vec d) (ε : ℝ) (j : Fin d)
    (a : CoefficientField d Λ) (x : Vec d) : ℝ :=
  ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j

/-- The flux component `F_ε` with the jointly measurable version `coefficientVersion` of the
coefficients in place of `a`. -/
def rescaledFluxVersion (S : HomogenizationData P) (e : Vec d) (ε : ℝ) (j : Fin d)
    (a : CoefficientField d Λ) (x : Vec d) : ℝ :=
  ((coefficientVersion a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
    S.homogenized.mulVec e) j

theorem ae_rescaled_sq_le (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) {e : Vec d} (he : euclideanNorm e < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j : Fin d,
      rescaledGradient S e ε j a x ^ 2 ≤ 2 * Λ ^ 2 * (1 + columnEnergy S a (ε⁻¹ • x)) ∧
      rescaledFlux S e ε j a x ^ 2 ≤ 2 * Λ ^ 2 * (1 + columnEnergy S a (ε⁻¹ • x)) := by
  filter_upwards [ae_sq_le_columnEnergy hd hΛ hP S he] with a ha
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hε.ne')).ae ha]
    with x hx j
  exact hx.2 j

/-! ### Measurability (the joint measurability needed for `O_s` and Lemma A.4) -/

theorem measurable_rescaledGradient (S : HomogenizationData P) (e : Vec d) (ε : ℝ) (j : Fin d) :
    Measurable (Function.uncurry (rescaledGradient S e ε j)) :=
  (measurable_pi_apply j).comp ((S.corrector e).measurable_grad.comp
    (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹)))

theorem measurable_rescaledFluxVersion (S : HomogenizationData P) (e : Vec d) (ε : ℝ)
    (j : Fin d) : Measurable (Function.uncurry (rescaledFluxVersion S e ε j)) := by
  have hφ : Measurable fun p : CoefficientField d Λ × Vec d => (p.1, ε⁻¹ • p.2) :=
    measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹)
  have hg : Measurable fun p : CoefficientField d Λ × Vec d =>
      e + (S.corrector e).grad p.1 (ε⁻¹ • p.2) :=
    measurable_const.add ((S.corrector e).measurable_grad.comp hφ)
  have hmv : Measurable fun p : CoefficientField d Λ × Vec d =>
      (coefficientVersion p.1 (ε⁻¹ • p.2)).mulVec (e + (S.corrector e).grad p.1 (ε⁻¹ • p.2)) := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct, coefficientVersion, Matrix.of_apply]
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_coefficientVersionEntry i k).comp hφ).mul ((measurable_pi_apply k).comp hg)
  exact (measurable_pi_apply j).comp (hmv.sub measurable_const)

theorem rescaledFlux_ae_eq (S : HomogenizationData P) (e : Vec d) {ε : ℝ} (hε : 0 < ε)
    (j : Fin d) (a : CoefficientField d Λ) :
    rescaledFlux S e ε j a =ᵐ[volume] rescaledFluxVersion S e ε j a := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hε.ne')).ae
    (ae_coefficientVersion_eq a)] with x hx
  simp only [rescaledFlux, rescaledFluxVersion]
  rw [hx]

theorem aestronglyMeasurable_rescaledGradient (S : HomogenizationData P) (e : Vec d) (ε : ℝ)
    (j : Fin d) (a : CoefficientField d Λ) :
    AEStronglyMeasurable (rescaledGradient S e ε j a) volume := by
  have h : Measurable fun x => Function.uncurry (rescaledGradient S e ε j) (a, x) :=
    (measurable_rescaledGradient S e ε j).comp measurable_prodMk_left
  exact h.aestronglyMeasurable

theorem aestronglyMeasurable_rescaledFlux (S : HomogenizationData P) (e : Vec d) {ε : ℝ}
    (hε : 0 < ε) (j : Fin d) (a : CoefficientField d Λ) :
    AEStronglyMeasurable (rescaledFlux S e ε j a) volume := by
  have h : Measurable fun x => Function.uncurry (rescaledFluxVersion S e ε j) (a, x) :=
    (measurable_rescaledFluxVersion S e ε j).comp measurable_prodMk_left
  exact h.aestronglyMeasurable.congr (rescaledFlux_ae_eq S e hε j a).symm

/-- **Joint measurability in `(a, t, x)`** of `(Φ(t) ∗ F_ε)(x)`, `F_ε = ∂ⱼφ_e(·/ε)`. -/
theorem measurable_heatSmooth_rescaledGradient (S : HomogenizationData P) (e : Vec d) (ε : ℝ)
    (j : Fin d) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d =>
      heatSmooth p.2.1 (rescaledGradient S e ε j p.1) p.2.2) :=
  measurable_heatSmooth_uncurry (measurable_rescaledGradient S e ε j)

/-- **Joint measurability in `(a, t, x)`** of `(Φ(t) ∗ F_ε)(x)`,
`F_ε = (a(·/ε)(e + ∇φ_e(·/ε)) - āe)_j`. -/
theorem measurable_heatSmooth_rescaledFlux (S : HomogenizationData P) (e : Vec d) {ε : ℝ}
    (hε : 0 < ε) (j : Fin d) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d =>
      heatSmooth p.2.1 (rescaledFlux S e ε j p.1) p.2.2) := by
  have heq : (fun p : CoefficientField d Λ × ℝ × Vec d =>
      heatSmooth p.2.1 (rescaledFlux S e ε j p.1) p.2.2) =
      fun p => heatSmooth p.2.1 (rescaledFluxVersion S e ε j p.1) p.2.2 := by
    funext p
    rw [heatSmooth_congr_ae (rescaledFlux_ae_eq S e hε j p.1)]
  rw [heq]
  exact measurable_heatSmooth_uncurry (measurable_rescaledFluxVersion S e ε j)

end Fields

/-! ## Rescaled weighted averages -/

/-- `∫ f(ε⁻¹ x) dx = ε^d ∫ f`. -/
theorem lintegral_comp_inv_smul (f : Vec d → ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x, f (ε⁻¹ • x) = ENNReal.ofReal (ε ^ d) * ∫⁻ y, f y := by
  have hc : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have h := lintegral_map_equiv f (MeasurableEquiv.smul₀ ε⁻¹ hc : Vec d ≃ᵐ Vec d) (μ := volume)
  have hcoe : ((MeasurableEquiv.smul₀ ε⁻¹ hc : Vec d ≃ᵐ Vec d) : Vec d → Vec d) =
      fun x => ε⁻¹ • x := rfl
  rw [hcoe, Measure.map_addHaar_smul volume hc, lintegral_smul_measure, Module.finrank_fin_fun,
    inv_pow, inv_inv, abs_of_pos (pow_pos hε d)] at h
  exact h.symm

/-- A weighted integral of `A(1 + U(ε⁻¹ ·))`:
`∫ g A(1 + U(ε⁻¹ y)) dy = A (∫ g + ∫ ε^d g(ε z) U(z) dz)`. -/
theorem lintegral_weight_rescaled_eq {g : Vec d → ℝ} (hg : Measurable g) {ε : ℝ} (hε : 0 < ε)
    {U : Vec d → ℝ} (hU0 : ∀ y, 0 ≤ U y) {A : ℝ} (hA : 0 ≤ A) :
    ∫⁻ y, ENNReal.ofReal (g y) * ENNReal.ofReal (A * (1 + U (ε⁻¹ • y))) =
      ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (g y)) +
        ∫⁻ z, ENNReal.ofReal (ε ^ d * g (ε • z)) * ENNReal.ofReal (U z)) := by
  have hsplit : ∀ y, ENNReal.ofReal (g y) * ENNReal.ofReal (A * (1 + U (ε⁻¹ • y))) =
      ENNReal.ofReal A * (ENNReal.ofReal (g y) +
        ENNReal.ofReal (g (ε • (ε⁻¹ • y))) * ENNReal.ofReal (U (ε⁻¹ • y))) := fun y => by
    rw [smul_inv_smul₀ hε.ne', ENNReal.ofReal_mul hA, ENNReal.ofReal_add zero_le_one (hU0 _),
      ENNReal.ofReal_one]
    ring
  have h3 : ENNReal.ofReal (ε ^ d) * ∫⁻ z, ENNReal.ofReal (g (ε • z)) * ENNReal.ofReal (U z) =
      ∫⁻ z, ENNReal.ofReal (ε ^ d * g (ε • z)) * ENNReal.ofReal (U z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hε.le d)]
    ring
  have hscale := lintegral_comp_inv_smul
    (fun z => ENNReal.ofReal (g (ε • z)) * ENNReal.ofReal (U z)) hε
  beta_reduce at hscale
  rw [lintegral_congr hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (f := fun y => ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg),
    hscale, h3]

/-! ## (4.143) without the mollifier -/

section Estimates

variable {Λ : ℝ}

/-- **(4.143) for `p = 2`, without the mollifier `ζ_ε`** (Meyers, (3.87), in its place): for the
components `F_ε` of `∇φ_e(·/ε)` and of `a(·/ε)(e + ∇φ_e(·/ε)) - āe`,
`∫ Ψ(x - x₀) |F_ε(x)|² dx ≤ O_{(2+δ)/2}(C)` for every `ε ∈ (0, 1/2)` and every centre `x₀`, for any
homogenization data of any law, with `δ` and `C` depending only on `d` and `Λ`: cover by the unit
balls at the scale of the correctors and apply Lemma A.4 at the exponent `(2+δ)/2 > 1`. -/
theorem weightedEnergy_rescaled_osBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ x₀ : Vec d,
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z ((2 + δ) / 2) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P, ∀ j : Fin d,
            ∫⁻ x, ENNReal.ofReal (expWeight (x - x₀)) *
                ENNReal.ofReal (rescaledGradient S e ε j a x ^ 2) ≤ ENNReal.ofReal (Z a) ∧
            ∫⁻ x, ENNReal.ofReal (expWeight (x - x₀)) *
                ENNReal.ofReal (rescaledFlux S e ε j a x ^ 2) ≤ ENNReal.ofReal (Z a) := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound hd hΛ
  have hσ : 1 ≤ (2 + δ) / 2 := by linarith
  have hσ0 : 0 < (2 + δ) / 2 := by linarith
  set B : ℝ := volume.real (ball (0 : Vec d) 1) with hBdef
  have hB : 0 < B := ball_volume_pos_finite d 1 one_pos
  set IΨ : ℝ := ∫ x, expWeight (d := d) x with hIΨ
  have hIΨ0 : 0 < IΨ := integral_expWeight_pos
  set A : ℝ := 2 * Λ ^ 2 with hAdef
  have hA : 0 < A := by positivity
  have hl : 0 < Real.log 2 ^ ((2 + δ) / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, A * (IΨ / Real.log 2 ^ ((2 + δ) / 2)⁻¹ + CE * (Real.exp 1 * IΨ) / B), hδ,
    by positivity, fun P hP S e he ε hε hε2 x₀ => ?_⟩
  have := hP.1
  obtain ⟨hEo, hEae⟩ := hE P hP S
  let w : Vec d → ℝ := fun y => ε ^ d * expWeight (ε • y - x₀)
  let W : Vec d → ℝ := fun z => ε ^ d * Real.exp 1 * expWeight (ε • z - x₀)
  have hWm : Measurable W :=
    measurable_const.mul (measurable_expWeight.comp ((measurable_id.const_smul ε).sub_const x₀))
  have hW0 : ∀ z, 0 < W z := fun z =>
    mul_pos (mul_pos (pow_pos hε d) (Real.exp_pos 1)) (expWeight_pos _)
  have hWi : Integrable W :=
    ((integrable_expWeight.comp_sub_right x₀).comp_smul hε.ne').const_mul (ε ^ d * Real.exp 1)
  have hWint : ∫ z, W z = Real.exp 1 * IΨ := by
    change ∫ z, ε ^ d * Real.exp 1 * expWeight (ε • z - x₀) = _
    have hs := Measure.integral_comp_smul volume (fun x => expWeight (x - x₀)) ε
    beta_reduce at hs
    rw [integral_const_mul, hs,
      integral_sub_right_eq_self (fun x => expWeight x) x₀, Module.finrank_fin_fun,
      abs_of_pos (inv_pos.2 (pow_pos hε d)), smul_eq_mul, ← hIΨ]
    field_simp
  have hwW : ∀ y z, euclideanNorm (y - z) < 1 → w y ≤ W z := by
    intro y z hyz
    have h1 := expWeight_le_mul_exp (ε • z - x₀) (ε • y - x₀)
    have h2 : euclideanNorm ((ε • z - x₀) - (ε • y - x₀)) ≤ 1 := by
      rw [sub_sub_sub_cancel_right, ← smul_sub, euclideanNorm_smul, abs_of_pos hε,
        euclideanNorm_sub_comm]
      nlinarith [euclideanNorm_nonneg (y - z)]
    have h3 := Real.exp_le_exp.mpr h2
    change ε ^ d * expWeight (ε • y - x₀) ≤ ε ^ d * Real.exp 1 * expWeight (ε • z - x₀)
    have hp : 0 ≤ ε ^ d := pow_nonneg hε.le d
    calc ε ^ d * expWeight (ε • y - x₀)
        ≤ ε ^ d * (expWeight (ε • z - x₀) * Real.exp 1) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left h3 (expWeight_pos _).le)) hp
      _ = _ := by ring
  obtain ⟨Z₀, hZ₀, hZ₀0, hZ₀ae⟩ := osBound_lintegral_weight_of_unitBall (P := P)
    (U := columnEnergy S) (measurable_columnEnergy_apply S)
    hσ (measurable_unitBallColumnEnergy S) (unitBallColumnEnergy_nonneg S) hEo
    (hEae.mono fun a ha z => (ha z).le) hWm hW0 hWi hwW
  rw [hWint] at hZ₀
  have hconst : OsBound P (fun _ => IΨ) ((2 + δ) / 2) (IΨ / Real.log 2 ^ ((2 + δ) / 2)⁻¹) :=
    osBound_of_le_const measurable_const hσ0 hIΨ0 (Eventually.of_forall fun _ => le_rfl)
  refine ⟨fun a => A * (IΨ + Z₀ a), (osBound_add hconst hZ₀ hσ).const_mul hA,
    fun a => mul_nonneg hA.le (add_nonneg hIΨ0.le (hZ₀0 a)), ?_⟩
  filter_upwards [hZ₀ae, ae_rescaled_sq_le hd hΛ hP S he hε] with a h1 h2 j
  have hgm : Measurable fun y : Vec d => expWeight (y - x₀) :=
    measurable_expWeight.comp (measurable_id.sub_const x₀)
  have hrw := lintegral_weight_rescaled_eq hgm hε (columnEnergy_nonneg S a) hA.le
  beta_reduce at hrw
  have hΨ : ∫⁻ y, ENNReal.ofReal (expWeight (y - x₀)) = ENNReal.ofReal IΨ := by
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (expWeight x)) x₀,
      ofReal_integral_eq_lintegral_ofReal integrable_expWeight
        (Eventually.of_forall fun x => (expWeight_pos x).le)]
  have hkey : ∫⁻ x, ENNReal.ofReal (expWeight (x - x₀)) *
      ENNReal.ofReal (A * (1 + columnEnergy S a (ε⁻¹ • x))) ≤
        ENNReal.ofReal (A * (IΨ + Z₀ a)) := by
    rw [hrw, hΨ, ENNReal.ofReal_mul hA.le, ENNReal.ofReal_add hIΨ0.le (hZ₀0 a)]
    exact mul_le_mul_right (add_le_add_right h1 _) _
  constructor
  · refine le_trans (lintegral_mono_ae ?_) hkey
    filter_upwards [h2] with x hx
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hx j).1) _
  · refine le_trans (lintegral_mono_ae ?_) hkey
    filter_upwards [h2] with x hx
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hx j).2) _

/-- **The large scales, pointwise**: for `t ≥ ε²` and every `x`,
`|(Φ(t) ∗ F_ε)(x)| ≤ O_{2+δ}(C)`, by Jensen's inequality,
`|(Φ(t) ∗ F_ε)(x)|² ≤ ∫ Φ(t, y - x) |F_ε(y)|² dy`, a Gaussian average at the scale `√t/ε ≥ 1`
of the unit-ball energies of the correctors (Lemma A.4). -/
theorem heatSmooth_rescaled_osBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ t : ℝ, ε ^ 2 ≤ t → ∀ x : Vec d,
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z (2 + δ) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P, ∀ j : Fin d,
            |heatSmooth t (rescaledGradient S e ε j a) x| ≤ Z a ∧
            |heatSmooth t (rescaledFlux S e ε j a) x| ≤ Z a := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound hd hΛ
  have hσ : 1 ≤ (2 + δ) / 2 := by linarith
  have hσ0 : 0 < (2 + δ) / 2 := by linarith
  set B : ℝ := volume.real (ball (0 : Vec d) 1) with hBdef
  have hB : 0 < B := ball_volume_pos_finite d 1 one_pos
  set A : ℝ := 2 * Λ ^ 2 with hAdef
  have hA : 0 < A := by positivity
  set κ : ℝ := Real.exp (1 / 4) * 2 ^ ((d : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hl : 0 < Real.log 2 ^ ((2 + δ) / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set θ : ℝ := A * (1 / Real.log 2 ^ ((2 + δ) / 2)⁻¹ + CE * κ / B) with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨δ, θ ^ (1 / 2 : ℝ), hδ, by positivity, fun P hP S e he ε hε hε2 t ht x => ?_⟩
  have := hP.1
  have hε2' : 0 < ε ^ 2 := by positivity
  have ht0 : 0 < t := hε2'.trans_le ht
  obtain ⟨hEo, hEae⟩ := hE P hP S
  let w : Vec d → ℝ := fun y => ε ^ d * euclideanHeatKernel t (ε • y - x)
  let W : Vec d → ℝ := fun z => ε ^ d * κ * euclideanHeatKernel (2 * t) (ε • z - x)
  have hWm : Measurable W := measurable_const.mul
    ((contDiff_euclideanHeatKernel (2 * t)).continuous.measurable.comp
      ((measurable_id.const_smul ε).sub_const x))
  have hW0 : ∀ z, 0 < W z := fun z =>
    mul_pos (mul_pos (pow_pos hε d) hκ0) (euclideanHeatKernel_pos (by positivity) _)
  have hWi : Integrable W :=
    (((integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 2 * t)).comp_sub_right
      x).comp_smul hε.ne').const_mul (ε ^ d * κ)
  have hWint : ∫ z, W z = κ := by
    change ∫ z, ε ^ d * κ * euclideanHeatKernel (2 * t) (ε • z - x) = _
    have hs := Measure.integral_comp_smul volume (fun y => euclideanHeatKernel (2 * t) (y - x)) ε
    beta_reduce at hs
    rw [integral_const_mul, hs,
      integral_sub_right_eq_self (fun y => euclideanHeatKernel (2 * t) y) x,
      integral_euclideanHeatKernel (by positivity), Module.finrank_fin_fun,
      abs_of_pos (inv_pos.2 (pow_pos hε d)), smul_eq_mul]
    field_simp
  have hwW : ∀ y z, euclideanNorm (y - z) < 1 → w y ≤ W z := by
    intro y z hyz
    have hyz' : euclideanNorm (ε • y - ε • z) < ε := by
      rw [← smul_sub, euclideanNorm_smul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε hyz
    have h := euclideanHeatKernel_le_of_lt ht0 ht x (ε • y) (ε • z) hyz'
    change ε ^ d * euclideanHeatKernel t (ε • y - x) ≤
      ε ^ d * κ * euclideanHeatKernel (2 * t) (ε • z - x)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hε.le d)
  obtain ⟨Z₀, hZ₀, hZ₀0, hZ₀ae⟩ := osBound_lintegral_weight_of_unitBall (P := P)
    (U := columnEnergy S) (measurable_columnEnergy_apply S)
    hσ (measurable_unitBallColumnEnergy S) (unitBallColumnEnergy_nonneg S) hEo
    (hEae.mono fun a ha z => (ha z).le) hWm hW0 hWi hwW
  rw [hWint] at hZ₀
  have hconst : OsBound P (fun _ => (1 : ℝ)) ((2 + δ) / 2) (1 / Real.log 2 ^ ((2 + δ) / 2)⁻¹) :=
    osBound_of_le_const measurable_const hσ0 one_pos (Eventually.of_forall fun _ => le_rfl)
  have hY : OsBound P (fun a => A * (1 + Z₀ a)) ((2 + δ) / 2) θ :=
    (osBound_add hconst hZ₀ hσ).const_mul hA
  have hY0 : ∀ a, 0 ≤ A * (1 + Z₀ a) := fun a =>
    mul_nonneg hA.le (add_nonneg zero_le_one (hZ₀0 a))
  have hexp : (2 + δ) / 2 / (1 / 2) = 2 + δ := by ring
  refine ⟨fun a => (A * (1 + Z₀ a)) ^ (1 / 2 : ℝ), ?_, fun a => Real.rpow_nonneg (hY0 a) _, ?_⟩
  · have h := hY.rpow hY0 (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [hexp] at h
  filter_upwards [hZ₀ae, ae_rescaled_sq_le hd hΛ hP S he hε] with a h1 h2 j
  have hgm : Measurable fun y : Vec d => euclideanHeatKernel t (y - x) :=
    (contDiff_euclideanHeatKernel t).continuous.measurable.comp (measurable_id.sub_const x)
  have hrw := lintegral_weight_rescaled_eq hgm hε (columnEnergy_nonneg S a) hA.le
  beta_reduce at hrw
  have hkey : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) *
      ENNReal.ofReal (A * (1 + columnEnergy S a (ε⁻¹ • y))) ≤
        ENNReal.ofReal (A * (1 + Z₀ a)) := by
    rw [hrw, lintegral_euclideanHeatKernel_sub ht0 x, ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_add zero_le_one (hZ₀0 a), ENNReal.ofReal_one]
    exact mul_le_mul_right (add_le_add_right h1 _) _
  have hbound : ∀ F : Vec d → ℝ, AEStronglyMeasurable F volume →
      (∀ᵐ y ∂(volume : Measure (Vec d)), F y ^ 2 ≤ A * (1 + columnEnergy S a (ε⁻¹ • y))) →
      |heatSmooth t F x| ≤ (A * (1 + Z₀ a)) ^ (1 / 2 : ℝ) := by
    intro F hFm hF
    have hs := (ofReal_heatSmooth_sq_le_lintegral ht0 hFm x).trans ((lintegral_mono_ae (hF.mono fun y hy =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _)).trans hkey)
    rw [ENNReal.ofReal_le_ofReal_iff (hY0 a)] at hs
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hs
  exact ⟨hbound _ (aestronglyMeasurable_rescaledGradient S e ε j a)
      (h2.mono fun y hy => (hy j).1),
    hbound _ (aestronglyMeasurable_rescaledFlux S e hε j a) (h2.mono fun y hy => (hy j).2)⟩

/-- **(3.87) for `∇φ_e` at every centre**: `‖∇φ_e‖_{L²(B₁(z))} ≤ O_{2+δ}(C)` for every `z`,
`|e| < 1`, for any homogenization data of any law, with `δ` and `C` depending only on `d`
and `Λ`. -/
theorem unitBall_gradient_osBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ z : Vec d,
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z (2 + δ) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P, ∫⁻ y in ball z 1, ENNReal.ofReal (euclideanSq ((S.corrector e).grad a y)) ≤
            ENNReal.ofReal (Z a ^ 2) := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound hd hΛ
  have hσ : 1 ≤ (2 + δ) / 2 := by linarith
  have hσ0 : 0 < (2 + δ) / 2 := by linarith
  set B : ℝ := volume.real (ball (0 : Vec d) 1) with hBdef
  have hB : 0 < B := ball_volume_pos_finite d 1 one_pos
  set A : ℝ := 2 * Λ ^ 2 with hAdef
  have hA : 0 < A := by positivity
  have hl : 0 < Real.log 2 ^ ((2 + δ) / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set θ : ℝ := A * (B / Real.log 2 ^ ((2 + δ) / 2)⁻¹ + CE) with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨δ, θ ^ (1 / 2 : ℝ), hδ, by positivity, fun P hP S e he z => ?_⟩
  have := hP.1
  obtain ⟨hEo, hEae⟩ := hE P hP S
  have hconst : OsBound P (fun _ => B) ((2 + δ) / 2) (B / Real.log 2 ^ ((2 + δ) / 2)⁻¹) :=
    osBound_of_le_const measurable_const hσ0 hB (Eventually.of_forall fun _ => le_rfl)
  have hY : OsBound P (fun a => A * (B + unitBallColumnEnergy S z a)) ((2 + δ) / 2) θ :=
    (osBound_add hconst (hEo z) hσ).const_mul hA
  have hY0 : ∀ a, 0 ≤ A * (B + unitBallColumnEnergy S z a) := fun a =>
    mul_nonneg hA.le (add_nonneg hB.le (unitBallColumnEnergy_nonneg S z a))
  have hexp : (2 + δ) / 2 / (1 / 2) = 2 + δ := by ring
  refine ⟨fun a => (A * (B + unitBallColumnEnergy S z a)) ^ (1 / 2 : ℝ), ?_,
    fun a => Real.rpow_nonneg (hY0 a) _, ?_⟩
  · have h := hY.rpow hY0 (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [hexp] at h
  filter_upwards [hEae, ae_sq_le_columnEnergy hd hΛ hP S he] with a h1 h2
  have hsq : ((A * (B + unitBallColumnEnergy S z a)) ^ (1 / 2 : ℝ)) ^ 2 =
      A * (B + unitBallColumnEnergy S z a) := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (hY0 a)]
  have hV1 : volume (ball z 1) = ENNReal.ofReal B := by
    rw [volume_ball_eq_volume_ball_zero]
    exact (ENNReal.ofReal_toReal (volume_ball_lt_top 0 1).ne).symm
  rw [hsq]
  calc ∫⁻ y in ball z 1, ENNReal.ofReal (euclideanSq ((S.corrector e).grad a y))
      ≤ ∫⁻ y in ball z 1, ENNReal.ofReal A * (1 + ENNReal.ofReal (columnEnergy S a y)) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [h2] with y hy
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (columnEnergy_nonneg S a y),
          ← ENNReal.ofReal_mul hA.le]
        exact ENNReal.ofReal_le_ofReal hy.1
    _ = ENNReal.ofReal A * (volume (ball z 1) +
          ∫⁻ y in ball z 1, ENNReal.ofReal (columnEnergy S a y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          setLIntegral_const, one_mul]
    _ = ENNReal.ofReal (A * (B + unitBallColumnEnergy S z a)) := by
        rw [h1 z, hV1, ← ENNReal.ofReal_add hB.le (unitBallColumnEnergy_nonneg S z a),
          ← ENNReal.ofReal_mul hA.le]

end Estimates

end QSH
