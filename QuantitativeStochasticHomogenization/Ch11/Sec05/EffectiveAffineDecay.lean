import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallPoincareFromPDE
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialBallVolume
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# Decay of the distance to affine functions for `L̄`-harmonic functions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.13, estimate (11.106).

The Hölder estimate of Lemma 11.12 (ii) shows that on `B_{θt}` the gradient of an `L̄`-harmonic
function is within `(θt)^β [∇u]_{C^{0,β}}` of its value `q` at the origin; the Poincaré inequality
on `B_{θt}` then bounds the distance of `u` to the affine function with slope `q` by `θt` times
this oscillation.  This gives
`inf_{p ∈ P₁} ‖u - p‖_{L̲²(B_{θt})} ≤ C θ^{1+β} inf_{p ∈ P₁} ‖u - p‖_{L̲²(B_t)}`.

* `exists_scalarRms_affine_le`: the Poincaré step on a centered ball.
* `exists_affine_decay_effFlux`: the decay estimate (11.106).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem mem_ball_zero_iff {x : Vec d} {r : ℝ} :
    x ∈ ball (0 : Vec d) r ↔ euclideanNorm x < r := by
  simp [ball]

private theorem euclideanNorm_zero_eq : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem euclideanNorm_pos_of_ne {x : Vec d} (hx : x ≠ 0) : 0 < euclideanNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine Real.sqrt_pos.mpr ?_
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private theorem measurableSet_ball_zero' (r : ℝ) : MeasurableSet (ball (0 : Vec d) r) := by
  have hU : IsOpen (ball (0 : Vec d) r) := by
    unfold ball euclideanNorm euclideanSq dot
    exact isOpen_lt (by fun_prop) continuous_const
  exact hU.measurableSet

private theorem abs_dot_le_of_mem_ball_zero {p x : Vec d} {r : ℝ}
    (hx : x ∈ ball (0 : Vec d) r) : |dot p x| ≤ (∑ i, |p i|) * r := by
  have h2 : euclideanNorm x < r := mem_ball_zero_iff.mp hx
  unfold dot
  calc |∑ i, p i * x i| ≤ ∑ i, |p i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |p i| * r := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((coordinate_abs_le_euclideanNorm x i).trans h2.le) (abs_nonneg _)
    _ = (∑ i, |p i|) * r := by rw [Finset.sum_mul]

/-- **Poincaré step on a centered ball.**  If the weak gradient of `u` in `B_r` is within `M` of
the constant `q` almost everywhere, then `u` is within `C_P r M` of an affine function with slope
`q` in the normalized `L²(B_r)` norm, where `C_P` depends only on `d`. -/
theorem exists_scalarRms_affine_le (hd : 2 ≤ d) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ r : ℝ, 0 < r → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H1 (ball 0 r) u g → ∀ (q : Vec d) (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (ball (0 : Vec d) r), euclideanNorm (g x - q) ≤ M) →
      ∃ c : ℝ, scalarRms volume (ball (0 : Vec d) r) (fun x => u x - (dot q x + c)) ≤
        CP * r * M := by
  obtain ⟨CP, hCP, hP⟩ := ballPoincareEstimate_from_pde d hd
  refine ⟨CP, hCP, ?_⟩
  intro r hr u g hu q M hM hgM
  have hV : 0 < volume.real (ball (0 : Vec d) r) := ball_volume_pos_finite d r hr
  have hfin : volume (ball (0 : Vec d) r) ≠ ⊤ := by
    intro h
    rw [measureReal_def, h] at hV
    simp at hV
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr hfin
  have hcont : Continuous fun x : Vec d => dot q x := by unfold dot; fun_prop
  have hdotL : MemLp (fun x => dot q x) 2 (volume.restrict (ball (0 : Vec d) r)) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable ((∑ i, |q i|) * r) ?_
    refine (ae_restrict_iff' (measurableSet_ball_zero' r)).mpr (Filter.Eventually.of_forall ?_)
    intro x hx
    rw [Real.norm_eq_abs]
    exact abs_dot_le_of_mem_ball_zero hx
  have hw : HasWeakGradient (ball (0 : Vec d) r) (fun x => u x - dot q x) (fun x => g x - q) :=
    hasWeakGradient_sub hu.2.2
      (hasWeakGradient_mono (Set.subset_univ _) (hasWeakGradient_dot q))
  have hwL : MemLp (fun x => u x - dot q x) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    hu.1.sub hdotL
  have hgL : MemLp (fun x => g x - q) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    hu.2.1.sub (memLp_const q)
  have hPo := hP 0 r hr _ _ hwL hgL hw
  set B := ball (0 : Vec d) r with hB
  set V := volume.real B with hVdef
  have hsq : ∀ x, euclideanSq (g x - q) = euclideanNorm (g x - q) ^ 2 := fun x =>
    (Real.sq_sqrt (euclideanSq_nonneg _)).symm
  have hint : ∫ x in B, euclideanSq (g x - q) ≤ M ^ 2 * V := by
    have h1 : ∫ x in B, euclideanSq (g x - q) ≤ ∫ _x in B, M ^ 2 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
        (integrable_const _) ?_
      refine hgM.mono fun x hx => ?_
      show euclideanSq (g x - q) ≤ M ^ 2
      rw [hsq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hsqrt : Real.sqrt (∫ x in B, euclideanSq (g x - q)) ≤ M * Real.sqrt V := by
    calc Real.sqrt (∫ x in B, euclideanSq (g x - q)) ≤ Real.sqrt (M ^ 2 * V) :=
          Real.sqrt_le_sqrt hint
      _ = M * Real.sqrt V := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]
  refine ⟨⨍ z in B, (u z - dot q z), ?_⟩
  have hfun : (fun x => u x - (dot q x + ⨍ z in B, (u z - dot q z))) =
      fun x => (u x - dot q x) - ⨍ z in B, (u z - dot q z) := by
    funext x
    ring
  have hrms : scalarRms volume B (fun x => u x - (dot q x + ⨍ z in B, (u z - dot q z))) =
      (Real.sqrt V)⁻¹ * Real.sqrt (∫ x in B,
        |(u x - dot q x) - ⨍ y in B, (u y - dot q y)| ^ 2) := by
    rw [hfun, scalarRms, setAverage_eq, smul_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hV.le),
      Real.sqrt_inv]
    simp only [sq_abs]
  rw [hrms, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hV)]
  calc Real.sqrt (∫ x in B, |(u x - dot q x) - ⨍ y in B, (u y - dot q y)| ^ 2)
      ≤ CP * r * Real.sqrt (∫ x in B, euclideanSq (g x - q)) := hPo
    _ ≤ CP * r * (M * Real.sqrt V) := by gcongr
    _ = Real.sqrt V * (CP * r * M) := by ring

/-- **Decay estimate (11.106)**: there are `β > 0` and `C` depending only on `d` and `Λ` such
that every solution of `-∇·DL̄(∇u) = 0` in `B_t` satisfies, for `θ ∈ (0, 1/2]`,
`inf_{p ∈ P₁} ‖u - p‖_{L̲²(B_{θt})} ≤ C θ^{1+β} inf_{p ∈ P₁} ‖u - p‖_{L̲²(B_t)}`. -/
theorem exists_affine_decay_effFlux (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∀ t : ℝ, 0 < t →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball 0 t) u g →
      HasWeakDivergence (ball 0 t) (fun x => effFlux P (g x)) (fun _ => 0) →
      ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
          (fun x => u x - (dot qc.1 x + qc.2)) ≤
        C * θ ^ (1 + β) * ⨅ qc : Vec d × ℝ,
          scalarRms volume (ball (0 : Vec d) t) (fun x => u x - (dot qc.1 x + qc.2)) := by
  obtain ⟨-, β, C₁, hβ, hC₁, h12⟩ := lemma_11_12 (Λ := Λ) hd
  obtain ⟨CP, hCP, hB⟩ := exists_scalarRms_affine_le hd
  refine ⟨β, CP * C₁, hβ, by positivity, ?_⟩
  intro K hK P hP θ hθ hθ2 t ht u g hu hdiv
  obtain ⟨g', hae, hbd⟩ := h12 K hK P hP t ht u g hu hdiv
  set I := ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) t)
    (fun x => u x - (dot qc.1 x + qc.2)) with hI
  have hI0 : 0 ≤ I := Real.iInf_nonneg fun _ => Real.sqrt_nonneg _
  set H := holderSeminorm β (ball (0 : Vec d) (t / 2)) g' with hH
  have htβ : 0 < t ^ β := Real.rpow_pos_of_pos ht β
  have hHle : ENNReal.ofReal (t ^ β) * H ≤ ENNReal.ofReal (C₁ / t * I) :=
    le_trans le_add_self hbd
  have hHtop : H ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr htβ).ne'] at hHle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hHle)
  set h := H.toReal with hh
  have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
  have hth : t ^ β * h ≤ C₁ / t * I := by
    have h1 : ENNReal.ofReal (t ^ β * h) ≤ ENNReal.ofReal (C₁ / t * I) := by
      rw [ENNReal.ofReal_mul htβ.le, hh, ENNReal.ofReal_toReal hHtop]
      exact hHle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hpt : ∀ x ∈ ball (0 : Vec d) (t / 2),
      euclideanNorm (g' x - g' 0) ≤ h * euclideanNorm x ^ β := by
    intro x hx
    have h0 : (0 : Vec d) ∈ ball (0 : Vec d) (t / 2) :=
      mem_ball_zero_iff.mpr (by rw [euclideanNorm_zero_eq]; positivity)
    by_cases hx0 : x = 0
    · subst hx0
      rw [sub_self, euclideanNorm_zero_eq, Real.zero_rpow hβ.ne', mul_zero]
    · have hne : x ≠ 0 := hx0
      have hle : ENNReal.ofReal (euclideanNorm (g' x - g' 0) / euclideanNorm (x - 0) ^ β) ≤ H :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le 0 (le_iSup_of_le h0
          (le_iSup_of_le hne le_rfl))))
      rw [← ENNReal.ofReal_toReal hHtop, ENNReal.ofReal_le_ofReal_iff hh0, sub_zero] at hle
      have hpos : 0 < euclideanNorm x ^ β :=
        Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne hne) β
      exact (div_le_iff₀ hpos).mp hle
  have hsub : ball (0 : Vec d) (θ * t) ⊆ ball (0 : Vec d) t :=
    fun x hx => mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hx).trans_le (by nlinarith))
  have hsub2 : ball (0 : Vec d) (θ * t) ⊆ ball (0 : Vec d) (t / 2) :=
    fun x hx => mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hx).trans_le (by nlinarith))
  have hθt : 0 < θ * t := mul_pos hθ ht
  have hu' : H1 (ball 0 (θ * t)) u g :=
    ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      hasWeakGradient_mono hsub hu.2.2⟩
  have hM0 : 0 ≤ h * (θ * t) ^ β := by positivity
  have hgM : ∀ᵐ x ∂volume.restrict (ball (0 : Vec d) (θ * t)),
      euclideanNorm (g x - g' 0) ≤ h * (θ * t) ^ β := by
    refine (ae_restrict_iff' (measurableSet_ball_zero' _)).mpr (hae.mono fun x hx hxB => ?_)
    rw [← hx (hsub2 hxB)]
    refine (hpt x (hsub2 hxB)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) (mem_ball_zero_iff.mp hxB).le hβ.le) hh0
  obtain ⟨c, hc⟩ := hB (θ * t) hθt u g hu' (g' 0) _ hM0 hgM
  have hbdd : BddBelow (Set.range fun qc : Vec d × ℝ => scalarRms volume
      (ball (0 : Vec d) (θ * t)) (fun x => u x - (dot qc.1 x + qc.2))) :=
    ⟨0, by rintro _ ⟨qc, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine (ciInf_le hbdd (g' 0, c)).trans (hc.trans ?_)
  have hkey : t * (h * t ^ β) ≤ C₁ * I := by
    have h1 := mul_le_mul_of_nonneg_left (show t ^ β * h ≤ C₁ / t * I from hth) ht.le
    calc t * (h * t ^ β) = t * (t ^ β * h) := by ring
      _ ≤ t * (C₁ / t * I) := h1
      _ = C₁ * I := by field_simp
  have hpow : θ ^ (1 + β) = θ * θ ^ β := by
    rw [Real.rpow_add hθ, Real.rpow_one]
  calc CP * (θ * t) * (h * (θ * t) ^ β)
      = CP * θ * θ ^ β * (t * (h * t ^ β)) := by
        rw [Real.mul_rpow hθ.le ht.le]
        ring
    _ ≤ CP * θ * θ ^ β * (C₁ * I) := by gcongr
    _ = CP * C₁ * θ ^ (1 + β) * I := by rw [hpow]; ring

end QSH
