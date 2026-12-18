import QuantitativeStochasticHomogenization.AppB.FracNearIncrements
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzFractionalTonelli
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzTranslationLp
import QuantitativeStochasticHomogenization.AppB.DefinitionB3

/-!
# Translation estimates for higher fractional extension

The common integer-order extension acts on adjacent Sobolev orders.
The resulting short-translation estimate involves an averaged difference
of the highest-order input derivatives plus an integer-norm remainder.
Here that pointwise estimate is integrated against the fractional
kernel without any measurable choice of one-scale approximants.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open SteinLipschitz
variable {d : ℕ}

/-- Weak derivative families are unique up to a.e. equality, in every
order in which both families satisfy the weak identities. -/
theorem IsWkp.ae_eq_family {U : Set (Vec d)} (hU : IsOpen U)
    {p q : ℝ≥0∞} {m k : ℕ} {f h : Vec d → ℝ} {G H : List (Fin d) → Vec d → ℝ}
    (hf : IsWkp U p m f G) (hh : IsWkp U q k h H)
    (he : f =ᵐ[volume.restrict U] h) (l : List (Fin d))
    (hm : l.length ≤ m) (hk : l.length ≤ k) :
    G l =ᵐ[volume.restrict U] H l := by
  induction l with
  | nil => rwa [hf.nil,hh.nil]
  | cons i l ih =>
    have hml : l.length < m := by simp only [List.length_cons] at hm; omega
    have hkl : l.length < k := by simp only [List.length_cons] at hk; omega
    have heq := ih hml.le hkl.le
    have hg := (hf.weak l i hml).congr_ae heq (EventuallyEq.refl _ _)
    exact (ae_restrict_iff' hU.measurableSet).2 (hg.ae_eq hU (hh.weak l i hkl))

/-- The Gagliardo integral of a measurable representative is controlled by
a near increment estimate involving local averaged input differences,
and the ordinary far increment bound. The pair function A is allowed to
include chart and localization indicators. -/
theorem exists_fractionalSeminorm_le_of_average_increments (hd : 0 < d)
    {α p L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (A : Vec d × Vec d → ℝ≥0∞) (B : ℝ≥0∞),
      Measurable f → Measurable A → (∀ x, A (x,x) = 0) →
      (∀ v : Vec d, 0 < euclideanNorm v → euclideanNorm v < 1 →
        incrementEnergy p f v ≤
          ENNReal.ofReal (euclideanNorm v^p)*B +
          ENNReal.ofReal (euclideanNorm v^(-(d : ℝ))) *
            ∫⁻ q : Vec d × Vec d, if euclideanNorm (q.1-q.2) ≤ L*euclideanNorm v then A q else 0
              ∂(volume.prod volume)) →
      (∀ v : Vec d, 1 ≤ euclideanNorm v → incrementEnergy p f v ≤ B) →
      (fractionalSeminormOn α (ENNReal.ofReal p) univ f)^p ≤
        ENNReal.ofReal C * (B + ∫⁻ q : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (q.1-q.2)^(-((d : ℝ)+α*p))) * A q ∂(volume.prod volume)) := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < α*p := mul_pos hα hp0
  have hnear : 0 < p*(1-α) := mul_pos hp0 (sub_pos.2 hα1)
  have hs' : 0 < (d : ℝ)+α*p := by positivity
  obtain ⟨C₀,hC₀,hnearI⟩ := exists_lintegral_rpow_lt_le (d := d) hd hnear
  obtain ⟨C₁,hC₁,hfarI⟩ := exists_lintegral_rpow_ge_le (d := d) hd hs
  obtain ⟨C₂,hC₂,havg⟩ := exists_averageDifferenceKernel_integral_le (d := d) hd hL hs'
  refine ⟨C₀+C₁+C₂,by positivity, fun f A B hf hA hA0 hsmall hlarge => ?_⟩
  let e := (d : ℝ)+α*p
  let J := ∫⁻ q : Vec d × Vec d, ENNReal.ofReal (euclideanNorm (q.1-q.2)^(-e)) * A q
      ∂(volume.prod volume)
  let near : Set (Vec d) := {v | 0 < euclideanNorm v ∧ euclideanNorm v < 1}
  let far : Set (Vec d) := {v | 1 ≤ euclideanNorm v}
  let M := fun v : Vec d => near.indicator (fun v => ENNReal.ofReal
      (euclideanNorm v^(p*(1-α)-(d : ℝ)))*B) v +
    far.indicator (fun v => ENNReal.ofReal (euclideanNorm v^(-e))*B) v
  let N := fun v : Vec d => ∫⁻ q : Vec d × Vec d, averageDifferenceKernel L e v q*A q
      ∂(volume.prod volume)
  have hmono (v : Vec d) : incrementEnergy p f v*incrementKernel d (α*p) v ≤ M v+N v := by
    have hv0 := zero_le_euclideanNorm v
    rcases hv0.eq_or_lt with hv | hv
    · have h0 : v = 0 := eq_zero_of_euclideanNorm_eq_zero hv.symm
      simp [h0,incrementEnergy,ENNReal.zero_rpow_of_pos hp0]
    · by_cases hv1 : euclideanNorm v < 1
      · refine (mul_le_mul_left (hsmall v hv hv1) _).trans ?_
        simp only [M, indicator_of_mem (show v ∈ near from ⟨hv,hv1⟩),
          indicator_of_notMem (show v ∉ far from not_le.2 hv1),add_zero,add_mul]
        have hpow₁ : ENNReal.ofReal (euclideanNorm v^p)*B*incrementKernel d (α*p) v =
            ENNReal.ofReal (euclideanNorm v^(p*(1-α)-(d : ℝ)))*B := by
          unfold incrementKernel
          rw [mul_right_comm,← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _),← Real.rpow_add hv]
          congr 2
          ring_nf
        rw [hpow₁]
        refine add_le_add le_rfl ?_
        unfold N
        rw [mul_right_comm,incrementKernel,← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _),
          ← Real.rpow_add hv,show -(d : ℝ)+(-((d : ℝ)+α*p))=-(d : ℝ)-e by dsimp [e]; ring,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun q => ?_
        by_cases hq : euclideanNorm (q.1-q.2) ≤ L*euclideanNorm v <;>
          simp [averageDifferenceKernel,hq]
      · refine (mul_le_mul_left (hlarge v (le_of_not_gt hv1)) _).trans ?_
        simp only [M, indicator_of_notMem (show v ∉ near from fun h => hv1 h.2),
          indicator_of_mem (show v ∈ far from le_of_not_gt hv1), zero_add,incrementKernel]
        rw [mul_comm B]
        exact le_self_add
  have hnearM : MeasurableSet near := (measurableSet_lt measurable_const euclideanNorm_continuous.measurable).inter
    (measurableSet_lt euclideanNorm_continuous.measurable measurable_const)
  have hfarM : MeasurableSet far := measurableSet_le measurable_const euclideanNorm_continuous.measurable
  have hM₁ : Measurable (fun v : Vec d => near.indicator (fun v => ENNReal.ofReal
      (euclideanNorm v^(p*(1-α)-(d : ℝ)))*B) v) :=
    ((euclideanNorm_continuous.measurable.pow_const _).ennreal_ofReal.mul_const _).indicator hnearM
  have hM₂ : Measurable (fun v : Vec d => far.indicator (fun v =>
      ENNReal.ofReal (euclideanNorm v^(-e))*B) v) :=
    ((euclideanNorm_continuous.measurable.pow_const _).ennreal_ofReal.mul_const _).indicator hfarM
  have hM : Measurable M := hM₁.add hM₂
  have hN : Measurable N := by
    have hm : Measurable (Function.uncurry (averageDifferenceKernel (d := d) L e)) := by
      unfold averageDifferenceKernel Function.uncurry
      exact Measurable.ite (measurableSet_le
        (euclideanNorm_continuous.measurable.comp ((measurable_fst.comp measurable_snd).sub
          (measurable_snd.comp measurable_snd)))
        (measurable_const.mul (euclideanNorm_continuous.measurable.comp measurable_fst)))
        ((euclideanNorm_continuous.measurable.comp measurable_fst).pow_const _).ennreal_ofReal measurable_const
    exact (hm.mul (hA.comp measurable_snd)).lintegral_prod_right'
  have hMI : ∫⁻ v, M v ≤ ENNReal.ofReal (C₀+C₁)*B := by
    unfold M
    rw [lintegral_add_left hM₁,lintegral_indicator hnearM,lintegral_indicator hfarM,
      lintegral_mul_const _ (euclideanNorm_continuous.measurable.pow_const _).ennreal_ofReal,
      lintegral_mul_const _ (euclideanNorm_continuous.measurable.pow_const _).ennreal_ofReal]
    have h1 := hnearI 1 zero_lt_one
    have h2 := hfarI 1 zero_lt_one
    simp only [Real.one_rpow, mul_one] at h1 h2
    rw [ENNReal.ofReal_add hC₀.le hC₁.le,add_mul]
    refine add_le_add (mul_le_mul_left h1 _) ?_
    simpa [e,show -((d : ℝ)+α*p)=-(d : ℝ)-α*p by ring] using mul_le_mul_left h2 _
  have hNI : ∫⁻ v, N v ≤ ENNReal.ofReal C₂*J := havg A hA hA0
  rw [fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp0 univ f,
    gagliardoIntegral_univ_eq α p hp0.le f hf]
  calc _ ≤ ∫⁻ v, incrementEnergy p f v*incrementKernel d (α*p) v :=
      mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))
    _ ≤ ∫⁻ v, M v+N v := lintegral_mono hmono
    _ = (∫⁻ v, M v)+(∫⁻ v, N v) := lintegral_add_left hM N
    _ ≤ ENNReal.ofReal (C₀+C₁)*B+ENNReal.ofReal C₂*J := add_le_add hMI hNI
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ C₀+C₁) hC₂.le,mul_add,add_mul,add_mul]
      calc _ ≤ _ + (ENNReal.ofReal (C₀+C₁)*J+ENNReal.ofReal C₂*B) := le_self_add
        _ = _ := by ring

end QSH
