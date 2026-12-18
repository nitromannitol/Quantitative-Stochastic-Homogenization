import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326Uniform
import QuantitativeStochasticHomogenization.Ch07.Sec01.LipschitzScale
import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71Link
import QuantitativeStochasticHomogenization.Ch07.Sec03.RandomForms
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421BridgeTranslate
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.AppC.BallIntegralContinuity
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34Inputs
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.Ch03.Sec03.LatticeRound
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimates
import QuantitativeStochasticHomogenization.Ch08.Sec05.Remark814
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random

/-!
# The boundary Lipschitz scale of Theorem 7.7 from Theorem 3.26 with one constant

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark 3.13 (the comparison of balls between nearby centres, pp. 97–98), Theorem 3.26
(pp. 106–107), Remark 8.14 (the lattice supremum scale) and the proof of Lemma 7.15, Step 2
("using this time Theorem 3.26", p. 293).

Filled gap (no printed proof): the print applies Theorem 3.26 at every boundary point of `U` with
one constant and uses one 2-Lipschitz scale for the interior and the boundary estimates of
`a(·/ε)`; it constructs neither. This file reduces the existence of that scale
(`boundaryLipschitzScale_exists_statement`) to Theorem 3.26 with one constant at every boundary
point (`theorem_3_26_uniform_statement`, not a statement of the book).

The construction, for fixed `ε ∈ (0, 1/2]`:
* the boundary net: for each lattice point `k` with `k = ⌊ε⁻¹ z⌉` for some `z ∈ ∂U`, one such
  boundary point `z_k`, and the random variable `X_k = X^{(k)} ∘ T_{ε⁻¹ z_k}` of Theorem 3.26 at
  `z_k` (applied to the translated law `(T_{ε⁻¹ z_k})_* P` and the domain `U - z_k`, exponent
  `(s + d)/2`); translating back gives the estimate (3.114) with `g = 0` for `a(·/ε)` at `z_k`
  above `ε X_k` (`boundaryHalfEstimateAt_of_translate`);
* the comparison of balls between the boundary points `z_k` and `z` with `|z - z_k| ≤ 2 ε √d`
  (as in Remark 3.13), with the volume ratios bounded by the boundary density of `U`
  (`BoundaryHalfEstimateAt.of_nearby`);
* the lattice supremum scale of Remark 8.14 for `Y(k) = (4 X_k + 9 √d)/(2d)` (and `0` off the
  net), which is `O_s` at every point from `Y(k) ≤ O_{(s+d)/2}`, 1-Lipschitz and at least
  `4 X_k + 8 √d` at `ε⁻¹ z` (`latticeSupScale`, `remark_8_14`);
* the maximum with the interior scale of Remark 3.13 (`lipschitzScale_exists`).

## Main results

The input `theorem_3_26_uniform_statement` (with `theorem326UniformAt`, `Theorem326ConclusionAt`,
`Theorem326EstimateAt` and `theorem_3_26_of_uniform`) is stated in
`Ch03/Sec05/Theorem326Uniform.lean`.

* `boundaryLipschitzScaleAt`: `boundaryLipschitzScale_exists_statement` at fixed `d` and `Λ`;
* `boundaryLipschitzScaleAt_of_theorem326UniformAt`, `boundaryLipschitzScale_exists_of_uniform`;
* `theorem_7_16_random_of_uniform`: Theorem 7.16 with the scale from the uniform input.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem boundaryLipschitzScale_exists_statement_iff_forall :
    boundaryLipschitzScale_exists_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → boundaryLipschitzScaleAt d Λ := by
  constructor
  · intro h d Λ hd hΛ s γ U hs hsd hγ hγ1 hU hUb
    exact h d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb
  · intro h d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb
    exact h d Λ hd hΛ s γ U hs hsd hγ hγ1 hU hUb

/-! ## The estimate at one boundary point -/

/-- **The boundary estimate (3.114) with `g = 0` at the boundary point `z`, for radii in
`[t, R/2]` and `R ≥ 2t`**, constant `C`: the form in which Theorem 3.26 gives it. -/
def BoundaryHalfEstimateAt (a : Vec d → Mat d) (U : Set (Vec d)) (z : Vec d) (t C : ℝ) : Prop :=
  ∀ R : ℝ, 2 * t ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
    H1 (ball z R ∩ U) u g → VanishesOnFrontierWithin (ball z R) U u g →
    HasWeakDivergence (ball z R ∩ U) (fun y => (a y).mulVec (g y)) (fun _ => 0) →
    ∀ r : ℝ, t ≤ r → r ≤ R / 2 →
      1 / r * scalarRms volume (ball z r ∩ U) u ≤ C / R * scalarRms volume (ball z R ∩ U) u

/-- **`BoundaryLipschitzEstimateAbove` at one boundary point**: the radii `[t, R]`, every
`R ≥ t`. -/
def BoundaryLipschitzEstimateAt (a : Vec d → Mat d) (U : Set (Vec d)) (z : Vec d)
    (t C : ℝ) : Prop :=
  ∀ R : ℝ, t ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
    H1 (ball z R ∩ U) u g → VanishesOnFrontierWithin (ball z R) U u g →
    HasWeakDivergence (ball z R ∩ U) (fun y => (a y).mulVec (g y)) (fun _ => 0) →
    ∀ r : ℝ, 0 < r → t ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball z r ∩ U) u ≤ C / R * scalarRms volume (ball z R ∩ U) u

theorem boundaryLipschitzEstimateAbove_iff (a : Vec d → Mat d) (U : Set (Vec d))
    (ρ : Vec d → ℝ) (C : ℝ) :
    BoundaryLipschitzEstimateAbove a U ρ C ↔
      ∀ z ∈ frontier U, BoundaryLipschitzEstimateAt a U z (ρ z) C := Iff.rfl

/-- A larger scale and a larger constant give a weaker estimate. -/
theorem BoundaryLipschitzEstimateAt.mono {a : Vec d → Mat d} {U : Set (Vec d)} {z : Vec d}
    {t t' C C' : ℝ} (h : BoundaryLipschitzEstimateAt a U z t C) (ht : t ≤ t') (hC : C ≤ C') :
    BoundaryLipschitzEstimateAt a U z t' C' := by
  intro R hR u g hu hvan hdiv r hr htr hrR
  have hR0 : 0 < R := hr.trans_le hrR
  refine (h R (ht.trans hR) u g hu hvan hdiv r hr (ht.trans htr) hrR).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hR0.le) (scalarRms_nonneg _ _)

/-- A larger scale and a larger constant give a weaker interior estimate. -/
theorem LipschitzEstimateAbove.mono {a : Vec d → Mat d} {ρ ρ' : Vec d → ℝ} {C C' : ℝ}
    (h : LipschitzEstimateAbove a ρ C) (hρ : ∀ x, ρ x ≤ ρ' x) (hC : C ≤ C') :
    LipschitzEstimateAbove a ρ' C' := by
  refine (lipschitzEstimateAbove_iff _ _ _).2 fun x => ?_
  intro R hR u g hu hg hgrad hdiv r hr htr hrR
  have hR0 : 0 < R := hr.trans_le hrR
  obtain ⟨h1, h2⟩ := (lipschitzEstimateAbove_iff _ _ _).1 h x R ((hρ x).trans hR) u g hu hg
    hgrad hdiv r hr ((hρ x).trans htr) hrR
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hR0.le) (scalarRms_nonneg _ _)
  · exact mul_le_mul_of_nonneg_right hC (scalarRms_nonneg _ _)

/-! ## Translation -/

/-- **Translation of the weak divergence** to the translated open set. -/
theorem HasWeakDivergence.comp_sub_of_isOpen {U : Set (Vec d)} (hU : IsOpen U) (y : Vec d)
    {F : Vec d → Vec d} {h : Vec d → ℝ} (H : HasWeakDivergence U F h) :
    HasWeakDivergence {x | x - y ∈ U} (fun x => F (x - y)) (fun x => h (x - y)) := by
  obtain ⟨hF, hh, hibp⟩ := H
  refine ⟨fun i => locallyIntegrableOn_comp_sub_of_isOpen y hU (hF i),
    locallyIntegrableOn_comp_sub_of_isOpen y hU hh, fun ψ hψ => ?_⟩
  have hψ' : IsSpatialTest U (fun u => ψ (u - -y)) := by
    have h := hψ.comp_sub (-y)
    rwa [preimage_sub_neg_preimage_sub] at h
  have h1 := hibp _ hψ'
  simp only [IsSpatialTest.gradient_comp_sub ψ (-y)] at h1
  have e1 := setIntegral_preimage_sub y U (fun u => dot (F u) (gradient ψ (u - -y)))
  have e2 := setIntegral_preimage_sub y U (fun u => h u * ψ (u - -y))
  simp only [sub_neg_eq_add, sub_add_cancel] at e1 e2
  rw [e1, e2]
  simpa only [sub_neg_eq_add] using h1

/-- The normalized `L²` norm is invariant under translation. -/
theorem scalarRms_preimage_add (S : Set (Vec d)) (z : Vec d) (f : Vec d → ℝ) :
    scalarRms volume ((· + z) ⁻¹' S) (fun x => f (x + z)) = scalarRms volume S f := by
  have e : {x | x - -z ∈ S} = (· + z) ⁻¹' S := by
    ext x
    simp
  have h1 := setIntegral_preimage_sub (-z) S (fun y => f y ^ 2)
  have h2 := volumeReal_preimage_sub (-z) S
  rw [e] at h1 h2
  simp only [sub_neg_eq_add] at h1
  unfold scalarRms
  rw [setAverage_eq, setAverage_eq, h1, h2]

private theorem setOf_sub_neg_mem_ball_inter (z : Vec d) (R : ℝ) (U : Set (Vec d)) :
    {x | x - -z ∈ ball z R ∩ U} = ball 0 R ∩ (· + z) ⁻¹' U := by
  ext x
  simp [ball]

private theorem setOf_sub_neg_mem_ball (z : Vec d) (R : ℝ) :
    {x | x - -z ∈ ball z R} = ball 0 R := by
  ext x
  simp [ball]

private theorem preimage_add_ball_inter (z : Vec d) (R : ℝ) (U : Set (Vec d)) :
    (· + z) ⁻¹' (ball z R ∩ U) = ball 0 R ∩ (· + z) ⁻¹' U := by
  ext x
  simp [ball]

private theorem gradient_zero_fun : gradient (fun _ : Vec d => (0 : ℝ)) = fun _ => 0 := by
  funext x i
  simp [gradient, coordinateDerivative]

private theorem holderSeminorm_zero_fun (β : ℝ) (S : Set (Vec d)) :
    holderSeminorm β S (fun _ => (0 : Vec d)) = 0 := by
  simp [holderSeminorm, euclideanNorm, euclideanSq, dot]

/-- **Translation (A2)**: the estimate of Theorem 3.26 for `T_{ε⁻¹ z} a` on `U - z` at `0`, above
`t`, gives (3.114) with `g = 0` for `a(·/ε)` on `U` at `z`, above `ε t`. -/
theorem boundaryHalfEstimateAt_of_translate {Λ : ℝ} {γ : ℝ≥0} {U : Set (Vec d)} (hUo : IsOpen U)
    {z : Vec d} {ε t C : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (ht : 0 < t) (hC : 0 ≤ C)
    {a : CoefficientField d Λ}
    (h : Theorem326EstimateAt γ ((· + z) ⁻¹' U) C (translate (ε⁻¹ • z) a) t) :
    BoundaryHalfEstimateAt (fun x => a.field (ε⁻¹ • x)) U z (ε * t) C := by
  intro R hR u G hu hvan hdiv r htr hrR
  have hopen : IsOpen (ball z R ∩ U) := (isOpen_ball_vitali z R).inter hUo
  have hu' := hu.comp_sub_of_isOpen (-z) hopen
  rw [setOf_sub_neg_mem_ball_inter] at hu'
  simp only [sub_neg_eq_add] at hu'
  have hdiv' := HasWeakDivergence.comp_sub_of_isOpen hopen (-z) hdiv
  rw [setOf_sub_neg_mem_ball_inter] at hdiv'
  simp only [sub_neg_eq_add] at hdiv'
  have hvan' := HasWeakGradient.comp_sub_of_isOpen (-z) (isOpen_ball_vitali z R) hvan
  rw [setOf_sub_neg_mem_ball] at hvan'
  simp only [sub_neg_eq_add] at hvan'
  have hvan'' : VanishesOnFrontierWithin (ball 0 R) ((· + z) ⁻¹' U)
      (fun x => u (x + z) - (fun _ => (0 : ℝ)) x)
      (fun x => G (x + z) - gradient (fun _ => (0 : ℝ)) x) := by
    have e1 : ((· + z) ⁻¹' U).indicator (fun x => u (x + z) - (fun _ => (0 : ℝ)) x) =
        fun x => U.indicator u (x + z) := by
      funext x
      simp only [sub_zero]
      exact Set.indicator_comp_right (fun x => x + z)
    have e2 : ((· + z) ⁻¹' U).indicator
        (fun x => G (x + z) - gradient (fun _ => (0 : ℝ)) x) =
        fun x => U.indicator G (x + z) := by
      funext x
      simp only [gradient_zero_fun, sub_zero]
      exact Set.indicator_comp_right (fun x => x + z)
    unfold VanishesOnFrontierWithin
    rw [e1, e2]
    exact hvan'
  have eF : (fun x => ((translate (ε⁻¹ • z) a).field (ε⁻¹ • x)).mulVec (G (x + z))) =
      fun x => (a.field (ε⁻¹ • (x + z))).mulVec (G (x + z)) := by
    funext x
    show (a.field (ε⁻¹ • z + ε⁻¹ • x)).mulVec _ = _
    rw [smul_add, add_comm (ε⁻¹ • x)]
  have hdiv'' : HasWeakDivergence (ball 0 R ∩ (· + z) ⁻¹' U)
      (fun x => ((translate (ε⁻¹ • z) a).field (ε⁻¹ • x)).mulVec (G (x + z))) (fun _ => 0) := by
    rw [eF]
    exact hdiv'
  have hR' : 2 * ε * t ≤ R := by rw [mul_assoc]; exact hR
  have key := h ε hε hε2 R hR' (fun _ => 0) contDiff_const (fun x => u (x + z))
    (fun x => G (x + z)) hu' hdiv'' hvan'' r htr hrR
  simp only [gradient_zero_fun, holderSeminorm_zero_fun, sub_zero, mul_zero, add_zero] at key
  have hsup : (⨆ x ∈ ball (0 : Vec d) R ∩ (· + z) ⁻¹' U,
      ENNReal.ofReal (euclideanNorm ((fun _ => (0 : Vec d)) x))) = 0 := by
    simp [euclideanNorm, euclideanSq, dot]
  rw [hsup, mul_zero, add_zero] at key
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hε ht) htr
  have hR0 : 0 < R := by linarith
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hC hR0.le) (scalarRms_nonneg _ _))]
    at key
  have e : ∀ ρ : ℝ, scalarRms volume (ball 0 ρ ∩ (· + z) ⁻¹' U) (fun x => u (x + z)) =
      scalarRms volume (ball z ρ ∩ U) u := fun ρ => by
    rw [← preimage_add_ball_inter, scalarRms_preimage_add]
  rw [e r, e R] at key
  exact key

/-! ## From a boundary point to a nearby one -/

/-- The volume constant `max (8^d / c, V / (c |B_{R₀}|))` of the comparison of balls centred at
boundary points of a set with boundary density `c` up to `R₀` and volume `V`. -/
def boundaryVolumeConstant (d : ℕ) (c R₀ V : ℝ) : ℝ :=
  max (8 ^ d / c) (V / (c * volume.real (ball (0 : Vec d) R₀)))

/-- The constant `8 (C + 1) (K + 1)` of the transfer between nearby boundary points,
`K = boundaryVolumeConstant d c R₀ V`. -/
def boundaryTransferConstant (d : ℕ) (C c R₀ V : ℝ) : ℝ :=
  8 * (C + 1) * (boundaryVolumeConstant d c R₀ V + 1)

private theorem volumeReal_ball_unit_pos : 0 < volume.real (ball (0 : Vec d) 1) :=
  ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)

theorem boundaryVolumeConstant_pos {c R₀ V : ℝ} (hc : 0 < c) :
    0 < boundaryVolumeConstant d c R₀ V :=
  lt_max_of_lt_left (by positivity)

private theorem ball_mono_bls (y : Vec d) {r R : ℝ} (h : r ≤ R) : ball y r ⊆ ball y R :=
  fun _ hp => lt_of_lt_of_le hp h

private theorem ball_subset_ball_of_le_bls {y z : Vec d} {r R δ : ℝ}
    (hδ : euclideanNorm (y - z) ≤ δ) (h : r + δ ≤ R) : ball y r ⊆ ball z R :=
  (ball_subset_ball_add_of_euclideanNorm_le hδ).trans (ball_mono_bls z h)

/-- **Volume comparison at a boundary point**: for `w ∈ ∂U` and `ρ > 0`, every subset of
`B_{8ρ}(x) ∩ U` has volume at most `K |B_ρ(w) ∩ U|`, `K = boundaryVolumeConstant d c R₀ |U|`. -/
theorem volumeReal_le_boundaryVolumeConstant_mul {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 0 < R₀) (hden : HasBoundaryDensity U c R₀) {w x : Vec d}
    (hw : w ∈ frontier U) {ρ : ℝ} (hρ : 0 < ρ) {S : Set (Vec d)} (hS : S ⊆ ball x (8 * ρ) ∩ U) :
    volume.real S ≤
      boundaryVolumeConstant d c R₀ (volume.real U) * volume.real (ball w ρ ∩ U) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hω := volumeReal_ball_unit_pos (d := d)
  have hI0 : 0 ≤ volume.real (ball w ρ ∩ U) := measureReal_nonneg
  by_cases hρR : ρ ≤ R₀
  · have hden1 := (hden w hw ρ hρ hρR).1
    have h1 : volume.real S ≤ volume.real (ball x (8 * ρ)) :=
      measureReal_mono (hS.trans Set.inter_subset_left) (volume_ball_ne_top' _ _)
    rw [volume_real_ball_eq_pow_mul x (by positivity), mul_pow] at h1
    rw [volume_real_ball_eq_pow_mul w hρ] at hden1
    have h2 : volume.real S ≤ 8 ^ d / c * volume.real (ball w ρ ∩ U) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      calc volume.real S * c ≤ 8 ^ d * ρ ^ d * volume.real (ball (0 : Vec d) 1) * c :=
            mul_le_mul_of_nonneg_right h1 hc.le
        _ = 8 ^ d * (c * (ρ ^ d * volume.real (ball (0 : Vec d) 1))) := by ring
        _ ≤ 8 ^ d * volume.real (ball w ρ ∩ U) :=
            mul_le_mul_of_nonneg_left hden1 (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0)
  · replace hρR := not_le.mp hρR
    have hden1 := (hden w hw R₀ hR₀ le_rfl).1
    have hsub : ball w R₀ ∩ U ⊆ ball w ρ ∩ U :=
      Set.inter_subset_inter_left _ (ball_mono_bls w hρR.le)
    have h3 : volume.real (ball w R₀ ∩ U) ≤ volume.real (ball w ρ ∩ U) :=
      measureReal_mono hsub
        (ne_top_of_le_ne_top (volume_ball_ne_top' w ρ) (measure_mono Set.inter_subset_left))
    have h1 : volume.real S ≤ volume.real U :=
      measureReal_mono (hS.trans Set.inter_subset_right) hUt
    have hB : volume.real (ball w R₀) = volume.real (ball (0 : Vec d) R₀) := by
      rw [volume_real_ball_eq_pow_mul w hR₀, volume_real_ball_eq_pow_mul 0 hR₀]
    rw [hB] at hden1
    have hcB : 0 < c * volume.real (ball (0 : Vec d) R₀) :=
      mul_pos hc (by rw [volume_real_ball_eq_pow_mul 0 hR₀]; positivity)
    have h2 : volume.real S ≤ volume.real U / (c * volume.real (ball (0 : Vec d) R₀)) *
        volume.real (ball w ρ ∩ U) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcB]
      exact mul_le_mul h1 (hden1.trans h3) hcB.le measureReal_nonneg
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI0)

/-- The set `B_ρ(w) ∩ U` has positive volume at a boundary point `w`. -/
theorem volume_ball_inter_ne_zero_of_mem_frontier {U : Set (Vec d)} {c R₀ : ℝ} (hc : 0 < c)
    (hR₀ : 0 < R₀) (hden : HasBoundaryDensity U c R₀) {w : Vec d} (hw : w ∈ frontier U) {ρ : ℝ}
    (hρ : 0 < ρ) : volume (ball w ρ ∩ U) ≠ 0 := by
  have hm : 0 < min ρ R₀ := lt_min hρ hR₀
  have h1 := (hden w hw (min ρ R₀) hm (min_le_right _ _)).1
  have hω := volumeReal_ball_unit_pos (d := d)
  have h2 : 0 < volume.real (ball w (min ρ R₀) ∩ U) := by
    refine lt_of_lt_of_le ?_ h1
    rw [volume_real_ball_eq_pow_mul w hm]
    positivity
  have hsub : ball w (min ρ R₀) ∩ U ⊆ ball w ρ ∩ U :=
    Set.inter_subset_inter_left _ (ball_mono_bls w (min_le_left _ _))
  intro h0
  have h3 := measure_mono_null hsub h0
  rw [measureReal_def, h3] at h2
  simp at h2

private theorem one_div_mul_le_div_mul_iff_bls {r R A B K : ℝ} (hr : 0 < r) (hR : 0 < R) :
    1 / r * A ≤ K / R * B ↔ A * R ≤ K * B * r := by
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ hr hR]

/-- **Transfer (A3)**, the comparison of balls of Remark 3.13 between boundary points: the estimate
(3.114) with `g = 0` at `z₀ ∈ ∂U` above `t` gives `BoundaryLipschitzEstimateAt` at every
`z ∈ ∂U` with `|z - z₀| ≤ δ`, above `4 t + 4 δ`, with `boundaryTransferConstant`. The radii
`r ≤ R/8` use `B_r(z) ⊆ B_{2r}(z₀)` and `B_{R/2}(z₀) ⊆ B_R(z)`, the others the comparison of
`B_r(z) ∩ U` with `B_R(z) ∩ U`; the volume ratios are bounded by the boundary density. -/
theorem BoundaryHalfEstimateAt.of_nearby {a : Vec d → Mat d} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 0 < R₀)
    (hden : HasBoundaryDensity U c R₀) {z₀ z : Vec d} {t δ C : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (h : BoundaryHalfEstimateAt a U z₀ t C) (hz₀ : z₀ ∈ frontier U)
    (hz : z ∈ frontier U) (hzz : euclideanNorm (z - z₀) ≤ δ) :
    BoundaryLipschitzEstimateAt a U z (4 * t + 4 * δ)
      (boundaryTransferConstant d C c R₀ (volume.real U)) := by
  intro R hTR u g hu hvan hdiv r hr hTr hrR
  have hK0 : 0 < boundaryVolumeConstant d c R₀ (volume.real U) := boundaryVolumeConstant_pos hc
  set K := boundaryVolumeConstant d c R₀ (volume.real U) with hK
  have hR0 : 0 < R := hr.trans_le hrR
  have hzz' : euclideanNorm (z₀ - z) ≤ δ := by rw [euclideanNorm_sub_comm]; exact hzz
  have hsq : IntegrableOn (fun x => u x ^ 2) (ball z R ∩ U) := hu.1.integrable_sq
  have hfin : ∀ (y : Vec d) (ρ : ℝ), volume (ball y ρ ∩ U) ≠ ⊤ := fun y ρ =>
    ne_top_of_le_ne_top (volume_ball_ne_top' y ρ) (measure_mono Set.inter_subset_left)
  have hE0 : 0 ≤ scalarRms volume (ball z R ∩ U) u := scalarRms_nonneg _ _
  rw [one_div_mul_le_div_mul_iff_bls hr hR0, boundaryTransferConstant, ← hK]
  by_cases hcase : 8 * r ≤ R
  · have hsub1 : ball z r ⊆ ball z₀ (2 * r) := ball_subset_ball_of_le_bls hzz (by linarith)
    have hsub2 : ball z₀ (R / 2) ⊆ ball z R := ball_subset_ball_of_le_bls hzz' (by linarith)
    have hsub3 : ball z₀ (2 * r) ⊆ ball z R := ball_subset_ball_of_le_bls hzz' (by linarith)
    have hhalf := h (R / 2) (by linarith) u g (hu.mono (Set.inter_subset_inter_left _ hsub2))
      (HasWeakGradient.mono hsub2 hvan) (hdiv.mono' (Set.inter_subset_inter_left _ hsub2))
      (2 * r) (by linarith) (by linarith)
    rw [one_div_mul_le_div_mul_iff_bls (by linarith) (by linarith)] at hhalf
    have hA := scalarRms_le_sqrt_mul_of_subset (g := u) (Set.inter_subset_inter_left U hsub1)
      (volume_ball_inter_ne_zero_of_mem_frontier hc hR₀ hden hz hr) (hfin z₀ (2 * r))
      (volumeReal_le_boundaryVolumeConstant_mul hUb hc hR₀ hden hz hr (x := z₀)
        (Set.inter_subset_inter_left _ (ball_mono_bls z₀ (by linarith)))) hK0.le
      (hsq.mono_set (Set.inter_subset_inter_left _ hsub3))
    have hD := scalarRms_le_sqrt_mul_of_subset (g := u) (Set.inter_subset_inter_left U hsub2)
      (volume_ball_inter_ne_zero_of_mem_frontier hc hR₀ hden hz₀ (by linarith : (0 : ℝ) < R / 2))
      (hfin z R)
      (volumeReal_le_boundaryVolumeConstant_mul hUb hc hR₀ hden hz₀
        (by linarith : (0 : ℝ) < R / 2) (x := z)
        (Set.inter_subset_inter_left _ (ball_mono_bls z (by linarith)))) hK0.le hsq
    have hs0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
    have hss : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK0.le
    have hB0 := scalarRms_nonneg (ball z₀ (2 * r) ∩ U) u
    have hD0 := scalarRms_nonneg (ball z₀ (R / 2) ∩ U) u
    calc scalarRms volume (ball z r ∩ U) u * R
        ≤ Real.sqrt K * scalarRms volume (ball z₀ (2 * r) ∩ U) u * R :=
          mul_le_mul_of_nonneg_right hA hR0.le
      _ = 2 * Real.sqrt K * (scalarRms volume (ball z₀ (2 * r) ∩ U) u * (R / 2)) := by ring
      _ ≤ 2 * Real.sqrt K * (C * scalarRms volume (ball z₀ (R / 2) ∩ U) u * (2 * r)) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = 4 * C * Real.sqrt K * r * scalarRms volume (ball z₀ (R / 2) ∩ U) u := by ring
      _ ≤ 4 * C * Real.sqrt K * r * (Real.sqrt K * scalarRms volume (ball z R ∩ U) u) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 4 * C * (Real.sqrt K * Real.sqrt K) * scalarRms volume (ball z R ∩ U) u * r := by ring
      _ = 4 * C * K * scalarRms volume (ball z R ∩ U) u * r := by rw [hss]
      _ ≤ 8 * (C + 1) * (K + 1) * scalarRms volume (ball z R ∩ U) u * r := by
          have h4 : 4 * C * K ≤ 8 * (C + 1) * (K + 1) := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hE0) hr.le
  · replace hcase := not_le.mp hcase
    have hA := scalarRms_le_sqrt_mul_of_subset (g := u)
      (Set.inter_subset_inter_left U (ball_mono_bls z hrR))
      (volume_ball_inter_ne_zero_of_mem_frontier hc hR₀ hden hz hr) (hfin z R)
      (volumeReal_le_boundaryVolumeConstant_mul hUb hc hR₀ hden hz hr (x := z)
        (Set.inter_subset_inter_left _ (ball_mono_bls z hcase.le))) hK0.le hsq
    have hsK : Real.sqrt K ≤ K + 1 := by
      calc Real.sqrt K ≤ Real.sqrt ((K + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = K + 1 := Real.sqrt_sq (by linarith)
    have hCE := mul_nonneg (mul_nonneg (mul_nonneg hC (by linarith : (0 : ℝ) ≤ K + 1)) hE0) hr.le
    calc scalarRms volume (ball z r ∩ U) u * R
        ≤ Real.sqrt K * scalarRms volume (ball z R ∩ U) u * R :=
          mul_le_mul_of_nonneg_right hA hR0.le
      _ ≤ (K + 1) * scalarRms volume (ball z R ∩ U) u * (8 * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsK hE0) hcase.le hR0.le (by positivity)
      _ ≤ 8 * (C + 1) * (K + 1) * scalarRms volume (ball z R ∩ U) u * r := by nlinarith

/-! ## The boundary net and the lattice supremum -/

/-- The lattice points `⌊ε⁻¹ z⌉` of the boundary points `z ∈ ∂U`. -/
private def boundaryNetIndex (U : Set (Vec d)) (ε : ℝ) : Set (LatticeIndex d) :=
  {k | ∃ z ∈ frontier U, latticeRound (ε⁻¹ • z) = k}

/-- The boundary point `z_k` chosen for `k` (the point `0` when `k` is not in the net). -/
private def boundaryNetPoint (U : Set (Vec d)) (ε : ℝ) (k : LatticeIndex d) : Vec d :=
  open Classical in
  if h : ∃ z ∈ frontier U, latticeRound (ε⁻¹ • z) = k then h.choose else 0

private theorem boundaryNetPoint_spec {U : Set (Vec d)} {ε : ℝ} {k : LatticeIndex d}
    (hk : k ∈ boundaryNetIndex U ε) :
    boundaryNetPoint U ε k ∈ frontier U ∧ latticeRound (ε⁻¹ • boundaryNetPoint U ε k) = k := by
  have hk' : ∃ z ∈ frontier U, latticeRound (ε⁻¹ • z) = k := hk
  unfold boundaryNetPoint
  split_ifs
  exact hk'.choose_spec

private theorem osBound_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    OsBound P (fun _ => (0 : ℝ)) s θ := by
  refine ⟨measurable_const, hs, hθ, ?_⟩
  simp [Real.zero_rpow hs.ne']

/-! ## The scale -/

/-- **The boundary Lipschitz scale at fixed `d` and `Λ`** from Theorem 3.26 with one constant at
every boundary point. For `ε ∈ (0, 1/2]` the scale is
`X_ε(a, x) = max (X_int(a, x), sup_k (2d Y_ε(a, k) - |x - k|))`: `X_int` the interior scale of
Remark 3.13 (`lipschitzScale_exists`), the supremum the scale of Remark 8.14 (`latticeSupScale`)
of `Y_ε(a, k) = (4 X_k(a) + 9 √d)/(2d)` on the lattice points `k = ⌊ε⁻¹ z⌉`, `z ∈ ∂U` (and `0`
elsewhere), `X_k = X^{(k)} ∘ T_{ε⁻¹ z_k}` with `z_k ∈ ∂U`, `⌊ε⁻¹ z_k⌉ = k`, and `X^{(k)}` the
random variable of Theorem 3.26 at `z_k`, exponent `(s + d)/2`, for the law `(T_{ε⁻¹ z_k})_* P`.
At `z ∈ ∂U`, with `k = ⌊ε⁻¹ z⌉`, `|z - z_k| ≤ 2 ε √d` and `X_ε(ε⁻¹ z) ≥ 4 X_k + 8 √d`, so the
estimate at `z_k` above `ε X_k` transfers to `z` above `ε X_ε(ε⁻¹ z)`. -/
theorem boundaryLipschitzScaleAt_of_theorem326UniformAt_of_interiorScale {Λ : ℝ} (hd : 2 ≤ d)
    (h : theorem326UniformAt d Λ)
    (hi : ∀ s : ℝ, 0 < s → s < d → ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P s CX CL X) :
    boundaryLipschitzScaleAt d Λ := by
  intro s γ U hs hsd hγ hγ1 hU hUb
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs'0 : 0 < (s + d) / 2 := by linarith
  have hs'd : (s + d) / 2 < d := by linarith
  obtain ⟨C₂, hC₂, hunif⟩ := h ((s + d) / 2) γ U hs'0 hs'd hγ hγ1 hU hUb
  obtain ⟨CXi, CLi, hCXi, hCLi, hint⟩ := hi s hs hsd
  have hUo : IsOpen U := hU.1
  obtain ⟨c, hc, -, hden⟩ := hasBoundaryDensity_of_isLipschitzDomain
    (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb 1
  have hρd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hA0 : 0 < (4 + 9 * Real.sqrt d) / (2 * d) := by positivity
  obtain ⟨C₁, hC₁, h814⟩ := remark_8_14 d s ((4 + 9 * Real.sqrt d) / (2 * d) * C₂) (by omega) hs
    hsd (mul_pos hA0 hC₂)
  have hCT0 : 0 < boundaryTransferConstant d C₂ c 1 (volume.real U) := by
    have := boundaryVolumeConstant_pos (d := d) (R₀ := 1) (V := volume.real U) hc
    rw [boundaryTransferConstant]
    positivity
  refine ⟨(2 : ℝ) ^ s⁻¹ * max CXi C₁, max CLi (boundaryTransferConstant d C₂ c 1 (volume.real U)),
    by positivity, lt_max_of_lt_left hCLi, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨Xi, hXim, hXios, hXi1, hXilip, hXiae⟩ := hint P hP
  have hex : ∀ (z : Vec d) (Q : Measure (CoefficientField d Λ)), ∃ X : CoefficientField d Λ → ℝ,
      z ∈ frontier U → LawHypotheses Q → OsBound Q X ((s + d) / 2) C₂ ∧ (∀ a, 1 ≤ X a) ∧
        ∀ᵐ a ∂Q, Theorem326EstimateAt γ ((· + z) ⁻¹' U) C₂ a (X a) := by
    intro z Q
    by_cases hzQ : z ∈ frontier U ∧ LawHypotheses Q
    · obtain ⟨X, hX⟩ := hunif z hzQ.1 Q hzQ.2
      exact ⟨X, fun _ _ => hX⟩
    · exact ⟨fun _ => 1, fun hz hQ => absurd ⟨hz, hQ⟩ hzQ⟩
  choose Xf hXf using hex
  -- the random variables at the points of the net
  obtain ⟨Xk, hXk⟩ : ∃ Xk : ℝ → LatticeIndex d → CoefficientField d Λ → ℝ, ∀ ε k a,
      Xk ε k a = Xf (boundaryNetPoint U ε k) (P.map (translate (ε⁻¹ • boundaryNetPoint U ε k)))
        (translate (ε⁻¹ • boundaryNetPoint U ε k) a) := ⟨_, fun _ _ _ => rfl⟩
  have hnet : ∀ ε k, k ∈ boundaryNetIndex U ε →
      OsBound P (Xk ε k) ((s + d) / 2) C₂ ∧ (∀ a, 1 ≤ Xk ε k a) ∧
      ∀ᵐ a ∂P, Theorem326EstimateAt γ ((· + boundaryNetPoint U ε k) ⁻¹' U) C₂
        (translate (ε⁻¹ • boundaryNetPoint U ε k) a) (Xk ε k a) := by
    intro ε k hk
    have hzf := (boundaryNetPoint_spec hk).1
    have hT := measurable_translateCoefficient (d := d) (K := Λ) (ε⁻¹ • boundaryNetPoint U ε k)
    obtain ⟨h1, h2, h3⟩ := hXf (boundaryNetPoint U ε k)
      (P.map (translate (ε⁻¹ • boundaryNetPoint U ε k))) hzf (lawHypotheses_map_translate hP _)
    have hmp : MeasurePreserving (translate (ε⁻¹ • boundaryNetPoint U ε k)) P
        (P.map (translate (ε⁻¹ • boundaryNetPoint U ε k))) := ⟨hT, rfl⟩
    have he : Xk ε k = fun a => Xf (boundaryNetPoint U ε k)
        (P.map (translate (ε⁻¹ • boundaryNetPoint U ε k)))
        (translate (ε⁻¹ • boundaryNetPoint U ε k) a) := funext fun a => hXk ε k a
    refine ⟨by rw [he]; exact OsBound.comp_of_map hT h1, fun a => (hXk ε k a).symm ▸ h2 _, ?_⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae h3] with a ha
    rw [hXk]
    exact ha
  -- the lattice family of Remark 8.14
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → CoefficientField d Λ → LatticeIndex d → ℝ, ∀ ε a k,
      Y ε a k = (boundaryNetIndex U ε).indicator
        (fun k => (4 * Xk ε k a + 9 * Real.sqrt d) / (2 * d)) k := ⟨_, fun _ _ _ => rfl⟩
  have hY0 : ∀ ε a k, 0 ≤ Y ε a k := by
    intro ε a k
    rw [hY]
    by_cases hk : k ∈ boundaryNetIndex U ε
    · rw [Set.indicator_of_mem hk]
      have := (hnet ε k hk).2.1 a
      positivity
    · rw [Set.indicator_of_notMem hk]
  have hYos : ∀ ε k, OsBound P (fun a => Y ε a k) ((s + d) / 2)
      ((4 + 9 * Real.sqrt d) / (2 * d) * C₂) := by
    intro ε k
    by_cases hk : k ∈ boundaryNetIndex U ε
    · obtain ⟨h1, h2, -⟩ := hnet ε k hk
      refine (h1.const_mul hA0).of_le ?_ fun a => ?_
      · have hm : Measurable fun a => (4 * Xk ε k a + 9 * Real.sqrt d) / (2 * d) :=
          ((h1.1.const_mul 4).add_const _).div_const _
        simpa only [hY, Set.indicator_of_mem hk] using hm
      · rw [hY, Set.indicator_of_mem hk, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [h2 a]
    · have he : (fun a => Y ε a k) = fun _ => 0 := by
        funext a
        rw [hY, Set.indicator_of_notMem hk]
      rw [he]
      exact osBound_const_zero hs'0 (mul_pos hA0 hC₂)
  have hjoint : ∀ ε, Measurable fun q : Vec d × CoefficientField d Λ =>
      latticeSupScale (Y ε q.2) q.1 := fun ε => measurable_latticeSupScale fun k => (hYos ε k).1
  refine ⟨fun ε a x => max (Xi a x) (latticeSupScale (Y ε a) x), fun ε hε hε2 => ?_,
    fun ε hε hε2 => ?_⟩
  · obtain ⟨-, hos814, hlip814, -, -⟩ := h814 P inferInstance (Y ε) (hY0 ε) (hYos ε)
    refine ⟨hXim.max ((hjoint ε).comp measurable_swap), fun x => ?_, fun a x =>
      le_max_of_le_left (hXi1 a x), fun a x y => ?_⟩
    · have hm : Measurable fun a => latticeSupScale (Y ε a) x :=
        (hjoint ε).comp measurable_prodMk_left
      exact osBound_max (hXios x) ⟨hm, (hos814 x).2.1, (hos814 x).2.2.1, (hos814 x).2.2.2⟩
    · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hXilip a x y) ?_)
      have := hlip814 a x y
      have := euclideanNorm_nonneg (x - y)
      linarith
  · obtain ⟨hbdd, -, hlip814, hlow814, -⟩ := h814 P inferInstance (Y ε) (hY0 ε) (hYos ε)
    have hall : ∀ᵐ a ∂P, ∀ k : LatticeIndex d, k ∈ boundaryNetIndex U ε →
        BoundaryHalfEstimateAt (fun x => a.field (ε⁻¹ • x)) U (boundaryNetPoint U ε k)
          (ε * Xk ε k a) C₂ := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : k ∈ boundaryNetIndex U ε
      · filter_upwards [(hnet ε k hk).2.2] with a ha _
        exact boundaryHalfEstimateAt_of_translate hUo hε hε2
          (by linarith [(hnet ε k hk).2.1 a]) hC₂.le ha
      · exact Filter.Eventually.of_forall fun a hk' => absurd hk' hk
    filter_upwards [hXiae, hbdd, hall] with a hia hba hka
    refine ⟨(hia.rescale hε).mono (fun x => mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le)
      (le_max_left _ _), (boundaryLipschitzEstimateAbove_iff _ _ _ _).2 fun z hz => ?_⟩
    have hk : latticeRound (ε⁻¹ • z) ∈ boundaryNetIndex U ε := ⟨z, hz, rfl⟩
    obtain ⟨hzk, hrk⟩ := boundaryNetPoint_spec hk
    have h1 := euclideanNorm_sub_latticeRound_le (ε⁻¹ • z)
    have h2 :=
      euclideanNorm_sub_latticeRound_le (ε⁻¹ • boundaryNetPoint U ε (latticeRound (ε⁻¹ • z)))
    rw [hrk] at h2
    have hdist : euclideanNorm (z - boundaryNetPoint U ε (latticeRound (ε⁻¹ • z))) ≤
        2 * ε * Real.sqrt d := by
      have e : z - boundaryNetPoint U ε (latticeRound (ε⁻¹ • z)) =
          ε • (ε⁻¹ • z - ε⁻¹ • boundaryNetPoint U ε (latticeRound (ε⁻¹ • z))) := by
        rw [← smul_sub, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      rw [e, euclideanNorm_smul_eq_abs_mul, abs_of_pos hε]
      have h3 := euclideanNorm_sub_le_via (latticeShift (latticeRound (ε⁻¹ • z))) (ε⁻¹ • z)
        (ε⁻¹ • boundaryNetPoint U ε (latticeRound (ε⁻¹ • z)))
      nlinarith
    have hX1 := (hnet ε (latticeRound (ε⁻¹ • z)) hk).2.1 a
    have hest := (hka _ hk).of_nearby hUb hc one_pos hden (by positivity)
      (by positivity : (0 : ℝ) ≤ 2 * ε * Real.sqrt d) hC₂.le hzk hz hdist
    refine hest.mono ?_ (le_max_right _ _)
    -- the value of the supremum at `ε⁻¹ z`
    have hlow := hlow814 a hba (latticeRound (ε⁻¹ • z))
    have hYk : 2 * d * Y ε a (latticeRound (ε⁻¹ • z)) =
        4 * Xk ε (latticeRound (ε⁻¹ • z)) a + 9 * Real.sqrt d := by
      rw [hY, Set.indicator_of_mem hk]
      field_simp
    have hl := hlip814 a (ε⁻¹ • z) (latticeShift (latticeRound (ε⁻¹ • z)))
    have hm : 4 * Xk ε (latticeRound (ε⁻¹ • z)) a + 8 * Real.sqrt d ≤
        latticeSupScale (Y ε a) (ε⁻¹ • z) := by
      have := (abs_le.1 hl).1
      linarith
    show 4 * (ε * Xk ε (latticeRound (ε⁻¹ • z)) a) + 4 * (2 * ε * Real.sqrt d) ≤
      ε * max (Xi a (ε⁻¹ • z)) (latticeSupScale (Y ε a) (ε⁻¹ • z))
    have := mul_le_mul_of_nonneg_left (hm.trans (le_max_right (Xi a (ε⁻¹ • z)) _)) hε.le
    linarith

/-- The original strict-ellipticity-bound formulation of the boundary scale supplier. -/
theorem boundaryLipschitzScaleAt_of_theorem326UniformAt {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (h : theorem326UniformAt d Λ) : boundaryLipschitzScaleAt d Λ :=
  boundaryLipschitzScaleAt_of_theorem326UniformAt_of_interiorScale hd h
    (fun s hs hsd => lipschitzScale_exists d Λ s hd hΛ hs hsd)

/-- **The boundary Lipschitz scale** (`boundaryLipschitzScale_exists_statement`) from Theorem 3.26
with one constant at every boundary point, by `boundaryLipschitzScaleAt_of_theorem326UniformAt` at
every `d ≥ 2` and `Λ > 1`. -/
theorem boundaryLipschitzScale_exists_of_uniform (h : theorem_3_26_uniform_statement) :
    boundaryLipschitzScale_exists_statement :=
  boundaryLipschitzScale_exists_statement_iff_forall.2 fun _ _ hd hΛ =>
    boundaryLipschitzScaleAt_of_theorem326UniformAt hd hΛ (h _ _ hd hΛ.le)

/-- **Theorem 7.16**, the printed form, with the existence of the scale reduced to the uniform form
of Theorem 3.26. -/
theorem theorem_7_16_random_of_uniform (h : theorem_7_16_statement)
    (hs : section_7_3_stochastic_input_statement) (hu : theorem_3_26_uniform_statement) :
    theorem_7_16_random_statement :=
  theorem_7_16_random_of h hs (boundaryLipschitzScale_exists_of_uniform hu)

end QSH
