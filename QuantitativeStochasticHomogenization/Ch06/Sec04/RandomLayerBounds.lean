import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomCorrectorData
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomLatticeSums
import QuantitativeStochasticHomogenization.Ch06.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerGeometry
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68a
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69
import QuantitativeStochasticHomogenization.AppC.BallIntegralContinuity

/-!
# Section 6.3 / 6.4: the layer norms of (6.47) and (6.63)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 6.13, (6.46)-(6.47): "By Theorem 4.1, (3.87) and Lemma A.4", and Proposition 6.18, (6.63).

For stationary corrector fields with unit-cell bounds (`StationaryCorrectorFields`), the layer
norms `X¹_ε`, `X²_ε` of (6.46) (`boundaryLayerCorrectorX`, `boundaryLayerCorrectorGradX`), the
layer norm of the flux correctors (`boundaryLayerFluxX`, Neumann case) and the layer norms of every
width `ρ ≥ R(ε)` behind (6.63) (`layerCorrectorX`, `layerCorrectorGradX`) are bounded by explicit
measurable majorants which are `O_{2+δ}(C)` for `d ≥ 3`, almost surely for every `p`, `ε`, `ρ` at
once. The per-cube bounds are the unit-cell norms of R1 (Theorem 4.1 (4.5), (3.87), (6.14)) over
the `3^d` cells of a cube, plus the heat term of `(φ ∗ Φ_{1/ε})(0)` for `φ` and `S`.

The layer count and Lemma A.4 for the layer sums hold for `ε ≤ 2ρ`, and the layer norms of the
gradients are bounded for a stationary gradient field `G` (`d ≥ 2`, `ρ ≥ R(ε)`); the
`StationaryCorrectorFields` gradient lemmas (`d ≥ 3`) are their one-line corollaries.

* `boundaryLayerLatticeNorm_eq_mul_layerLatticeNorm`: the layer norm normalized by `R(ε)` on the
  layer of width `3R(ε)` is `3^{1/q}` times the one normalized by its width.
* `exists_layerWeight_le_two_mul`, `exists_layerWeight_le`:
  `ρ⁻¹ ε^d #{z ∈ εℤ^d ∩ (L_ρ + ε □₀)} ≤ K` for `ε ≤ 2ρ` (resp. `ε ≤ ρ`), `ε ≤ 1/2`, from
  `latticeCount_cubeThickening_boundaryLayer_le` (small widths) and the volume of `U + □₀`.
* `exists_osBound_layerMajorant_linear`, `exists_osBound_layerMajorant`: Lemma A.4 for the layer
  sums of per-cube `O_s(θ)` variables.
* `gradFieldCubeBound`, `osBound_gradFieldCubeBound`, `ae_layerCorrectorGradX_le_gradField`,
  `exists_osBound_layerGradFieldMajorant`: the layer norms of a stationary gradient field.
* `StationaryCorrectorFields.ae_layerCorrectorGradX_le`,
  `StationaryCorrectorFields.exists_osBound_layerGradMajorant` and their `X²_ε` forms.
* `StationaryCorrectorFields.ae_layerCorrectorX_le`,
  `StationaryCorrectorFields.exists_osBound_layerCorrMajorant` and their `X¹_ε` forms.
* `StationaryCorrectorFields.ae_boundaryLayerFluxX_le`,
  `StationaryCorrectorFields.exists_osBound_boundaryLayerFluxMajorant`: the flux layer norm.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The normalization of the layer of width `3R(ε)` -/

/-- The layer norm normalized by `R(ε)` on the layer of width `3R(ε)` (the sums of (6.46)) is
`3^{1/q}` times the layer norm normalized by its own width, `q = 2p/(p-2)`. -/
theorem boundaryLayerLatticeNorm_eq_mul_layerLatticeNorm (U : Set (Vec d)) {ε : ℝ}
    (hR : 0 < boundaryLayerWidth d ε) (p : ℝ≥0∞) (A : Vec d → ℝ≥0∞) :
    boundaryLayerLatticeNorm U ε p A = ENNReal.ofReal (3 ^ (1 / dualExponent p)) *
      layerLatticeNorm U (3 * boundaryLayerWidth d ε) ε p A := by
  rw [boundaryLayerLatticeNorm, layerLatticeNorm, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.mul_rpow (by norm_num) hR.le, ← mul_assoc,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_inv_cancel₀ (by positivity), one_mul]

/-- `X²_ε` of (6.46) is `3^{1/q}` times the layer norm of the corrector gradients of width
`3R(ε)`. -/
theorem boundaryLayerCorrectorGradX_eq (U : Set (Vec d)) {ε : ℝ}
    (hR : 0 < boundaryLayerWidth d ε) (p : ℝ≥0∞) (Dφ : Vec d → Vec d → Vec d) :
    boundaryLayerCorrectorGradX U ε p Dφ = ENNReal.ofReal (3 ^ (1 / dualExponent p)) *
      layerCorrectorGradX U (3 * boundaryLayerWidth d ε) ε p Dφ := by
  rw [boundaryLayerCorrectorGradX, layerCorrectorGradX, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => boundaryLayerLatticeNorm_eq_mul_layerLatticeNorm U hR p _

/-- `X¹_ε` of (6.46) is `3^{1/q}` times the layer norm of the correctors of width `3R(ε)`. -/
theorem boundaryLayerCorrectorX_eq (U : Set (Vec d)) {ε : ℝ}
    (hR : 0 < boundaryLayerWidth d ε) (p : ℝ≥0∞) (φ : Vec d → Vec d → ℝ) :
    boundaryLayerCorrectorX U ε p φ = ENNReal.ofReal (3 ^ (1 / dualExponent p)) *
      layerCorrectorX U (3 * boundaryLayerWidth d ε) ε p φ := by
  rw [boundaryLayerCorrectorX, layerCorrectorX, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => boundaryLayerLatticeNorm_eq_mul_layerLatticeNorm U hR p _

/-! ## The lattice points of a layer -/

/-- The cubes `εn + ε □₀` of finitely many lattice points of `U + ε □₀` are disjoint and lie in
`U + □₀` (`ε ≤ 1/2`), so their number is at most `ε^{-d} |U + □₀|`. -/
private theorem latticeCount_finset_le_volume {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (F : Finset (LatticeIndex d))
    (hF : ∀ n ∈ F, ε • latticeShift n ∈ cubeThickening U ε) :
    ENNReal.ofReal (ε ^ d) * F.card ≤ volume (cubeThickening U 1) := by
  have hdisj : Set.PairwiseDisjoint (F : Set (LatticeIndex d))
      fun n => cube (ε • latticeShift n) ε := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun x hxa hxb => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    have h1 : (1 : ℝ) ≤ |((a i : ℤ) : ℝ) - ((b i : ℤ) : ℝ)| := by
      have := Int.one_le_abs (sub_ne_zero.2 hi)
      exact_mod_cast this
    have h2 : |x i - ε * ((a i : ℤ) : ℝ)| < ε / 2 := hxa i
    have h3 : |x i - ε * ((b i : ℤ) : ℝ)| < ε / 2 := hxb i
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
    rcases le_abs'.1 h1 with h | h
    · have := mul_le_mul_of_nonneg_left h hε.le
      linarith
    · have := mul_le_mul_of_nonneg_left h hε.le
      linarith
  have hsub : (⋃ n ∈ F, cube (ε • latticeShift n) ε) ⊆ cubeThickening U 1 := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨y, hy, hzy⟩ := hF n hn
    refine ⟨y, hy, fun i => ?_⟩
    have h1 : |x i - (ε • latticeShift n) i| < ε / 2 := hxn i
    have h2 : |(ε • latticeShift n) i - y i| < ε / 2 := hzy i
    calc |x i - y i| ≤ |x i - (ε • latticeShift n) i| + |(ε • latticeShift n) i - y i| :=
          abs_sub_le _ _ _
      _ < 1 / 2 := by linarith
  have hvol : volume (⋃ n ∈ F, cube (ε • latticeShift n) ε) =
      ENNReal.ofReal (ε ^ d) * F.card := by
    rw [measure_biUnion_finset hdisj fun n _ => measurableSet_cube_eq _ _]
    simp_rw [volume_cube_eq_ofReal_pow]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_pow hε.le, mul_comm]
  rw [← hvol]
  exact measure_mono hsub

/-- The real form of `latticeCount_finset_le_volume`. -/
private theorem latticeCount_finset_le_volume_real {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (F : Finset (LatticeIndex d)) (hF : ∀ n ∈ F, ε • latticeShift n ∈ cubeThickening U ε) :
    ε ^ d * F.card ≤ (volume (cubeThickening U 1)).toReal := by
  have hfin : volume (cubeThickening U 1) ≠ ⊤ := (isBounded_cubeThickening hUb 1).measure_lt_top.ne
  have h := latticeCount_finset_le_volume hε hε2 F hF
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (pow_nonneg hε.le d)] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h

/-- For a bounded `U` and `ε ∈ (0, 1/2]`, the lattice points of `U + ε □₀` are finitely many. -/
theorem finite_latticePoints_cubeThickening {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    {n : LatticeIndex d | ε • latticeShift n ∈ cubeThickening U ε}.Finite := by
  by_contra hinf
  set W := (volume (cubeThickening U 1)).toReal
  obtain ⟨F, hFs, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈W / ε ^ d⌉₊ + 1)
  have h := latticeCount_finset_le_volume_real hUb hε hε2 F fun n hn => hFs hn
  have hεd : 0 < ε ^ d := pow_pos hε d
  rw [hFc, Nat.cast_add, Nat.cast_one] at h
  have h2 : W / ε ^ d < ⌈W / ε ^ d⌉₊ + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
  rw [div_lt_iff₀ hεd] at h2
  linarith

/-- The lattice points of the layer `(boundaryLayer U ρ) + ε □₀` are lattice points of
`U + ε □₀`. -/
theorem mem_cubeThickening_of_boundaryLayer {U : Set (Vec d)} {ρ ε : ℝ} {x : Vec d}
    (hx : x ∈ cubeThickening (boundaryLayer U ρ) ε) : x ∈ cubeThickening U ε :=
  cubeThickening_mono_set (fun _ hy => hy.1) hx

/-- For a bounded `U` and `ε ∈ (0, 1/2]`, the lattice points of a layer are finitely many. -/
theorem finite_latticePoints_layer {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    {n : LatticeIndex d | ε • latticeShift n ∈ cubeThickening (boundaryLayer U ρ) ε}.Finite :=
  (finite_latticePoints_cubeThickening hUb hε hε2).subset fun _ hn =>
    mem_cubeThickening_of_boundaryLayer hn

/-- **The normalized count of the layer of width `ρ ≥ ε / 2`**:
`ρ⁻¹ ε^d #{z ∈ εℤ^d ∩ (L_ρ + ε □₀)} ≤ K` with `K` independent of `ρ ≥ ε / 2` and `ε ∈ (0, 1/2]`.
For `ρ + ε ≤ r₀` by `latticeCount_cubeThickening_boundaryLayer_le` (`≤ C (ρ + ε) ≤ 3Cρ`);
otherwise `ρ ≥ r₀ / 3` and the count is at most `ε^{-d} |U + □₀|`. -/
theorem exists_layerWeight_le_two_mul [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ 2 * ρ →
      ρ⁻¹ * ε ^ d * ((latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε).card : ℝ) ≤ K := by
  obtain ⟨r₀, C₁, hr₀, hC₁, hsmall⟩ := latticeCount_cubeThickening_boundaryLayer_le hU hUb
  set W := (volume (cubeThickening U 1)).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨3 * C₁ + 3 * W / r₀ + 1, by positivity, fun ρ ε hε hε2 hερ => ?_⟩
  have hρ : 0 < ρ := by linarith
  set V := cubeThickening (boundaryLayer U ρ) ε
  have hfin := finite_latticePoints_layer hUb ρ hε hε2
  set F := latticeFinset V ε
  have hFV : ∀ n ∈ F, ε • latticeShift n ∈ V := fun n hn => (mem_latticeFinset hfin).1 hn
  have hcard : ε ^ d * (F.card : ℝ) ≤ W :=
    latticeCount_finset_le_volume_real hUb hε hε2 F fun n hn =>
      mem_cubeThickening_of_boundaryLayer (hFV n hn)
  have h3W : 0 ≤ 3 * W / r₀ := by positivity
  rw [mul_assoc, inv_mul_le_iff₀ hρ]
  by_cases h : ρ + ε ≤ r₀
  · classical
    have hle : (F.card : ℝ≥0∞) ≤ ∑' _ : {n : LatticeIndex d // ε • latticeShift n ∈ V},
        (1 : ℝ≥0∞) := by
      have := ENNReal.sum_le_tsum (f := fun _ : {n : LatticeIndex d // ε • latticeShift n ∈ V} =>
        (1 : ℝ≥0∞)) (F.subtype _)
      simpa [Finset.card_subtype, Finset.filter_true_of_mem hFV] using this
    have hs := (mul_le_mul' le_rfl hle).trans (hsmall ρ ε hρ hε h)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (pow_nonneg hε.le d)] at hs
    have hs' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hs
    have h3 : C₁ * (ρ + ε) ≤ C₁ * (3 * ρ) := mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    nlinarith
  · have hr : r₀ ≤ 3 * ρ := by linarith [not_le.1 h]
    have : W ≤ ρ * (3 * W / r₀) := by
      rw [mul_div_assoc', le_div_iff₀ hr₀]
      nlinarith
    nlinarith

/-- **The normalized count of the layer of width `ρ ≥ ε`**:
`ρ⁻¹ ε^d #{z ∈ εℤ^d ∩ (L_ρ + ε □₀)} ≤ K` with `K` independent of `ρ ≥ ε` and `ε ∈ (0, 1/2]`: the
case `ε ≤ ρ` of `exists_layerWeight_le_two_mul`. -/
theorem exists_layerWeight_le [NeZero d] {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ ρ →
      ρ⁻¹ * ε ^ d * ((latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε).card : ℝ) ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_layerWeight_le_two_mul hU hUb
  exact ⟨K, hK, fun ρ ε hε hε2 hερ => h ρ ε hε hε2 (by linarith)⟩

/-! ## Lemma A.4 for the layer sums -/

/-- **The explicit layer majorant**:
`∑_k (ρ⁻¹ ε^d ∑_{z = εn ∈ εℤ^d ∩ (L_ρ + ε □₀)} B_k(n)^q)^{1/q}`, for per-cube bounds `B_k(n)`. -/
def layerMajorant {Ω : Type*} (U : Set (Vec d)) (ρ ε q : ℝ)
    (B : Fin d → LatticeIndex d → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k, (ρ⁻¹ * ε ^ d *
    ∑ n ∈ latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε, B k n ω ^ q) ^ (1 / q)

/-- The layer norm of width `ρ` of per-cube quantities `A(εn) ≤ B(n)` is at most
`(ρ⁻¹ ε^d ∑_n B(n)^q)^{1/q}`, `q = 2p/(p-2)`. -/
theorem layerLatticeNorm_le_ofReal {U : Set (Vec d)} {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    {p : ℝ≥0∞} (hp : 2 < p)
    (hfin : {n : LatticeIndex d | ε • latticeShift n ∈ cubeThickening (boundaryLayer U ρ) ε}.Finite)
    {A : Vec d → ℝ≥0∞} {B : LatticeIndex d → ℝ} (hB0 : ∀ n, 0 ≤ B n)
    (hAB : ∀ n, ε • latticeShift n ∈ cubeThickening (boundaryLayer U ρ) ε →
      A (ε • latticeShift n) ≤ ENNReal.ofReal (B n)) :
    layerLatticeNorm U ρ ε p A ≤ ENNReal.ofReal ((ρ⁻¹ * ε ^ d *
      ∑ n ∈ latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε, B n ^ dualExponent p) ^
        (1 / dualExponent p)) := by
  have hq := dualExponent_pos hp
  rw [layerLatticeNorm]
  refine (mul_le_mul' le_rfl
    (latticeLqNorm_le_ofReal_latticeFinset hε hq hfin hB0 hAB)).trans (le_of_eq ?_)
  have hS : 0 ≤ ε ^ d * ∑ n ∈ latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε,
      B n ^ dualExponent p :=
    mul_nonneg (pow_nonneg hε.le _) (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (hB0 n) _)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), mul_assoc,
    Real.mul_rpow (inv_nonneg.2 hρ.le) hS, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]

/-- **Lemma A.4 for the layer sums**, linear in the per-cube scale: there is `K` such that for
every probability space, every `ρ ≥ ε / 2`, `ε ∈ (0, 1/2]` and `θ > 0`, if the per-cube bounds
are nonnegative and `O_s(θ)` at the lattice points of the layer, `s ≥ 1`, then the layer majorant
is `O_s(K θ)`. -/
theorem exists_osBound_layerMajorant_linear [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {s q : ℝ} (hs : 1 ≤ s)
    (hq : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω),
      IsProbabilityMeasure P → ∀ ρ ε θ : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ 2 * ρ → 0 < θ →
      ∀ B : Fin d → LatticeIndex d → Ω → ℝ, (∀ k n ω, 0 ≤ B k n ω) →
        (∀ k, ∀ n ∈ latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε,
          OsBound P (B k n) s θ) →
        OsBound P (layerMajorant U ρ ε q B) s (K * θ) := by
  obtain ⟨K, hK, hW⟩ := exists_layerWeight_le_two_mul hU hUb
  have hκ : 0 < lemmaA4Const (s / q) :=
    one_pos.trans_le (one_le_lemmaA4Const (div_pos (by linarith) hq))
  refine ⟨∑ _k : Fin d, (lemmaA4Const (s / q) * K) ^ (1 / q),
    Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty,
    fun P _ ρ ε θ hε hε2 hερ hθ B hB0 hB => ?_⟩
  have hρ : 0 < ρ := by linarith
  rw [Finset.sum_mul]
  exact osBound_finset_sum Finset.univ Finset.univ_nonempty hs fun k _ =>
    osBound_weighted_lq_finset_sum _ (by linarith) hθ hq (by positivity) hK
      (hW ρ ε hε hε2 hερ) (hB0 k) (hB k)

/-- **Lemma A.4 for the layer sums, one constant for every probability space**: if the per-cube
bounds are nonnegative and `O_s(θ)`, `s ≥ 1`, then the layer majorant is `O_s(C')` with `C'`
independent of the probability space, of `ρ ≥ ε`, `ε ∈ (0, 1/2]` and of the bounds. -/
theorem exists_osBound_layerMajorant_uniform [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {s θ q : ℝ} (hs : 1 ≤ s)
    (hθ : 0 < θ) (hq : 0 < q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω),
      IsProbabilityMeasure P → ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ ρ →
      ∀ B : Fin d → LatticeIndex d → Ω → ℝ, (∀ k n ω, 0 ≤ B k n ω) →
        (∀ k n, OsBound P (B k n) s θ) → OsBound P (layerMajorant U ρ ε q B) s C' :=
  (exists_osBound_layerMajorant_linear hU hUb hs hq).elim fun K hK => ⟨K * θ, mul_pos hK.1 hθ,
    fun P hP ρ ε hε hε2 hερ B hB0 hB => hK.2 P hP ρ ε θ hε hε2 (by linarith) hθ B hB0
      fun k n _ => hB k n⟩

/-- **Lemma A.4 for the layer sums**: if the per-cube bounds are nonnegative and `O_s(θ)`,
`s ≥ 1`, then the layer majorant is `O_s(C')` with `C'` independent of `ρ ≥ ε`, `ε ∈ (0, 1/2]` and
of the bounds. -/
theorem exists_osBound_layerMajorant [NeZero d] {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s θ q : ℝ} (hs : 1 ≤ s) (hθ : 0 < θ) (hq : 0 < q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ ρ →
      ∀ B : Fin d → LatticeIndex d → Ω → ℝ, (∀ k n ω, 0 ≤ B k n ω) →
        (∀ k n, OsBound P (B k n) s θ) → OsBound P (layerMajorant U ρ ε q B) s C' :=
  (exists_osBound_layerMajorant_uniform hU hUb hs hθ hq).imp fun _ h => ⟨h.1, h.2 P inferInstance⟩

/-! ## The layer norms of the corrector gradients -/

/-- `R(ε) = ε` for `d ≥ 3`. -/
theorem boundaryLayerWidth_eq_of_three_le (hd : 3 ≤ d) (ε : ℝ) : boundaryLayerWidth d ε = ε := by
  simp [boundaryLayerWidth, show d ≠ 2 by omega]

/-! ## The layer norms of a stationary gradient field -/

section GradField

variable {Λ : ℝ}

/-- The per-cube bound of `‖G_k(·/ε)‖_{L̲²(εn + 2ε □₀)}` for a gradient field `G`: the sum of the
unit-cell norms `‖G_k‖_{L²(n + m + □₀)}`, `m ∈ {-1, 0, 1}^d`. For
`R : StationaryCorrectorFields P δ C`, `R.gradCubeBound = gradFieldCubeBound R.Dφ` by `rfl`. -/
def gradFieldCubeBound (G : Fin d → CoefficientField d Λ → Vec d → Vec d) (k : Fin d)
    (n : LatticeIndex d) (a : CoefficientField d Λ) : ℝ :=
  ∑ m ∈ neighbourOffsets d, Real.sqrt (∫ x in latticeCell 1 (n + m), euclideanSq (G k a x))

theorem gradFieldCubeBound_nonneg (G : Fin d → CoefficientField d Λ → Vec d → Vec d)
    (k : Fin d) (n : LatticeIndex d) (a : CoefficientField d Λ) :
    0 ≤ gradFieldCubeBound G k n a :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- (3.87) on the cube for a stationary gradient field with the unit-cell bound `O_{2+δ}(C)`:
`gradFieldCubeBound ≤ O_{2+δ}(3^d C)` (stationarity and Lemma A.4 over the `3^d` cells). -/
theorem osBound_gradFieldCubeBound {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {δ C : ℝ} (hδ : 0 < δ) {G : Fin d → CoefficientField d Λ → Vec d → Vec d}
    (hG : ∀ k, IsStationaryRandomField P (G k))
    (hGC : ∀ k, OsBound P (fun a => Real.sqrt (∫ x in unitCell d, euclideanSq (G k a x)))
      (2 + δ) C)
    (k : Fin d) (n : LatticeIndex d) :
    OsBound P (gradFieldCubeBound G k n) (2 + δ) (3 ^ d * C) := by
  have h := osBound_finset_sum (neighbourOffsets d) ⟨0, by simp [neighbourOffsets]⟩
    (by linarith) fun m _ =>
      (hG k).osBound_sqrt_latticeCell hP continuous_euclideanSq.measurable (hGC k) (n + m)
  rw [Finset.sum_const, card_neighbourOffsets, nsmul_eq_mul] at h
  exact_mod_cast h

/-- The cube norm of `G_k(·/ε)` is at most `gradFieldCubeBound` when `|G_k|²` is integrable on
the unit cells. -/
theorem cubeMeanL2_gradField_le {P : Measure (CoefficientField d Λ)}
    {G : Fin d → CoefficientField d Λ → Vec d → Vec d} {k : Fin d}
    (hG : IsStationaryRandomField P (G k)) {a : CoefficientField d Λ}
    (hi : ∀ z, IntegrableOn (fun x => euclideanSq (G k a x)) (latticeCell 1 z))
    {ε : ℝ} (hε : 0 < ε) (n : LatticeIndex d) :
    cubeMeanL2 ε (fun x => euclideanNorm (G k a (ε⁻¹ • x))) (ε • latticeShift n) ≤
      ENNReal.ofReal (gradFieldCubeBound G k n a) := by
  have hm : Measurable fun x => euclideanNorm (G k a x) :=
    continuous_euclideanNorm_of_vec.measurable.comp (hG.1.comp measurable_prodMk_left)
  have h := cubeMeanL2_comp_inv_smul_le_ofReal hε hm n fun m _ => by
    simpa only [sq_euclideanNorm] using hi (n + m)
  simpa only [sq_euclideanNorm, gradFieldCubeBound] using h

/-- **The layer norms of `G_k(·/ε)`** for a stationary gradient field `G`, almost surely for all
`p`, `ε`, `ρ` at once: for every corrector data `D` whose gradients are the linear combinations
of the `G_k`, `layerCorrectorGradX U ρ ε p D.Dφ ≤ layerMajorant U ρ ε q (gradFieldCubeBound G)`. -/
theorem ae_layerCorrectorGradX_le_gradField {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {G : Fin d → CoefficientField d Λ → Vec d → Vec d}
    (hG : ∀ k, IsStationaryRandomField P (G k))
    (hGi : ∀ k, ∀ᵐ a ∂P, IntegrableOn (fun x => euclideanSq (G k a x)) (unitCell d))
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.Dφ e x = ∑ k, e k • G k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < ρ →
        layerCorrectorGradX U ρ ε p D.Dφ ≤
          ENNReal.ofReal (layerMajorant U ρ ε (dualExponent p) (gradFieldCubeBound G) a) := by
  have hcell : ∀ᵐ a ∂P, ∀ k : Fin d, ∀ z : LatticeIndex d,
      IntegrableOn (fun x => euclideanSq (G k a x)) (latticeCell 1 z) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun z =>
      (hG k).ae_integrableOn_latticeCell hP (g := euclideanSq) (hGi k) z
  filter_upwards [hcell] with a ha D hD p hp ρ ε hε hε2 hρ
  rw [layerCorrectorGradX, layerMajorant, ENNReal.ofReal_sum_of_nonneg fun k _ =>
    Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
      Real.rpow_nonneg (gradFieldCubeBound_nonneg G k n a) _)) _]
  refine Finset.sum_le_sum fun k _ => ?_
  have hDk : ∀ x, D.Dφ (unitVector k) x = G k a x := fun x => by
    rw [hD]
    exact sum_unitVector_smul_eq k _
  simp_rw [hDk]
  exact layerLatticeNorm_le_ofReal hρ hε hp (finite_latticePoints_layer hUb ρ hε hε2)
    (fun n => gradFieldCubeBound_nonneg G k n a) fun n _ =>
      cubeMeanL2_gradField_le (hG k) (ha k) hε n

/-- **The layer norms of a stationary gradient field are `O_{2+δ}(K)`**, `d ≥ 2`: for every
`p > 2` there is `K`, chosen before the law, with
`layerMajorant U ρ ε q (gradFieldCubeBound G) ≤ O_{2+δ}(K)` for every `ε ∈ (0, 1/2]` and
`ρ ≥ R(ε)` (`ε ≤ 2R(ε)`, `le_two_mul_boundaryLayerWidth`). -/
theorem exists_osBound_layerGradFieldMajorant (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 < C) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ G : Fin d → CoefficientField d Λ → Vec d → Vec d,
      (∀ k, IsStationaryRandomField P (G k)) →
      (∀ k, OsBound P (fun a => Real.sqrt (∫ x in unitCell d, euclideanSq (G k a x)))
        (2 + δ) C) →
      ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
        OsBound P (layerMajorant U ρ ε (dualExponent p) (gradFieldCubeBound G)) (2 + δ) K := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, h⟩ := exists_osBound_layerMajorant_linear hU hUb (s := 2 + δ) (by linarith)
    (dualExponent_pos hp)
  refine ⟨K * (3 ^ d * C), by positivity, fun P hP G hG hGC ε ρ hε hε2 hρ => ?_⟩
  have hR := le_two_mul_boundaryLayerWidth (d := d) hε hε2
  exact h P hP.1 ρ ε (3 ^ d * C) hε hε2 (by linarith) (by positivity) (gradFieldCubeBound G)
    (gradFieldCubeBound_nonneg G) fun k n _ => osBound_gradFieldCubeBound hP hδ hG hGC k n

end GradField

namespace StationaryCorrectorFields

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {δ C : ℝ}

/-- The per-cube bound of `‖(∇φ_{e_k})(·/ε)‖_{L̲²(εn + 2ε □₀)}`: the sum of the unit-cell norms
`‖∇φ_{e_k}‖_{L²(n + m + □₀)}`, `m ∈ {-1, 0, 1}^d`. -/
def gradCubeBound (R : StationaryCorrectorFields P δ C) (k : Fin d) (n : LatticeIndex d)
    (a : CoefficientField d Λ) : ℝ :=
  ∑ m ∈ neighbourOffsets d, Real.sqrt (∫ x in latticeCell 1 (n + m), euclideanSq (R.Dφ k a x))

theorem gradCubeBound_nonneg (R : StationaryCorrectorFields P δ C) (k : Fin d)
    (n : LatticeIndex d) (a : CoefficientField d Λ) : 0 ≤ R.gradCubeBound k n a :=
  gradFieldCubeBound_nonneg R.Dφ k n a

/-- (3.87) on the cube: `gradCubeBound ≤ O_{2+δ}(3^d C)` (Lemma A.4 over the `3^d` cells). -/
theorem osBound_gradCubeBound (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (hδ : 0 < δ) (k : Fin d) (n : LatticeIndex d) :
    OsBound P (R.gradCubeBound k n) (2 + δ) (3 ^ d * C) :=
  osBound_gradFieldCubeBound hP hδ R.stationary_Dφ R.osBound_Dφ k n

/-- The cube norm of `(∇φ_{e_k})(·/ε)` is at most `gradCubeBound` when `∇φ_{e_k}` is square
integrable on the unit cells. -/
theorem cubeMeanL2_grad_le (R : StationaryCorrectorFields P δ C) {a : CoefficientField d Λ}
    {k : Fin d} (hi : ∀ z, IntegrableOn (fun x => euclideanSq (R.Dφ k a x)) (latticeCell 1 z))
    {ε : ℝ} (hε : 0 < ε) (n : LatticeIndex d) :
    cubeMeanL2 ε (fun x => euclideanNorm (R.Dφ k a (ε⁻¹ • x))) (ε • latticeShift n) ≤
      ENNReal.ofReal (R.gradCubeBound k n a) :=
  cubeMeanL2_gradField_le (R.stationary_Dφ k) hi hε n

/-- **The layer norms of `(∇φ_{e_k})(·/ε)`**, almost surely for all `p`, `ε`, `ρ` at once: for every
corrector data `D` whose gradients are the linear combinations of `R.Dφ`,
`layerCorrectorGradX U ρ ε p D.Dφ ≤ layerMajorant U ρ ε q R.gradCubeBound`. -/
theorem ae_layerCorrectorGradX_le (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.Dφ e x = ∑ k, e k • R.Dφ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < ρ →
        layerCorrectorGradX U ρ ε p D.Dφ ≤
          ENNReal.ofReal (layerMajorant U ρ ε (dualExponent p) R.gradCubeBound a) :=
  ae_layerCorrectorGradX_le_gradField hP R.stationary_Dφ R.integrableOn_Dφ hUb

/-- **The layer norms of `(∇φ_{e_k})(·/ε)` are `O_{2+δ}(C')`**, `d ≥ 3`, with `C'` chosen before
the law: for every `p > 2` there is `C'` with
`layerMajorant U ρ ε q R.gradCubeBound ≤ O_{2+δ}(C')` for every law, every stationary correctors
`R` with constants `δ, C`, every `ε ∈ (0, 1/2]` and `ρ ≥ R(ε)`. -/
theorem exists_osBound_layerGradMajorant_uniform (hδ : 0 < δ) (hC : 0 < C) (hd : 3 ≤ d)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞}
    (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (P : Measure (CoefficientField d Λ))
      (R : StationaryCorrectorFields P δ C), LawHypotheses P →
      ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
        OsBound P (layerMajorant U ρ ε (dualExponent p) R.gradCubeBound) (2 + δ) C' :=
  (exists_osBound_layerGradFieldMajorant (Λ := Λ) (by omega) hU hUb hδ hC hp).imp
    fun _ h => ⟨h.1, fun P R hP => h.2 P hP R.Dφ R.stationary_Dφ R.osBound_Dφ⟩

/-- **The layer norms of `(∇φ_{e_k})(·/ε)` are `O_{2+δ}(C')`**, `d ≥ 3`: for every `p > 2` there
is `C'` with `layerMajorant U ρ ε q R.gradCubeBound ≤ O_{2+δ}(C')` for every `ε ∈ (0, 1/2]` and
`ρ ≥ R(ε)`. -/
theorem exists_osBound_layerGradMajorant (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hδ : 0 < δ) (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      OsBound P (layerMajorant U ρ ε (dualExponent p) R.gradCubeBound) (2 + δ) C' :=
  (exists_osBound_layerGradMajorant_uniform hδ (R.osBound_φ ⟨0, by omega⟩).scale_pos hd hU hUb
    hp).imp fun _ h => ⟨h.1, h.2 P R hP⟩

/-- **`X²_ε` of (6.46)**, almost surely for all `p`, `ε` at once, `d ≥ 3`:
`X²_ε ≤ 3^{1/q} layerMajorant U (3R(ε)) ε q R.gradCubeBound`. -/
theorem ae_boundaryLayerCorrectorGradX_le (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hd : 3 ≤ d) {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.Dφ e x = ∑ k, e k • R.Dφ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (3 ^ (1 / dualExponent p) *
          layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p) R.gradCubeBound a) := by
  filter_upwards [R.ae_layerCorrectorGradX_le hP hUb] with a ha D hD p hp ε hε hε2
  have hR : 0 < boundaryLayerWidth d ε := by rw [boundaryLayerWidth_eq_of_three_le hd]; exact hε
  rw [boundaryLayerCorrectorGradX_eq U hR, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ha D hD p hp _ ε hε hε2 (by positivity))

/-- **`X²_ε ≤ O_{2+δ}(C)`**, (6.47), `d ≥ 3`: the majorant of
`ae_boundaryLayerCorrectorGradX_le` is `O_{2+δ}(C')` for every `ε ∈ (0, 1/2]`. -/
theorem exists_osBound_boundaryLayerGradMajorant (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hδ : 0 < δ) (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (fun a => 3 ^ (1 / dualExponent p) *
        layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p) R.gradCubeBound a)
        (2 + δ) C' := by
  obtain ⟨C', hC', h⟩ := R.exists_osBound_layerGradMajorant hP hδ hd hU hUb hp
  refine ⟨3 ^ (1 / dualExponent p) * C', by positivity, fun ε hε hε2 => ?_⟩
  have hR : 0 < boundaryLayerWidth d ε := by rw [boundaryLayerWidth_eq_of_three_le hd]; exact hε
  exact (h ε _ hε hε2 (by linarith)).const_mul (by positivity)

end StationaryCorrectorFields

/-! ## Sums over the slopes of layer norms -/

/-- `∑_k` of the layer norms of width `ρ` of per-cube quantities `A_k(εn) ≤ B_k(n)` is at most the
layer majorant. -/
theorem sum_layerLatticeNorm_le_layerMajorant {Ω : Type*} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {p : ℝ≥0∞} (hp : 2 < p) {A : Fin d → Vec d → ℝ≥0∞} {B : Fin d → LatticeIndex d → Ω → ℝ}
    {ω : Ω} (hB0 : ∀ k n, 0 ≤ B k n ω)
    (hAB : ∀ k n, A k (ε • latticeShift n) ≤ ENNReal.ofReal (B k n ω)) :
    ∑ k, layerLatticeNorm U ρ ε p (A k) ≤
      ENNReal.ofReal (layerMajorant U ρ ε (dualExponent p) B ω) := by
  rw [layerMajorant, ENNReal.ofReal_sum_of_nonneg fun k _ =>
    Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
      Real.rpow_nonneg (hB0 k n) _)) _]
  exact Finset.sum_le_sum fun k _ => layerLatticeNorm_le_ofReal hρ hε hp
    (finite_latticePoints_layer hUb ρ hε hε2) (fun n => hB0 k n) fun n _ => hAB k n

private theorem measurable_entry_rlb {α : Type*} [MeasurableSpace α] {M : α → Mat d}
    (hM : Measurable M) (i j : Fin d) : Measurable fun x => M x i j := by
  have hcont : Continuous (fun N : Mat d => N i j) := by
    change Continuous (fun N : Fin d → Fin d → ℝ => N i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact hcont.measurable.comp hM

private theorem measurable_frobeniusSq_rlb {α : Type*} [MeasurableSpace α] {M : α → Mat d}
    (hM : Measurable M) : Measurable fun x => frobeniusSq (M x) := by
  unfold frobeniusSq
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_entry_rlb hM i j).mul (measurable_entry_rlb hM i j)

/-! ## The layer norms of the rescaled correctors, `X¹_ε` -/

namespace StationaryCorrectorFields

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {δ C : ℝ}

/-- The unit-cell norms `‖φ_{e_k}‖_{L²(m + □₀)}`. -/
def corrCellNorm (R : StationaryCorrectorFields P δ C) (k : Fin d) (a : CoefficientField d Λ)
    (m : LatticeIndex d) : ℝ :=
  Real.sqrt (∫ x in latticeCell 1 m, R.φ k a x ^ 2)

/-- The per-cube bound of `‖φ^ε_{e_k}‖_{L̲²(εn + 2ε □₀)}`: the `3^d` cell norms of `φ_{e_k}` and
the heat term of `(φ_{e_k} ∗ Φ_{1/ε})(0)` (`cubeCellTerm`). -/
def corrCubeBound (R : StationaryCorrectorFields P δ C) (ε : ℝ) (k : Fin d) (n : LatticeIndex d)
    (a : CoefficientField d Λ) : ℝ :=
  cubeCellTerm (R.corrCellNorm k a) ε n

theorem corrCubeBound_nonneg (R : StationaryCorrectorFields P δ C) (ε : ℝ) (k : Fin d)
    (n : LatticeIndex d) (a : CoefficientField d Λ) : 0 ≤ R.corrCubeBound ε k n a :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (heatCellTerm_nonneg (fun _ => Real.sqrt_nonneg _) ε)

/-- (4.5) on the cube, with the heat term: `corrCubeBound ≤ O_{2+δ}(C_d C)` (Lemma A.4). -/
theorem osBound_corrCubeBound (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) (k : Fin d) (n : LatticeIndex d) :
    OsBound P (R.corrCubeBound ε k n) (2 + δ) (cubeCellScale d (2 + δ) C) := by
  have : IsProbabilityMeasure P := hP.1
  exact osBound_cubeCellTerm (c := fun m a => R.corrCellNorm k a m) (by linarith)
    (fun _ _ => Real.sqrt_nonneg _) (fun m => R.osBound_φ_latticeCell hP k m) hε n

/-- The cube norm of `φ^ε_{e_k}` is at most `corrCubeBound` when `φ_{e_k}` is square integrable on
the unit cells and the heat terms are integrable. -/
theorem cubeMeanL2_corr_le (R : StationaryCorrectorFields P δ C) {a : CoefficientField d Λ}
    {k : Fin d} (hi : ∀ z, IntegrableOn (fun x => R.φ k a x ^ 2) (latticeCell 1 z))
    (hh : ∀ r : ℝ, 0 < r → ∀ w : ℝ,
      Integrable fun y => w * heatKernel 0 r y * R.corrCellNorm k a (cellIndex 1 y))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : LatticeIndex d) :
    cubeMeanL2 ε (rescaledCorrector ε (R.φ k a)) (ε • latticeShift n) ≤
      ENNReal.ofReal (R.corrCubeBound ε k n a) := by
  have hm : Measurable (R.φ k a) := (R.stationary_φ k).1.comp measurable_prodMk_left
  have h := cubeMeanL2_rescaledCorrector_le hε hε1 hm (Finset.univ : Finset Unit)
    (G := fun _ => R.φ k a) (fun _ => hm) (fun y => by simp)
    (c := fun _ => R.corrCellNorm k a) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ m => eLpNorm_two_eq_sqrt_integral
      ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hi m)))
    (fun _ => hh _ (by positivity) _) n
  simpa [corrCubeBound] using h

/-- Almost surely the heat terms of the cell norms of `φ_{e_k}` are integrable at every scale. -/
theorem ae_integrable_corrHeatCell (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : Fin d, ∀ r : ℝ, 0 < r → ∀ w : ℝ,
      Integrable fun y => w * heatKernel 0 r y * R.corrCellNorm k a (cellIndex 1 y) := by
  have : IsProbabilityMeasure P := hP.1
  exact ae_all_iff.2 fun k => ae_integrable_heatCell (c := fun m a => R.corrCellNorm k a m)
    (fun _ _ => Real.sqrt_nonneg _) fun m => R.osBound_φ_latticeCell hP k m

/-- **The layer norms of `φ^ε_{e_k}`**, almost surely for all `p`, `ε`, `ρ` at once: for every
corrector data `D` whose correctors are the linear combinations of `R.φ`,
`layerCorrectorX U ρ ε p D.φ ≤ layerMajorant U ρ ε q (R.corrCubeBound ε)`. -/
theorem ae_layerCorrectorX_le (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.φ e x = ∑ k, e k * R.φ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < ρ →
        layerCorrectorX U ρ ε p D.φ ≤
          ENNReal.ofReal (layerMajorant U ρ ε (dualExponent p) (R.corrCubeBound ε) a) := by
  filter_upwards [R.ae_integrableOn_φ_latticeCell hP, R.ae_integrable_corrHeatCell hP]
    with a ha hha D hD p hp ρ ε hε hε2 hρ
  have hDk : ∀ k, D.φ (unitVector k) = R.φ k a := fun k => funext fun x => by
    rw [hD]
    exact sum_unitVector_mul_eq k _
  rw [layerCorrectorX]
  simp_rw [hDk]
  exact sum_layerLatticeNorm_le_layerMajorant hUb hρ hε hε2 hp
    (fun k n => R.corrCubeBound_nonneg ε k n a)
    fun k n => R.cubeMeanL2_corr_le (ha k) (hha k) hε (by linarith) n

/-- **The layer norms of `φ^ε_{e_k}` are `O_{2+δ}(C')`**, `d ≥ 3`, with `C'` chosen before the
law: for every law, every stationary correctors `R` with constants `δ, C`, every `ε ∈ (0, 1/2]`
and `ρ ≥ R(ε)`. -/
theorem exists_osBound_layerCorrMajorant_uniform (hδ : 0 < δ) (hC : 0 < C) (hd : 3 ≤ d)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞}
    (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (P : Measure (CoefficientField d Λ))
      (R : StationaryCorrectorFields P δ C), LawHypotheses P →
      ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
        OsBound P (layerMajorant U ρ ε (dualExponent p) (R.corrCubeBound ε)) (2 + δ) C' := by
  have : NeZero d := ⟨by omega⟩
  have hκ : 0 < lemmaA4Const (2 + δ) := one_pos.trans_le (one_le_lemmaA4Const (by linarith))
  have hθ : 0 < cubeCellScale d (2 + δ) C :=
    mul_pos (add_pos (pow_pos (by norm_num) d) (mul_pos hκ heatCellWeight_pos)) hC
  obtain ⟨C', hC', h⟩ := exists_osBound_layerMajorant_uniform hU hUb (s := 2 + δ) (by linarith)
    hθ (dualExponent_pos hp)
  refine ⟨C', hC', fun P R hP ε ρ hε hε2 hρ => h P hP.1 ρ ε hε hε2 ?_ _
    (R.corrCubeBound_nonneg ε) fun k n => R.osBound_corrCubeBound hP hδ hε k n⟩
  rwa [boundaryLayerWidth_eq_of_three_le hd] at hρ

/-- **The layer norms of `φ^ε_{e_k}` are `O_{2+δ}(C')`**, `d ≥ 3`, for every `ε ∈ (0, 1/2]` and
`ρ ≥ R(ε)`. -/
theorem exists_osBound_layerCorrMajorant (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hδ : 0 < δ) (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      OsBound P (layerMajorant U ρ ε (dualExponent p) (R.corrCubeBound ε)) (2 + δ) C' :=
  (exists_osBound_layerCorrMajorant_uniform hδ (R.osBound_φ ⟨0, by omega⟩).scale_pos hd hU hUb
    hp).imp fun _ h => ⟨h.1, h.2 P R hP⟩

/-- **`X¹_ε` of (6.46)**, almost surely for all `p`, `ε` at once, `d ≥ 3`:
`X¹_ε ≤ 3^{1/q} layerMajorant U (3R(ε)) ε q (R.corrCubeBound ε)`. -/
theorem ae_boundaryLayerCorrectorX_le (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hd : 3 ≤ d) {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.φ e x = ∑ k, e k * R.φ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (3 ^ (1 / dualExponent p) *
          layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p)
            (R.corrCubeBound ε) a) := by
  filter_upwards [R.ae_layerCorrectorX_le hP hUb] with a ha D hD p hp ε hε hε2
  have hR : 0 < boundaryLayerWidth d ε := by rw [boundaryLayerWidth_eq_of_three_le hd]; exact hε
  rw [boundaryLayerCorrectorX_eq U hR, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ha D hD p hp _ ε hε hε2 (by positivity))

/-- **`X¹_ε ≤ O_{2+δ}(C)`**, (6.47), `d ≥ 3`. -/
theorem exists_osBound_boundaryLayerCorrMajorant (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hδ : 0 < δ) (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (fun a => 3 ^ (1 / dualExponent p) *
        layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p) (R.corrCubeBound ε) a)
        (2 + δ) C' := by
  obtain ⟨C', hC', h⟩ := R.exists_osBound_layerCorrMajorant hP hδ hd hU hUb hp
  refine ⟨3 ^ (1 / dualExponent p) * C', by positivity, fun ε hε hε2 => ?_⟩
  have hR : 0 < boundaryLayerWidth d ε := by rw [boundaryLayerWidth_eq_of_three_le hd]; exact hε
  exact (h ε _ hε hε2 (by linarith)).const_mul (by positivity)

/-! ## The layer norm of the flux correctors -/

/-- The unit-cell norms `‖S_{e_k}‖_{L²(m + □₀)}` (Frobenius norm). -/
def fluxCellNorm (R : StationaryCorrectorFields P δ C) (k : Fin d) (a : CoefficientField d Λ)
    (m : LatticeIndex d) : ℝ :=
  Real.sqrt (∫ x in latticeCell 1 m, frobeniusSq (R.S k a x))

/-- The per-cube bound of `∑_{i,j} ‖(S^ε_{e_k})_{ij}‖_{L̲²(εn + 2ε □₀)}`: for each entry, the `3^d`
cell norms of `S_{e_k}` and the heat term. -/
def fluxCubeBound (R : StationaryCorrectorFields P δ C) (ε : ℝ) (k : Fin d) (n : LatticeIndex d)
    (a : CoefficientField d Λ) : ℝ :=
  ∑ _i : Fin d, ∑ _j : Fin d, cubeCellTerm (R.fluxCellNorm k a) ε n

theorem fluxCubeBound_nonneg (R : StationaryCorrectorFields P δ C) (ε : ℝ) (k : Fin d)
    (n : LatticeIndex d) (a : CoefficientField d Λ) : 0 ≤ R.fluxCubeBound ε k n a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (heatCellTerm_nonneg (fun _ => Real.sqrt_nonneg _) ε)

/-- (6.14) on the cube, with the heat term: `fluxCubeBound ≤ O_{2+δ}(d² C_d C)` (Lemma A.4). -/
theorem osBound_fluxCubeBound [NeZero d] (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) (k : Fin d) (n : LatticeIndex d) :
    OsBound P (R.fluxCubeBound ε k n) (2 + δ)
      (∑ _i : Fin d, ∑ _j : Fin d, cubeCellScale d (2 + δ) C) := by
  have : IsProbabilityMeasure P := hP.1
  have h1 : OsBound P (fun a => cubeCellTerm (R.fluxCellNorm k a) ε n) (2 + δ)
      (cubeCellScale d (2 + δ) C) :=
    osBound_cubeCellTerm (c := fun m a => R.fluxCellNorm k a m) (by linarith)
      (fun _ _ => Real.sqrt_nonneg _) (fun m => R.osBound_S_latticeCell hP k m) hε n
  exact osBound_finset_sum _ Finset.univ_nonempty (by linarith) fun _ _ =>
    osBound_finset_sum _ Finset.univ_nonempty (by linarith) fun _ _ => h1

/-- The cube norm of `S^ε_{e_k}` (sum over the entries) is at most `fluxCubeBound` when `S_{e_k}`
is square integrable on the unit cells and the heat terms are integrable. -/
theorem cubeMeanL2Matrix_flux_le (R : StationaryCorrectorFields P δ C)
    {a : CoefficientField d Λ} {k : Fin d}
    (hi : ∀ z, IntegrableOn (fun x => frobeniusSq (R.S k a x)) (latticeCell 1 z))
    (hh : ∀ r : ℝ, 0 < r → ∀ w : ℝ,
      Integrable fun y => w * heatKernel 0 r y * R.fluxCellNorm k a (cellIndex 1 y))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : LatticeIndex d) :
    cubeMeanL2Matrix ε (rescaledFluxCorrector ε (R.S k a)) (ε • latticeShift n) ≤
      ENNReal.ofReal (R.fluxCubeBound ε k n a) := by
  have hm : Measurable (R.S k a) := (R.stationary_S k).1.comp measurable_prodMk_left
  have hG : Measurable fun y => Real.sqrt (frobeniusSq (R.S k a y)) :=
    Real.continuous_sqrt.measurable.comp (measurable_frobeniusSq_rlb hm)
  have hi' : ∀ m, IntegrableOn (fun x => Real.sqrt (frobeniusSq (R.S k a x)) ^ 2)
      (latticeCell 1 m) := fun m => by
    simpa only [Real.sq_sqrt (frobeniusSq_nonneg _)] using hi m
  have hentry : ∀ i j, cubeMeanL2 ε (fun x => rescaledFluxCorrector ε (R.S k a) x i j)
      (ε • latticeShift n) ≤ ENNReal.ofReal (cubeCellTerm (R.fluxCellNorm k a) ε n) := by
    intro i j
    have h := cubeMeanL2_rescaledCorrector_le hε hε1 (measurable_entry_rlb hm i j)
      (Finset.univ : Finset Unit) (G := fun _ y => Real.sqrt (frobeniusSq (R.S k a y)))
      (fun _ => hG) (fun y => by
        simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using
          Real.abs_le_sqrt (sq_entry_le_frobeniusSq (R.S k a y) i j))
      (c := fun _ => R.fluxCellNorm k a) (fun _ _ => Real.sqrt_nonneg _)
      (fun _ m => by
        rw [eLpNorm_two_eq_sqrt_integral
          ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).2 (hi' m))]
        simp only [Real.sq_sqrt (frobeniusSq_nonneg _), fluxCellNorm])
      (fun _ => hh _ (by positivity) _) n
    rw [show (fun x => rescaledFluxCorrector ε (R.S k a) x i j) =
        rescaledCorrector ε (fun y => R.S k a y i j) from
      funext fun x => by simp [rescaledFluxCorrector, rescaledCorrector]]
    simpa using h
  have hct : 0 ≤ cubeCellTerm (R.fluxCellNorm k a) ε n :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (heatCellTerm_nonneg (fun _ => Real.sqrt_nonneg _) ε)
  rw [cubeMeanL2Matrix, fluxCubeBound,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hct]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => hct]
  exact Finset.sum_le_sum fun j _ => hentry i j

/-- Almost surely the heat terms of the cell norms of `S_{e_k}` are integrable at every scale. -/
theorem ae_integrable_fluxHeatCell (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : Fin d, ∀ r : ℝ, 0 < r → ∀ w : ℝ,
      Integrable fun y => w * heatKernel 0 r y * R.fluxCellNorm k a (cellIndex 1 y) := by
  have : IsProbabilityMeasure P := hP.1
  exact ae_all_iff.2 fun k => ae_integrable_heatCell (c := fun m a => R.fluxCellNorm k a m)
    (fun _ _ => Real.sqrt_nonneg _) fun m => R.osBound_S_latticeCell hP k m

/-- **The layer norm of the flux correctors** (Neumann case), almost surely for all `p`, `ε` at
once, `d ≥ 3`: `boundaryLayerFluxX ≤ 3^{1/q} layerMajorant U (3R(ε)) ε q (R.fluxCubeBound ε)`. -/
theorem ae_boundaryLayerFluxX_le (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (hd : 3 ≤ d) {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.S e x = ∑ k, e k • R.S k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        boundaryLayerFluxX U ε p D.S ≤ ENNReal.ofReal (3 ^ (1 / dualExponent p) *
          layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p)
            (R.fluxCubeBound ε) a) := by
  filter_upwards [R.ae_integrableOn_S_latticeCell hP, R.ae_integrable_fluxHeatCell hP]
    with a ha hha D hD p hp ε hε hε2
  have hR : 0 < boundaryLayerWidth d ε := by rw [boundaryLayerWidth_eq_of_three_le hd]; exact hε
  have hDk : ∀ k, D.S (unitVector k) = R.S k a := fun k => funext fun x => by
    rw [hD]
    exact sum_unitVector_smul_eq k _
  rw [boundaryLayerFluxX]
  simp_rw [hDk, boundaryLayerLatticeNorm_eq_mul_layerLatticeNorm U hR p]
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (sum_layerLatticeNorm_le_layerMajorant hUb (by positivity) hε hε2 hp
    (fun k n => R.fluxCubeBound_nonneg ε k n a)
    fun k n => R.cubeMeanL2Matrix_flux_le (ha k) (hha k) hε (by linarith) n)

/-- **The flux layer norm is `O_{2+δ}(C)`**, `d ≥ 3`: the majorant of `ae_boundaryLayerFluxX_le`
is `O_{2+δ}(C')` for every `ε ∈ (0, 1/2]`. -/
theorem exists_osBound_boundaryLayerFluxMajorant (R : StationaryCorrectorFields P δ C)
    (hP : LawHypotheses P) (hδ : 0 < δ) (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (fun a => 3 ^ (1 / dualExponent p) *
        layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p) (R.fluxCubeBound ε) a)
        (2 + δ) C' := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure P := hP.1
  have hθ := (R.osBound_fluxCubeBound hP hδ one_half_pos 0 0).scale_pos
  obtain ⟨C', hC', h⟩ := exists_osBound_layerMajorant hU hUb (P := P) (s := 2 + δ)
    (by linarith) hθ (dualExponent_pos hp)
  refine ⟨3 ^ (1 / dualExponent p) * C', by positivity, fun ε hε hε2 => ?_⟩
  have hR : 0 < boundaryLayerWidth d ε := by rw [boundaryLayerWidth_eq_of_three_le hd]; exact hε
  have h3 : ε ≤ 3 * boundaryLayerWidth d ε := by
    rw [boundaryLayerWidth_eq_of_three_le hd]; linarith
  exact (h _ ε hε hε2 h3 _ (R.fluxCubeBound_nonneg ε) fun k n =>
    R.osBound_fluxCubeBound hP hδ hε k n).const_mul (by positivity)

end StationaryCorrectorFields

end QSH
