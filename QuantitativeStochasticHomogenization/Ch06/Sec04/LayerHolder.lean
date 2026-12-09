import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition

/-!
# Section 6.4: the term with `∇φ` in Step 2 of Proposition 6.18 (Jensen, Fubini, Hölder)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, Step 2 of the proof of Proposition 6.18, (6.68) as corrected
(erratum E-d): for `g = ∂_k u` and `f = |∇φ_{e_k}(·/ε)|` on an open set `L`,

* Jensen, `(ζ_ε ∗ g)² ≤ ζ_ε ∗ g²` (`ζ_ε ≥ 0`, `∫ ζ_ε = 1`; `enorm_mollifierConv_rpow_two_le`);
* Fubini, `∫_L f² (ζ_ε ∗ g²) = ∫ g² (ζ_ε ∗ (1_L f²))`;
* Hölder as printed, with `‖g‖²_{L^q}` and `‖ζ_ε ∗ (1_L f²)‖_{L^{q/(q-2)}}`
  (`lintegral_indicator_mul_le_holder`).

The norm `‖ζ_ε ∗ (1_L f²)‖_{L^{q/(q-2)}}` is then compared with the lattice norm of the statement
(the difference of form of `proposition_6_18_statement`): `ζ_ε ∗ (1_L f²)` lies below the cube
majorant `Σ_z 1_{z + 3ε □₀} C ‖f‖²_{L̲²(z + 2ε □₀)}`, `z ∈ εℤ^d ∩ (L + ε □₀)`
(`lintegral_scaledMollifier_mul_indicator_le`), at most `3^d` cubes of which contain a given point
(`lintegral_layerCubeMajorant_rpow_le`). The result (`exists_eLpNorm_mul_mollifierConv_le_holder`)
has the form of (6.33) of Lemma 6.9.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `ζ_ε` is continuous. -/
theorem continuous_scaledMollifier (ε : ℝ) : Continuous (scaledMollifier ε : Vec d → ℝ) := by
  show Continuous fun x : Vec d => (ε ^ d)⁻¹ * standardMollifier (ε⁻¹ • x)
  exact continuous_const.mul (contDiff_standardMollifier.continuous.comp (continuous_const_smul _))

/-- `∫_{z + 2ε □₀} |f|² ≤ (2ε)^d ‖f‖²_{L̲²(z + 2ε □₀)}` (an equality for measurable `f`). -/
theorem lintegral_cube_two_le {ε : ℝ} (hε : 0 < ε) (f : Vec d → ℝ) (z : Vec d) :
    ∫⁻ x in cube z (2 * ε), ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * ε) ^ d) * cubeMeanL2 ε f z ^ (2 : ℝ) := by
  have h := eLpNorm_cube_two_eq hε f z
  by_cases hm : AEStronglyMeasurable f (volume.restrict (cube z (2 * ε)))
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm] at h
    simp only [ENNReal.toReal_ofNat] at h
    refine le_of_eq ?_
    calc ∫⁻ x in cube z (2 * ε), ‖f x‖ₑ ^ (2 : ℝ)
        = ((∫⁻ x in cube z (2 * ε), ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]
          norm_num
      _ = (ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) * cubeMeanL2 ε f z) ^ (2 : ℝ) := by rw [h]
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
  · -- not measurable: the normalized norm is `∞`
    rw [eLpNorm_of_not_aestronglyMeasurable hm] at h
    have hA : cubeMeanL2 ε f z = ⊤ := by
      by_contra hA
      have h0 : ENNReal.ofReal ((2 * ε) ^ d) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top h0 hA h.symm
    have hpos : ENNReal.ofReal ((2 * ε) ^ d) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pow_pos (by linarith) d
    rw [hA, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hpos]
    exact le_top

/-! ## Jensen -/

/-- **Jensen's inequality for the mollifier** (`ζ_ε ≥ 0`, `∫ ζ_ε = 1`):
`|ζ_ε ∗ g|² ≤ ζ_ε ∗ |g|²`, by the Cauchy-Schwarz inequality for `ζ_ε^{1/2} · ζ_ε^{1/2} |g|`. -/
theorem enorm_mollifierConv_rpow_two_le {ε : ℝ} (hε : 0 < ε) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) (x : Vec d) :
    ‖mollifierConv ε g x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ‖g y‖ₑ ^ (2 : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k : Vec d → ℝ≥0∞, k = fun y => ENNReal.ofReal (scaledMollifier ε (x - y)) :=
    ⟨_, rfl⟩
  have hkm : Measurable k := by
    rw [hk]
    exact ENNReal.measurable_ofReal.comp ((continuous_scaledMollifier ε).measurable.comp
      (measurable_const.sub measurable_id))
  have hk1 : ∫⁻ y, k y = 1 := by
    rw [hk, ← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier_sub hε x)
      (Filter.Eventually.of_forall fun y => scaledMollifier_nonneg hε _),
      integral_scaledMollifier_sub hε x, ENNReal.ofReal_one]
  have hgm : AEMeasurable (fun y => ‖g y‖ₑ) volume := hg.enorm
  have ham : Measurable fun y => k y ^ (1 / 2 : ℝ) := hkm.pow_const _
  have hab : ∀ y, k y ^ (1 / 2 : ℝ) * (k y ^ (1 / 2 : ℝ) * ‖g y‖ₑ) = k y * ‖g y‖ₑ := fun y => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h1 : ‖mollifierConv ε g x‖ₑ ≤ ∫⁻ y, k y * ‖g y‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
    rw [hk, enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (scaledMollifier_nonneg hε _)]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    ham.aemeasurable (ham.aemeasurable.mul hgm)
  simp only [Pi.mul_apply, hab] at h2
  have h3 : ∫⁻ y, (k y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 1 := by
    rw [← hk1]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  have h4 : ∫⁻ y, (k y ^ (1 / 2 : ℝ) * ‖g y‖ₑ) ^ (2 : ℝ) = ∫⁻ y, k y * ‖g y‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun y => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  rw [h3, h4, ENNReal.one_rpow, one_mul] at h2
  have hfin : ∫⁻ y, k y * ‖g y‖ₑ ^ (2 : ℝ) =
      ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ‖g y‖ₑ ^ (2 : ℝ) := by
    subst hk
    rfl
  rw [← hfin]
  calc ‖mollifierConv ε g x‖ₑ ^ (2 : ℝ)
      ≤ ((∫⁻ y, k y * ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num)
    _ = _ := by
        rw [← ENNReal.rpow_mul]
        norm_num

/-! ## The cube majorant of `ζ_ε ∗ (1_L |f|²)` -/

/-- The cube majorant `Σ_z 1_{z + 3ε □₀}(y) c ‖f‖²_{L̲²(z + 2ε □₀)}`, the sum over
`z ∈ εℤ^d ∩ (L + ε □₀)`. -/
def layerCubeMajorant (L : Set (Vec d)) (ε c : ℝ) (f : Vec d → ℝ) (y : Vec d) : ℝ≥0∞ :=
  ∑' m : LatticePieceIndex d L ε, (cube (ε • latticeShift m.1) (3 * ε)).indicator
    (fun _ => ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) y

theorem measurable_layerCubeMajorant (L : Set (Vec d)) (ε c : ℝ) (f : Vec d → ℝ) :
    Measurable (layerCubeMajorant L ε c f) :=
  Measurable.tsum fun _ => measurable_const.indicator (measurableSet_cube_eq _ _)

/-- **The pointwise bound of `ζ_ε ∗ (1_L |f|²)`**: it vanishes outside `L + 3ε □₀` and lies
below the cube majorant with `c = (∫ ζ-profile)⁻¹ 2^d`. -/
theorem lintegral_scaledMollifier_mul_indicator_le {L : Set (Vec d)} (hL : IsOpen L) {ε : ℝ}
    (hε : 0 < ε) (f : Vec d → ℝ) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (scaledMollifier ε (x - y)) *
        L.indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x ≤
      (cubeThickening L (3 * ε)).indicator (layerCubeMajorant L ε
        ((∫ y : Vec d, standardMollifierProfile y)⁻¹ * 2 ^ d) f) y := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ inv_pos.2 integral_standardMollifierProfile_pos
  rw [← hκ]
  have hLm : MeasurableSet L := hL.measurableSet
  -- the kernel lies below `κ ε^{-d} 1_{B_ε(y)}`
  have hb : ∫⁻ x, ENNReal.ofReal (scaledMollifier ε (x - y)) *
        L.indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x ≤
      ENNReal.ofReal (κ * (ε ^ d)⁻¹) *
        ∫⁻ x in L, (ball y ε).indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x := by
    calc _ ≤ ∫⁻ x, (ball y ε).indicator (fun x => ENNReal.ofReal (κ * (ε ^ d)⁻¹) *
            L.indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball y ε
          · rw [Set.indicator_of_mem hx]
            gcongr
            rw [hκ]
            exact scaledMollifier_le hε _
          · have hx' : ¬ euclideanNorm (x - y) < ε := hx
            rw [Set.indicator_of_notMem hx, scaledMollifier_sub_eq_zero_of_le hε ?_,
              ENNReal.ofReal_zero, zero_mul]
            rw [euclideanNorm_sub_comm]
            exact not_lt.1 hx'
      _ = ENNReal.ofReal (κ * (ε ^ d)⁻¹) *
            ∫⁻ x, (ball y ε).indicator (L.indicator fun x => ‖f x‖ₑ ^ (2 : ℝ)) x := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ ball y ε
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
      _ = _ := by
          rw [← lintegral_indicator hLm, Set.indicator_indicator, Set.indicator_indicator,
            Set.inter_comm]
  have hT : ∀ x ∈ L, x ∈ ball y ε → y ∈ cube x (3 * ε) := by
    intro x _ hxb i
    have h1 := abs_apply_le_euclideanNorm' (y - x) i
    rw [euclideanNorm_sub_comm] at h1
    have h2 : euclideanNorm (x - y) < ε := hxb
    rw [Pi.sub_apply] at h1
    show |y i - x i| < 3 * ε / 2
    linarith
  by_cases hy : y ∈ cubeThickening L (3 * ε)
  · rw [Set.indicator_of_mem hy]
    refine hb.trans ?_
    -- the cover of `L` by the cubes `z + ε □₀`
    have hcov := lintegral_le_tsum_lintegral_cubes hε L
      ((ball y ε).indicator fun x => ‖f x‖ₑ ^ (2 : ℝ))
    have hterm : ∀ m : LatticePieceIndex d L ε,
        ∫⁻ x in L ∩ cube (ε • latticeShift m.1) ε,
            (ball y ε).indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x ≤
          (cube (ε • latticeShift m.1) (3 * ε)).indicator
            (fun _ => ∫⁻ x in cube (ε • latticeShift m.1) (2 * ε), ‖f x‖ₑ ^ (2 : ℝ)) y := by
      intro m
      by_cases hym : y ∈ cube (ε • latticeShift m.1) (3 * ε)
      · rw [Set.indicator_of_mem hym]
        calc _ ≤ ∫⁻ x in L ∩ cube (ε • latticeShift m.1) ε, ‖f x‖ₑ ^ (2 : ℝ) :=
              lintegral_mono fun x => Set.indicator_le_self _ _ x
          _ ≤ _ := lintegral_mono_set (by
              intro x hx i
              have h1 : |x i - (ε • latticeShift m.1) i| < ε / 2 := hx.2 i
              show |x i - (ε • latticeShift m.1) i| < 2 * ε / 2
              linarith)
      · rw [Set.indicator_of_notMem hym]
        refine (setLIntegral_mono' (hLm.inter (measurableSet_cube_eq _ _))
          (g := fun _ => (0 : ℝ≥0∞)) fun x hx => ?_).trans_eq (by simp)
        rw [Set.indicator_of_notMem]
        intro hxb
        apply hym
        intro i
        have h1 : |x i - (ε • latticeShift m.1) i| < ε / 2 := hx.2 i
        have h2 := hT x hx.1 hxb i
        have h3 := abs_apply_le_euclideanNorm' (y - x) i
        rw [euclideanNorm_sub_comm] at h3
        have h4 : euclideanNorm (x - y) < ε := hxb
        rw [Pi.sub_apply] at h3
        have h5 := abs_sub_le (y i) (x i) ((ε • latticeShift m.1) i)
        show |y i - (ε • latticeShift m.1) i| < 3 * ε / 2
        linarith
    calc _ ≤ ENNReal.ofReal (κ * (ε ^ d)⁻¹) * ∑' m : LatticePieceIndex d L ε,
          (cube (ε • latticeShift m.1) (3 * ε)).indicator
            (fun _ => ∫⁻ x in cube (ε • latticeShift m.1) (2 * ε), ‖f x‖ₑ ^ (2 : ℝ)) y :=
          mul_le_mul' le_rfl (hcov.trans (ENNReal.tsum_le_tsum hterm))
      _ = ∑' m : LatticePieceIndex d L ε, ENNReal.ofReal (κ * (ε ^ d)⁻¹) *
          (cube (ε • latticeShift m.1) (3 * ε)).indicator
            (fun _ => ∫⁻ x in cube (ε • latticeShift m.1) (2 * ε), ‖f x‖ₑ ^ (2 : ℝ)) y :=
          ENNReal.tsum_mul_left.symm
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          by_cases hym : y ∈ cube (ε • latticeShift m.1) (3 * ε)
          · rw [Set.indicator_of_mem hym, Set.indicator_of_mem hym]
            refine (mul_le_mul' le_rfl (lintegral_cube_two_le hε f _)).trans (le_of_eq ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hκ0.le (inv_nonneg.2 (pow_nonneg hε.le d)))]
            congr 2
            have hεne : ε ≠ 0 := hε.ne'
            rw [mul_pow]
            field_simp
          · rw [Set.indicator_of_notMem hym, Set.indicator_of_notMem hym, mul_zero]
  · rw [Set.indicator_of_notMem hy]
    refine hb.trans (le_of_eq ?_)
    have h0 : ∫⁻ x in L, (ball y ε).indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x = 0 := by
      refine le_antisymm ((setLIntegral_mono' hLm (g := fun _ => (0 : ℝ≥0∞))
        fun x hx => ?_).trans_eq (by simp)) zero_le
      rw [Set.indicator_of_notMem]
      exact fun hxb => hy ⟨x, hx, hT x hx hxb⟩
    rw [h0, mul_zero]

/-- **The `L^t` norm of the majorant** (`t ≥ 1`): at most `3^d` of the cubes `z + 3ε □₀` contain
a given point, so `∫ (Σ_z 1_{z + 3ε □₀} w_z)^t ≤ 3^{d(t-1)} Σ_z w_z^t |z + 3ε □₀|`. -/
theorem lintegral_layerCubeMajorant_rpow_le {L : Set (Vec d)} {ε : ℝ} (hε : 0 < ε) (c : ℝ)
    (f : Vec d → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ y, layerCubeMajorant L ε c f y ^ t ≤
      ((3 : ℝ≥0∞) ^ d) ^ (t - 1) * ∑' m : LatticePieceIndex d L ε,
        (ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) ^ t *
          ENNReal.ofReal (3 * ε) ^ d := by
  have ht0 : 0 < t := by linarith
  have hpow : ∀ (S : Set (Vec d)) (w : ℝ≥0∞) (y : Vec d),
      (S.indicator (fun _ => w) y) ^ t = S.indicator (fun _ => w ^ t) y := by
    intro S w y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos ht0]
  have hpt : ∀ y, layerCubeMajorant L ε c f y ^ t ≤ ((3 : ℝ≥0∞) ^ d) ^ (t - 1) *
      ∑' m : LatticePieceIndex d L ε, (cube (ε • latticeShift m.1) (3 * ε)).indicator
        (fun _ => (ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) ^ t) y := by
    intro y
    classical
    obtain ⟨s0, hs0, hsub0⟩ := exists_finset_lattice_cube_card_le (d := d) hε 3 y
    have h3 : ⌈(3 : ℝ)⌉₊ = 3 := by norm_num
    rw [h3] at hs0
    obtain ⟨s, hs⟩ : ∃ s : Finset (LatticePieceIndex d L ε),
        s = s0.subtype (fun n : LatticeIndex d => ε • latticeShift n ∈ cubeThickening L ε) :=
      ⟨_, rfl⟩
    have hcard : s.card ≤ 3 ^ d := by
      rw [hs]
      exact (Finset.card_subtype _ _).trans_le ((Finset.card_filter_le _ _).trans hs0)
    have hmem : ∀ m : LatticePieceIndex d L ε,
        y ∈ cube (ε • latticeShift m.1) (3 * ε) → m ∈ s := fun m hm => by
      rw [hs, Finset.mem_subtype]
      exact hsub0 m.1 hm
    have e1 : layerCubeMajorant L ε c f y = ∑ m ∈ s, (cube (ε • latticeShift m.1) (3 * ε)).indicator
        (fun _ => ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) y := by
      unfold layerCubeMajorant
      exact tsum_eq_sum fun m hm => Set.indicator_of_notMem (fun h => hm (hmem m h)) _
    rw [e1]
    calc _ ≤ (s.card : ℝ≥0∞) ^ (t - 1) * ∑ m ∈ s,
          ((cube (ε • latticeShift m.1) (3 * ε)).indicator
            (fun _ => ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) y) ^ t :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ ht
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.rpow_le_rpow (by exact_mod_cast hcard) (by linarith)) ?_
          simp only [hpow]
          exact ENNReal.sum_le_tsum _
  have hK : ((3 : ℝ≥0∞) ^ d) ^ (t - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  calc ∫⁻ y, layerCubeMajorant L ε c f y ^ t
      ≤ ∫⁻ y, ((3 : ℝ≥0∞) ^ d) ^ (t - 1) * ∑' m : LatticePieceIndex d L ε,
          (cube (ε • latticeShift m.1) (3 * ε)).indicator (fun _ =>
            (ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) ^ t) y :=
        lintegral_mono hpt
    _ = _ := by
        rw [lintegral_const_mul' _ _ hK, lintegral_tsum fun m =>
          (measurable_const.indicator (measurableSet_cube_eq _ _)).aemeasurable]
        congr 1
        refine tsum_congr fun m => ?_
        rw [lintegral_indicator_const (measurableSet_cube_eq _ _), volume_cube_eq_ofReal_pow]

/-! ## Hölder -/

/-- `2_q := (dualExponent q)/2 = q/(q-2) ≥ 1` for `q > 2`. -/
theorem one_le_half_dualExponent {q : ℝ≥0∞} (hq : 2 < q) : 1 ≤ dualExponent q / 2 := by
  have h := one_div_dualExponent hq
  have hs := dualExponent_pos hq
  have h0 : 0 ≤ 1 / q.toReal := by positivity
  have h1 : 1 / dualExponent q ≤ 1 / 2 := by linarith
  rw [one_div_le_one_div hs (by norm_num)] at h1
  linarith

/-- **Hölder's inequality as printed** in (6.68): with the exponents `q/2` and `q/(q-2)`,
`∫ 1_T |g|² H ≤ ‖g‖²_{L^q(T)} ‖H‖_{L^{q/(q-2)}}` (`q = ∞`: `‖g‖²_{L^∞(T)} ‖H‖_{L^1}`). -/
theorem lintegral_indicator_mul_le_holder {T : Set (Vec d)} (hT : MeasurableSet T) {q : ℝ≥0∞}
    (hq : 2 < q) {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume) {H : Vec d → ℝ≥0∞}
    (hH : AEMeasurable H volume) :
    ∫⁻ y, T.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ)) y * H y ≤
      eLpNorm g q (volume.restrict T) ^ (2 : ℝ) *
        (∫⁻ y, H y ^ (dualExponent q / 2)) ^ (1 / (dualExponent q / 2)) := by
  by_cases hqt : q = ⊤
  · subst hqt
    rw [dualExponent_top, div_self two_ne_zero, div_one, ENNReal.rpow_one,
      eLpNorm_exponent_top hg.restrict]
    simp only [ENNReal.rpow_one]
    have hae := (ae_restrict_iff' hT).1 (ae_le_eLpNormEssSup (f := g) (μ := volume.restrict T))
    calc ∫⁻ y, T.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ)) y * H y
        ≤ ∫⁻ y, eLpNormEssSup g (volume.restrict T) ^ (2 : ℝ) * H y := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with y hy
          by_cases hyT : y ∈ T
          · rw [Set.indicator_of_mem hyT]
            gcongr
            exact hy hyT
          · rw [Set.indicator_of_notMem hyT, zero_mul]
            exact zero_le
      _ = _ := lintegral_const_mul'' _ hH
  · have hQ := two_lt_toReal hq hqt
    obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = q.toReal := ⟨_, rfl⟩
    rw [← hQd] at hQ
    have hQ2 : Q - 2 ≠ 0 := by linarith
    have hs : dualExponent q / 2 = Q / (Q - 2) := by
      rw [dualExponent_of_ne_top hqt, ← hQd]
      field_simp
    have hpq : (Q / 2).HolderConjugate (dualExponent q / 2) := by
      rw [hs]
      refine ⟨?_, by linarith, div_pos (by linarith) (by linarith)⟩
      have : Q - 2 ≠ 0 := by linarith
      have : Q ≠ 0 := by linarith
      field_simp
      ring
    have hG : AEMeasurable (T.indicator fun y => ‖g y‖ₑ ^ (2 : ℝ)) volume :=
      (hg.enorm.pow_const _).indicator hT
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hG hH
    simp only [Pi.mul_apply] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    have hQ0 : 0 < Q := by linarith
    have hGp : ∫⁻ y, (T.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ)) y) ^ (Q / 2) =
        ∫⁻ y in T, ‖g y‖ₑ ^ Q := by
      rw [← lintegral_indicator hT]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ T
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ENNReal.rpow_mul]
        congr 1
        ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
          ENNReal.zero_rpow_of_pos (by linarith)]
    rw [hGp, eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_trans (by norm_num) hq).ne' hqt
      hg.restrict, ← hQd,
      ← ENNReal.rpow_mul]
    congr 1
    field_simp

/-! ## (6.68) in the form of Lemma 6.9 -/

/-- **Jensen and Fubini** in (6.68): `∫_L |f|² |ζ_ε ∗ g|² ≤ ∫ |g|² (ζ_ε ∗ (1_L |f|²))`. -/
theorem lintegral_mul_mollifierConv_le_fubini {L : Set (Vec d)} (hLm : MeasurableSet L) {ε : ℝ}
    (hε : 0 < ε) {f g : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict L))
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x in L, ‖f x * mollifierConv ε g x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) * ∫⁻ x, ENNReal.ofReal (scaledMollifier ε (x - y)) *
        L.indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x := by
  obtain ⟨F, hFd⟩ : ∃ F : Vec d → ℝ≥0∞, F = L.indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) := ⟨_, rfl⟩
  have hFm : AEMeasurable F volume := by
    rw [hFd]
    exact (aemeasurable_indicator_iff hLm).2 (hf.enorm.pow_const _)
  have hGm : AEMeasurable (fun y => ‖g y‖ₑ ^ (2 : ℝ)) volume := hg.enorm.pow_const _
  have hkm : Measurable fun p : Vec d × Vec d => ENNReal.ofReal (scaledMollifier ε (p.1 - p.2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_scaledMollifier ε).measurable.comp
      (measurable_fst.sub measurable_snd))
  have hkx : ∀ x : Vec d, Measurable fun y : Vec d => ENNReal.ofReal (scaledMollifier ε (x - y)) :=
    fun x => ENNReal.measurable_ofReal.comp ((continuous_scaledMollifier ε).measurable.comp
      (measurable_const.sub measurable_id))
  have hky : ∀ y : Vec d, Measurable fun x : Vec d => ENNReal.ofReal (scaledMollifier ε (x - y)) :=
    fun y => ENNReal.measurable_ofReal.comp ((continuous_scaledMollifier ε).measurable.comp
      (measurable_id.sub measurable_const))
  have hprod : AEMeasurable (fun p : Vec d × Vec d => F p.1 *
      (ENNReal.ofReal (scaledMollifier ε (p.1 - p.2)) * ‖g p.2‖ₑ ^ (2 : ℝ)))
      (volume.prod volume) :=
    hFm.comp_fst.mul (hkm.aemeasurable.mul hGm.comp_snd)
  -- Jensen
  have hJ : ∫⁻ x in L, ‖f x * mollifierConv ε g x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x, F x * ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ‖g y‖ₑ ^ (2 : ℝ) := by
    rw [hFd, ← lintegral_indicator hLm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, enorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      exact mul_le_mul' le_rfl (enorm_mollifierConv_rpow_two_le hε hg x)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  -- Fubini
  have hFub : ∫⁻ x, F x * ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ‖g y‖ₑ ^ (2 : ℝ) =
      ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) * ∫⁻ x, ENNReal.ofReal (scaledMollifier ε (x - y)) * F x := by
    calc _ = ∫⁻ x, ∫⁻ y, F x * (ENNReal.ofReal (scaledMollifier ε (x - y)) *
          ‖g y‖ₑ ^ (2 : ℝ)) := lintegral_congr fun x =>
            (lintegral_const_mul'' _ ((hkx x).aemeasurable.mul hGm)).symm
      _ = ∫⁻ y, ∫⁻ x, F x * (ENNReal.ofReal (scaledMollifier ε (x - y)) *
          ‖g y‖ₑ ^ (2 : ℝ)) :=
          lintegral_lintegral_swap hprod
      _ = _ := by
          refine lintegral_congr fun y => ?_
          have hm : AEMeasurable (fun x => ENNReal.ofReal (scaledMollifier ε (x - y)) * F x)
              volume := (hky y).aemeasurable.mul hFm
          rw [← lintegral_const_mul'' _ hm]
          refine lintegral_congr fun x => ?_
          ac_rfl
  rw [← hFd]
  exact hJ.trans hFub.le

/-- **The comparison with the lattice norm** (the difference of form in (6.68)):
`‖Σ_z 1_{z + 3ε □₀} c ‖f‖²_{L̲²(z + 2ε □₀)}‖_{L^{q/(q-2)}} ≤ 3^d c Λ²`, `Λ` the lattice norm with the
exponent `2q/(q-2)`. -/
theorem layerCubeMajorant_norm_le {L : Set (Vec d)} {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : 2 < q)
    (c : ℝ) (f : Vec d → ℝ) :
    (∫⁻ y, layerCubeMajorant L ε c f y ^ (dualExponent q / 2)) ^ (1 / (dualExponent q / 2)) ≤
      (3 ^ d * ENNReal.ofReal c) *
        latticeLqNorm ε (cubeThickening L ε) (dualExponent q) (cubeMeanL2 ε f) ^ (2 : ℝ) := by
  have hs0 := dualExponent_pos hq
  have ht1 := one_le_half_dualExponent hq
  obtain ⟨Λ, hΛ⟩ : ∃ Λ,
      Λ = latticeLqNorm ε (cubeThickening L ε) (dualExponent q) (cubeMeanL2 ε f) := ⟨_, rfl⟩
  rw [← hΛ]
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = dualExponent q / 2 := ⟨_, rfl⟩
  rw [← htd] at ht1 ⊢
  have ht0 : 0 < t := by linarith
  have hst : dualExponent q = 2 * t := by rw [htd]; ring
  have h1 := lintegral_layerCubeMajorant_rpow_le hε c f ht1 (L := L)
  have hX : ∀ m : LatticePieceIndex d L ε,
      (ENNReal.ofReal c * cubeMeanL2 ε f (ε • latticeShift m.1) ^ (2 : ℝ)) ^ t *
        ENNReal.ofReal (3 * ε) ^ d =
      (ENNReal.ofReal c ^ t * 3 ^ d) *
        (ENNReal.ofReal (ε ^ d) * cubeMeanL2 ε f (ε • latticeShift m.1) ^ dualExponent q) := by
    intro m
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul, ← hst,
      ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_pow hε.le]
    simp only [ENNReal.ofReal_ofNat]
    ring
  simp only [hX] at h1
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at h1
  have hΛs : Λ ^ (2 * t) = ENNReal.ofReal (ε ^ d) * ∑' m : LatticePieceIndex d L ε,
      cubeMeanL2 ε f (ε • latticeShift m.1) ^ dualExponent q := by
    rw [hΛ, latticeLqNorm, ← ENNReal.rpow_mul, ← hst, one_div, inv_mul_cancel₀ hs0.ne',
      ENNReal.rpow_one]
  rw [← hΛs] at h1
  have e3 : ((3 : ℝ≥0∞) ^ d) ^ (t - 1) * (ENNReal.ofReal c ^ t * 3 ^ d * Λ ^ (2 * t)) =
      (3 ^ d * ENNReal.ofReal c) ^ t * Λ ^ (2 * t) := by
    have e : ((3 : ℝ≥0∞) ^ d) ^ (t - 1) * 3 ^ d = ((3 : ℝ≥0∞) ^ d) ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by ring]
      rw [ENNReal.rpow_add _ _ (by simp) (by simp), ENNReal.rpow_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← e]
    ring
  rw [e3] at h1
  calc (∫⁻ y, layerCubeMajorant L ε c f y ^ t) ^ (1 / t)
      ≤ ((3 ^ d * ENNReal.ofReal c) ^ t * Λ ^ (2 * t)) ^ (1 / t) :=
        ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 ht0.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ht0.le), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_one_div_cancel ht0.ne', ENNReal.rpow_one,
          show 2 * t * (1 / t) = 2 by field_simp]

/-- **(6.68), Jensen + Fubini + Hölder** (erratum E-d): for `q ∈ (2, ∞]` there is `C(q, d)` such
that for every bounded open `L`, `ε > 0`, `f`, and `g ∈ L^q(L + 3ε □₀)`,
`‖f (ζ_ε ∗ g)‖_{L²(L)} ≤ C Λ ‖g‖_{L^q(L + 3ε □₀)}`, with `Λ` the lattice norm of
`‖f‖_{L̲²(z + 2ε □₀)}` with the exponent `2q/(q-2)`. The steps: Jensen
`|ζ_ε ∗ g|² ≤ ζ_ε ∗ |g|²`; Fubini `∫_L f² (ζ_ε ∗ g²) = ∫ g² (ζ_ε ∗ (1_L f²))`; Hölder with
`‖g‖²_{L^q}` and `‖ζ_ε ∗ (1_L f²)‖_{L^{q/(q-2)}}`; and the comparison of the last norm with `Λ²`
through the cube majorant (the difference of form). -/
theorem exists_eLpNorm_mul_mollifierConv_le_holder {q : ℝ≥0∞} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Set (Vec d)), IsOpen L → Bornology.IsBounded L → ∀ ε : ℝ, 0 < ε →
      ∀ (f g : Vec d → ℝ), AEStronglyMeasurable g volume →
      MemLp g q (volume.restrict (cubeThickening L (3 * ε))) →
      eLpNorm (fun x => f x * mollifierConv ε g x) 2 (volume.restrict L) ≤
        ENNReal.ofReal C * latticeLqNorm ε (cubeThickening L ε) (dualExponent q) (cubeMeanL2 ε f) *
          eLpNorm g q (volume.restrict (cubeThickening L (3 * ε))) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ inv_pos.2 integral_standardMollifierProfile_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = κ * 2 ^ d := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos hκ0 (by positivity)
  have hCpos : 0 < (3 ^ d * c) ^ (1 / 2 : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (mul_nonneg (by positivity) hc0.le) _) one_pos
  refine ⟨(3 ^ d * c) ^ (1 / 2 : ℝ) + 1, hCpos, ?_⟩
  intro L hL hLb ε hε f g hg hgT
  have hLm : MeasurableSet L := hL.measurableSet
  have hTm : MeasurableSet (cubeThickening L (3 * ε)) := measurableSet_cubeThickening _ _
  have hs0 := dualExponent_pos hq
  have ht1 := one_le_half_dualExponent hq
  have hq0 : q ≠ 0 := (lt_trans (by norm_num) hq).ne'
  have hq1 : 1 ≤ q := (lt_trans (by norm_num) hq).le
  have hC0 : ENNReal.ofReal ((3 ^ d * c) ^ (1 / 2 : ℝ) + 1) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hCpos
  obtain ⟨E, hE⟩ : ∃ E, E = eLpNorm g q (volume.restrict (cubeThickening L (3 * ε))) :=
    ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ,
      Λ = latticeLqNorm ε (cubeThickening L ε) (dualExponent q) (cubeMeanL2 ε f) := ⟨_, rfl⟩
  rw [← hE, ← hΛ]
  by_cases hΛt : Λ = ⊤
  · by_cases hE0 : E = 0
    · -- `g = 0` on `L + 3ε □₀`, so `ζ_ε ∗ g = 0` on `L`
      have hg0 := (eLpNorm_eq_zero_iff hq0).1 (by rw [← hE]; exact hE0)
      have hae := (ae_restrict_iff' hTm).1 hg0
      have hmc : ∀ x ∈ L, mollifierConv ε g x = 0 := by
        intro x hx
        unfold mollifierConv
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with y hy
        by_cases hyT : y ∈ cubeThickening L (3 * ε)
        · simp [hy hyT]
        · have : ε ≤ euclideanNorm (y - x) := by
            by_contra hlt
            exact hyT (euclideanNorm_le_mem_cubeThickening hε hx y (not_le.1 hlt).le)
          simp [scaledMollifier_sub_eq_zero_of_le hε this]
      have h0 : (fun x => f x * mollifierConv ε g x) =ᵐ[volume.restrict L] 0 :=
        ae_restrict_of_forall_mem hLm fun x hx => by simp [hmc x hx]
      rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      exact zero_le
    · rw [hΛt, ENNReal.mul_top hC0, ENNReal.top_mul hE0]
      exact le_top
  -- `f` is measurable on `L`
  have hfin' : ∀ z : LatticePieceIndex d L ε,
      eLpNorm f 2 (volume.restrict (cube (ε • latticeShift z.1) (2 * ε))) ≠ ⊤ := by
    intro z
    rw [eLpNorm_cube_two_eq hε]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (cubeMeanL2_ne_top_of_latticeLqNorm_ne_top hε hs0 (by rw [← hΛ]; exact hΛt) z)
  have hf : AEStronglyMeasurable f (volume.restrict L) :=
    aestronglyMeasurable_of_eLpNorm_cubes_ne_top hε hfin'
  have hmcm : AEStronglyMeasurable (mollifierConv ε g) (volume.restrict L) :=
    aestronglyMeasurable_mollifierConv hL hLb hε hq1 hgT
  have hFub := lintegral_mul_mollifierConv_le_fubini hLm hε hf hg
  -- the majorant and Hölder
  have hMaj : ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) * ∫⁻ x, ENNReal.ofReal (scaledMollifier ε (x - y)) *
        L.indicator (fun x => ‖f x‖ₑ ^ (2 : ℝ)) x ≤
      ∫⁻ y, (cubeThickening L (3 * ε)).indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ)) y *
        layerCubeMajorant L ε c f y := by
    refine lintegral_mono fun y => ?_
    have h1 := lintegral_scaledMollifier_mul_indicator_le hL hε f y
    rw [← hκ, ← hc] at h1
    by_cases hy : y ∈ cubeThickening L (3 * ε)
    · rw [Set.indicator_of_mem hy] at h1 ⊢
      exact mul_le_mul' le_rfl h1
    · rw [Set.indicator_of_notMem hy] at h1 ⊢
      rw [le_antisymm h1 zero_le, mul_zero, zero_mul]
  have hH := lintegral_indicator_mul_le_holder hTm hq hg
    (measurable_layerCubeMajorant L ε c f).aemeasurable
  rw [← hE] at hH
  have hcmp := layerCubeMajorant_norm_le (L := L) hε hq c f
  rw [← hΛ] at hcmp
  -- the conclusion
  have hI : ∫⁻ x in L, ‖f x * mollifierConv ε g x‖ₑ ^ (2 : ℝ) ≤
      E ^ (2 : ℝ) * ((3 ^ d * ENNReal.ofReal c) * Λ ^ (2 : ℝ)) :=
    hFub.trans (hMaj.trans (hH.trans (mul_le_mul' le_rfl hcmp)))
  have hK : (3 : ℝ≥0∞) ^ d * ENNReal.ofReal c = ENNReal.ofReal (3 ^ d * c) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hfm : AEStronglyMeasurable (fun x => f x * mollifierConv ε g x) (volume.restrict L) :=
    hf.mul hmcm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hfm]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x in L, ‖f x * mollifierConv ε g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (E ^ (2 : ℝ) * ((3 ^ d * ENNReal.ofReal c) * Λ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hI (by norm_num)
    _ = ENNReal.ofReal (3 ^ d * c) ^ (1 / 2 : ℝ) * Λ * E := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          hK]
        norm_num
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hc0.le) (by norm_num)]
        gcongr
        exact le_add_of_nonneg_right zero_le_one

end QSH
