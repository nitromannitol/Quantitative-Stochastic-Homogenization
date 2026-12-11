import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderDensity
import QuantitativeStochasticHomogenization.AppB.StarShapedSobolevPoincare
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma116

/-!
# Sobolev–Poincaré and the div-curl lemma on the class `G_η`

Armstrong–Kuusi–Mourrat, Lemma 3.31 (Section 3.5). Filled gap (L331-unif): Theorem 1.17 on the
domains of the class `InGraphClass η a` uses the div-curl Lemma 1.16, whose only domain input is the
Sobolev–Poincaré inequality (`lemma_1_16_of_sobolevPoincare`). Here its constant is uniform over the
class.

For `0 ≤ η ≤ 1/8` every member `graphCylinder Q i ψ a` is star-shaped with respect to the Euclidean
ball `centerBall Q i a = {x | |Qx - (a/2) e_i| < a/8}` (`segment_subset_graphCylinder`), whose
volume does not depend on the member, and has diameter at most `4a`. The star-shaped
Sobolev–Poincaré inequality (`exists_lintegral_sub_integralAverage_rpow_le_of_starShaped`) then
holds with a constant depending on `(d, s, a)` only; the mean over the center ball is replaced by
the mean over `W` at the cost of a factor `2` (`eLpNorm_sub_integral_le_two_mul`). Since
`|W| = a^{d-1} ω a` is the same for all members, the normalized inequality has a constant
chosen before `W` (`exists_sobolevPoincare_of_inGraphClass`), and so does the div-curl lemma
(`lemma_1_16_of_inGraphClass`).
-/

open MeasureTheory Set
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace GraphCylinderGeometry

variable {d : ℕ}

/-! ### Replacing a constant by the mean -/

/-- On a probability space, `‖f - ∫ f‖_{L^p} ≤ 2 ‖f - c‖_{L^p}` for `p ≥ 1`. -/
theorem eLpNorm_sub_integral_le_two_mul {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : Integrable f μ) (c : ℝ) :
    eLpNorm (fun x => f x - ∫ y, f y ∂μ) p μ ≤ 2 * eLpNorm (fun x => f x - c) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hfc : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
  have hsplit : (fun x => f x - ∫ y, f y ∂μ) =
      (fun x => f x - c) - fun _ => ∫ y, (f y - c) ∂μ := by
    funext x
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul]
    simp only [Pi.sub_apply]; ring
  rw [hsplit]
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
    mul_one, two_mul]
  refine add_le_add le_rfl ?_
  calc ‖∫ y, (f y - c) ∂μ‖ₑ ≤ ∫⁻ y, ‖f y - c‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun x => f x - c) 1 μ :=
        (eLpNorm_one_eq_lintegral_enorm hfc.aestronglyMeasurable).symm
    _ ≤ eLpNorm (fun x => f x - c) p μ :=
        eLpNorm_le_eLpNorm_of_exponent_le hp

theorem integralAverage_eq_integral_normalizedVolumeOn {U : Set (Vec d)} {u : Vec d → ℝ}
    (hu : IntegrableOn u U volume) (hU0 : 0 < volume U) (hUt : volume U < ⊤) :
    PDE.integralAverage U u = ∫ y, u y ∂PDE.normalizedVolumeOn U := by
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hU0 hUt
  have h := PDE.sub_integralAverage_eq_integral_sub_normalizedVolumeOn hu hU0 hUt 0
  rw [integral_sub (integrable_const _) (PDE.integrable_normalizedVolumeOn_of_integrableOn hu hU0),
    integral_const, probReal_univ, one_smul] at h
  linarith

/-! ### Sobolev–Poincaré on the class -/

theorem eLpNorm_ofReal_eq_lintegral {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) {t : ℝ} (ht : 0 < t) :
    eLpNorm f (ENNReal.ofReal t) μ = (∫⁻ x, ENNReal.ofReal |f x| ^ t ∂μ) ^ (1 / t) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using ht) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ht.le]
  simp_rw [Real.enorm_eq_ofReal_abs]

theorem one_div_max_sobolevConjugate_gt {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hsd : s < d) :
    0 < max (PDE.sobolevConjugate d s) 2 ∧
      1 / 2 - 1 / (d : ℝ) < 1 / max (PDE.sobolevConjugate d s) 2 := by
  have hs0 : 0 < s := by linarith
  have hd0 : (0 : ℝ) < d := hs0.trans hsd
  refine ⟨lt_max_of_lt_right two_pos, ?_⟩
  rcases le_total (PDE.sobolevConjugate d s) 2 with h | h
  · rw [max_eq_right h]
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  · have h1 : 1 / PDE.sobolevConjugate d s = s⁻¹ - (d : ℝ)⁻¹ := by
      rw [one_div, PDE.inv_sobolevConjugate hs0 hsd]
    rw [max_eq_left h, h1]
    simp only [one_div]
    have : (2 : ℝ)⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 hs2
    linarith

/-- **Sobolev–Poincaré on the class** (Filled gap (L331-unif)): for `η ≤ 1/8`, `a > 0`,
`1 ≤ s < 2` with `s < d`, there is `C(d, s, a)`, chosen before the domain, such that every
`W ∈ G_η` of size `a` and `u ∈ H¹(W)` with weak gradient `G` satisfy
`‖u - (u)_W‖_{L̲^{s*}(W)} ≤ C ‖G‖_{L̲²(W)}`. -/
theorem exists_sobolevPoincare_of_inGraphClass (hd : 2 ≤ d) {η : ℝ} (hη : 0 ≤ η)
    (hη8 : η ≤ 1 / 8) {a : ℝ} (ha : 0 < a) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Set (Vec d), InGraphClass η a W →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 W u G →
        PDE.eLpMeanNormOn W (ENNReal.ofReal (PDE.sobolevConjugate d s))
            (fun x => u x - PDE.integralAverage W u) ≤
          ENNReal.ofReal C * PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x)) := by
  have hd0 : 0 < d := by omega
  set t' : ℝ := max (PDE.sobolevConjugate d s) 2 with ht'
  obtain ⟨ht'0, htd⟩ := one_div_max_sobolevConjugate_gt hs1 hs2 hsd
  have ht'2 : 2 ≤ t' := le_max_right _ _
  have ht't : PDE.sobolevConjugate d s ≤ t' := le_max_left _ _
  obtain ⟨Cp, -, hCp⟩ := exists_lintegral_sub_integralAverage_rpow_le_of_starShaped hd0 ht'2
    htd (D := 4 * a) (by positivity)
  set v : ℝ≥0∞ := ENNReal.ofReal a ^ (d - 1) * diskConst d * ENNReal.ofReal a with hv
  have hv0 : v ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 ha).ne')
    (diskConst_pos d).ne') (ENNReal.ofReal_pos.2 ha).ne'
  have hvt : v ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    ENNReal.ofReal_ne_top) (diskConst_ne_top d)) ENNReal.ofReal_ne_top
  set A : ℝ≥0∞ := ENNReal.ofReal (Cp / (volume (ball (0 : Vec d) (a / 8))).toReal) with hA
  set a₁ : ℝ≥0∞ := v⁻¹ ^ (1 / ENNReal.ofReal t').toReal with ha₁
  set b : ℝ≥0∞ := v⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal with hb
  have ha₁top : a₁ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hv0)
  have hbpos : b ≠ 0 := (ENNReal.rpow_pos (ENNReal.inv_pos.2 hvt)
    (ENNReal.inv_ne_top.2 hv0)).ne'
  have hbtop : b ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hv0)
  set K : ℝ≥0∞ := a₁ * (2 * A) * b⁻¹ with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ha₁top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)) (ENNReal.inv_ne_top.2 hbpos)
  refine ⟨K.toReal + 1, by positivity, fun W hW u G hu => ?_⟩
  have hWv : volume W = v := volume_of_inGraphClass hd ha.le hW
  have hWo : IsOpen W := isOpen_of_inGraphClass hW
  have hWfin : volume W < ⊤ := hWv ▸ hvt.lt_top
  have hWpos : 0 < volume W := hWv ▸ pos_iff_ne_zero.2 hv0
  have hprob := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hWpos hWfin
  have hscale : ∀ (q : ℝ≥0∞) (f : Vec d → ℝ), PDE.eLpMeanNormOn W q f =
      v⁻¹ ^ (1 / q).toReal * eLpNorm f q (volume.restrict W) := fun q f => by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hWfin q f, hWv]
    rfl
  set Γ : ℝ≥0∞ := (∫⁻ y in W, ENNReal.ofReal (euclideanNorm (G y)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    with hΓ
  have hGmeas : AEStronglyMeasurable (fun x => euclideanNorm (G x)) (volume.restrict W) :=
    PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
  have hGnorm : eLpNorm (fun x => euclideanNorm (G x)) 2 (volume.restrict W) = Γ := by
    have h := eLpNorm_ofReal_eq_lintegral hGmeas (t := 2) two_pos
    rw [ENNReal.ofReal_ofNat] at h
    rw [h, hΓ]
    have hnn : ∀ y, |euclideanNorm (G y)| = euclideanNorm (G y) := fun y =>
      abs_of_nonneg (Real.sqrt_nonneg _)
    simp only [hnn]
  have hu0 : AEStronglyMeasurable u (volume.restrict W) := hu.1.aestronglyMeasurable
  -- the star-shaped bound with the mean over the center ball `S`
  obtain ⟨Q, i, ψ, hQ, hψ0, hψL, hWeq⟩ := id hW
  obtain ⟨hSo, hSc, hSne, hSv⟩ := centerBall_props hQ i ha
  set c := PDE.integralAverage (centerBall Q i a) u
  have hpiece : eLpNorm (fun x => u x - c) (ENNReal.ofReal t') (volume.restrict W) ≤ A * Γ := by
    rw [eLpNorm_ofReal_eq_lintegral (f := fun x => u x - c)
      (hu0.sub aestronglyMeasurable_const) ht'0]
    have h := hCp hWo (isBounded_of_inGraphClass hη ha hW)
      (fun x hx y hy => euclideanNorm_sub_le_of_inGraphClass hη hη8 ha hW x hx y hy)
      hSo hSc hSne (by rw [hWeq]; exact segment_subset_graphCylinder hη hη8 hψL hψ0 ha) u G hu
    rwa [hSv] at h
  -- the mean over `W`
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWfin.ne
  have huint : IntegrableOn u W volume := hu.1.integrable (by norm_num)
  have huμ : Integrable u (PDE.normalizedVolumeOn W) :=
    PDE.integrable_normalizedVolumeOn_of_integrableOn huint hWpos
  have hsw : PDE.eLpMeanNormOn W (ENNReal.ofReal t') (fun x => u x - PDE.integralAverage W u) ≤
      2 * PDE.eLpMeanNormOn W (ENNReal.ofReal t') (fun x => u x - c) := by
    rw [integralAverage_eq_integral_normalizedVolumeOn huint hWpos hWfin]
    exact eLpNorm_sub_integral_le_two_mul (ENNReal.one_le_ofReal.2 (by linarith)) huμ c
  have hle : PDE.eLpMeanNormOn W (ENNReal.ofReal (PDE.sobolevConjugate d s))
      (fun x => u x - PDE.integralAverage W u) ≤
      PDE.eLpMeanNormOn W (ENNReal.ofReal t') (fun x => u x - PDE.integralAverage W u) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal ht't)
  rw [hscale 2, hGnorm]
  calc _ ≤ 2 * PDE.eLpMeanNormOn W (ENNReal.ofReal t') (fun x => u x - c) := hle.trans hsw
    _ ≤ 2 * (a₁ * (A * Γ)) := by
        rw [hscale]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hpiece)
    _ = K * (b * Γ) := by
        calc 2 * (a₁ * (A * Γ)) = a₁ * (2 * A) * (b⁻¹ * b) * Γ := by
              rw [ENNReal.inv_mul_cancel hbpos hbtop, mul_one]
              ring
          _ = K * (b * Γ) := by
              rw [hK]
              ring
    _ ≤ ENNReal.ofReal (K.toReal + 1) * (b * Γ) := by
        gcongr
        calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKtop).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

/-! ### The div-curl lemma on the class -/

/-- **Lemma 1.16 on the class** (Filled gap (L331-unif)): for `d ≥ 2`, `η ≤ 1/8`, `a > 0` and
`q ∈ [1, d/(d-1))` there is `C(q, d, a)`, chosen before the domain, such that (1.54) holds on
every `W ∈ G_η` of size `a`. -/
theorem lemma_1_16_of_inGraphClass (hd : 2 ≤ d) {η : ℝ} (hη : 0 ≤ η) (hη8 : η ≤ 1 / 8)
    {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : 1 ≤ q) (hqd : q < d / (d - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Set (Vec d), InGraphClass η a W →
      ∀ (u₁ u₂ : Vec d → ℝ) (G₁ G₂ g₁ g₂ : Vec d → Vec d),
        H1 W u₁ G₁ → H1 W u₂ G₂ → IsL2Sol W g₁ → IsL2Sol W g₂ →
        negativeSobolevTwoNorm (ENNReal.ofReal q) W
            (fun x => dot (G₁ x) (g₁ x) - dot (G₂ x) (g₂ x)) ≤
          ENNReal.ofReal C *
            (PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G₁ x)) *
                vectorNegativeSobolevOneNorm 2 W (fun x => g₁ x - g₂ x) +
              PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (g₂ x)) *
                PDE.eLpMeanNormOn W 2 (fun x => u₁ x - u₂ x)) := by
  have hd0 : 0 < d := by omega
  set D : ℝ := 4 * a with hDdef
  set ω := (diskConst d).toReal with hωdef
  have hω : 0 < ω := ENNReal.toReal_pos (diskConst_pos d).ne' (diskConst_ne_top d)
  have hD : 0 < D := by positivity
  obtain ⟨C, hC, h⟩ := lemma_1_16_of_sobolevPoincare hd hq hqd
    (κ := a ^ (d - 1) * ω * a / D ^ d) (by positivity) (InGraphClass η a)
    (fun {s} hs1 hs2 hsd => by
      obtain ⟨Cs, hCs, hSP⟩ := exists_sobolevPoincare_of_inGraphClass hd hη hη8 ha hs1 hs2 hsd
      refine ⟨Cs / (a / 2), by positivity, fun U D' _ _ hU _ hD' u G hu => ?_⟩
      have hδD : a / 2 ≤ D' := by
        obtain ⟨Q, i, ψ, hQ, hψ0, -, rfl⟩ := id hU
        have h1 := hD' _ (transpose_single_mem hQ hψ0 (r := 3 * a / 4) (by positivity)
          (by linarith)) _ (transpose_single_mem hQ hψ0 (r := a / 4) (by positivity)
          (by linarith))
        have e : Qᵀ *ᵥ (Pi.single i (3 * a / 4) : Vec d) - Qᵀ *ᵥ Pi.single i (a / 4) =
            Qᵀ *ᵥ Pi.single i (a / 2) := by
          rw [← Matrix.mulVec_sub, ← Pi.single_sub]; congr 2; ring
        have h2 := euclideanNorm_mulVec hQ (Qᵀ *ᵥ (Pi.single i (a / 2) : Vec d))
        rw [mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, euclideanNorm_single,
          abs_of_pos (by positivity)] at h2
        rw [e, ← h2] at h1
        exact h1
      refine (hSP U hU u G hu).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      calc Cs = Cs / (a / 2) * (a / 2) := by field_simp
        _ ≤ Cs / (a / 2) * D' := by gcongr)
  refine ⟨C * D, mul_pos hC hD, fun W hW u₁ u₂ G₁ G₂ g₁ g₂ hu₁ hu₂ hg₁ hg₂ => ?_⟩
  have hWo : IsOpen W := isOpen_of_inGraphClass hW
  obtain ⟨Q, i, ψ, hQ, hψ0, -, hWeq⟩ := id hW
  have hne : W.Nonempty := ⟨_, hWeq ▸ transpose_single_mem hQ hψ0 (r := a / 2) (by positivity)
    (by linarith)⟩
  refine h W D hWo hW hne hD (euclideanNorm_sub_le_of_inGraphClass hη hη8 ha hW) (le_of_eq ?_)
    u₁ u₂ G₁ G₂ g₁ g₂ hu₁ hu₂ hg₁ hg₂
  rw [div_mul_cancel₀ _ (by positivity), volume_of_inGraphClass hd ha.le hW, ENNReal.ofReal_mul
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ha.le, hωdef,
    ENNReal.ofReal_toReal (diskConst_ne_top d)]

end GraphCylinderGeometry

end QSH
