import QuantitativeStochasticHomogenization.Ch06.Sec02.Theorem64
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69
import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements

/-!
# Section 6.3: the bound of `F^ε` in `L²(U)`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the bound (6.35) of the proof of Theorem 6.4 on a bounded open set `U`.

`eLpNorm_twoScaleFlux_le_twoScaleXOn` bounds the `L²(U)` norm of the Euclidean length of the
vector field `F^ε` of (6.28) by `C ε^α (1 + X_{ε,p}(U)) ‖u‖_{W^{1+α,p}(ℝ^d)}`, with `X_{ε,p}(U) =
twoScaleXOn U ε p φ S`. The proof is that of `theorem_6_4_of_lemma_6_9` with `B₁` replaced by `U`
and without the normalization by `|B₁|`: the pointwise bound of `|F^ε|`
(`euclideanNorm_twoScaleFlux_le`), the first bound of Lemma 6.8 with `q = 2` on `U`
(`lemma_6_8_first`) and Lemma 6.9 on `U` (`lemma_6_9`), whose lattice set `cubeThickening U ε` is
the one of `twoScaleXOn U`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The bound (6.35) on a bounded open set `U`**: for `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞]` there is
`C(d, Λ, α, p, U)` such that `‖F^ε‖_{L²(U)} ≤ C ε^α (1 + X_{ε,p}(U)) ‖u‖_{W^{1+α,p}(ℝ^d)}`. -/
theorem eLpNorm_twoScaleFlux_le_twoScaleXOn (Λ α : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hα : 0 < α)
    (hα1 : α ≤ 1) (hp : 2 < p) (U : Set (Vec d)) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
        dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ p u Du →
      (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
        eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal (C * ε ^ α) * (1 + twoScaleXOn U ε p D.φ D.S) *
            sobolevOnePlusNorm α p u Du D2u := by
  classical
  have hd0 : 0 < d := by omega
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  have hp2 : (2 : ℝ≥0∞) ≤ p := hp.le
  obtain ⟨C8, hC8, h8⟩ := lemma_6_8_first d p α α hd0 hp1 hα le_rfl hα1
  obtain ⟨C9, hC9, h9⟩ := lemma_6_9 d p α hd0 hp hα.le hα1
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = C8 *
      (volume U).toReal ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) := ⟨_, rfl⟩
  have hC1 : 0 ≤ C1 := by
    rw [hC1def]
    exact mul_nonneg hC8.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine ⟨2 * |Λ| * d * d * C1 + d * C9 * (1 + d * d * |Λ|), ?_, ?_⟩
  · have h3 : 0 < 1 + (d : ℝ) * d * |Λ| := by positivity
    have h4 : 0 < (d : ℝ) * C9 * (1 + d * d * |Λ|) := by positivity
    have h5 : 0 ≤ 2 * |Λ| * (d : ℝ) * d * C1 := by positivity
    exact add_pos_of_nonneg_of_pos h5 h4
  intro a aBar hsym hell D ε hε _ u Du D2u hW hW2
  have hΛ0 : 0 ≤ Λ := by
    have h := hell (unitVector ⟨0, hd0⟩)
    have h1 : euclideanSq (unitVector ⟨0, hd0⟩ : Vec d) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [h1] at h
    linarith [h.1, h.2]
  rw [abs_of_nonneg hΛ0]
  -- integrability facts on the data
  have hDuMem : MemLp Du p volume := by
    have h := hW.2.1
    rwa [Measure.restrict_univ] at h
  have hDuk : ∀ k, MemLp (fun x => Du x k) p volume := fun k =>
    hDuMem.of_le ((continuous_apply k).comp_aestronglyMeasurable hDuMem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_le_pi_norm (Du x) k)
  have hDuAE : ∀ k, AEStronglyMeasurable (fun x => Du x k) volume := fun k =>
    (hDuk k).aestronglyMeasurable
  have hDuLoc : ∀ k, LocallyIntegrable (fun x => Du x k) volume := fun k =>
    locallyIntegrableOn_univ.1 (hW.2.2 k).2.1
  have hgmem : ∀ k, MemLp (fun x => Du x k) p
      (volume.restrict (cubeThickening U (3 * ε))) := fun k =>
    (hDuk k).mono_measure Measure.restrict_le_self
  have hgw : ∀ k, α = 1 → HasWeakGradient (cubeThickening U (3 * ε))
      (fun x => Du x k) (D2u k) := fun k h1 => (hW2 h1 k).2.2.mono (Set.subset_univ _)
  -- the seminorms are bounded by the norm
  have hT : ∀ k, sobolevSeminorm α p (cubeThickening U (3 * ε))
      (fun x => Du x k) (D2u k) ≤ sobolevOnePlusNorm α p u Du D2u := fun k => by
    unfold sobolevOnePlusNorm
    exact (sobolevSeminorm_mono (Set.subset_univ _) _ _).trans
      ((Finset.single_le_sum (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k))
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self)
  -- the lattice norms are bounded by `X`
  have hX : ∀ k, latticeLqNorm ε (cubeThickening U ε) (dualExponent p)
      (fun z => cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
        cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z) ≤
      twoScaleXOn U ε p D.φ D.S := fun k => by
    unfold twoScaleXOn
    exact le_iSup (fun e : {e : Vec d // euclideanNorm e = 1} =>
      latticeLqNorm ε (cubeThickening U ε) (dualExponent p) fun z =>
        cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S e.1)) z +
          cubeMeanL2 ε (rescaledCorrector ε (D.φ e.1)) z) ⟨unitVector k, euclideanNorm_unitVector k⟩
  have hφ : ∀ k, AEStronglyMeasurable (rescaledCorrector ε (D.φ (unitVector k))) volume :=
    fun k => aestronglyMeasurable_rescaledCorrector_of_corrector_h1 D
      (euclideanNorm_unitVector k) hε ⟨0, hd0⟩
  have hS : ∀ k i j, AEStronglyMeasurable
      (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) volume := fun k i j =>
    aestronglyMeasurable_rescaledFluxCorrector_of_flux_h1 D (euclideanNorm_unitVector k) hε i j
  have hLQ : ∀ k, latticeLqNorm ε (cubeThickening U ε) (dualExponent p)
      (cubeMeanL2 ε (fun x => ∑ i, ∑ j,
        (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖))) ≤
      ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleXOn U ε p D.φ D.S := fun k =>
    calc _ ≤ latticeLqNorm ε (cubeThickening U ε) (dualExponent p)
          (fun z => ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
            (cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
              cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z)) :=
          latticeLqNorm_mono (dualExponent_pos hp).le fun z =>
            cubeMeanL2_sumNorm_le_mul (S := rescaledFluxCorrector ε (D.S (unitVector k)))
              (φ := rescaledCorrector ε (D.φ (unitVector k))) z hΛ0 (hS k) (hφ k)
      _ = ENNReal.ofReal (1 + (d : ℝ) * d * Λ) *
          latticeLqNorm ε (cubeThickening U ε) (dualExponent p)
            (fun z => cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k))) z +
              cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k))) z) :=
          latticeLqNorm_const_mul (dualExponent_pos hp) _ _
      _ ≤ _ := mul_le_mul' le_rfl (hX k)
  -- Lemma 6.8 for the terms `∂_j u - ζ_ε ∗ ∂_j u`
  have hA : ∀ j, eLpNorm (fun x => Du x j - mollifierConv ε (fun y => Du y j) x) 2
      (volume.restrict U) ≤
      ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u := fun j =>
    ((h8 2 one_le_two hp2 U hUo hUb ε hε (fun y => Du y j) (D2u j)
      (hgmem j) (hgw j)).trans (by
        rw [hC1def]
        exact mul_le_mul' le_rfl (hT j)))
  -- Lemma 6.9 for the corrector terms
  have hB : ∀ k, eLpNorm (fun x => (∑ i, ∑ j,
      (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) 2
      (volume.restrict U) ≤
      ENNReal.ofReal (C9 * ε ^ (α - 1)) *
        (ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleXOn U ε p D.φ D.S) *
          sobolevOnePlusNorm α p u Du D2u := fun k =>
    ((h9 U hUo hUb ε hε
      (fun x => ∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) (fun y => Du y k) (D2u k)).2
      (hgmem k) (hgw k)).trans (mul_le_mul' (mul_le_mul' le_rfl (hLQ k)) (hT k))
  -- the pointwise bound and the triangle inequality
  have hFmeas := aestronglyMeasurable_euclideanNorm_twoScaleFlux D hd0 hε hW.2.2 hDuAE
  have hgm : ∀ j, AEStronglyMeasurable
      (fun x => Du x j - mollifierConv ε (fun y => Du y j) x)
      (volume.restrict U) := fun j =>
    ((hDuAE j).sub (contDiff_mollifierConv hε (hDuLoc j)).continuous.aestronglyMeasurable
      ).mono_measure Measure.restrict_le_self
  have hE1 : eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x)) 2
      (volume.restrict U) ≤
      eLpNorm (fun x => 2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖ +
        ε * ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) 2
        (volume.restrict U) :=
    eLpNorm_mono_real (hFmeas.mono_measure Measure.restrict_le_self) fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x) from
        Real.sqrt_nonneg _)]
      exact euclideanNorm_twoScaleFlux_le hsym hell D hε hW.2.2 x
  have hE2 := eLpNorm_add_le
    (f := fun x => 2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖)
    (g := fun x => ε * ∑ k, (∑ i, ∑ j, (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
          Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
          euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x))
    (p := 2) (μ := volume.restrict U) one_le_two
  have hE3 : eLpNorm (fun x => 2 * Λ * d * ∑ j, ‖Du x j - mollifierConv ε (fun y => Du y j) x‖)
      2 (volume.restrict U) ≤
      ENNReal.ofReal (2 * Λ * d) * ((d : ℝ≥0∞) *
        (ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u)) := by
    rw [eLpNorm_const_mul_eq (show (0 : ℝ) ≤ 2 * Λ * d by positivity)]
    refine mul_le_mul' le_rfl ?_
    refine (eLpNorm_finset_sum_le_sum_eLpNorm Finset.univ
      (fun j x => ‖Du x j - mollifierConv ε (fun y => Du y j) x‖) one_le_two).trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (C1 * ε ^ α) * sobolevOnePlusNorm α p u Du D2u) fun j _ => ?_).trans ?_
    · exact (eLpNorm_norm _ (hgm j)).trans_le (hA j)
    · exact le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hE4 : eLpNorm (fun x => ε * ∑ k, (∑ i, ∑ j,
      (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) 2
      (volume.restrict U) ≤
      ENNReal.ofReal ε * ((d : ℝ≥0∞) * (ENNReal.ofReal (C9 * ε ^ (α - 1)) *
        (ENNReal.ofReal (1 + (d : ℝ) * d * Λ) * twoScaleXOn U ε p D.φ D.S) *
          sobolevOnePlusNorm α p u Du D2u)) := by
    rw [eLpNorm_const_mul_eq hε.le]
    refine mul_le_mul' le_rfl ?_
    refine (eLpNorm_finset_sum_le_sum_eLpNorm Finset.univ (fun k x => (∑ i, ∑ j,
      (‖rescaledFluxCorrector ε (D.S (unitVector k)) x i j‖ +
        Λ * ‖rescaledCorrector ε (D.φ (unitVector k)) x‖)) *
      euclideanNorm (gradient (mollifierConv ε (fun y => Du y k)) x)) one_le_two).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hB k).trans ?_
    exact le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hrpow : ε ^ (α - 1) * ε = ε ^ α := by
    rw [Real.rpow_sub_one hε.ne', div_mul_cancel₀ _ hε.ne']
  have hfin := twoScaleFlux_bound_algebra (k0 := 1) (c1 := 2 * Λ * d) (C1 := C1) (C9 := C9)
    (c3 := 1 + (d : ℝ) * d * Λ) d (sobolevOnePlusNorm α p u Du D2u) (twoScaleXOn U ε p D.φ D.S)
    zero_le_one (by positivity) hC1 hC9.le (by positivity) (Real.rpow_nonneg hε.le _) hrpow
  rw [ENNReal.ofReal_one, one_mul, one_mul] at hfin
  exact (hE1.trans (hE2.trans (add_le_add hE3 hE4))).trans hfin

end QSH
