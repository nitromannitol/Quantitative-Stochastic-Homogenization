import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Commutator
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorHomogenizedDivergence
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSkew
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorGradAeEq
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectorTensorIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation

/-!
# (6.16) of Proposition 6.2, `d = 2`: the commutator form of the dyadic terms for `S_e`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 6.2, (6.16) (p. 250): "mirroring the proof of (4.7), in particular
the analysis in Sect. 4.7", with `S_e` in place of `φ_e`. The analysis of Sect. 4.7 is the proof
of Proposition 4.27 under the gap erratum E-4.27-S6 (metric of `ā`, commutator
`Ξ_e = (a − ā)(e + ∇φ_e)`). Its item 4 turns the `k`-th term `Y = ∫ η^ā ā∇G^ā · ∇φ_e` into a
commutator pairing (`p427_term_eq_neg_integral_xi`). This file is item 4 in the `S_e` form.

* (6.5) and (6.6) in `d = 2` (`FluxCorrector.ae_grad_zero_one_eq`): with `s = S_{e,12}` (indices
  `0, 1` in Lean) and `g = a(e + ∇φ_e) − āe`, `∇s = Jᵀ g`, i.e. `∂₁s = −g₂`, `∂₂s = g₁`, for
  `J = [[0, 1], [−1, 0]]` (`planarJ`).
* (4.149) for `∇S_{e,12}` (`fluxCorrectorRescaled_holds`): the proof of
  `negativeSobolevCorrectorRescaled_holds`, with the flux term of (4.126) and `∇S_{e,12} = Jᵀ g`.
* `āJā = det(ā) J` for symmetric `ā` (`dot_mulVec_planarJ_mul_mulVec`), and
  `∫ ∇φ · J∇Ψ = 0` for a weak gradient `∇φ` and a test function `Ψ`
  (`integral_weakGradient_curl_pairing_eq_zero`).
* The `S_e` form of item 4 (`p427_flux_term_eq_integral_xi`):
  `Y^S = ∫ η^ā ā∇G^ā · ∇S_{e,12} = ∫ Ξ_e · (Jā)∇Ψ`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-! ## The planar rotation and two deterministic identities -/

/-- The rotation `J = [[0, 1], [−1, 0]]` of the plane, `J v = (v₂, −v₁)`. -/
def planarJ : Mat 2 := !![0, 1; -1, 0]

/-- `āJā = det(ā) J` for a symmetric `2 × 2` matrix `ā`, paired:
`(ā u) · (Jā v) = det(ā) (u₁ v₂ − u₂ v₁)`. -/
theorem dot_mulVec_planarJ_mul_mulVec {M : Mat 2} (hM : M.transpose = M) (u v : Vec 2) :
    dot (M *ᵥ u) ((planarJ * M) *ᵥ v) = M.det * (u 0 * v 1 - u 1 * v 0) := by
  have h10 : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hM 0) 1
    simpa [Matrix.transpose_apply] using this
  simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.det_fin_two, planarJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [h10]
  ring

/-- `∫ (∂₁φ ∂₂Ψ − ∂₂φ ∂₁Ψ) = 0` for a weak gradient `∇φ = g` and a test function `Ψ`: the weak
gradient is curl free. -/
theorem integral_weakGradient_curl_pairing_eq_zero {u : Vec 2 → ℝ} {g : Vec 2 → Vec 2}
    (hw : HasWeakGradient Set.univ u g) {Ψ : Vec 2 → ℝ} (hΨ : IsSpatialTest Set.univ Ψ) :
    ∫ x, (g x 0 * coordinateDerivative 1 Ψ x - g x 1 * coordinateDerivative 0 Ψ x) = 0 := by
  have hg : ∀ j, LocallyIntegrable fun x => g x j := fun j => by
    have := (hw j).2.1
    rwa [locallyIntegrableOn_univ] at this
  have h0 := (hw 0).2.2 _ (isSpatialTest_coordinateDerivative hΨ 1)
  have h1 := (hw 1).2.2 _ (isSpatialTest_coordinateDerivative hΨ 0)
  rw [coordinateDerivative_comm hΨ.1 0 1] at h0
  simp only [Measure.restrict_univ] at h0 h1
  rw [integral_sub (integrable_mul_coordinateDerivative_l267 (hg 0) hΨ 1)
    (integrable_mul_coordinateDerivative_l267 (hg 1) hΨ 0)]
  linarith

/-! ## (6.5) and (6.6) in `d = 2`: `∇S_{e,12} = Jᵀ g` -/

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)}

/-- **(6.5) and (6.6) in `d = 2`**: almost surely, almost everywhere, with
`g = a(e + ∇φ_e) − āe`, `∂₁S_{e,12} = −g₂` and `∂₂S_{e,12} = g₁` (indices `0, 1` in Lean), i.e.
`∇S_{e,12} = Jᵀ g`. The divergence of (6.6) is taken row-wise, `g_j = Σ_k ∂_k S_{jk}`, and (6.5)
gives `∇S_{11} = ∇S_{22} = 0`, `∇S_{21} = −∇S_{12}`. -/
theorem FluxCorrector.ae_grad_zero_one_eq (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (H : HomogenizationData P) {e : Vec 2} (he : euclideanNorm e = 1) {φ : Corrector P e}
    (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      S.grad a 0 1 x 0 = -(((a x).mulVec (e + φ.grad a x)) 1 - (H.homogenized.mulVec e) 1) ∧
      S.grad a 0 1 x 1 = ((a x).mulVec (e + φ.grad a x)) 0 - (H.homogenized.mulVec e) 0 := by
  filter_upwards [S.ae_hasWeakDivergence_homogenized le_rfl hΛ hP H he, S.weak_gradient,
    S.heat_selected] with a hdiv hw hsel
  have hrow : ∀ j : Fin 2, ∀ᵐ x ∂(volume : Measure (Vec 2)), ∑ k, S.grad a j k x k =
      ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j := fun j => by
    have h := HasWeakDivergence.ae_eq isOpen_univ
      (hasWeakDivergence_of_hasWeakGradient (F := fun x k => S.potential a x j k)
        (G := S.grad a j) (fun k => hw j k)) (hdiv j)
    filter_upwards [h] with x hx using hx (mem_univ x)
  filter_upwards [hrow 0, hrow 1, hsel.ae_antisymm] with x h0 h1 hanti
  simp only [Fin.sum_univ_two] at h0 h1
  have a00 := hanti 0 0 0
  have a11 := hanti 1 1 1
  have a10 := hanti 1 0 0
  constructor <;> linarith

/-! ## (4.149) for `∇S_{e,12}` -/

/-- **(4.149) for `∇S_{e,12}`** (`d = 2`, `m = 2`), the input of Steps 0 and 2 of the mirrored
proof: for `L ≥ 1`, smooth `f` supported in `B_L` and `l ∈ {1, 2}`,
`|∫ f ∂_l S_{e,12}| ≤ O_s(C L³) ‖f‖_{H²(B_L)}`, one random factor for every `f`. The form of
`NegativeSobolevCorrectorRescaled` with `∇S_{e,12}` in place of `∇φ_e`. -/
def FluxCorrectorRescaled : Prop :=
  ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ L : ℝ, 1 ≤ L → ∀ l : Fin 2,
        ∃ Z : CoefficientField 2 Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * L ^ (((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ))) ∧
          ∀ᵐ a ∂P, ∀ f : Vec 2 → ℝ, IsSpatialTest (originBall 2 L) f →
            |∫ x, f x * S.grad a 0 1 x l| ≤
              Z a * integerSobolevTestNorm 2 (originBall 2 L) f

private theorem osBound_max_zero_flux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun t => max (X t) 0) s θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  have e : ∀ t, max (max (X t) 0) 0 = max (X t) 0 := fun t => max_eq_left (le_max_right _ _)
  exact ⟨hm.max measurable_const, hs, hθ, by simpa only [e] using hint⟩

/-- **(4.149) for `∇S_{e,12}` holds**: the proof of `negativeSobolevCorrectorRescaled_holds`
with the flux term of (4.126) (`negativeSobolevCorrectorAt_holds`) at `ε = 1/(3L)` in the
direction `e/2`, and `∇S_{e,12} = Jᵀ g`, `g = a(e + ∇φ_e) − āe = 2 g_{e/2}`
(`FluxCorrector.ae_grad_zero_one_eq`, `HomogenizationData.doubleHalf`). -/
theorem fluxCorrectorRescaled_holds : FluxCorrectorRescaled := by
  intro Λ s hΛ hs0 hs2
  obtain ⟨C, hC, hP⟩ := negativeSobolevCorrectorAt_holds 2 le_rfl Λ s hΛ hs0 hs2 2
    (by norm_num)
  have hV₁ := volumeReal_originBall_one_pos (d := 2)
  refine ⟨2 * 3 ^ (((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ)) * volume.real (originBall 2 1) * C,
    mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by norm_num) _)) hV₁) hC,
    fun P hPl e he φ S L hL l => ?_⟩
  obtain ⟨H, hH⟩ := hP P hPl
  have hL0 : 0 < L := by linarith
  have hc : (0 : ℝ) < 3 * L := by linarith
  have hε : 0 < (3 * L)⁻¹ := inv_pos.mpr hc
  have hε2 : (3 * L)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hc two_pos]
    linarith
  have he2 : euclideanNorm ((1 / 2 : ℝ) • e) < 1 := by
    rw [euclideanNorm_smul_rescaled, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨Z, hZm, hZ, hae⟩ := hH _ he2 _ hε hε2
  have hK : 0 < 2 * (3 * L) ^ 2 * volume.real (originBall 2 1) * 3 ^ 2 * L ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos two_pos (pow_pos hc 2)) hV₁) (pow_pos (by norm_num) 2))
      (pow_pos hL0 2)
  refine ⟨fun a => 2 * (3 * L) ^ 2 * volume.real (originBall 2 1) * 3 ^ 2 * L ^ 2 *
      max (Z a) 0, measurable_const.mul (hZm.max measurable_const), ?_, ?_⟩
  · exact ((osBound_max_zero_flux hZ).const_mul hK).mono_scale
      (rescaled_scale_eq (d := 2) hL 2).le
  filter_upwards [hae, S.ae_grad_zero_one_eq hΛ hPl H he,
    Corrector.ae_grad_eq le_rfl hΛ.le hPl φ (H.doubleHalf.corrector e)] with a ha hs hφ f hf
  set ψ := H.corrector ((1 / 2 : ℝ) • e)
  set gH : Vec 2 → Vec 2 := fun x => (a x).mulVec ((1 / 2 : ℝ) • e + ψ.grad a x) -
    H.homogenized.mulVec ((1 / 2 : ℝ) • e) with hgH
  have hj : ∀ l' : Fin 2, negativeIntegerSobolevNorm 2 (originBall 2 1)
      (fun x => gH ((3 * L) • x) l') ≤ ENNReal.ofReal (max (Z a) 0) := fun l' => by
    have h1 : negativeIntegerSobolevNorm 2 (originBall 2 1) (fun x => gH ((3 * L) • x) l') ≤
        vectorNegativeIntegerSobolevNorm 2 (originBall 2 1)
          (fun x => (a ((3 * L)⁻¹⁻¹ • x)).mulVec ((1 / 2 : ℝ) • e + ψ.grad a ((3 * L)⁻¹⁻¹ • x)) -
            H.homogenized.mulVec ((1 / 2 : ℝ) • e)) := by
      rw [inv_inv]
      exact Finset.single_le_sum (f := fun i => negativeIntegerSobolevNorm 2 (originBall 2 1)
        (fun x => gH ((3 * L) • x) i)) (fun _ _ => zero_le) (Finset.mem_univ l')
    exact h1.trans (le_add_self.trans (ha.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have key : ∀ (l' : Fin 2) (σ : ℝ), |σ| = 1 →
      (fun x => f x * S.grad a 0 1 x l) =ᵐ[volume] (fun x => σ * 2 * (f x * gH x l')) →
      |∫ x, f x * S.grad a 0 1 x l| ≤
        2 * (3 * L) ^ 2 * volume.real (originBall 2 1) * 3 ^ 2 * L ^ 2 * max (Z a) 0 *
          integerSobolevTestNorm 2 (originBall 2 L) f := by
    intro l' σ hσ hfun
    have hmain := abs_integral_le_rescaled (G := fun x => gH x l') hL (le_max_right _ _)
      (hj l') hf
    rw [integral_congr_ae hfun, integral_const_mul, abs_mul, abs_mul, hσ, abs_two]
    calc 1 * 2 * |∫ x, f x * gH x l'|
        ≤ 2 * ((3 * L) ^ 2 * volume.real (originBall 2 1) * 3 ^ 2 * L ^ 2 * max (Z a) 0 *
          integerSobolevTestNorm 2 (originBall 2 L) f) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hmain two_pos.le
      _ = _ := by ring
  have hcomp : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ j,
      ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j = 2 * gH x j := by
    filter_upwards [hφ] with x hx j
    have hcj : ∀ i, φ.grad a x i = 2 * ψ.grad a x i := fun i => by
      rw [hx]
      exact H.doubleHalf_grad e a x i
    simp only [hgH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hcj]
    ring
  fin_cases l
  · refine key 1 (-1) (by simp) ?_
    filter_upwards [hs, hcomp] with x hsx hcx
    show f x * S.grad a 0 1 x 0 = -1 * 2 * (f x * gH x 1)
    rw [hsx.1, hcx 1]
    ring
  · refine key 0 1 (by simp) ?_
    filter_upwards [hs, hcomp] with x hsx hcx
    show f x * S.grad a 0 1 x 1 = 1 * 2 * (f x * gH x 0)
    rw [hsx.2, hcx 0]
    ring

/-! ## Item 4 of E-4.27-S6 in the `S_e` form -/

/-- Departure from the printed proof (erratum E-4.27-S6): item 4 in the S_e form. The `k`-th term of (4.159) in
the metric of `ā`, written for `S_e` as the printed proof of (6.16) asks ("mirroring the proof of
(4.7)", p. 250), is a commutator pairing almost surely:
`Y^S = ∫ η^ā ā∇G^ā · ∇S_{e,12} = ∫ Ξ_e · (Jā)∇Ψ`, `Ξ_e = (a − ā)(e + ∇φ_e)` (`p427Xi`),
`J = [[0, 1], [−1, 0]]` (`planarJ`), `∇Ψ = η^ā ∇G^ā` (`gradient_p427Psi_eq`).

Hypotheses (the `S_e` form):
* H1. (6.5) as `S + Sᵀ = const` almost surely: `∇S_{11} = ∇S_{22} = 0`, `∇S_{21} = −∇S_{12}`
  (`IsHeatSelectedFluxGradient.ae_antisymm`).
* H2. (6.6) row-wise, `Σ_k ∂_k S_{jk} = (a(e + ∇φ_e))_j − D_j`, here with the constant
  `D = āe` of the given homogenization data (`FluxCorrector.ae_hasWeakDivergence_homogenized`).
  The row-wise sign gives `∇S_{12} = Jᵀ g`, `g = a(e + ∇φ_e) − āe`
  (`FluxCorrector.ae_grad_zero_one_eq`); a column-wise divergence would flip it.
* H3. `∫ ∇φ_e · J∇Ψ = 0` for `Ψ ∈ C_c^∞`, since `∇φ_e` is the weak gradient of the corrector
  potential (`integral_weakGradient_curl_pairing_eq_zero`).

Proof: `Y^S = ∫ ā∇Ψ · Jᵀg = ∫ g · Jā∇Ψ`, `g = Ξ_e + ā∇φ_e`, and
`∫ ā∇φ_e · Jā∇Ψ = det(ā) ∫ ∇φ_e · J∇Ψ = 0` by `āJā = det(ā)J` and H3. New: the printed proof
has no `Ξ_e`; the identity replaces the corrector equation of the `φ_e` form of item 4. -/
theorem p427_flux_term_eq_integral_xi (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (H : HomogenizationData P) {e : Vec 2} (he : euclideanNorm e = 1) {φ : Corrector P e}
    (S : FluxCorrector φ) {Q : Mat 2} (hQ : IsUnit Q.det) {η : ℝ → ℝ} {a₀ b : ℝ}
    (ha₀ : 0 < a₀) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a₀ → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) :
    ∀ᵐ a ∂P, ∫ x, p427Cutoff Q η x *
        dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad a 0 1 x) =
      ∫ x, dot (p427Xi H a e x) ((planarJ * H.homogenized) *ᵥ gradient (p427Psi Q η b) x) := by
  have hΨ : IsSpatialTest Set.univ (p427Psi Q η b) := isSpatialTest_p427Psi hQ ha₀ hη h0 h1
  filter_upwards [S.ae_grad_zero_one_eq hΛ hP H he,
    Corrector.ae_grad_eq le_rfl hΛ.le hP φ (H.corrector e), (H.corrector e).harmonic,
    (H.corrector e).weak_gradient] with a hs hφψ ha hw
  set A := H.homogenized with hA
  set B : Mat 2 := planarJ * A with hB
  have hF : ∀ i, LocallyIntegrable fun x =>
      (a.field x *ᵥ (e + (H.corrector e).grad a x)) i := fun i => by
    have := ha.1 i
    rwa [locallyIntegrableOn_univ] at this
  have hg : ∀ j, LocallyIntegrable fun x => (H.corrector e).grad a x j := fun j => by
    have := (hw j).2.1
    rwa [locallyIntegrableOn_univ] at this
  -- the commutator pairing is integrable
  have hI1 : Integrable fun x => dot (p427Xi H a e x) (B *ᵥ gradient (p427Psi Q η b) x) := by
    have i1 := integrable_dot_mulVec_gradient_l267 B.transpose
      (w := fun x => a.field x *ᵥ (e + (H.corrector e).grad a x)) hF hΨ
    have i2 := integrable_dot_mulVec_gradient_l267 (B.transpose * A)
      (w := fun x => e + (H.corrector e).grad a x)
      (fun j => (locallyIntegrable_const (e j)).add (hg j)) hΨ
    refine (i1.sub i2).congr (Eventually.of_forall fun x => ?_)
    show _ = dot (p427Xi H a e x) (B *ᵥ gradient (p427Psi Q η b) x)
    have hdot : dot (p427Xi H a e x) (B *ᵥ gradient (p427Psi Q η b) x) =
        dot (B.transpose *ᵥ p427Xi H a e x) (gradient (p427Psi Q η b) x) := by
      change p427Xi H a e x ⬝ᵥ (B *ᵥ gradient (p427Psi Q η b) x) =
        (B.transpose *ᵥ p427Xi H a e x) ⬝ᵥ gradient (p427Psi Q η b) x
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [Pi.sub_apply, hdot, p427Xi, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mulVec_mulVec, hA]
  -- the curl pairing is integrable
  have hI2 : Integrable fun x => A.det * ((H.corrector e).grad a x 0 *
      coordinateDerivative 1 (p427Psi Q η b) x -
        (H.corrector e).grad a x 1 * coordinateDerivative 0 (p427Psi Q η b) x) :=
    ((integrable_mul_coordinateDerivative_l267 (hg 0) hΨ 1).sub
      (integrable_mul_coordinateDerivative_l267 (hg 1) hΨ 0)).const_mul _
  have hpt : (fun x => p427Cutoff Q η x *
      dot (A *ᵥ gradient (p427Green Q) x) (S.grad a 0 1 x)) =ᵐ[volume]
      fun x => dot (p427Xi H a e x) (B *ᵥ gradient (p427Psi Q η b) x) +
        A.det * ((H.corrector e).grad a x 0 * coordinateDerivative 1 (p427Psi Q η b) x -
          (H.corrector e).grad a x 1 * coordinateDerivative 0 (p427Psi Q η b) x) := by
    filter_upwards [hs, hφψ] with x hsx hx
    obtain ⟨hs0, hs1⟩ := hsx
    rw [hx] at hs0 hs1
    have hdet := dot_mulVec_planarJ_mul_mulVec H.symmetric ((H.corrector e).grad a x)
      (gradient (p427Psi Q η b) x)
    change _ = _ + A.det * ((H.corrector e).grad a x 0 * gradient (p427Psi Q η b) x 1 -
      (H.corrector e).grad a x 1 * gradient (p427Psi Q η b) x 0)
    rw [← hdet, gradient_p427Psi_eq Q ha₀ hη h0 b x]
    simp only [dot, Fin.sum_univ_two]
    rw [hs0, hs1]
    simp only [p427Xi, B, planarJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  rw [integral_congr_ae hpt, integral_add hI1 hI2, integral_const_mul,
    integral_weakGradient_curl_pairing_eq_zero hw hΨ, mul_zero, add_zero]

end QSH

end
