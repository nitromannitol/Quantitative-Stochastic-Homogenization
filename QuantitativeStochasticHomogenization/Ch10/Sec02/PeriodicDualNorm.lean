import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicHodge
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffProductRms
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus

/-!
# The periodic dual norm of a cut-off field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 10.8, Step 2.

For a smooth cutoff `η'` with compact support, `0 ≤ η' ≤ 1` and `|∇η'| ≤ K / R` on the cell
`□_R = (-R/2, R/2)^d`, and a function `g ∈ L²(□_R)` with finite `Ĥ⁻¹(□_R)` norm, the normalized
periodic dual norm of `η' g` is bounded by `(2 + K)` times the `Ĥ⁻¹(□_R)` norm of `g`:
`√(periodicNegNormSq R (η' g)) ≤ (2 + K) ‖g‖_{Ĥ̲⁻¹(□_R)}`.

The proof is by the Riesz representer: the real function `ψ` with Fourier coefficients
`F̂(k) / (1 + 4π²|k|²)` lies in `H¹(□_R)` (Fourier multipliers are weak derivatives), Parseval gives
`⨍ F ψ = ∑ |F̂(k)|² / (1 + 4π²|k|²)`, and the product `η' ψ` is an admissible test function for the
`Ĥ⁻¹` norm after normalization.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {R : ℝ}

/-! ## Facts on the cell and the weight -/

theorem cube_zero_eq_pi_Ioo (R : ℝ) :
    (cube (0 : Vec d) R) = Set.pi Set.univ (fun _ => Set.Ioo (-(R / 2)) (R / 2)) := by
  ext x
  simp only [cube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    Pi.zero_apply, sub_zero]
  exact forall_congr' fun i => abs_lt

theorem volume_real_cube_zero (hR : 0 < R) : volume.real (cube (0 : Vec d) R) = R ^ d := by
  rw [cube_zero_eq_pi_Ioo, measureReal_def,
    Real.volume_pi_Ioo_toReal (a := fun _ : Fin d => -(R / 2)) (b := fun _ => R / 2)
      (fun _ => by show -(R / 2) ≤ R / 2; linarith)]
  have : R / 2 - -(R / 2) = R := by ring
  simp [this]

theorem rpow_volume_real_cube_zero (hR : 0 < R) (hd : 0 < d) :
    (volume.real (cube (0 : Vec d) R)) ^ ((-1 : ℝ) / d) = R⁻¹ := by
  rw [volume_real_cube_zero hR, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have : (d : ℝ) * ((-1 : ℝ) / d) = -1 := by field_simp
  rw [this, Real.rpow_neg_one]

theorem periodicWeight_neg (k : Fin d → ℤ) : periodicWeight (-k) = periodicWeight k := by
  simp [periodicWeight]

/-! ## Testing the `Ĥ⁻¹` norm with a function of norm at most `B` -/

theorem setAverage_const_mul_hat {U : Set (Vec d)} (c : ℝ) (f : Vec d → ℝ) :
    ⨍ x in U, c * f x = c * ⨍ x in U, f x := by
  rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem abs_setAverage_mul_le_hat {U : Set (Vec d)} {f v : Vec d → ℝ} {w : Vec d → Vec d}
    {B : ℝ} (hv : H1 U v w) (hB : 0 < B) (hn : h1Norm U v w ≤ B)
    (hfin : hatNegativeSobolevNorm U f ≠ ⊤) :
    |⨍ x in U, f x * v x| ≤ B * (hatNegativeSobolevNorm U f).toReal := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = B⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact inv_pos.2 hB
  have hBc : B * c = 1 := by rw [hcdef]; exact mul_inv_cancel₀ hB.ne'
  have hv' : H1 U (fun x => c * v x) (fun x => c • w x) :=
    ⟨hv.1.const_mul c, hv.2.1.const_smul c, hv.2.2.const_mul c⟩
  have hnorm : h1Norm U (fun x => c * v x) (fun x => c • w x) = c * h1Norm U v w := by
    unfold h1Norm
    rw [scalarRms_const_mul, vectorRms_const_smul, abs_of_pos hc]
    ring
  have hn' : h1Norm U (fun x => c * v x) (fun x => c • w x) ≤ 1 := by
    rw [hnorm, ← hBc]
    exact mul_le_mul_of_nonneg_left hn hc.le |>.trans_eq (mul_comm _ _)
  have hle : ENNReal.ofReal |⨍ x in U, f x * (c * v x)| ≤ hatNegativeSobolevNorm U f :=
    le_iSup (fun w : {w : (Vec d → ℝ) × (Vec d → Vec d) //
      H1 U w.1 w.2 ∧ h1Norm U w.1 w.2 ≤ 1} =>
      ENNReal.ofReal |⨍ y in U, f y * w.1.1 y|) ⟨(fun x => c * v x, fun x => c • w x), hv', hn'⟩
  have hle' := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  have e : (fun x => f x * (c * v x)) = fun x => c * (f x * v x) := by
    funext x
    ring
  rw [e, setAverage_const_mul_hat, abs_mul, abs_of_pos hc] at hle'
  calc |⨍ x in U, f x * v x| = B * (c * |⨍ x in U, f x * v x|) := by rw [← mul_assoc, hBc, one_mul]
    _ ≤ B * (hatNegativeSobolevNorm U f).toReal := mul_le_mul_of_nonneg_left hle' hB.le

/-! ## The Riesz representer -/

theorem exists_riesz_representer_aux (hR : 0 < R) {F : Vec d → ℝ}
    (hF : MemLp (fun x => (F x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    ∃ (ψ : Vec d → ℝ) (G : Vec d → Vec d), H1 (cube (0 : Vec d) R) ψ G ∧
      ⨍ x in cube (0 : Vec d) R, F x * ψ x =
        ∑' k : Fin d → ℤ, ‖cellCoeff R (fun x => (F x : ℂ)) k‖ ^ 2 / periodicWeight k ∧
      ⨍ x in cube (0 : Vec d) R, ψ x ^ 2 ≤
        ∑' k : Fin d → ℤ, ‖cellCoeff R (fun x => (F x : ℂ)) k‖ ^ 2 / periodicWeight k ∧
      ⨍ x in cube (0 : Vec d) R, euclideanSq (G x) ≤
        (∑' k : Fin d → ℤ, ‖cellCoeff R (fun x => (F x : ℂ)) k‖ ^ 2 / periodicWeight k) /
          R ^ 2 := by
  set fh : (Fin d → ℤ) → ℂ := fun k => cellCoeff R (fun x => (F x : ℂ)) k with hfh
  have hsumf : Summable fun k => ‖fh k‖ ^ 2 := summable_sq_norm_cellCoeff hR hF
  have hω1 := one_le_periodicWeight (d := d)
  have hωpos := periodicWeight_pos (d := d)
  have hS1 : Summable fun k => ‖fh k‖ ^ 2 / periodicWeight k :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (hωpos k).le)
      (fun k => div_le_self (sq_nonneg _) (hω1 k)) hsumf
  set c : (Fin d → ℤ) → ℂ := fun k => fh k / ((periodicWeight k : ℝ) : ℂ) with hc
  have hcsq : ∀ k, ‖c k‖ ^ 2 = ‖fh k‖ ^ 2 / periodicWeight k ^ 2 := fun k => by
    simp only [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (hωpos k).le, div_pow]
  have hc_le : ∀ k, ‖c k‖ ^ 2 ≤ ‖fh k‖ ^ 2 / periodicWeight k := fun k => by
    rw [hcsq, sq (periodicWeight k), ← div_div]
    exact div_le_self (div_nonneg (sq_nonneg _) (hωpos k).le) (hω1 k)
  have hcsum : Summable fun k => ‖c k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hc_le hS1
  have hfh_neg : ∀ k, fh (-k) = conj (fh k) := fun k => by
    have h := cellCoeff_conj (R := R) (fun x => (F x : ℂ)) (-k)
    simp only [Complex.conj_ofReal, neg_neg] at h
    exact h
  have hc_neg : ∀ k, c (-k) = conj (c k) := fun k => by
    simp only [hc, hfh_neg, periodicWeight_neg, map_div₀, Complex.conj_ofReal]
  obtain ⟨ψ, hψC, hψc⟩ := exists_real_cellCoeff_eq hR c hcsum hc_neg
  have hu_norm : ∀ (l : Fin d) (k : Fin d → ℤ), ‖gradCoeff R c l k‖ ^ 2 = cellFreq R k l ^ 2 * ‖c k‖ ^ 2 := fun l k => by
    simp only [gradCoeff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hξ : ∀ k : Fin d → ℤ, ∑ l, cellFreq R k l ^ 2 ≤ periodicWeight k / R ^ 2 := fun k => by
    rw [sum_cellFreq_sq]
    unfold periodicWeight
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
  have hsu_sum : ∀ k, ∑ l, ‖gradCoeff R c l k‖ ^ 2 ≤
      ‖fh k‖ ^ 2 / periodicWeight k / R ^ 2 := fun k => by
    have hne : periodicWeight k ≠ 0 := (hωpos k).ne'
    have hRne : R ≠ 0 := hR.ne'
    simp only [hu_norm]
    rw [← Finset.sum_mul, hcsq]
    calc (∑ l, cellFreq R k l ^ 2) * (‖fh k‖ ^ 2 / periodicWeight k ^ 2)
        ≤ periodicWeight k / R ^ 2 * (‖fh k‖ ^ 2 / periodicWeight k ^ 2) :=
          mul_le_mul_of_nonneg_right (hξ k) (by positivity)
      _ = ‖fh k‖ ^ 2 / periodicWeight k / R ^ 2 := by
          field_simp
  have hb : HasSum (fun k => ‖fh k‖ ^ 2 / periodicWeight k / R ^ 2)
      ((∑' k, ‖fh k‖ ^ 2 / periodicWeight k) / R ^ 2) := hS1.hasSum.div_const (R ^ 2)
  have hsu : ∀ l, Summable fun k => ‖gradCoeff R c l k‖ ^ 2 := fun l =>
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k =>
      (Finset.single_le_sum (f := fun l => ‖gradCoeff R c l k‖ ^ 2) (fun l _ => sq_nonneg _)
        (Finset.mem_univ l)).trans (hsu_sum k)) hb.summable
  have hg : ∀ l, ∃ g : Vec d → ℝ, MemLp (fun x => (g x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) ∧
      ∀ k, cellCoeff R (fun x => (g x : ℂ)) k = gradCoeff R c l k := fun l =>
    exists_real_cellCoeff_eq hR _ (hsu l) (gradCoeff_neg c hc_neg l)
  choose g hgC hgc using hg
  refine ⟨ψ, fun x l => g l x, ?_, ?_, ?_, ?_⟩
  · refine H1_of_cellCoeff_multiplier hR (memLp_real_of_ofReal hψC)
      (fun l => memLp_real_of_ofReal (hgC l)) fun l k => ?_
    show cellCoeff R (fun x => (g l x : ℂ)) k = _
    rw [hgc l k, hψc k, two_pi_I_div_eq]
    rfl
  · have h := hasSum_average_mul hR hF hψC
    have e : ∀ k, conj (cellCoeff R (fun x => (F x : ℂ)) k) *
        cellCoeff R (fun x => (ψ x : ℂ)) k = ((‖fh k‖ ^ 2 / periodicWeight k : ℝ) : ℂ) :=
      fun k => by
        rw [hψc k]
        show conj (fh k) * (fh k / ((periodicWeight k : ℝ) : ℂ)) = _
        rw [mul_div_assoc', conj_mul_self_eq, Complex.ofReal_div]
    simp only [e] at h
    exact (Complex.hasSum_ofReal.1 h).tsum_eq.symm
  · rw [average_sq_eq_tsum hR hψC]
    simp only [hψc]
    exact Summable.tsum_le_tsum hc_le hcsum hS1
  · show ⨍ x in cube (0 : Vec d) R, euclideanSq (fun l => g l x) ≤ _
    have hsq : ∀ x, euclideanSq (fun l => g l x) = ∑ l, g l x ^ 2 := fun x => by
      simp only [euclideanSq, dot, sq]
    simp only [hsq]
    have hint : ∀ l ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x => g l x ^ 2)
        ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := fun l _ =>
      (memLp_real_of_ofReal (hgC l)).integrable_sq
    have e1 : ⨍ x in cube (0 : Vec d) R, ∑ l, g l x ^ 2 =
        ∑ l, ⨍ x in cube (0 : Vec d) R, g l x ^ 2 := by
      simp only [setAverage_eq, smul_eq_mul, ← Finset.mul_sum]
      rw [integral_finsetSum _ hint]
    rw [e1]
    have hl : ∀ l, ⨍ x in cube (0 : Vec d) R, g l x ^ 2 = ∑' k, ‖gradCoeff R c l k‖ ^ 2 :=
      fun l => by
        rw [average_sq_eq_tsum hR (hgC l)]
        simp only [hgc l]
    simp only [hl]
    have h1 : HasSum (fun k => ∑ l, ‖gradCoeff R c l k‖ ^ 2)
        (∑ l, ∑' k, ‖gradCoeff R c l k‖ ^ 2) := hasSum_sum fun l _ => (hsu l).hasSum
    exact hasSum_le hsu_sum h1 hb

/-- The Riesz representer of the periodic dual norm: a function `ψ ∈ H¹(□_R)` with
`⨍ F ψ = N / R²`, `⨍ ψ² ≤ N / R²` and `⨍ |∇ψ|² ≤ N / R⁴`, where `N` is the squared periodic dual
norm of `F`. -/
theorem exists_riesz_representer (hR : 0 < R) {F : Vec d → ℝ}
    (hF : MemLp (fun x => (F x : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R))) :
    ∃ (ψ : Vec d → ℝ) (G : Vec d → Vec d), H1 (cube (0 : Vec d) R) ψ G ∧
      ⨍ x in cube (0 : Vec d) R, F x * ψ x = periodicNegNormSq R F / R ^ 2 ∧
      ⨍ x in cube (0 : Vec d) R, ψ x ^ 2 ≤ periodicNegNormSq R F / R ^ 2 ∧
      ⨍ x in cube (0 : Vec d) R, euclideanSq (G x) ≤ periodicNegNormSq R F / R ^ 4 := by
  obtain ⟨ψ, G, h1, h2, h3, h4⟩ := exists_riesz_representer_aux hR hF
  have hRne : R ≠ 0 := hR.ne'
  refine ⟨ψ, G, h1, ?_, ?_, ?_⟩
  · rw [h2, periodicNegNormSq_eq]
    field_simp
  · refine h3.trans (le_of_eq ?_)
    rw [periodicNegNormSq_eq]
    field_simp
  · refine h4.trans (le_of_eq ?_)
    rw [periodicNegNormSq_eq]
    field_simp <;> ring

/-! ## The comparison with the `Ĥ⁻¹` norm -/

/-- **The periodic dual norm of a cut-off field** (AKM Lemma 10.8, Step 2). If `η'` is smooth with
compact support, `|η'| ≤ 1` and `|∇η'| ≤ K / R` on the cell `□_R`, and `g ∈ L²(□_R)` has finite
`Ĥ⁻¹(□_R)` norm, then `‖η' g‖_{periodic dual} ≤ (2 + K) ‖g‖_{Ĥ̲⁻¹(□_R)}`. The dimension is
positive: for `d = 0` the normalization of the `H¹` norm degenerates. -/
theorem periodicNegNormSq_cutoff_le (hR : 0 < R) (hd : 0 < d) {K : ℝ} (hK : 0 ≤ K)
    {η' gj : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η') (hηc : HasCompactSupport η')
    (hη1 : ∀ x ∈ cube (0 : Vec d) R, |η' x| ≤ 1)
    (hηK : ∀ x ∈ cube (0 : Vec d) R, euclideanNorm (gradient η' x) ≤ K / R)
    (hgj : MemLp gj 2 ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hfin : hatNegativeSobolevNorm (cube (0 : Vec d) R) gj ≠ ⊤) :
    Real.sqrt (periodicNegNormSq R (fun x => η' x * gj x)) ≤
      (2 + K) * (hatNegativeSobolevNorm (cube (0 : Vec d) R) gj).toReal := by
  have hFr : MemLp (fun x => η' x * gj x) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    memLp_mul_of_ae_abs_le hη.continuous.aestronglyMeasurable hgj zero_le_one
      (ae_restrict_of_forall_mem (measurableSet_cube 0 R) hη1)
  have hFc : MemLp (fun x => ((η' x * gj x : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := hFr.ofReal
  obtain ⟨ψ, G, hH1, hpair, hψ2, hG2⟩ := exists_riesz_representer hR hFc
  obtain ⟨N, hNdef⟩ : ∃ N, N = periodicNegNormSq R (fun x => η' x * gj x) := ⟨_, rfl⟩
  rw [← hNdef] at hpair hψ2 hG2 ⊢
  have hN0 : 0 ≤ N := by
    rw [hNdef, periodicNegNormSq_eq]
    exact mul_nonneg (sq_nonneg R)
      (tsum_nonneg fun k => div_nonneg (sq_nonneg _) (periodicWeight_pos k).le)
  have hRne : R ≠ 0 := hR.ne'
  obtain ⟨P, hPdef⟩ : ∃ P, P = Real.sqrt N := ⟨_, rfl⟩
  rw [← hPdef]
  have hP0 : 0 ≤ P := by rw [hPdef]; exact Real.sqrt_nonneg _
  have hPsq : P ^ 2 = N := by rw [hPdef]; exact Real.sq_sqrt hN0
  have hsq2 : Real.sqrt (N / R ^ 2) = P / R := by
    rw [Real.sqrt_div hN0, Real.sqrt_sq hR.le, hPdef]
  have hsq4 : Real.sqrt (N / R ^ 4) = P / R ^ 2 := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_div hN0, Real.sqrt_sq (sq_nonneg R), hPdef]
  have hsc : scalarRms volume (cube (0 : Vec d) R) ψ ≤ P / R := by
    unfold scalarRms
    rw [← hsq2]
    exact Real.sqrt_le_sqrt hψ2
  have hvec : vectorRms volume (cube (0 : Vec d) R) G ≤ P / R ^ 2 := by
    unfold vectorRms
    rw [← hsq4]
    exact Real.sqrt_le_sqrt hG2
  have hηb : ∃ C, ∀ x, ‖η' x‖ ≤ C := hη.continuous.bounded_above_of_compact_support hηc
  have hηg : ∃ C, ∀ x, ‖fderiv ℝ η' x‖ ≤ C :=
    (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hηc.fderiv (𝕜 := ℝ))
  have hv : H1 (cube (0 : Vec d) R) (fun x => η' x * ψ x)
      (fun x => η' x • G x + ψ x • gradient η' x) := H1.smooth_mul hH1 hη hηb hηg
  have hKR : 0 ≤ K / R := div_nonneg hK hR.le
  have hnorm := h1Norm_cutoff_le (measurableSet_cube 0 R) (volume_cube_zero_ne_zero hR)
    (volume_cube_zero_lt_top (d := d) R).ne (hη.of_le (by simp)) hH1.1 hH1.2.1 hKR hη1 hηK
  have hnormB : h1Norm (cube (0 : Vec d) R) (fun x => η' x * ψ x)
      (fun x => η' x • G x + ψ x • gradient η' x) ≤ (2 + K) * P / R ^ 2 := by
    refine hnorm.trans ?_
    rw [rpow_volume_real_cube_zero hR hd]
    calc vectorRms volume (cube (0 : Vec d) R) G +
          (R⁻¹ + K / R) * scalarRms volume (cube (0 : Vec d) R) ψ
        ≤ P / R ^ 2 + (R⁻¹ + K / R) * (P / R) :=
          add_le_add hvec (mul_le_mul_of_nonneg_left hsc (by positivity))
      _ = (2 + K) * P / R ^ 2 := by field_simp; ring
  rcases hP0.eq_or_lt with hP | hP
  · rw [← hP]
    exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
  · have hB : 0 < (2 + K) * P / R ^ 2 := by positivity
    have key : |⨍ x in cube (0 : Vec d) R, gj x * (η' x * ψ x)| ≤
        (2 + K) * P / R ^ 2 * (hatNegativeSobolevNorm (cube (0 : Vec d) R) gj).toReal :=
      abs_setAverage_mul_le_hat hv hB hnormB hfin
    have e : ⨍ x in cube (0 : Vec d) R, gj x * (η' x * ψ x) = N / R ^ 2 := by
      rw [← hpair]
      congr 1
      funext x
      ring
    rw [e, abs_of_nonneg (div_nonneg hN0 (sq_nonneg R)), ← hPsq] at key
    have hR2 : 0 < R ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hR2] at key
    refine le_of_mul_le_mul_left ?_ hP
    nlinarith [key]

end QSH
