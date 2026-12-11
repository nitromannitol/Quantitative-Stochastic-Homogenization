import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersReverseHolderBoundary
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEnergyAssembly

/-!
# Section 8.2, (8.17): the reverse Hölder inequality on every backward cylinder

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19157).

Filled gap: the book cites [7, Proposition B.2] for (8.17) and gives no proof (AKM 19159-19162).
No printed step is replaced. This file puts together the three cases of the reverse Hölder
inequality for the zero extensions (`zeroExt`) of `∇v` and `F` outside `U × (t₀, t₁)`:

* the term `(⨍_{Q_{4r}} |G|₀)²`, `G = ā∇v + F`, of the interior and the initial cases is bounded
  by `2Λ² (⨍_{Q_{4r}} |∇v|₀^{2_*})^{2/2_*} + 2 ⨍_{Q_{4r}} |F|₀²`
  (`sq_setAverage_zeroExt_flux_le`), from `|āξ| ≤ Λ |ξ|` (`euclideanSq_mulVec_le_brh`) and
  Jensen's inequality;
* `parabolicBackwardReverseHolder`: for every backward cylinder `Q_{2r}(x, s)` with `s < t₁` there
  is `ρ ∈ [2r, 4r]` with
  `⨍_{Q_ρ} |∇v|₀² ≤ θ ⨍_{Q_{4ρ}} |∇v|₀²
    + C_θ ((⨍_{Q_{4ρ}} |∇v|₀^{2_*})^{2/2_*} + ⨍_{Q_{4ρ}} |F|₀²)`:
  `ρ = 2r` with the interior (`parabolicInteriorReverseHolder`) or the initial
  (`parabolicInitialReverseHolder`) case when `B_{8r}(x) ⊆ U`, and `ρ = 4r` with the lateral case
  (`parabolicLateralReverseHolder`) when `B_{8r}(x) ⊄ U`, through the exterior density of `U` at
  the scale `16r`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary bounds -/

/-- The supremum norm of `Vec d` is at most the Euclidean norm. -/
theorem norm_le_euclideanNorm_brh (w : Vec d) : ‖w‖ ≤ euclideanNorm w := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have hs : euclideanSq w = ∑ j, w j * w j := rfl
  rw [hs, sq]
  exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
    (Finset.mem_univ i)

/-- `|āξ|² ≤ Λ² |ξ|²` for a symmetric `ā` with `|ξ|² ≤ ξ · āξ ≤ Λ |ξ|²`: with `w = āξ`,
`0 ≤ (w - Λξ) · ā(w - Λξ) ≤ Λ|w|² - 2Λ|w|² + Λ³|ξ|²`. -/
theorem euclideanSq_mulVec_le_brh {aBar : Mat d} (hsym : aBar.transpose = aBar) {Λ : ℝ}
    (hā : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) (ξ : Vec d) :
    euclideanSq (aBar.mulVec ξ) ≤ Λ ^ 2 * euclideanSq ξ := by
  obtain ⟨w, hw⟩ : ∃ w, w = aBar.mulVec ξ := ⟨_, rfl⟩
  rw [← hw]
  have hξ0 : 0 ≤ euclideanSq ξ := euclideanSq_nonneg_coords ξ
  have hw0 : 0 ≤ euclideanSq w := euclideanSq_nonneg_coords w
  have hww := hā w
  by_cases hΛ : Λ < 1
  · have h1 : euclideanSq w ≤ 0 := by nlinarith [hww.1, hww.2]
    nlinarith [sq_nonneg Λ]
  have hΛ1 : 1 ≤ Λ := not_lt.1 hΛ
  have hsymm : ∀ g e : Vec d, (aBar.mulVec g) ⬝ᵥ e = g ⬝ᵥ (aBar.mulVec e) := fun g e => by
    calc (aBar.mulVec g) ⬝ᵥ e = (Matrix.vecMul g aBar.transpose) ⬝ᵥ e := by
          rw [Matrix.vecMul_transpose]
      _ = g ⬝ᵥ (aBar.transpose.mulVec e) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = g ⬝ᵥ (aBar.mulVec e) := by rw [hsym]
  have h0 : 0 ≤ (w - Λ • ξ) ⬝ᵥ aBar.mulVec (w - Λ • ξ) :=
    (euclideanSq_nonneg_coords _).trans (hā _).1
  have e1 : ξ ⬝ᵥ aBar.mulVec w = w ⬝ᵥ w := by rw [← hsymm, ← hw]
  have e2 : w ⬝ᵥ aBar.mulVec ξ = w ⬝ᵥ w := by rw [← hw]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, e1, e2] at h0
  have hww2 : w ⬝ᵥ aBar.mulVec w ≤ Λ * (w ⬝ᵥ w) := hww.2
  have hξξ : ξ ⬝ᵥ aBar.mulVec ξ ≤ Λ * (ξ ⬝ᵥ ξ) := (hā ξ).2
  have hsw : euclideanSq w = w ⬝ᵥ w := rfl
  have hsξ : euclideanSq ξ = ξ ⬝ᵥ ξ := rfl
  rw [hsw, hsξ]
  have key : Λ * (w ⬝ᵥ w) ≤ Λ * (Λ ^ 2 * (ξ ⬝ᵥ ξ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hξξ (sq_nonneg Λ)]
  exact le_of_mul_le_mul_left key (by linarith)

/-- `|āξ| ≤ |Λ| |ξ|`. -/
theorem euclideanNorm_mulVec_le_brh {aBar : Mat d} (hsym : aBar.transpose = aBar) {Λ : ℝ}
    (hā : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) (ξ : Vec d) :
    euclideanNorm (aBar.mulVec ξ) ≤ |Λ| * euclideanNorm ξ := by
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg Λ)]
  exact Real.sqrt_le_sqrt (euclideanSq_mulVec_le_brh hsym hā ξ)

theorem setAverage_nonneg_brh {Q : Set (Vec d × ℝ)} {f : Vec d × ℝ → ℝ} (h0 : ∀ z, 0 ≤ f z) :
    0 ≤ ⨍ z in Q, f z := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg h0)

/-- **Jensen's inequality** in the form `(⨍_Q h)² ≤ (⨍_Q h^p)^{2/p}`, `h ≥ 0`, `p ≥ 1`. -/
theorem sq_setAverage_le_rpow_brh {Q : Set (Vec d × ℝ)} (hQ0 : volume Q ≠ 0)
    (hQt : volume Q ≠ ⊤) {h : Vec d × ℝ → ℝ} (h0 : ∀ z, 0 ≤ h z) {p : ℝ} (hp : 1 ≤ p)
    (hi : IntegrableOn h Q) (hip : IntegrableOn (fun z => h z ^ p) Q) :
    (⨍ z in Q, h z) ^ 2 ≤ (⨍ z in Q, h z ^ p) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hA0 : 0 ≤ ⨍ z in Q, h z := setAverage_nonneg_brh h0
  have hJ : (⨍ z in Q, h z) ^ p ≤ ⨍ z in Q, h z ^ p :=
    ConvexOn.map_set_average_le (convexOn_rpow hp)
      (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici hQ0 hQt
      (Eventually.of_forall fun z => (h0 z : h z ∈ Ici (0 : ℝ))) hi hip
  have e : p * (2 / p) = 2 := by field_simp
  calc (⨍ z in Q, h z) ^ 2 = ((⨍ z in Q, h z) ^ p) ^ (2 / p) := by
        rw [← Real.rpow_mul hA0, e, Real.rpow_two]
    _ ≤ (⨍ z in Q, h z ^ p) ^ (2 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hJ (by positivity)

/-! ## Zero extensions on cylinders -/

/-- On a set `Q ⊆ U × (t₀, t₁)` the averages of a zero extension are those of the function. -/
theorem setAverage_zeroExt_of_subset {U : Set (Vec d)} {t₀ t₁ : ℝ} {Q : Set (Vec d × ℝ)}
    (hQ : MeasurableSet Q) (hQΩ : Q ⊆ U ×ˢ Ioo t₀ t₁) (f : Vec d × ℝ → ℝ) :
    ⨍ z in Q, zeroExt U t₀ t₁ f z = ⨍ z in Q, f z := by
  have h : ∫ z in Q, zeroExt U t₀ t₁ f z = ∫ z in Q, f z :=
    setIntegral_congr_fun hQ fun z hz => by
      unfold zeroExt
      exact indicator_of_mem (hQΩ hz) f
  rw [setAverage_eq, setAverage_eq, h]

theorem integrableOn_euclideanSq_of_memLp_brh {Ω : Set (Vec d × ℝ)} {F : Vec d × ℝ → Vec d}
    (hF : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict Ω)) :
    IntegrableOn (fun z => euclideanSq (F z)) Ω := by
  have hsqsum : ∀ g : Vec d, euclideanSq g = ∑ i, g i ^ 2 := fun g => by
    simp only [euclideanSq, dot, sq]
  simp only [hsqsum]
  exact integrable_finsetSum _ fun i _ => (hF i).integrable_sq

/-- The zero extension of `|G|` is in `L²(ℝ^d × ℝ)` when `|G|² ∈ L¹(U × (t₀, t₁))`. -/
theorem memLp_zeroExt_norm_of_sq {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {G : Vec d × ℝ → Vec d}
    (hsqU : IntegrableOn (fun z => euclideanSq (G z)) (U ×ˢ Ioo t₀ t₁)) :
    MemLp (zeroExt U t₀ t₁ (fun z => euclideanNorm (G z))) 2 volume := by
  have hnsq : ∀ z, euclideanNorm (G z) ^ 2 = euclideanSq (G z) := fun z =>
    Real.sq_sqrt (euclideanSq_nonneg_coords _)
  have hn2Ω : IntegrableOn (fun z => euclideanNorm (G z) ^ 2) (U ×ˢ Ioo t₀ t₁) := by
    simp only [hnsq]; exact hsqU
  exact memLp_zeroExt hU ((memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hsqU.aestronglyMeasurable)).2 hn2Ω)

theorem volume_parabolicCylinderAt_ne_zero_brh (x : Vec d) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (parabolicCylinderAt x s ρ) ≠ 0 := by
  rw [parabolicCylinderAt, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
    sub_sub_cancel]
  exact mul_ne_zero (volume_ball_ne_zero' x hρ) (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-! ## The flux term -/

/-- **The `L¹` term of the flux.** With `G = ā∇v + F`,
`(⨍_Q |G|₀)² ≤ 2Λ² (⨍_Q |∇v|₀^{2_*})^{2/2_*} + 2 ⨍_Q |F|₀²` on every `Q` with `0 < |Q| < ∞`:
`|G| ≤ |Λ| |∇v| + |F|` (`euclideanNorm_mulVec_le_brh`) and Jensen's inequality
(`sq_setAverage_le_rpow_brh`) with the exponents `2_*` and `2`.
Filled gap: a step of (8.17), which the book cites (AKM 19150-19162); route of Theorem C.7. -/
theorem sq_setAverage_zeroExt_flux_le {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ Λ : ℝ}
    {aBar : Mat d} (hsym : aBar.transpose = aBar)
    (hā : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {F : Vec d × ℝ → Vec d}
    (hF : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    {Q : Set (Vec d × ℝ)} (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤) :
    (⨍ z in Q, zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z) ^ 2 ≤
      2 * Λ ^ 2 * (⨍ z in Q, zeroExt U t₀ t₁
        (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d) z) ^
          (2 / lowerSobolevExponent d) +
      2 * ⨍ z in Q, zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQt
  obtain ⟨p, hpdef⟩ : ∃ p, p = lowerSobolevExponent d := ⟨_, rfl⟩
  rw [← hpdef]
  have hp1 : 1 ≤ p := by rw [hpdef]; exact one_le_lowerSobolevExponent d
  have hp2 : p < 2 := by rw [hpdef]; exact lowerSobolevExponent_lt_two d
  have hp0 : 0 < p := by linarith
  obtain ⟨n, hn⟩ : ∃ n : Vec d × ℝ → ℝ,
      n = zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Vec d × ℝ → ℝ,
      m = zeroExt U t₀ t₁ (fun z => euclideanNorm (F z)) := ⟨_, rfl⟩
  have hn0 : ∀ z, 0 ≤ n z := fun z => by
    rw [hn]; exact zeroExt_nonneg U t₀ t₁ (fun z => euclideanNorm_nonneg' _) z
  have hm0 : ∀ z, 0 ≤ m z := fun z => by
    rw [hm]; exact zeroExt_nonneg U t₀ t₁ (fun z => euclideanNorm_nonneg' _) z
  have hnL : MemLp n 2 (volume.restrict Q) := by
    rw [hn]; exact (memLp_zeroExt_norm_grad hU v).mono_measure Measure.restrict_le_self
  have hmL : MemLp m 2 (volume.restrict Q) := by
    rw [hm]
    exact (memLp_zeroExt_norm_of_sq hU (integrableOn_euclideanSq_of_memLp_brh hF)).mono_measure
      Measure.restrict_le_self
  have hn1 : IntegrableOn n Q := hnL.integrable one_le_two
  have hm1 : IntegrableOn m Q := hmL.integrable one_le_two
  have hpo : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2.le
  have hnp : IntegrableOn (fun z => n z ^ p) Q := by
    have h := (hnL.mono_exponent hpo).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (Eventually.of_forall fun z => by
      show |n z| ^ p = n z ^ p
      rw [abs_of_nonneg (hn0 z)])
  have hm2 : IntegrableOn (fun z => m z ^ (2 : ℝ)) Q := by
    simp only [Real.rpow_two]; exact hmL.integrable_sq
  have hJn := sq_setAverage_le_rpow_brh hQ0 hQt hn0 hp1 hn1 hnp
  have hJm := sq_setAverage_le_rpow_brh hQ0 hQt hm0 one_le_two hm1 hm2
  rw [div_self two_ne_zero, Real.rpow_one] at hJm
  have hnpe : (fun z => n z ^ p) = zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ p) :=
    funext fun z => by rw [hn, zeroExt_rpow U t₀ t₁ _ hp0.ne']
  have hm2e : (fun z => m z ^ (2 : ℝ)) = zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) :=
    funext fun z => by rw [Real.rpow_two, hm, zeroExt_norm_sq U t₀ t₁ F z]
  rw [hnpe] at hJn
  rw [hm2e] at hJm
  -- the pointwise bound `|G|₀ ≤ |Λ| |∇v|₀ + |F|₀` and its average
  have hpt : ∀ z, zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z ≤
      |Λ| * n z + m z := by
    intro z
    rw [hn, hm]
    unfold zeroExt
    by_cases hz : z ∈ U ×ˢ Ioo t₀ t₁
    · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz]
      calc ‖aBar.mulVec (v.grad z) + F z‖ ≤ ‖aBar.mulVec (v.grad z)‖ + ‖F z‖ := norm_add_le _ _
        _ ≤ euclideanNorm (aBar.mulVec (v.grad z)) + euclideanNorm (F z) :=
            add_le_add (norm_le_euclideanNorm_brh _) (norm_le_euclideanNorm_brh _)
        _ ≤ |Λ| * euclideanNorm (v.grad z) + euclideanNorm (F z) := by
            gcongr; exact euclideanNorm_mulVec_le_brh hsym hā _
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, indicator_of_notMem hz]
      simp
  have hA : ⨍ z in Q, zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z ≤
      |Λ| * (⨍ z in Q, n z) + ⨍ z in Q, m z := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hI : ∫ z in Q, zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z ≤
        ∫ z in Q, (|Λ| * n z + m z) :=
      integral_mono_of_nonneg
        (Eventually.of_forall fun z => zeroExt_nonneg U t₀ t₁ (fun z => norm_nonneg _) z)
        ((hn1.const_mul _).add hm1) (Eventually.of_forall hpt)
    rw [integral_add (hn1.const_mul _) hm1, integral_const_mul] at hI
    have h' := mul_le_mul_of_nonneg_left hI
      (inv_nonneg.mpr (measureReal_nonneg (μ := volume) (s := Q)))
    calc _ ≤ (volume.real Q)⁻¹ * (|Λ| * (∫ z in Q, n z) + ∫ z in Q, m z) := h'
      _ = _ := by ring
  have hA0 : 0 ≤ ⨍ z in Q, zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z :=
    setAverage_nonneg_brh fun z => zeroExt_nonneg U t₀ t₁ (fun z => norm_nonneg _) z
  have ha₁ : 0 ≤ ⨍ z in Q, n z := setAverage_nonneg_brh hn0
  have ha₂ : 0 ≤ ⨍ z in Q, m z := setAverage_nonneg_brh hm0
  have h1 := pow_le_pow_left₀ hA0 hA 2
  have h2 : (|Λ| * (⨍ z in Q, n z) + ⨍ z in Q, m z) ^ 2 ≤
      2 * Λ ^ 2 * (⨍ z in Q, n z) ^ 2 + 2 * (⨍ z in Q, m z) ^ 2 := by
    have habs : |Λ| ^ 2 = Λ ^ 2 := sq_abs Λ
    nlinarith [sq_nonneg (|Λ| * (⨍ z in Q, n z) - ⨍ z in Q, m z)]
  nlinarith [mul_le_mul_of_nonneg_left hJn (by positivity : (0 : ℝ) ≤ 2 * Λ ^ 2)]

/-! ## The three cases together -/

theorem reverseHolder_combine_arith {Y X P Φ G2 θ C M Λ : ℝ} (hC : 0 ≤ C) (hCM : C ≤ M)
    (hP : 0 ≤ P) (hΦ : 0 ≤ Φ) (hG0 : 0 ≤ G2) (hG : G2 ≤ 2 * Λ ^ 2 * P + 2 * Φ)
    (h : Y ≤ θ * X + C * (P + G2 + Φ)) : Y ≤ θ * X + M * (3 + 2 * Λ ^ 2) * (P + Φ) := by
  have h1 : P + G2 + Φ ≤ (3 + 2 * Λ ^ 2) * (P + Φ) := by
    nlinarith [mul_nonneg (sq_nonneg Λ) hΦ]
  have h2 : C * (P + G2 + Φ) ≤ M * ((3 + 2 * Λ ^ 2) * (P + Φ)) :=
    mul_le_mul hCM h1 (by linarith) (hC.trans hCM)
  calc Y ≤ θ * X + C * (P + G2 + Φ) := h
    _ ≤ θ * X + M * ((3 + 2 * Λ ^ 2) * (P + Φ)) := by linarith
    _ = θ * X + M * (3 + 2 * Λ ^ 2) * (P + Φ) := by ring

/-- **The reverse Hölder inequality on every backward cylinder** (`d ≥ 2`), for the zero
extensions of `∇v` and `F`, `v ∈ H¹_par,⊔(I × U)`, `∂ₜv = ∇·(ā∇v + F)`, when `U` has exterior
density `a` at every scale (`a |B_{2r}(x)| ≤ |B_{2r}(x) \ U|` whenever `B_r(x) ⊄ U`). For
`θ > 0` there is `C_θ` (depending on `θ, a, Λ, d`) such that for every `x`, `r > 0` and `s < t₁`
there is `ρ ∈ [2r, 4r]` with
`⨍_{Q_ρ(x,s)} |∇v|₀² ≤ θ ⨍_{Q_{4ρ}(x,s)} |∇v|₀² +`
`C_θ ((⨍_{Q_{4ρ}(x,s)} |∇v|₀^{2_*})^{2/2_*} + ⨍_{Q_{4ρ}(x,s)} |F|₀²)`.

Filled gap (AKM 19150-19162): if `B_{8r}(x) ⊆ U`, the interior case
(`parabolicInteriorReverseHolder`, when `t₀ < s - 64r²`) or the initial case
(`parabolicInitialReverseHolder`) at `ρ = 2r`, with the flux term bounded by
`sq_setAverage_zeroExt_flux_le`; otherwise the lateral case (`parabolicLateralReverseHolder`) at
`ρ = 4r`, with the density at the scale `16r`. -/
theorem parabolicBackwardReverseHolder (hd : 2 ≤ d) (Λ : ℝ) {θ a : ℝ} (hθ : 0 < θ)
    (ha : 0 < a) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ (U : Set (Vec d)), IsOpen U → volume U ≠ ⊤ →
    (∀ (x : Vec d) (r : ℝ), 0 < r → ¬ ball x r ⊆ U →
      a * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U)) →
    ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (s r : ℝ), 0 < r → s < t₁ → ∃ ρ : ℝ, 2 * r ≤ ρ ∧ ρ ≤ 4 * r ∧
      ⨍ z in parabolicCylinderAt x s ρ, zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z ≤
        θ * (⨍ z in parabolicCylinderAt x s (4 * ρ),
          zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z) +
        Cθ * ((⨍ z in parabolicCylinderAt x s (4 * ρ),
              zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d) z) ^
              (2 / lowerSobolevExponent d) +
          ⨍ z in parabolicCylinderAt x s (4 * ρ),
            zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z) := by
  obtain ⟨Ci, hCi, hint⟩ := parabolicInteriorReverseHolder (d := d) (by omega) Λ hθ
  obtain ⟨Cn, hCn, hini⟩ := parabolicInitialReverseHolder (d := d)
    parabolicDirichletZeroCutoffEnergy (by omega) Λ hθ
  obtain ⟨Cl, hCl, hlat⟩ := parabolicLateralReverseHolder (d := d)
    parabolicDirichletZeroCutoffEnergy hd Λ hθ ha
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max Ci (max Cn Cl) := ⟨_, rfl⟩
  have hCiM : Ci ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hCnM : Cn ≤ M := by rw [hMdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hClM : Cl ≤ M := by rw [hMdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 < M := hCi.trans_le hCiM
  refine ⟨M * (3 + 2 * Λ ^ 2), by positivity, ?_⟩
  intro U hU hUt hden t₀ t₁ ht aBar hsym hā v F hF hv hsol x s r hr hs
  have hr2 : 0 < 2 * r := by linarith
  have hQm : ∀ ρ, MeasurableSet (parabolicCylinderAt x s ρ) :=
    measurableSet_parabolicCylinderAt x s
  have hP0 : ∀ ρ, 0 ≤ (⨍ z in parabolicCylinderAt x s ρ, zeroExt U t₀ t₁
      (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d) z) ^
        (2 / lowerSobolevExponent d) := fun ρ =>
    Real.rpow_nonneg (setAverage_nonneg_brh fun z =>
      zeroExt_nonneg U t₀ t₁ (fun z => Real.rpow_nonneg (euclideanNorm_nonneg' _) _) z) _
  have hΦ0 : ∀ ρ, 0 ≤ ⨍ z in parabolicCylinderAt x s ρ,
      zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z := fun ρ =>
    setAverage_nonneg_brh fun z => zeroExt_nonneg U t₀ t₁ (fun z => euclideanSq_nonneg_coords _) z
  by_cases hB : ball x (4 * (2 * r)) ⊆ U
  · refine ⟨2 * r, le_rfl, by linarith, ?_⟩
    have hQ0 : volume (parabolicCylinderAt x s (4 * (2 * r))) ≠ 0 :=
      volume_parabolicCylinderAt_ne_zero_brh x s (by linarith)
    have hQt := volume_parabolicCylinderAt_ne_top_rh x s (4 * (2 * r))
    have hG := sq_setAverage_zeroExt_flux_le hU hsym hā v hF hQ0 hQt
    by_cases ht0 : t₀ < s - (4 * (2 * r)) ^ 2
    · -- the interior case
      have hsub : ∀ ρ, 0 ≤ ρ → ρ ≤ 4 * (2 * r) →
          parabolicCylinderAt x s ρ ⊆ U ×ˢ Ioo t₀ t₁ := by
        rintro ρ hρ0 hρ ⟨y, σ⟩ ⟨hy, hσ1, hσ2⟩
        have hy' : euclideanNorm (y - x) < ρ := hy
        have hρ2 : ρ ^ 2 ≤ (4 * (2 * r)) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
        exact ⟨hB (show euclideanNorm (y - x) < 4 * (2 * r) from lt_of_lt_of_le hy' hρ),
          by linarith, by linarith⟩
      have hs2 := hsub (2 * r) hr2.le (by linarith)
      have hs8 := hsub (4 * (2 * r)) (by linarith) le_rfl
      have c1 := setAverage_zeroExt_of_subset (hQm _) hs2 (fun z => euclideanSq (v.grad z))
      have c2 := setAverage_zeroExt_of_subset (hQm _) hs8 (fun z => euclideanSq (v.grad z))
      have c3 := setAverage_zeroExt_of_subset (hQm _) hs8
        (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d)
      have c4 := setAverage_zeroExt_of_subset (hQm _) hs8
        (fun z => ‖aBar.mulVec (v.grad z) + F z‖)
      have c5 := setAverage_zeroExt_of_subset (hQm _) hs8 (fun z => euclideanSq (F z))
      have hres := hint U hU hUt t₀ t₁ ht aBar hsym hā v F hF hsol x s (2 * r) hr2 hB ht0 hs
      rw [← c1, ← c2, ← c3, ← c4, ← c5] at hres
      exact reverseHolder_combine_arith hCi.le hCiM (hP0 _) (hΦ0 _) (sq_nonneg _) hG hres
    · -- the initial case
      have hres := hini U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x s (2 * r) hr2 hB
        (not_lt.1 ht0) hs
      exact reverseHolder_combine_arith hCn.le hCnM (hP0 _) (hΦ0 _) (sq_nonneg _) hG hres
  · -- the lateral case
    refine ⟨4 * r, by linarith, le_rfl, ?_⟩
    have hden' := hden x (4 * (2 * r)) (by linarith) hB
    have e : 2 * (4 * (2 * r)) = 4 * (4 * r) := by ring
    rw [e] at hden'
    have hres := hlat U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x s (4 * r) (by linarith) hden'
    exact reverseHolder_combine_arith (G2 := 0) hCl.le hClM (hP0 _) (hΦ0 _) le_rfl
      (add_nonneg (mul_nonneg (by positivity) (hP0 _)) (mul_nonneg (by norm_num) (hΦ0 _)))
      (by rw [add_zero]; exact hres)

end QSH
