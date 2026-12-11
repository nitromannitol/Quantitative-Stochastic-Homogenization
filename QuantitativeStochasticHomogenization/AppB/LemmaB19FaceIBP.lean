import QuantitativeStochasticHomogenization.AppB.LemmaB19Periodic
import QuantitativeStochasticHomogenization.AppD.ProductDerivatives

/-!
# Lemma B.19, step P5: integration by parts on `(0, 1)^d` against tests vanishing on two faces

For `φ ∈ H¹(□)`, `□ = (0, 1)^d`, and a smooth `ψ` with `ψ` and `∂_l ψ` bounded and
`|ψ(y)| ⩽ L min(y_l, 1 - y_l)` on `□` (so `ψ` vanishes on the two faces `{y_l = 0}`, `{y_l = 1}`
but not necessarily on the others), `∫_□ φ ∂_l ψ = -∫_□ ∂_l φ ψ`
(`integral_unitCube_mul_coordinateDerivative`).

The proof truncates `ψ` by `η_δ(y) = ∏_i h_δ(y_i)`, `h_δ(t) = s(t/δ) s((1 - t)/δ)` with the
smooth step `s` (`0` on `(-∞, 1]`, `1` on `[2, ∞)`); `ψ η_δ` is a test function of `□`. The error
`∫ φ ψ ∂_l η_δ` is bounded by `4 L C ∫ |φ|` uniformly and tends to `0` pointwise, since
`∂_l η_δ` lives where `y_l ∈ [δ, 2δ] ∪ [1 - 2δ, 1 - δ]`, where `|ψ| ⩽ 2 L δ` and
`|∂_l η_δ| ⩽ 2C/δ`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH.LemmaB19

variable {d : ℕ}

/-- The smooth one-sided step: `0` on `(-∞, 1]` and `1` on `[2, ∞)`. -/
private def faceStep (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

private theorem contDiff_faceStep : ContDiff ℝ (⊤ : ℕ∞) faceStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem faceStep_eq_zero {s : ℝ} (hs : s ≤ 1) : faceStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem faceStep_eq_one {s : ℝ} (hs : 2 ≤ s) : faceStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem faceStep_nonneg (s : ℝ) : 0 ≤ faceStep s := Real.smoothTransition.nonneg _

private theorem faceStep_le_one (s : ℝ) : faceStep s ≤ 1 := Real.smoothTransition.le_one _

private theorem deriv_faceStep_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) : deriv faceStep s = 0 := by
  rcases hs with hs | hs
  · have h : faceStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact faceStep_eq_zero (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  · have h : faceStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact faceStep_eq_one (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]

private theorem exists_bound_deriv_faceStep : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv faceStep s| ≤ C := by
  have hc : HasCompactSupport (deriv faceStep) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
      fun s hs => ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact hs (deriv_faceStep_eq_zero h)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous
    (contDiff_faceStep.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun s => by simpa only [Real.norm_eq_abs] using hC s⟩

/-- The one-dimensional cutoff `h_δ(t) = s(t/δ) s((1 - t)/δ)`. -/
private def faceCut (δ t : ℝ) : ℝ := faceStep (t / δ) * faceStep ((1 - t) / δ)

private theorem contDiff_faceCut (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (faceCut δ) :=
  (contDiff_faceStep.comp (contDiff_id.div_const δ)).mul
    (contDiff_faceStep.comp ((contDiff_const.sub contDiff_id).div_const δ))

private theorem faceCut_nonneg (δ t : ℝ) : 0 ≤ faceCut δ t :=
  mul_nonneg (faceStep_nonneg _) (faceStep_nonneg _)

private theorem faceCut_le_one (δ t : ℝ) : faceCut δ t ≤ 1 :=
  (mul_le_mul (faceStep_le_one _) (faceStep_le_one _) (faceStep_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private theorem abs_faceCut_le_one (δ t : ℝ) : |faceCut δ t| ≤ 1 := by
  rw [abs_of_nonneg (faceCut_nonneg δ t)]
  exact faceCut_le_one δ t

private theorem hasDerivAt_faceCut (δ t : ℝ) :
    HasDerivAt (faceCut δ) (deriv faceStep (t / δ) * (1 / δ) * faceStep ((1 - t) / δ) +
      faceStep (t / δ) * (deriv faceStep ((1 - t) / δ) * (-1 / δ))) t := by
  have hd := contDiff_faceStep.differentiable (by simp)
  have h1 : HasDerivAt (fun t => faceStep (t / δ)) (deriv faceStep (t / δ) * (1 / δ)) t :=
    (hd _).hasDerivAt.comp t ((hasDerivAt_id t).div_const δ)
  have h2 : HasDerivAt (fun t => faceStep ((1 - t) / δ))
      (deriv faceStep ((1 - t) / δ) * (-1 / δ)) t := by
    have := ((hasDerivAt_id t).const_sub 1).div_const δ
    exact (hd _).hasDerivAt.comp t (by simpa using this)
  exact h1.mul h2

private theorem faceCut_eq_one {δ t : ℝ} (hδ : 0 < δ) (h1 : 2 * δ ≤ t) (h2 : 2 * δ ≤ 1 - t) :
    faceCut δ t = 1 := by
  rw [faceCut, faceStep_eq_one (by rw [le_div_iff₀ hδ]; linarith),
    faceStep_eq_one (by rw [le_div_iff₀ hδ]; linarith), mul_one]

private theorem deriv_faceCut_eq_zero {δ t : ℝ} (hδ : 0 < δ) (h1 : 2 * δ < t) (h2 : 2 * δ < 1 - t) :
    deriv (faceCut δ) t = 0 := by
  rw [(hasDerivAt_faceCut δ t).deriv, deriv_faceStep_eq_zero (Or.inr (by
    rw [lt_div_iff₀ hδ]; linarith)), deriv_faceStep_eq_zero (Or.inr (by
    rw [lt_div_iff₀ hδ]; linarith))]
  ring

private theorem faceCut_eq_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ δ ∨ 1 - t ≤ δ) :
    faceCut δ t = 0 := by
  rcases h with h | h
  · rw [faceCut, faceStep_eq_zero (by rw [div_le_iff₀ hδ]; linarith), zero_mul]
  · rw [faceCut, faceStep_eq_zero (s := (1 - t) / δ) (by rw [div_le_iff₀ hδ]; linarith),
      mul_zero]

/-- `|∏ a_i| ⩽ |a_l|` when the other factors are bounded by `1`. -/
theorem abs_prod_le_abs_of_abs_le_one (a : Fin d → ℝ) (l : Fin d) (h : ∀ i, i ≠ l → |a i| ≤ 1) :
    |∏ i, a i| ≤ |a l| := by
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    fun i hi => h i (Finset.ne_of_mem_erase hi))

/-- `|ψ ∂_l η_δ| ⩽ 4 L C` on `□`. -/
private theorem abs_mul_deriv_faceCut_le {L C δ : ℝ} (hδ : 0 < δ) (hC : ∀ s, |deriv faceStep s| ≤ C)
    {a b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ L * a) (hb2 : b ≤ L * (1 - a)) (hL : 0 ≤ L) :
    b * |deriv (faceCut δ) a| ≤ 4 * L * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [(hasDerivAt_faceCut δ a).deriv]
  have t1 : b * |deriv faceStep (a / δ) * (1 / δ) * faceStep ((1 - a) / δ)| ≤ 2 * L * C := by
    by_cases hd : deriv faceStep (a / δ) = 0
    · rw [hd]
      simp only [zero_mul, abs_zero, mul_zero]
      positivity
    · have hs : a / δ ≤ 2 := by
        by_contra h
        exact hd (deriv_faceStep_eq_zero (Or.inr (not_le.1 h)))
      have ha : a ≤ 2 * δ := (div_le_iff₀ hδ).1 hs
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hδ), abs_of_nonneg (faceStep_nonneg _)]
      calc b * (|deriv faceStep (a / δ)| * (1 / δ) * faceStep ((1 - a) / δ))
          ≤ (L * (2 * δ)) * (C * (1 / δ) * 1) := by
            apply mul_le_mul (hb1.trans (mul_le_mul_of_nonneg_left ha hL)) _
              (mul_nonneg (by positivity) (faceStep_nonneg _)) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hC _) (by positivity))
              (faceStep_le_one _) (faceStep_nonneg _) (by positivity)
        _ = 2 * L * C := by field_simp
  have t2 : b * |faceStep (a / δ) * (deriv faceStep ((1 - a) / δ) * (-1 / δ))| ≤ 2 * L * C := by
    by_cases hd : deriv faceStep ((1 - a) / δ) = 0
    · rw [hd]
      simp only [zero_mul, mul_zero, abs_zero]
      positivity
    · have hs : (1 - a) / δ ≤ 2 := by
        by_contra h
        exact hd (deriv_faceStep_eq_zero (Or.inr (not_le.1 h)))
      have ha : 1 - a ≤ 2 * δ := (div_le_iff₀ hδ).1 hs
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hδ,
        abs_of_nonneg (faceStep_nonneg _)]
      calc b * (faceStep (a / δ) * (|deriv faceStep ((1 - a) / δ)| * (1 / δ)))
          ≤ (L * (2 * δ)) * (1 * (C * (1 / δ))) := by
            apply mul_le_mul (hb2.trans (mul_le_mul_of_nonneg_left ha hL)) _
              (mul_nonneg (faceStep_nonneg _) (by positivity)) (by positivity)
            exact mul_le_mul (faceStep_le_one _)
              (mul_le_mul_of_nonneg_right (hC _) (by positivity)) (by positivity) zero_le_one
        _ = 2 * L * C := by field_simp
  calc b * |deriv faceStep (a / δ) * (1 / δ) * faceStep ((1 - a) / δ) +
        faceStep (a / δ) * (deriv faceStep ((1 - a) / δ) * (-1 / δ))|
      ≤ b * |deriv faceStep (a / δ) * (1 / δ) * faceStep ((1 - a) / δ)| +
        b * |faceStep (a / δ) * (deriv faceStep ((1 - a) / δ) * (-1 / δ))| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hb0
    _ ≤ 4 * L * C := by linarith

/-- The cutoff `η_δ(y) = ∏_i h_δ(y_i)`. -/
private def cubeCut (δ : ℝ) (y : Vec d) : ℝ := prodFun (fun _ => faceCut δ) y

private theorem contDiff_cubeCut (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cubeCut (d := d) δ) := by
  show ContDiff ℝ _ fun y : Vec d => ∏ i, faceCut δ (y i)
  exact contDiff_prod fun i _ => (contDiff_faceCut δ).comp (contDiff_apply ℝ ℝ i)

private theorem abs_cubeCut_le_one (δ : ℝ) (y : Vec d) : |cubeCut δ y| ≤ 1 := by
  rw [cubeCut, prodFun, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => abs_faceCut_le_one δ (y i)

private theorem coordinateDerivative_cubeCut (δ : ℝ) (l : Fin d) (y : Vec d) :
    coordinateDerivative l (cubeCut δ) y =
      ∏ i, Function.update (fun _ => faceCut δ) l (deriv (faceCut δ)) i (y i) := by
  have h := coordinateDerivative_prodFun (h := fun _ : Fin d => faceCut δ)
    (fun _ => (contDiff_faceCut δ).differentiable (by simp)) l y
  exact h

private theorem abs_coordinateDerivative_cubeCut_le (δ : ℝ) (l : Fin d) (y : Vec d) :
    |coordinateDerivative l (cubeCut δ) y| ≤ |deriv (faceCut δ) (y l)| := by
  rw [coordinateDerivative_cubeCut]
  have h := abs_prod_le_abs_of_abs_le_one
    (fun i => Function.update (fun _ => faceCut δ) l (deriv (faceCut δ)) i (y i)) l
    fun i hi => by
      simp only [Function.update_of_ne hi]
      exact abs_faceCut_le_one δ (y i)
  simpa only [Function.update_self] using h

private theorem support_cubeCut_subset {δ : ℝ} (hδ : 0 < δ) :
    Function.support (cubeCut (d := d) δ) ⊆ Set.pi univ fun _ => Icc δ (1 - δ) := by
  intro y hy i _
  by_contra h
  apply hy
  rw [cubeCut, prodFun]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (faceCut_eq_zero_of_le hδ ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact Or.inl h.le
  · exact Or.inr (by linarith)

private theorem isSpatialTest_mul_cubeCut {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {δ : ℝ}
    (hδ : 0 < δ) : IsSpatialTest (unitCube d) (fun y => ψ y * cubeCut δ y) := by
  have hK : IsCompact (Set.pi univ fun _ : Fin d => Icc δ (1 - δ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hKc : IsClosed (Set.pi univ fun _ : Fin d => Icc δ (1 - δ)) :=
    isClosed_set_pi fun _ _ => isClosed_Icc
  have hts : tsupport (cubeCut (d := d) δ) ⊆ Set.pi univ fun _ => Icc δ (1 - δ) :=
    closure_minimal (support_cubeCut_subset hδ) hKc
  refine ⟨hψ.mul (contDiff_cubeCut δ),
    (HasCompactSupport.of_support_subset_isCompact hK (support_cubeCut_subset hδ)).mul_left,
    fun y hy => ?_⟩
  have h := hts (tsupport_mul_subset_right hy)
  refine mem_unitCube.2 fun i => ?_
  have := h i (mem_univ i)
  constructor <;> linarith [this.1, this.2]

/-- **Integration by parts against a test vanishing on the two `l`-faces of `(0, 1)^d`.** -/
theorem integral_unitCube_mul_coordinateDerivative {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hφ : IsW1p (unitCube d) 2 φ Dφ) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (l : Fin d)
    {L B : ℝ} (hψB : ∀ y, |ψ y| ≤ B) (hdψB : ∀ y, |coordinateDerivative l ψ y| ≤ B)
    (hψ0 : ∀ y ∈ unitCube d, |ψ y| ≤ L * y l)
    (hψ1 : ∀ y ∈ unitCube d, |ψ y| ≤ L * (1 - y l)) :
    ∫ y in unitCube d, φ y * coordinateDerivative l ψ y =
      -∫ y in unitCube d, Dφ y l * ψ y := by
  have hQm : MeasurableSet (unitCube d) := (isOpen_cube _ _).measurableSet
  have hφ1 : Integrable φ (volume.restrict (unitCube d)) := hφ.1.integrable one_le_two
  have hDφ1 : Integrable (fun y => Dφ y l) (volume.restrict (unitCube d)) :=
    (hφ.2.1.eval l).integrable one_le_two
  have hmid : halfVec d ∈ unitCube d := mem_unitCube.2 fun _ => by norm_num [halfVec]
  have hL : 0 ≤ L := by
    have h := (abs_nonneg _).trans (hψ0 _ hmid)
    simp only [halfVec] at h
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_faceStep
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => one_div_pos.2 (by positivity)
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdψc : Continuous (coordinateDerivative l ψ) :=
    (contDiff_top_coordinateDerivative hψ l).continuous
  have hdηc : ∀ n, Continuous (coordinateDerivative l (cubeCut (d := d) (δ n))) := fun n =>
    (contDiff_top_coordinateDerivative (contDiff_cubeCut (δ n)) l).continuous
  -- pointwise: eventually `η = 1` and `∂_l η = 0`
  have hev : ∀ y ∈ unitCube d, ∀ᶠ n in atTop,
      cubeCut (δ n) y = 1 ∧ coordinateDerivative l (cubeCut (δ n)) y = 0 := by
    intro y hy
    have hy' := mem_unitCube.1 hy
    have hall : ∀ᶠ n in atTop, ∀ i, 2 * δ n < y i ∧ 2 * δ n < 1 - y i := by
      refine eventually_all.2 fun i => ?_
      have hm : 0 < min (y i) (1 - y i) := lt_min (hy' i).1 (by linarith [(hy' i).2])
      filter_upwards [(tendsto_order.1 hδt).2 (min (y i) (1 - y i) / 2) (by linarith)] with n hn
      constructor <;> linarith [min_le_left (y i) (1 - y i), min_le_right (y i) (1 - y i)]
    filter_upwards [hall] with n hn
    refine ⟨?_, ?_⟩
    · rw [cubeCut, prodFun]
      exact Finset.prod_eq_one fun i _ =>
        faceCut_eq_one (hδ n) (hn i).1.le (hn i).2.le
    · rw [coordinateDerivative_cubeCut]
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [Function.update_self]
      exact deriv_faceCut_eq_zero (hδ n) (hn l).1 (hn l).2
  have hEb : ∀ n, ∀ y ∈ unitCube d,
      ‖ψ y * coordinateDerivative l (cubeCut (δ n)) y‖ ≤ 4 * L * C := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_coordinateDerivative_cubeCut_le _ l y)
      (abs_nonneg _)).trans ?_
    exact abs_mul_deriv_faceCut_le (hδ n) hC (abs_nonneg _) (hψ0 y hy) (hψ1 y hy) hL
  have hint : ∀ {g G : Vec d → ℝ} {K : ℝ}, Integrable g (volume.restrict (unitCube d)) →
      Continuous G → (∀ y ∈ unitCube d, ‖G y‖ ≤ K) →
      Integrable (fun y => g y * G y) (volume.restrict (unitCube d)) := by
    intro g G K hg hG hK
    refine hg.mul_bdd (c := K) hG.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQm] with y hy
    exact hK y hy
  have hn : ∀ n, (∫ y in unitCube d, φ y * (cubeCut (δ n) y * coordinateDerivative l ψ y)) +
      (∫ y in unitCube d, φ y * (ψ y * coordinateDerivative l (cubeCut (δ n)) y)) =
      -∫ y in unitCube d, Dφ y l * (ψ y * cubeCut (δ n) y) := by
    intro n
    have h := (hφ.2.2 l).2.2 _ (isSpatialTest_mul_cubeCut hψ (hδ n))
    rw [← integral_add (hint (G := fun y => cubeCut (δ n) y * coordinateDerivative l ψ y) hφ1
        ((contDiff_cubeCut _).continuous.mul hdψc) fun y _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cubeCut_le_one _ y)).trans (hdψB y))
      (hint (G := fun y => ψ y * coordinateDerivative l (cubeCut (δ n)) y) hφ1
        (hψ.continuous.mul (hdηc n)) (hEb n)), ← h]
    congr 1
    funext y
    rw [coordinateDerivative_mul' (hψ.differentiable (by simp))
      ((contDiff_cubeCut _).differentiable (by simp)) l y]
    ring
  have hA : Tendsto (fun n => ∫ y in unitCube d,
      φ y * (cubeCut (δ n) y * coordinateDerivative l ψ y)) atTop
      (𝓝 (∫ y in unitCube d, φ y * coordinateDerivative l ψ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖φ y‖ * B)
      (fun n => (hφ1.aestronglyMeasurable.mul
        ((contDiff_cubeCut _).continuous.mul hdψc).aestronglyMeasurable))
      (hφ1.norm.mul_const B) (fun n => Eventually.of_forall fun y => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs (_ * _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (abs_cubeCut_le_one _ y)).trans (hdψB y))
        (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hQm] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y hy] with n hn
      rw [hn.1, one_mul]
  have hE : Tendsto (fun n => ∫ y in unitCube d,
      φ y * (ψ y * coordinateDerivative l (cubeCut (δ n)) y)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (unitCube d))
      (F := fun n y => φ y * (ψ y * coordinateDerivative l (cubeCut (δ n)) y))
      (f := fun _ => (0 : ℝ)) (fun y => ‖φ y‖ * (4 * L * C))
      (fun n => hφ1.aestronglyMeasurable.mul
        (hψ.continuous.mul (hdηc n)).aestronglyMeasurable) (hφ1.norm.mul_const _)
      (fun n => by
        filter_upwards [ae_restrict_mem hQm] with y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hEb n y hy) (norm_nonneg _)) (by
        filter_upwards [ae_restrict_mem hQm] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev y hy] with n hn
        rw [hn.2, mul_zero, mul_zero])
    simpa only [integral_zero] using h
  have hG : Tendsto (fun n => ∫ y in unitCube d, Dφ y l * (ψ y * cubeCut (δ n) y)) atTop
      (𝓝 (∫ y in unitCube d, Dφ y l * ψ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖Dφ y l‖ * B)
      (fun n => hDφ1.aestronglyMeasurable.mul
        (hψ.continuous.mul (contDiff_cubeCut _).continuous).aestronglyMeasurable)
      (hDφ1.norm.mul_const B) (fun n => Eventually.of_forall fun y => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs (_ * _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (abs_nonneg _) (abs_cubeCut_le_one _ y)).trans (hψB y))
        (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hQm] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y hy] with n hn
      rw [hn.1, mul_one]
  have hlim := tendsto_nhds_unique (hA.add hE) (hG.neg.congr fun n => (hn n).symm)
  rw [add_zero] at hlim
  exact hlim

end QSH.LemmaB19
