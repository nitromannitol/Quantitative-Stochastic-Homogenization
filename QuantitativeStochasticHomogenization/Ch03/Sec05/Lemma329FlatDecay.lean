import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329FlatDecayStatement
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma330
import QuantitativeStochasticHomogenization.AppB.HalfSpaceReflectionH2
import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicTaylorBall

/-!
# Lemma 3.29, Step 4 in the flat coordinates: the decay of the flat excess

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Step 4 (AKM 7637-7642): "Since `w̃ = 0` on `∂E⁰_r`,
we may use Lemma 3.30 to obtain
  `inf_{p∈L_g} ‖w̃ − p‖_{L̲²(E_{θr})} ⩽ Cθ² inf_{p∈L_g} ‖w̃ − p‖_{L̲²(E_r)}`."

This file proves `FlatDecayStatement d Λ` (`flatDecayStatement`). Write `E_s = B_s ∩ {y_i > 0}`
and `w` for `w̃`.

* For `q ∈ ℝ^d`, the function `f = w − q_i y_i` vanishes on the flat part (the zero extension of
  `y ↦ y_i` has the weak gradient `1_{y_i > 0} e_i` in `B_r`: it is half the sum of `y_i` and its
  even reflection `|y_i|`, `hasWeakGradient_indicator_coord`), so Lemma 3.30 applies to `f`
  with `k = 1` and `k = 2`: `|∇ f| ≤ C r⁻¹ ‖f‖_{L̲²(E_r)}`, `|∇² f| ≤ C r⁻² ‖f‖_{L̲²(E_r)}` in
  `E_{r/2}`.
* Filled gap (the values on the flat part): the smooth representative `v` of `f` satisfies
  `|v(y)| ≤ L y_i` in `E_{r/2}` with `L` the bound of `|∂_i v|`
  (`abs_le_mul_coord_of_zeroExtension`): mollify the zero extension, whose derivative in `e_i`
  is at most `L`, and integrate from the point `y − (y_i + ε) e_i`, where the mollification
  vanishes.
* Taylor at the flat boundary: with `z = s e_i`, `|v(y) − ∇v(z)·y| ≤ 2 L s + M (|y| + s)²` for
  `y ∈ E_{r/2}`; letting `s → 0`, `inf_p ‖w − p‖_{L̲²(E_{tr})} ≤ C t² ‖f‖_{L̲²(E_r)}` for `t ≤ 1/4`.
* Filled gap (tangential `q`, qa-272f question): Lemma 3.30 only applies to `w − q_i y_i`, while
  the infimum is over all `q`. With `ℓ(y) = q'·y'` (the tangential part, constant in `y_i`) and
  `g = f − ℓ = w − q·y`: on the flattened half ball `σ_δ E_{r/2}` (`σ_δ` multiplies `y_i` by
  `δ`) `|f| ≤ L δ r / 2`, while `∫_{σ_δ E_{r/2}} ℓ² = δ ∫_{E_{r/2}} ℓ²` and
  `∫_{E_r} ℓ² = 2^{d+2} ∫_{E_{r/2}} ℓ²`; for `δ = δ(d, Λ)` small this gives
  `‖f‖_{L̲²(E_r)} ≤ C ‖g‖_{L̲²(E_r)}` (`scalarRms_le_of_tangential`).
* For `t ∈ (1/4, 1]` the volume ratio `|E_r|/|E_{tr}| = t^{-d}` suffices.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma329

variable {d : ℕ}

/-! ## Mollification of bounded functions -/

/-- `|∫ ζ_ε(x − y) f(y) dy| ≤ K` when `|f| ≤ K` a.e. on `B_ε(x)`. -/
theorem abs_integral_scaledMollifier_mul_le {ε K : ℝ} (hε : 0 < ε) {x : Vec d}
    {f : Vec d → ℝ} (hf : ∀ᵐ y ∂(volume.restrict (ball x ε)), |f y| ≤ K) :
    |∫ y, scaledMollifier ε (x - y) * f y| ≤ K := by
  have hf' := (ae_restrict_iff' (isOpen_ball_vitali x ε).measurableSet).1 hf
  have hb : ∀ᵐ y : Vec d, ‖scaledMollifier ε (x - y) * f y‖ ≤ scaledMollifier ε (x - y) * K := by
    filter_upwards [hf'] with y hy
    by_cases hyb : y ∈ ball x ε
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε _)]
      exact mul_le_mul_of_nonneg_left (hy hyb) (scaledMollifier_nonneg hε _)
    · have h : ε ≤ euclideanNorm (y - x) := not_lt.1 hyb
      rw [scaledMollifier_sub_eq_zero_of_le hε h, zero_mul, zero_mul, norm_zero]
  have h := norm_integral_le_of_norm_le ((integrable_scaledMollifier_sub hε x).mul_const K) hb
  rw [integral_mul_const, integral_scaledMollifier_sub hε, one_mul, Real.norm_eq_abs] at h
  exact h

/-- `|(ζ_ε ∗ f)(x)| ≤ K` when `|f| ≤ K` a.e. on `B_ε(x)`. -/
theorem abs_mollifierConv_le {ε K : ℝ} (hε : 0 < ε) {x : Vec d} {f : Vec d → ℝ}
    (hf : ∀ᵐ y ∂(volume.restrict (ball x ε)), |f y| ≤ K) :
    |mollifierConv ε f x| ≤ K :=
  abs_integral_scaledMollifier_mul_le hε hf

/-- The closed Euclidean ball is compact. -/
theorem isCompact_closedEuclideanBall (x : Vec d) (r : ℝ) :
    IsCompact {y : Vec d | euclideanNorm (y - x) ≤ r} := by
  refine (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_le (mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (mollifier_norm_le_euclideanNorm _).trans hy

/-! ## The values on the flat part -/

/-- `(y − s e_i)_i = y_i − s`. -/
theorem sub_smul_unitVector_apply_self (y : Vec d) (s : ℝ) (i : Fin d) :
    (y - s • unitVector i) i = y i - s := by
  simp [unitVector]

/-- `|y − s e_i| ≤ |y|` for `0 ≤ s ≤ 2 y_i`. -/
theorem euclideanNorm_sub_smul_unitVector_le {y : Vec d} {s : ℝ} {i : Fin d} (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * y i) : euclideanNorm (y - s • unitVector i) ≤ euclideanNorm y := by
  unfold euclideanNorm
  refine Real.sqrt_le_sqrt ?_
  have h : euclideanSq (y - s • unitVector i) = euclideanSq y - 2 * s * y i + s ^ 2 := by
    simp only [euclideanSq, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitVector,
      Pi.single_apply]
    have e : ∀ k : Fin d,
        (y k - s * (if k = i then 1 else 0)) * (y k - s * (if k = i then 1 else 0))
        = y k * y k - (if k = i then 2 * s * y i - s ^ 2 else 0) := by
      intro k
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]; ring
      · simp only [hk, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [h]
  nlinarith

/-- **Filled gap (the values on the flat part).** Let `v` be continuous in `E_ρ` and let the zero
extension of `v` have a weak gradient `G` in `B_ρ` with `|G_i| ≤ L`. Then `|v(y)| ≤ L y_i` in
`E_ρ`: the mollification `ζ_ε ∗ (1_{y_i>0} v)` has `|∂_i| ≤ L` near the segment from `y` to
`y − (y_i + ε) e_i`, vanishes at its lower end, and tends to `v(y)` as `ε → 0`. -/
theorem abs_le_mul_coord_of_zeroExtension {ρ L : ℝ} (hL : 0 ≤ L) {i : Fin d}
    {v : Vec d → ℝ} {G : Vec d → Vec d}
    (hv : ContinuousOn v (ball 0 ρ ∩ {y | 0 < y i}))
    (hext : HasWeakGradient (ball 0 ρ) ({y | 0 < y i}.indicator v) G)
    (hG : ∀ᵐ y ∂(volume.restrict (ball 0 ρ)), |G y i| ≤ L)
    {y : Vec d} (hy : y ∈ ball 0 ρ ∩ {y | 0 < y i}) : |v y| ≤ L * y i := by
  set F : Vec d → ℝ := {y : Vec d | 0 < y i}.indicator v with hFdef
  set h : ℝ := y i with hhdef
  have hh : 0 < h := hy.2
  have hyρ : euclideanNorm y < ρ := by
    have := hy.1; simp only [ball, mem_ofPred_eq, sub_zero] at this; exact this
  have hBo : IsOpen (ball (0 : Vec d) ρ) := isOpen_ball_vitali 0 ρ
  have hEo : IsOpen (ball (0 : Vec d) ρ ∩ {y | 0 < y i}) := isOpen_halfBall ρ i
  have hFloc : LocallyIntegrableOn F (ball 0 ρ) volume := (hext i).1
  refine le_of_forall_pos_le_add fun η hη => ?_
  set η₀ : ℝ := η / (L + 1) with hη₀def
  have hη₀ : 0 < η₀ := div_pos hη (by linarith)
  -- continuity of `v` at `y`
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuousAt_iff.1 (hv.continuousAt (hEo.mem_nhds hy)) η₀ hη₀
  set ε : ℝ := min (min δ η₀) (min (h / 2) ((ρ - euclideanNorm y) / 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hδ hη₀) (lt_min (by linarith) (by linarith))
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hεh : ε ≤ h / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ (ρ - euclideanNorm y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the mollification near the segment
  set p : ℝ → Vec d := fun s => y - s • unitVector i with hpdef
  have hpB : ∀ s ∈ Icc (0 : ℝ) (h + ε), ∀ z : Vec d, euclideanNorm (z - p s) ≤ ε →
      z ∈ ball (0 : Vec d) ρ := by
    intro s hs z hz
    have h1 := euclideanNorm_sub_smul_unitVector_le (y := y) (i := i) hs.1 (by linarith [hs.2])
    have h2 := euclideanNorm_add_le (z - p s) (p s)
    rw [sub_add_cancel] at h2
    show euclideanNorm (z - 0) < ρ
    rw [sub_zero]
    linarith
  set Fε : Vec d → ℝ := mollifierConv ε F with hFεdef
  have hderiv : ∀ s ∈ Icc (0 : ℝ) (h + ε),
      HasDerivAt (fun s => Fε (p s)) (-coordinateDerivative i Fε (p s)) s := by
    intro s hs
    have hd : DifferentiableAt ℝ Fε (p s) :=
      (contDiffAt_mollifierConv_of_locallyIntegrableOn hε hBo hFloc (hpB s hs)).differentiableAt
        (by simp)
    have hp : HasDerivAt p (-unitVector i) s := by
      have := ((hasDerivAt_id s).smul_const (unitVector i : Vec d)).const_sub y
      simpa using this
    have := hd.hasFDerivAt.comp_hasDerivAt s hp
    exact this.congr_deriv (by simp [coordinateDerivative])
  have hbound : ∀ s ∈ Icc (0 : ℝ) (h + ε), |coordinateDerivative i Fε (p s)| ≤ L := by
    intro s hs
    rw [hFεdef, coordinateDerivative_mollifierConv_apply_of_hasWeakGradient hε hBo hext
      (hpB s hs) i]
    refine abs_mollifierConv_le hε ?_
    have hsub : ball (p s) ε ⊆ ball (0 : Vec d) ρ := fun z hz => hpB s hs z (le_of_lt hz)
    exact ae_restrict_of_ae_restrict_of_subset hsub hG
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => Fε (p s))
    (fun s hs => (hderiv s hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs, abs_neg]; exact hbound s (Ico_subset_Icc_self hs))
    (h + ε) (right_mem_Icc.2 (by linarith))
  -- the mollification vanishes at the lower end
  have hlow : Fε (p (h + ε)) = 0 := by
    rw [hFεdef, mollifierConv_congr_of_eqOn hε (f' := fun _ => (0 : ℝ)) fun z hz => ?_,
      mollifierConv_const hε]
    have hz' : euclideanNorm (z - p (h + ε)) < ε := hz
    have hzi := abs_apply_le_euclideanNorm (z - p (h + ε)) i
    have hpi : p (h + ε) i = y i - (h + ε) := sub_smul_unitVector_apply_self y (h + ε) i
    rw [Pi.sub_apply, hpi] at hzi
    have hneg : ¬ 0 < z i := by
      have := (abs_lt.1 (lt_of_le_of_lt hzi hz')).2
      intro hzi'
      linarith
    exact indicator_of_notMem (show z ∉ {y : Vec d | 0 < y i} from hneg) v
  -- the mollification at `y` is close to `v(y)`
  have hp0 : p 0 = y := by simp [hpdef]
  have htop : |Fε y - v y| ≤ η₀ := by
    have hball : ∀ z ∈ ball y ε, F z = v z := by
      intro z hz
      have hz' : euclideanNorm (z - y) < ε := hz
      have hzi := abs_apply_le_euclideanNorm (z - y) i
      rw [Pi.sub_apply] at hzi
      have : 0 < z i := by linarith [(abs_lt.1 (lt_of_le_of_lt hzi hz')).1]
      exact indicator_of_mem (show z ∈ {y : Vec d | 0 < y i} from this) v
    have hint : IntegrableOn F (ball y ε) := by
      refine (hFloc.integrableOn_compact_subset (fun z hz => ?_)
        (isCompact_closedEuclideanBall y ε)).mono_set fun z hz => by
          show euclideanNorm (z - y) ≤ ε
          exact le_of_lt hz
      exact hpB 0 (left_mem_Icc.2 (by linarith)) z (by rw [hp0]; exact hz)
    rw [hFεdef, mollifierConv_sub_const hε hint (v y)]
    refine abs_integral_scaledMollifier_mul_le hε ?_
    refine (ae_restrict_iff' (isOpen_ball_vitali y ε).measurableSet).2 (ae_of_all _ fun z hz => ?_)
    rw [hball z hz]
    have hzd : dist z y < δ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (mollifier_norm_le_euclideanNorm _) (lt_of_lt_of_le hz hεδ)
    have := hδv hzd
    rw [Real.dist_eq] at this
    exact this.le
  have hFy : |Fε y| ≤ L * (h + ε) := by
    have := hmvt
    simp only [hp0, sub_zero, Real.norm_eq_abs, hlow, zero_sub, abs_neg] at this
    exact this
  calc |v y| ≤ |Fε y| + |Fε y - v y| := by
        have h1 := abs_add_le (Fε y) (v y - Fε y)
        have e : Fε y + (v y - Fε y) = v y := by ring
        rw [e, abs_sub_comm] at h1
        exact h1
    _ ≤ L * (h + ε) + η₀ := add_le_add hFy htop
    _ ≤ L * h + η := by
        have h1 : L * ε ≤ L * η₀ := mul_le_mul_of_nonneg_left hεη hL
        have h2 : L * η₀ + η₀ = η := by
          rw [hη₀def]; field_simp
        nlinarith

/-! ## The zero extension of `y ↦ y_i` -/

/-- `e_i · y = y_i`. -/
theorem dot_unitVector_left_apply (i : Fin d) (y : Vec d) : dot (unitVector i) y = y i := by
  simp [dot, unitVector, Pi.single_apply]

/-- `(c e_i) · y = c y_i`. -/
theorem dot_smul_unitVector_left (c : ℝ) (i : Fin d) (y : Vec d) :
    dot (c • unitVector i) y = c * y i := by
  simp [dot, unitVector, Pi.single_apply]

/-- `g · (s e_i) = s g_i`. -/
theorem dot_smul_unitVector_right (g : Vec d) (s : ℝ) (i : Fin d) :
    dot g (s • unitVector i) = s * g i := by
  simp [dot, unitVector, Pi.single_apply, mul_comm]

/-- The zero extension of `y ↦ y_i` from `E_R` to `B_R` has the weak gradient `1_{y_i > 0} e_i`:
it is half the sum of `y_i` and its even reflection `|y_i|` across `{y_i = 0}`
(`hasWeakGradient_higherOrderReflection` with coefficients `(1, 0)`). -/
theorem hasWeakGradient_indicator_coord (i : Fin d) {R : ℝ} (hR : 0 < R) :
    HasWeakGradient (ball 0 R) ({y : Vec d | 0 < y i}.indicator fun y => y i)
      ({y : Vec d | 0 < y i}.indicator fun _ => unitVector i) := by
  have e : (fun y : Vec d => dot (unitVector i) y) = fun y => y i :=
    funext fun y => dot_unitVector_left_apply i y
  have hlin : HasWeakGradient Set.univ (fun y : Vec d => y i) (fun _ => unitVector i) := by
    rw [← e]; exact hasWeakGradient_dot _
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ∩ {x | 0 < x i})) :=
    isFiniteMeasure_restrict.2 (volume_halfBall_lt_top hR i).ne
  have hmem : MemLp (fun y : Vec d => y i) 2
      (volume.restrict (ball (0 : Vec d) R ∩ {x | 0 < x i})) :=
    MemLp.of_bound (continuous_apply i).aestronglyMeasurable R
      ((ae_restrict_iff' (measurableSet_halfBall R i)).2 (ae_of_all _ fun y hy => by
        rw [Real.norm_eq_abs]
        have h1 : euclideanNorm (y - 0) < R := hy.1
        rw [sub_zero] at h1
        exact (abs_apply_le_euclideanNorm y i).trans h1.le))
  have hu : IsW1p (ball (0 : Vec d) R ∩ {x | 0 < x i}) 2 (fun y => y i) (fun _ => unitVector i) :=
    ⟨hmem, memLp_const _, hasWeakGradient_mono (subset_univ _) hlin⟩
  have hrefl := hasWeakGradient_higherOrderReflection (i := i) (z := 0) (by simp)
    (a := 1) (b := 0) (by norm_num) hu
  have hsum := (hasWeakGradient_add (hasWeakGradient_mono (subset_univ _) hlin) hrefl).const_mul
    (1 / 2)
  refine hasWeakGradient_congr_ae (isOpen_ball_vitali 0 R) hsum
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · by_cases hx : 0 < x i
    · simp only [indicator_of_mem (show x ∈ {y : Vec d | 0 < y i} from hx),
        higherOrderReflection_of_pos _ hx]
      ring
    · simp only [indicator_of_notMem (show x ∉ {y : Vec d | 0 < y i} from hx)]
      unfold higherOrderReflection
      simp only [hx, ↓reduceIte, halfSpaceScaling_apply_self]
      ring
  · funext j
    by_cases hx : 0 < x i
    · simp only [indicator_of_mem (show x ∈ {y : Vec d | 0 < y i} from hx),
        higherOrderReflectionGradient, higherOrderReflection, hx, ↓reduceIte, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      ring
    · simp only [indicator_of_notMem (show x ∉ {y : Vec d | 0 < y i} from hx),
        higherOrderReflectionGradient, higherOrderReflection, hx, ↓reduceIte, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, Pi.zero_apply, reflectionWeight, unitVector, Pi.single_apply]
      by_cases hj : j = i <;> simp [hj]

/-! ## Lemma 3.30 with `k = 1` and `k = 2` -/

/-- **Lemma 3.30** (`lemma_3_30` with `e = e_i`, `k = 1` and `k = 2`) for a solution vanishing on
the flat part: one smooth representative `v` with `|∂_i v| ≤ C₁ r⁻¹ ‖f‖_{L̲²(E_r)}` and
`|∇² v| ≤ C₂ r⁻² ‖f‖_{L̲²(E_r)}` in `E_{r/2}`. -/
theorem exists_flat_derivative_bounds (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
      ∀ (i : Fin d) (r : ℝ), 0 < r → ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
        H1 (ball 0 r ∩ {y | 0 < y i}) f F →
        HasWeakDivergence (ball 0 r ∩ {y | 0 < y i}) (fun y => A.mulVec (F y)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) {y | 0 < y i} f F →
        ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 r ∩ {y | 0 < y i}) ∧
          (∀ᵐ y ∂(volume.restrict (ball 0 r ∩ {y | 0 < y i})), v y = f y) ∧
          (∀ y ∈ ball 0 (r / 2) ∩ {y | 0 < y i}, |coordinateDerivative i v y| ≤
            C₁ * r⁻¹ * scalarRms volume (ball 0 r ∩ {y | 0 < y i}) f) ∧
          ∀ y ∈ ball 0 (r / 2) ∩ {y | 0 < y i},
            Real.sqrt (∑ ι : Fin 2 → Fin d,
                (iteratedFDeriv ℝ 2 v y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
              C₂ * (r ^ 2)⁻¹ * scalarRms volume (ball 0 r ∩ {y | 0 < y i}) f := by
  obtain ⟨C₁, hC₁, h1⟩ := lemma_3_30 hd hΛ 1
  obtain ⟨C₂, hC₂, h2⟩ := lemma_3_30 hd hΛ 2
  refine ⟨C₁, C₂, hC₁, hC₂, fun A hA i r hr f F hf hdiv hvan => ?_⟩
  have hset : {x : Vec d | 0 < dot x (unitVector i)} = {x | 0 < x i} := halfSpace_unitVector i
  have he : euclideanNorm (unitVector i : Vec d) = 1 := euclideanNorm_unitVector i
  obtain ⟨v₁, hv₁s, hv₁ae, hv₁b⟩ := h1 A hA (unitVector i) he r hr f F
    (by rw [hset]; exact hf.1) (fun j => by rw [hset]; exact hf.2.1.eval j)
    (by rw [hset]; exact hf.2.2) (by rw [hset]; exact hdiv) (by rw [hset]; exact hvan)
  obtain ⟨v₂, hv₂s, hv₂ae, hv₂b⟩ := h2 A hA (unitVector i) he r hr f F
    (by rw [hset]; exact hf.1) (fun j => by rw [hset]; exact hf.2.1.eval j)
    (by rw [hset]; exact hf.2.2) (by rw [hset]; exact hdiv) (by rw [hset]; exact hvan)
  rw [hset] at hv₁s hv₁ae hv₁b hv₂s hv₂ae hv₂b
  have hEo := isOpen_halfBall r i
  have hae : v₁ =ᵐ[volume.restrict (ball 0 r ∩ {y | 0 < y i})] v₂ := by
    filter_upwards [hv₁ae, hv₂ae] with x h1 h2
    rw [h1, h2]
  have heq : EqOn v₁ v₂ (ball 0 r ∩ {y | 0 < y i}) :=
    Measure.eqOn_open_of_ae_eq hae hEo hv₁s.continuousOn hv₂s.continuousOn
  have hhalf : ball (0 : Vec d) (r / 2) ∩ {y | 0 < y i} ⊆ ball 0 r ∩ {y | 0 < y i} :=
    halfBall_subset (by linarith) i
  refine ⟨v₂, hv₂s, hv₂ae, fun y hy => ?_, fun y hy => ?_⟩
  · rw [← coordinateDerivative_congr_of_eqOn hEo heq i (hhalf hy)]
    have hb := hv₁b y hy
    have e1 : iteratedFDeriv ℝ 1 v₁ y (fun l => Pi.single ((fun _ : Fin 1 => i) l) 1) =
        coordinateDerivative i v₁ y := by
      rw [iteratedFDeriv_one_apply]; rfl
    have hle : |coordinateDerivative i v₁ y| ≤ Real.sqrt (∑ ι : Fin 1 → Fin d,
        (iteratedFDeriv ℝ 1 v₁ y (fun l => Pi.single (ι l) 1)) ^ 2) := by
      rw [← e1]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun ι : Fin 1 → Fin d =>
        (iteratedFDeriv ℝ 1 v₁ y (fun l => Pi.single (ι l) 1)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
    refine hle.trans (hb.trans_eq ?_)
    simp [zpow_neg]
  · refine (hv₂b y hy).trans_eq ?_
    simp [zpow_neg]

/-! ## The values of the representative near the flat part -/

/-- **Filled gap (the values on the flat part)**, for the representative of Lemma 3.30: if `v` is
smooth in `E_r`, equal a.e. to `f`, the zero extension of `f` has the zero extension of `F` as weak
gradient, and `|∂_i v| ≤ L` in `E_{r/2}`, then `|v(y)| ≤ L y_i` in `E_{r/2}`. -/
theorem abs_le_mul_coord_of_flat {r L : ℝ} (hL : 0 ≤ L) {i : Fin d} {f v : Vec d → ℝ}
    {F : Vec d → Vec d}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 r ∩ {y | 0 < y i}))
    (hvae : ∀ᵐ y ∂(volume.restrict (ball 0 r ∩ {y | 0 < y i})), v y = f y)
    (hF : HasWeakGradient (ball 0 r ∩ {y | 0 < y i}) f F)
    (hvan : VanishesOnFrontierWithin (ball 0 r) {y | 0 < y i} f F)
    (hdi : ∀ y ∈ ball 0 (r / 2) ∩ {y | 0 < y i}, |coordinateDerivative i v y| ≤ L)
    {y : Vec d} (hy : y ∈ ball 0 (r / 2) ∩ {y | 0 < y i}) : |v y| ≤ L * y i := by
  have hEo := isOpen_halfBall r i
  have hEm := measurableSet_halfBall r i
  have hBr : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := fun x hx => by
    have h1 : euclideanNorm (x - 0) < r / 2 := hx
    have h0 := euclideanNorm_nonneg (x - 0)
    show euclideanNorm (x - 0) < r
    linarith
  have hhalf : ball (0 : Vec d) (r / 2) ∩ {y | 0 < y i} ⊆ ball 0 r ∩ {y | 0 < y i} :=
    fun x hx => ⟨hBr hx.1, hx.2⟩
  have hfv : ∀ᵐ x ∂(volume.restrict (ball 0 r ∩ {y | 0 < y i})), f x = v x := by
    filter_upwards [hvae] with x hx using hx.symm
  have hgrad := ae_eq_gradient_of_contDiffOn hEo hF hfv hv
  have hvae' := (ae_restrict_iff' hEm).1 hvae
  have hgrad' := (ae_restrict_iff' hEm).1 hgrad
  have hBm : MeasurableSet (ball (0 : Vec d) (r / 2)) :=
    (isOpen_ball_vitali 0 (r / 2)).measurableSet
  refine abs_le_mul_coord_of_zeroExtension (ρ := r / 2) (G := {y : Vec d | 0 < y i}.indicator F)
    hL (hv.continuousOn.mono hhalf) ?_ ?_ hy
  · refine (hasWeakGradient_mono hBr hvan).congr_fun_ae ?_
    refine (ae_restrict_iff' hBm).2 ?_
    filter_upwards [hvae'] with x hx hxB
    by_cases hxi : 0 < x i
    · rw [indicator_of_mem (show x ∈ {y : Vec d | 0 < y i} from hxi),
        indicator_of_mem (show x ∈ {y : Vec d | 0 < y i} from hxi), hx ⟨hBr hxB, hxi⟩]
    · rw [indicator_of_notMem (show x ∉ {y : Vec d | 0 < y i} from hxi),
        indicator_of_notMem (show x ∉ {y : Vec d | 0 < y i} from hxi)]
  · refine (ae_restrict_iff' hBm).2 ?_
    filter_upwards [hgrad'] with x hx hxB
    by_cases hxi : 0 < x i
    · rw [indicator_of_mem (show x ∈ {y : Vec d | 0 < y i} from hxi), hx ⟨hBr hxB, hxi⟩]
      exact hdi x ⟨hxB, hxi⟩
    · rw [indicator_of_notMem (show x ∉ {y : Vec d | 0 < y i} from hxi)]
      simpa using hL

/-! ## Taylor at the flat boundary -/

/-- The half ball `E_ρ` is convex. -/
theorem convex_halfBall (ρ : ℝ) (i : Fin d) : Convex ℝ (ball (0 : Vec d) ρ ∩ {y | 0 < y i}) := by
  intro a ha b hb θ₁ θ₂ h1 h2 h12
  have ha' : euclideanNorm (a - 0) < ρ := ha.1
  have hb' : euclideanNorm (b - 0) < ρ := hb.1
  rw [sub_zero] at ha' hb'
  have hai : 0 < a i := ha.2
  have hbi : 0 < b i := hb.2
  refine ⟨?_, ?_⟩
  · show euclideanNorm (θ₁ • a + θ₂ • b - 0) < ρ
    rw [sub_zero]
    calc euclideanNorm (θ₁ • a + θ₂ • b) ≤ euclideanNorm (θ₁ • a) + euclideanNorm (θ₂ • b) :=
          euclideanNorm_add_le _ _
      _ = θ₁ * euclideanNorm a + θ₂ * euclideanNorm b := by
          rw [euclideanNorm_smul_of_zero_le _ h1, euclideanNorm_smul_of_zero_le _ h2]
      _ < ρ := by
          have hρ : θ₁ * ρ + θ₂ * ρ = ρ := by rw [← add_mul, h12, one_mul]
          rcases h1.lt_or_eq with h1' | h1'
          · linarith [mul_lt_mul_of_pos_left ha' h1', mul_le_mul_of_nonneg_left hb'.le h2]
          · subst h1'
            have : θ₂ = 1 := by linarith
            subst this
            simpa using hb'
  · show 0 < (θ₁ • a + θ₂ • b) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases h1.lt_or_eq with h1' | h1'
    · linarith [mul_pos h1' hai, mul_nonneg h2 hbi.le]
    · subst h1'
      have : θ₂ = 1 := by linarith
      subst this
      simpa using hbi

/-- `∇v(x) · h = Dv(x) h`. -/
theorem fderiv_apply_eq_dot_gradient' (v : Vec d → ℝ) (x h : Vec d) :
    fderiv ℝ v x h = dot (gradient v x) h := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  unfold dot gradient
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : Pi.single k (h k) = h k • unitVector k := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Taylor at the flat boundary.** Let `v` be smooth in `E_ρ` with `|v(y)| ≤ L y_i`,
`|∂_i v| ≤ L` and `|∇² v| ≤ M` there. For `z = s e_i` with `0 < s < ρ` and `y ∈ E_ρ`,
`|v(y) − ∇v(z)·y| ≤ 2 L s + M (|y| + s)²`: by Taylor's formula at `z` (the segment `[z, y]` lies
in the convex `E_ρ`), `v(y) = v(z) + ∇v(z)·(y − z) + ½ ∇²v(ξ)(y − z, y − z)`, with
`|v(z)| ≤ L s` and `|∇v(z)·z| = s |∂_i v(z)| ≤ L s`. -/
theorem abs_sub_dot_gradient_le {ρ L M s : ℝ} {i : Fin d} {v : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 ρ ∩ {y | 0 < y i}))
    (hval : ∀ y ∈ ball 0 ρ ∩ {y | 0 < y i}, |v y| ≤ L * y i)
    (hdi : ∀ y ∈ ball 0 ρ ∩ {y | 0 < y i}, |coordinateDerivative i v y| ≤ L)
    (hM : ∀ y ∈ ball 0 ρ ∩ {y | 0 < y i}, Real.sqrt (∑ ι : Fin 2 → Fin d,
        (iteratedFDeriv ℝ 2 v y (fun l => Pi.single (ι l) 1)) ^ 2) ≤ M)
    (hs : 0 < s) (hsρ : s < ρ) {y : Vec d} (hy : y ∈ ball 0 ρ ∩ {y | 0 < y i}) :
    |v y - dot (gradient v (s • unitVector i)) y| ≤
      2 * L * s + M * (euclideanNorm y + s) ^ 2 := by
  set E := ball (0 : Vec d) ρ ∩ {y | 0 < y i} with hEdef
  set z : Vec d := s • unitVector i with hzdef
  have hzi : z i = s := by simp [hzdef, unitVector]
  have hzn : euclideanNorm z = s := by
    rw [hzdef, euclideanNorm_smul_of_zero_le _ hs.le, euclideanNorm_unitVector, mul_one]
  have hzE : z ∈ E := by
    refine ⟨?_, ?_⟩
    · show euclideanNorm (z - 0) < ρ
      rw [sub_zero, hzn]; exact hsρ
    · show 0 < z i
      rw [hzi]; exact hs
  have hEo : IsOpen E := isOpen_halfBall ρ i
  have hcvx := convex_halfBall ρ i
  set U' : Set (Vec d) := {x | z + x ∈ E} with hU'def
  have hU'o : IsOpen U' := hEo.preimage (continuous_const.add continuous_id)
  have hstar : ∀ x ∈ U', ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U' := by
    intro x hx t ht
    show z + t • x ∈ E
    have h := hcvx hzE hx (sub_nonneg.2 ht.2) ht.1 (by ring)
    have e : (1 - t) • z + t • (z + x) = z + t • x := by
      rw [smul_add, sub_smul, one_smul]; abel
    rwa [e] at h
  have hW : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => v (z + x)) U' :=
    hv.comp (contDiff_const.add contDiff_id).contDiffOn fun x hx => hx
  have hyU : y - z ∈ U' := by
    show z + (y - z) ∈ E
    rw [add_sub_cancel]; exact hy
  obtain ⟨ξ, hξ, htay⟩ := PDE.taylor_line hU'o hstar hW hyU 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
    Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
    add_zero, add_sub_cancel] at htay
  rw [fderiv_comp_add_left, add_zero, iteratedFDeriv_comp_add_left] at htay
  -- the remainder
  set p : Vec d := z + ξ • (y - z) with hpdef
  have hpE : p ∈ E := hstar (y - z) hyU ξ ⟨hξ.1.le, hξ.2.le⟩
  set R := iteratedFDeriv ℝ 2 v p (fun _ => y - z) with hRdef
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM z hzE)
  have hyz : euclideanNorm (y - z) ≤ euclideanNorm y + s := by
    have h := euclideanNorm_add_le y ((-1 : ℝ) • z)
    rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg,
      hzn] at h
    exact h
  have hR : |R| ≤ M * (euclideanNorm y + s) ^ 2 := by
    refine (TaylorHarmonic.abs_diag_le _ _).trans ?_
    exact mul_le_mul (hM p hpE) (pow_le_pow_left₀ (euclideanNorm_nonneg _) hyz 2)
      (pow_nonneg (euclideanNorm_nonneg _) 2) hM0
  -- the first-order terms
  have hlin : fderiv ℝ v z (y - z) = dot (gradient v z) y - s * coordinateDerivative i v z := by
    rw [map_sub, fderiv_apply_eq_dot_gradient', fderiv_apply_eq_dot_gradient', hzdef,
      dot_smul_unitVector_right]
    rfl
  have hvz := hval z hzE
  rw [hzi] at hvz
  have hdz := hdi z hzE
  have heq : v y - dot (gradient v z) y = v z - s * coordinateDerivative i v z + R / 2 := by
    rw [htay, hlin]; simp only [Nat.succ_eq_add_one]; ring
  rw [heq]
  have h2 : |s * coordinateDerivative i v z| ≤ L * s := by
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact mul_le_mul_of_nonneg_right hdz hs.le
  have h3 : |R / 2| ≤ M * (euclideanNorm y + s) ^ 2 := by
    rw [abs_div, abs_two]
    have := abs_nonneg R
    linarith
  calc |v z - s * coordinateDerivative i v z + R / 2|
      ≤ |v z| + |s * coordinateDerivative i v z| + |R / 2| := by
        have := abs_add_le (v z - s * coordinateDerivative i v z) (R / 2)
        have := abs_sub (v z) (s * coordinateDerivative i v z)
        linarith
    _ ≤ L * s + L * s + M * (euclideanNorm y + s) ^ 2 := by gcongr
    _ = 2 * L * s + M * (euclideanNorm y + s) ^ 2 := by ring

/-! ## Normalized norms -/

theorem scalarRms_eq_sqrt (E : Set (Vec d)) (h : Vec d → ℝ) :
    scalarRms volume E h = Real.sqrt ((volume.real E)⁻¹ * ∫ y in E, h y ^ 2) := by
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]

/-- A pointwise bound gives a bound of the normalized `L²` norm. -/
theorem scalarRms_le_of_ae_abs_le {E : Set (Vec d)} (hE0 : 0 < volume.real E)
    (hEt : volume E < ⊤) {h : Vec d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ᵐ y ∂(volume.restrict E), |h y| ≤ B) : scalarRms volume E h ≤ B := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hEt.ne
  rw [scalarRms_eq_sqrt]
  have hI : ∫ y in E, h y ^ 2 ≤ ∫ y in E, B ^ 2 :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) (integrable_const _)
      (by
        filter_upwards [hh] with y hy
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
  rw [setIntegral_const, smul_eq_mul] at hI
  calc Real.sqrt ((volume.real E)⁻¹ * ∫ y in E, h y ^ 2)
      ≤ Real.sqrt ((volume.real E)⁻¹ * (volume.real E * B ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hE0.le))
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hE0.ne', one_mul, Real.sqrt_sq hB]

/-- A linear function is in `L²(E_r)`. -/
theorem memLp_dot_halfBall {r : ℝ} (hr : 0 < r) (i : Fin d) (q : Vec d) :
    MemLp (fun y => dot q y) 2 (volume.restrict (ball (0 : Vec d) r ∩ {y | 0 < y i})) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r ∩ {y | 0 < y i})) :=
    isFiniteMeasure_restrict.2 (volume_halfBall_lt_top hr i).ne
  have hc : Continuous fun y : Vec d => dot q y := by unfold dot; fun_prop
  refine MemLp.of_bound hc.aestronglyMeasurable (∑ k, |q k| * r)
    ((ae_restrict_iff' (measurableSet_halfBall r i)).2 (ae_of_all _ fun y hy => ?_))
  have hy' : euclideanNorm (y - 0) < r := hy.1
  rw [sub_zero] at hy'
  rw [Real.norm_eq_abs]
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_apply_le_euclideanNorm y k).trans hy'.le) (abs_nonneg _)

/-! ## The tangential part of `q` -/

/-- A tangential linear function (`q_i = 0`) does not see `σ_δ`. -/
theorem dot_halfSpaceScaling_of_apply_eq_zero {q : Vec d} {i : Fin d} (hq : q i = 0) (t : ℝ)
    (x : Vec d) : dot q (halfSpaceScaling i t x) = dot q x := by
  unfold dot
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [halfSpaceScaling_apply]
  by_cases hk : k = i
  · subst hk; rw [hq]; ring
  · simp [reflectionWeight, hk]

/-- **Change of variables under `σ_δ`**: `∫_{E} h(σ_δ x) dx = δ⁻¹ ∫_{σ_{δ⁻¹}⁻¹ E} h`. -/
theorem setIntegral_comp_halfSpaceScaling {δ : ℝ} (hδ : 0 < δ) {E : Set (Vec d)}
    (hE : MeasurableSet E) (i : Fin d) {h : Vec d → ℝ} (hh : Continuous h) :
    ∫ x in E, h (halfSpaceScaling i δ x) =
      δ⁻¹ * ∫ y in halfSpaceScaling i δ⁻¹ ⁻¹' E, h y := by
  have hmap := map_halfSpaceScaling_restrict (i := i) (t := δ) (s := δ⁻¹)
    (mul_inv_cancel₀ hδ.ne') hE
  have hm : AEMeasurable (halfSpaceScaling i δ) (volume.restrict E) :=
    (halfSpaceScaling i δ).continuous.measurable.aemeasurable
  rw [← integral_map hm hh.aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hδ), smul_eq_mul]

/-- **Filled gap (tangential `q`).** Let `f ∈ L²(E_r)` with `|f(y)| ≤ L y_i` a.e. in `E_{r/2}`,
`L ≤ K r⁻¹ ‖f‖_{L̲²(E_r)}`, and let `q_i = 0`. Then
`‖f‖_{L̲²(E_r)} ≤ C(d, K) ‖f − q·y‖_{L̲²(E_r)}`. With `ℓ = q·y` (constant in `y_i`) and
`J = ∫_{E_{r/2}} ℓ²`: `∫_{E_r} ℓ² = 2^{d+2} J` (scaling by `2`); on `T = σ_δ E_{r/2}`,
`∫_T ℓ² = δ J`, `|T| = δ |E_{r/2}|` and `|f| ≤ L δ r / 2`; hence
`δ J ≤ 2 ∫_{E_r} (f − ℓ)² + δ³ K² ∫_{E_r} f² / 2`, and `δ = (2^{d+2}(K + 1))⁻¹` closes. -/
theorem scalarRms_le_of_tangential {r K L : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hL0 : 0 ≤ L)
    {i : Fin d} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 r ∩ {y | 0 < y i})))
    (hL : L ≤ K * r⁻¹ * scalarRms volume (ball 0 r ∩ {y | 0 < y i}) f)
    (hval : ∀ᵐ y ∂(volume.restrict (ball 0 (r / 2) ∩ {y | 0 < y i})), |f y| ≤ L * y i)
    {q : Vec d} (hq : q i = 0) :
    scalarRms volume (ball 0 r ∩ {y | 0 < y i}) f ≤
      Real.sqrt (4 + 2 ^ (2 * d + 7) * (K + 1)) *
        scalarRms volume (ball 0 r ∩ {y | 0 < y i}) (fun y => f y - dot q y) := by
  set E := ball (0 : Vec d) r ∩ {y | 0 < y i} with hEdef
  set H := ball (0 : Vec d) (r / 2) ∩ {y | 0 < y i} with hHdef
  have hr2 : 0 < r / 2 := half_pos hr
  have hEm := measurableSet_halfBall r i
  have hHm := measurableSet_halfBall (r / 2) i
  have hHE : H ⊆ E := halfBall_subset (by linarith) i
  have hN := measureReal_halfBall_pos hr i
  set N := volume.real E with hNdef
  set ℓ : Vec d → ℝ := fun y => dot q y with hℓdef
  have hℓc : Continuous ℓ := by rw [hℓdef]; unfold dot; fun_prop
  have hℓ := memLp_dot_halfBall hr i q
  have hfi : IntegrableOn (fun y => f y ^ 2) E := hf.integrable_sq
  have hℓi : IntegrableOn (fun y => ℓ y ^ 2) E := hℓ.integrable_sq
  have hgi : IntegrableOn (fun y => (f y - ℓ y) ^ 2) E := (hf.sub hℓ).integrable_sq
  set Sf := ∫ y in E, f y ^ 2 with hSfdef
  set Sg := ∫ y in E, (f y - ℓ y) ^ 2 with hSgdef
  set J := ∫ y in H, ℓ y ^ 2 with hJdef
  have hSf0 : 0 ≤ Sf := setIntegral_nonneg hEm fun y _ => sq_nonneg _
  have hSg0 : 0 ≤ Sg := setIntegral_nonneg hEm fun y _ => sq_nonneg _
  have hJ0 : 0 ≤ J := setIntegral_nonneg hHm fun y _ => sq_nonneg _
  -- (a) scaling by 2
  have hscale : ∫ y in E, ℓ y ^ 2 = 2 ^ d * 4 * J := by
    have hsm := Measure.setIntegral_comp_smul_of_pos (μ := volume) (fun y => ℓ y ^ 2) H
      (two_pos : (0 : ℝ) < 2)
    rw [← halfBall_eq_smul two_pos (r / 2) i, show 2 * (r / 2) = r by ring,
      Module.finrank_fin_fun, smul_eq_mul] at hsm
    have e : ∀ x : Vec d, ℓ ((2 : ℝ) • x) ^ 2 = 4 * ℓ x ^ 2 := fun x => by
      simp only [hℓdef, dot, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ k, q k * (2 * x k)) = 2 * ∑ k, q k * x k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
      ring
    simp only [e] at hsm
    rw [integral_const_mul] at hsm
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    rw [← hJdef] at hsm
    field_simp at hsm
    linarith
  -- (b) the flattened half ball
  set δ : ℝ := (2 ^ (d + 2) * (K + 1))⁻¹ with hδdef
  have hP : (4 : ℝ) ≤ 2 ^ (d + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hδ : 0 < δ := inv_pos.2 (by positivity)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  set T := halfSpaceScaling i δ⁻¹ ⁻¹' H with hTdef
  have hTm : MeasurableSet T := (halfSpaceScaling i δ⁻¹).continuous.measurable hHm
  have hcancel : ∀ y : Vec d, halfSpaceScaling i δ (halfSpaceScaling i δ⁻¹ y) = y :=
    halfSpaceScaling_cancel (mul_inv_cancel₀ hδ.ne')
  have hTH : T ⊆ H := by
    intro y hy
    have hy1 : euclideanNorm (halfSpaceScaling i δ⁻¹ y - 0) < r / 2 := hy.1
    have hy2 : 0 < halfSpaceScaling i δ⁻¹ y i := hy.2
    rw [sub_zero] at hy1
    rw [halfSpaceScaling_apply_self] at hy2
    refine ⟨?_, ?_⟩
    · show euclideanNorm (y - 0) < r / 2
      rw [sub_zero, ← hcancel y]
      exact lt_of_le_of_lt (euclideanNorm_halfSpaceScaling_le (by rw [abs_of_pos hδ]; exact hδ1)
        _) hy1
    · show 0 < y i
      exact pos_of_mul_pos_right hy2 (inv_pos.2 hδ).le
  have hTi : ∀ y ∈ T, y i ≤ δ * (r / 2) := by
    intro y hy
    have hy1 : euclideanNorm (halfSpaceScaling i δ⁻¹ y - 0) < r / 2 := hy.1
    rw [sub_zero] at hy1
    have h1 := (le_abs_self _).trans (abs_apply_le_euclideanNorm (halfSpaceScaling i δ⁻¹ y) i)
    rw [halfSpaceScaling_apply_self] at h1
    have : y i = δ * (δ⁻¹ * y i) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (h1.trans hy1.le) hδ.le
  have hJT : ∫ y in T, ℓ y ^ 2 = δ * J := by
    have h := setIntegral_comp_halfSpaceScaling hδ hHm i (h := fun y => ℓ y ^ 2) (hℓc.pow 2)
    have e : ∀ x, ℓ (halfSpaceScaling i δ x) ^ 2 = ℓ x ^ 2 := fun x => by
      show dot q (halfSpaceScaling i δ x) ^ 2 = dot q x ^ 2
      rw [dot_halfSpaceScaling_of_apply_eq_zero hq]
    simp only [e] at h
    rw [← hJdef] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  have hvolT : volume.real T = δ * volume.real H := by
    have h := setIntegral_comp_halfSpaceScaling hδ hHm i (h := fun _ => (1 : ℝ)) continuous_const
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  -- (c) the estimate on `T`
  have hfT : ∫ y in T, f y ^ 2 ≤ volume.real T * (L * (δ * (r / 2))) ^ 2 := by
    have hTt : volume T < ⊤ := (measure_mono (hTH.trans hHE)).trans_lt (volume_halfBall_lt_top hr i)
    have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 hTt.ne
    have hvT := ae_restrict_of_ae_restrict_of_subset hTH hval
    have hI : ∫ y in T, f y ^ 2 ≤ ∫ y in T, (L * (δ * (r / 2))) ^ 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
        (integrable_const _) ?_
      filter_upwards [hvT, ae_restrict_mem hTm] with y hy hyT
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (hy.trans ?_) 2
      exact mul_le_mul_of_nonneg_left (hTi y hyT) hL0
    rwa [setIntegral_const, smul_eq_mul] at hI
  have hℓT : δ * J ≤ 2 * Sg + 2 * (volume.real T * (L * (δ * (r / 2))) ^ 2) := by
    rw [← hJT]
    have hTE : T ⊆ E := hTH.trans hHE
    have h1 : ∫ y in T, ℓ y ^ 2 ≤ ∫ y in T, (2 * (f y - ℓ y) ^ 2 + 2 * f y ^ 2) :=
      setIntegral_mono_on (hℓi.mono_set hTE) (((hgi.mono_set hTE).const_mul 2).add
        ((hfi.mono_set hTE).const_mul 2)) hTm fun y _ => by
          nlinarith [sq_nonneg (f y + (f y - ℓ y))]
    rw [integral_add ((hgi.mono_set hTE).const_mul 2) ((hfi.mono_set hTE).const_mul 2),
      integral_const_mul, integral_const_mul] at h1
    have h2 : ∫ y in T, (f y - ℓ y) ^ 2 ≤ Sg :=
      setIntegral_mono_set hgi (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall hTE)
    nlinarith
  -- (d) the bound of `L`
  have hNH : volume.real H ≤ N := measureReal_mono hHE (volume_halfBall_lt_top hr i).ne
  have hrms : scalarRms volume E f = Real.sqrt (N⁻¹ * Sf) := scalarRms_eq_sqrt E f
  have hL2 : L ^ 2 ≤ K ^ 2 * (r ^ 2)⁻¹ * (N⁻¹ * Sf) := by
    have h := pow_le_pow_left₀ hL0 hL 2
    rw [hrms, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow] at h
    exact h
  have hT2 : volume.real T * (L * (δ * (r / 2))) ^ 2 ≤ δ ^ 3 * K ^ 2 * Sf / 4 := by
    rw [hvolT]
    have e : δ * volume.real H * (L * (δ * (r / 2))) ^ 2 =
        δ ^ 3 * (volume.real H * r ^ 2 / 4) * L ^ 2 := by ring
    rw [e]
    have hH0 : 0 ≤ volume.real H := measureReal_nonneg
    calc δ ^ 3 * (volume.real H * r ^ 2 / 4) * L ^ 2
        ≤ δ ^ 3 * (N * r ^ 2 / 4) * (K ^ 2 * (r ^ 2)⁻¹ * (N⁻¹ * Sf)) := by
          gcongr
      _ = δ ^ 3 * K ^ 2 * Sf / 4 := by field_simp
  -- (e) closing
  have hSfle : Sf ≤ 2 * Sg + 2 * ∫ y in E, ℓ y ^ 2 := by
    have h1 : Sf ≤ ∫ y in E, (2 * (f y - ℓ y) ^ 2 + 2 * ℓ y ^ 2) :=
      setIntegral_mono_on hfi ((hgi.const_mul 2).add (hℓi.const_mul 2)) hEm
        fun y _ => by nlinarith [sq_nonneg (f y - ℓ y - ℓ y)]
    rwa [integral_add (hgi.const_mul 2) (hℓi.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
  rw [hscale] at hSfle
  have hJb : δ * J ≤ 2 * Sg + δ ^ 3 * K ^ 2 * Sf / 2 := by linarith
  set P : ℝ := 2 ^ (d + 2) with hPdef
  have hδP : δ * (P * (K + 1)) = 1 := by rw [hδdef]; field_simp
  have h2d : (2 : ℝ) ^ d * 4 = P := by rw [hPdef, pow_add]; norm_num
  rw [h2d] at hSfle
  -- `P δ² K² ≤ 1/4` and `J ≤ 2 Sg / δ + δ² K² Sf / 2`
  have hJ' : J ≤ 2 * Sg * (P * (K + 1)) + δ ^ 2 * K ^ 2 * Sf / 2 := by
    have : J = (δ * J) * (P * (K + 1)) := by rw [mul_comm δ J, mul_assoc, hδP, mul_one]
    rw [this]
    have hPK : 0 < P * (K + 1) := by positivity
    calc δ * J * (P * (K + 1)) ≤ (2 * Sg + δ ^ 3 * K ^ 2 * Sf / 2) * (P * (K + 1)) :=
          mul_le_mul_of_nonneg_right hJb hPK.le
      _ = 2 * Sg * (P * (K + 1)) + δ ^ 2 * K ^ 2 * Sf / 2 * (δ * (P * (K + 1))) := by ring
      _ = _ := by rw [hδP, mul_one]
  have hP0 : 0 < P := by linarith
  have hsmall : 2 * P * (δ ^ 2 * K ^ 2 / 2) ≤ 1 / 4 := by
    have h1 : P * δ ^ 2 * K ^ 2 ≤ P * δ ^ 2 * (K + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP0.le (sq_nonneg δ))
    have h2 : P * δ ^ 2 * (K + 1) ^ 2 = 1 / P := by
      have : (δ * (P * (K + 1))) ^ 2 = 1 := by rw [hδP, one_pow]
      rw [eq_div_iff hP0.ne']
      linear_combination this
    have h3 : 1 / P ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hP
    have e : 2 * P * (δ ^ 2 * K ^ 2 / 2) = P * δ ^ 2 * K ^ 2 := by ring
    rw [e]
    linarith
  have hfinal : Sf ≤ (4 + 2 ^ (2 * d + 7) * (K + 1)) * Sg := by
    have hP2 : (2 : ℝ) ^ (2 * d + 7) = 8 * P ^ 2 := by
      rw [hPdef, ← pow_mul, show 2 * d + 7 = (d + 2) * 2 + 3 by ring, pow_add]
      norm_num
      ring
    rw [hP2]
    have a1 : P * J ≤ 2 * Sg * P ^ 2 * (K + 1) + (P * (δ ^ 2 * K ^ 2 / 2)) * Sf := by
      calc P * J ≤ P * (2 * Sg * (P * (K + 1)) + δ ^ 2 * K ^ 2 * Sf / 2) :=
            mul_le_mul_of_nonneg_left hJ' hP0.le
        _ = _ := by ring
    have a2 : (2 * P * (δ ^ 2 * K ^ 2 / 2)) * Sf ≤ 1 / 4 * Sf :=
      mul_le_mul_of_nonneg_right hsmall hSf0
    have b1 : 0 ≤ P ^ 2 * K * Sg := by positivity
    have b2 : 0 ≤ P ^ 2 * Sg := by positivity
    have e1 : 2 * (P * (δ ^ 2 * K ^ 2 / 2) * Sf) = 2 * P * (δ ^ 2 * K ^ 2 / 2) * Sf := by ring
    have e2 : 2 * (2 * Sg * P ^ 2 * (K + 1)) = 4 * (P ^ 2 * K * Sg) + 4 * (P ^ 2 * Sg) := by ring
    have e3 : (4 + 8 * P ^ 2 * (K + 1)) * Sg =
        4 * Sg + 8 * (P ^ 2 * K * Sg) + 8 * (P ^ 2 * Sg) := by
      ring
    rw [e3]
    linarith
  calc scalarRms volume E f = Real.sqrt (N⁻¹ * Sf) := hrms
    _ ≤ Real.sqrt (N⁻¹ * ((4 + 2 ^ (2 * d + 7) * (K + 1)) * Sg)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfinal (inv_nonneg.2 hN.le))
    _ = Real.sqrt (4 + 2 ^ (2 * d + 7) * (K + 1)) * Real.sqrt (N⁻¹ * Sg) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    _ = _ := by rw [scalarRms_eq_sqrt E (fun y => f y - dot q y)]

/-! ## Step 4 -/

theorem dot_add_left_apply (a b y : Vec d) : dot (a + b) y = dot a y + dot b y := by
  unfold dot; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- **Step 4 of Lemma 3.29 in the flat coordinates** (AKM 7637-7642): `FlatDecayStatement`.

"Since `w̃ = 0` on `∂E⁰_r`, we may use Lemma 3.30 to obtain
`inf_{p∈L_g} ‖w̃ − p‖_{L̲²(E_{θr})} ⩽ Cθ² inf_{p∈L_g} ‖w̃ − p‖_{L̲²(E_r)}`."

For `q ∈ ℝ^d`, Lemma 3.30 (`k = 1, 2`) applies to `f = w̃ − q_i y_i`, which vanishes on the
flat part. Taylor at the flat boundary gives
`inf_p ‖w̃ − p‖_{L̲²(E_{tr})} ≤ C₂ t² ‖f‖_{L̲²(E_r)}` for `t < 1/4`.

Filled gap (the values on the flat part): `|v(y)| ≤ L y_i` for the smooth representative `v` of
`f` (`abs_le_mul_coord_of_zeroExtension`), used at the base point `s e_i → 0` of the Taylor
expansion.

Filled gap (tangential `q`, qa-272f question): `‖f‖_{L̲²(E_r)} ≤ C ‖w̃ − q·y‖_{L̲²(E_r)}`
(`scalarRms_le_of_tangential`), since `w̃ − q·y = f − q'·y'` with `q' = q − q_i e_i`.

For `t ≥ 1/4` the volume ratio `|E_r|/|E_{tr}| = t^{-d} ≤ 4^d` suffices. -/
theorem flat_decay (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) : FlatDecayStatement d Λ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_flat_derivative_bounds hd hΛ
  set Kt : ℝ := Real.sqrt (4 + 2 ^ (2 * d + 7) * (C₁ + 1)) with hKtdef
  have hKt : 0 ≤ Kt := Real.sqrt_nonneg _
  refine ⟨C₂ * Kt + 16 * 2 ^ d, by positivity,
    fun A _ hA i r hr w G hw hdiv hvan t ht ht1 => ?_⟩
  set E := ball (0 : Vec d) r ∩ {y | 0 < y i} with hEdef
  set Et := ball (0 : Vec d) (t * r) ∩ {y | 0 < y i} with hEtdef
  set C := C₂ * Kt + 16 * 2 ^ d with hCdef
  have htr : 0 < t * r := mul_pos ht hr
  have hEm := measurableSet_halfBall r i
  have hEtm := measurableSet_halfBall (t * r) i
  have hEt := volume_halfBall_lt_top hr i
  have hEtt := volume_halfBall_lt_top htr i
  have hN := measureReal_halfBall_pos hr i
  have hNt := measureReal_halfBall_pos htr i
  have hEtE : Et ⊆ E := halfBall_subset (by nlinarith) i
  have hX0 : ∀ q : Vec d, 0 ≤ scalarRms volume Et (fun y => w y - dot q y) :=
    fun q => scalarRms_nonneg _ _
  have hbdd : BddBelow (Set.range fun q : Vec d => scalarRms volume Et (fun y => w y - dot q y)) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact hX0 q⟩
  have hCt : 0 ≤ C * t ^ 2 := by rw [hCdef]; positivity
  rw [Real.mul_iInf_of_nonneg hCt]
  refine le_ciInf fun q => ?_
  have hmemq : MemLp (fun y => w y - dot q y) 2 (volume.restrict E) :=
    hw.1.sub (memLp_dot_halfBall hr i q)
  by_cases ht4 : 1 / 4 ≤ t
  · -- the volume ratio
    refine (ciInf_le hbdd q).trans ?_
    refine (scalarRms_le_of_subset hEtE hEt hNt hmemq.integrable_sq).trans ?_
    have hvol : volume.real Et = t ^ d * volume.real E := by
      rw [hEtdef, measureReal_def, volume_halfBall_smul ht, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      rfl
    have hratio : Real.sqrt (volume.real E / volume.real Et) ≤ 16 * 2 ^ d * t ^ 2 := by
      rw [hvol, show volume.real E / (t ^ d * volume.real E) = (t ^ d)⁻¹ by
        rw [mul_comm, ← div_div, div_self hN.ne', one_div]]
      have h1 : (1 / 4 : ℝ) ^ d ≤ t ^ d := pow_le_pow_left₀ (by norm_num) ht4 d
      have h2 : (t ^ d)⁻¹ ≤ 4 ^ d := by
        rw [inv_le_comm₀ (by positivity) (by positivity), ← inv_pow]
        simpa [one_div] using h1
      have h4 : ((2 : ℝ) ^ d) ^ 2 = 4 ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
      have h5 : (1 : ℝ) ≤ 256 * t ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) ht4 4
        norm_num at this
        linarith
      have h3 : (4 : ℝ) ^ d ≤ (16 * 2 ^ d * t ^ 2) ^ 2 := by
        have e : (16 * 2 ^ d * t ^ 2 : ℝ) ^ 2 = ((2 : ℝ) ^ d) ^ 2 * (256 * t ^ 4) := by ring
        rw [e, h4]
        nlinarith [show (0 : ℝ) < 4 ^ d by positivity]
      calc Real.sqrt (t ^ d)⁻¹ ≤ Real.sqrt ((16 * 2 ^ d * t ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (h2.trans h3)
        _ = 16 * 2 ^ d * t ^ 2 := Real.sqrt_sq (by positivity)
    have hY := scalarRms_nonneg E (fun y => w y - dot q y)
    calc Real.sqrt (volume.real E / volume.real Et) * scalarRms volume E (fun y => w y - dot q y)
        ≤ 16 * 2 ^ d * t ^ 2 * scalarRms volume E (fun y => w y - dot q y) :=
          mul_le_mul_of_nonneg_right hratio hY
      _ ≤ C * t ^ 2 * scalarRms volume E (fun y => w y - dot q y) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hY
          rw [hCdef]; nlinarith [mul_nonneg hC₂ hKt]
  · replace ht4 : t < 1 / 4 := lt_of_not_ge ht4
    -- `f = w − q_i y_i`
    set p : Vec d := q i • unitVector i with hpdef
    set f : Vec d → ℝ := fun y => w y - dot p y with hfdef
    set F : Vec d → Vec d := fun y => G y - p with hFdef
    have hfin : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hEt.ne
    have hf1 : H1 E f F := by
      refine ⟨hw.1.sub (memLp_dot_halfBall hr i p), hw.2.1.sub (memLp_const p), ?_⟩
      exact hasWeakGradient_sub hw.2.2
        (hasWeakGradient_mono (subset_univ _) (hasWeakGradient_dot p))
    have hdivf : HasWeakDivergence E (fun y => A.mulVec (F y)) (fun _ => 0) := by
      have h := hasWeakDivergence_sub hdiv
        (HasWeakDivergence.mono_univ (hasWeakDivergence_const_field (A.mulVec p)))
      have e1 : (fun y => A.mulVec (G y) - A.mulVec p) = fun y => A.mulVec (F y) :=
        funext fun y => by rw [hFdef, Matrix.mulVec_sub]
      have e2 : (fun _ : Vec d => (0 : ℝ) - 0) = fun _ => 0 := funext fun _ => sub_zero 0
      rw [e1, e2] at h
      exact h
    have hvanf : VanishesOnFrontierWithin (ball 0 r) {y | 0 < y i} f F := by
      have h := hasWeakGradient_sub hvan ((hasWeakGradient_indicator_coord i hr).const_mul (q i))
      refine hasWeakGradient_congr_ae (isOpen_ball_vitali 0 r) h
        (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      · by_cases hy : 0 < y i
        · simp only [indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hy), hfdef, hpdef,
            dot_smul_unitVector_left]
        · simp only [indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hy)]
          ring
      · by_cases hy : 0 < y i
        · simp only [indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hy), hFdef, hpdef]
        · simp only [indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hy)]
          simp
    obtain ⟨v, hvs, hvae, hdi, hM⟩ := hb A hA i r hr f F hf1 hdivf hvanf
    set Nf := scalarRms volume E f with hNfdef
    have hNf0 : 0 ≤ Nf := scalarRms_nonneg _ _
    set L := C₁ * r⁻¹ * Nf with hLdef
    have hL0 : 0 ≤ L := by rw [hLdef]; positivity
    set M := C₂ * (r ^ 2)⁻¹ * Nf with hMdef
    have hM0 : 0 ≤ M := by rw [hMdef]; positivity
    have hval : ∀ y ∈ ball 0 (r / 2) ∩ {y | 0 < y i}, |v y| ≤ L * y i :=
      fun y hy => abs_le_mul_coord_of_flat hL0 hvs hvae hf1.2.2 hvanf hdi hy
    -- Taylor at the flat boundary
    have hEtH : Et ⊆ ball 0 (r / 2) ∩ {y | 0 < y i} := halfBall_subset (by nlinarith) i
    have hvaeEt := ae_restrict_of_ae_restrict_of_subset hEtE hvae
    have htay : ∀ s : ℝ, 0 < s → s < r / 2 →
        ⨅ q' : Vec d, scalarRms volume Et (fun y => w y - dot q' y) ≤
          2 * L * s + M * (t * r + s) ^ 2 := by
      intro s hs hsr
      set qs := gradient v (s • unitVector i)
      refine (ciInf_le hbdd (p + qs)).trans ?_
      refine scalarRms_le_of_ae_abs_le hNt hEtt
        (add_nonneg (by positivity) (mul_nonneg hM0 (sq_nonneg _))) ?_
      filter_upwards [hvaeEt, ae_restrict_mem hEtm] with y hy hyE
      have e : w y - dot (p + qs) y = v y - dot qs y := by
        rw [dot_add_left_apply, hy]; simp only [hfdef]; ring
      rw [e]
      have hHE : ball (0 : Vec d) (r / 2) ∩ {y | 0 < y i} ⊆ E := halfBall_subset (by linarith) i
      refine (abs_sub_dot_gradient_le (hvs.mono hHE) hval hdi hM hs hsr (hEtH hyE)).trans ?_
      have hyn : euclideanNorm y < t * r := by
        have : euclideanNorm (y - 0) < t * r := hyE.1
        rwa [sub_zero] at this
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (euclideanNorm_nonneg y) hs.le)
        (show euclideanNorm y + s ≤ t * r + s by linarith) 2) hM0
      linarith
    have hlim : Tendsto (fun s : ℝ => 2 * L * s + M * (t * r + s) ^ 2) (𝓝[>] 0)
        (𝓝 (M * (t * r) ^ 2)) := by
      have hc : Continuous fun s : ℝ => 2 * L * s + M * (t * r + s) ^ 2 := by fun_prop
      have := hc.tendsto 0
      simp only [mul_zero, zero_add, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hdecay :
        ⨅ q' : Vec d, scalarRms volume Et (fun y => w y - dot q' y) ≤ C₂ * t ^ 2 * Nf := by
      have h := ge_of_tendsto hlim (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 2 by linarith)] with s hs
        exact htay s hs.1 hs.2)
      have e : M * (t * r) ^ 2 = C₂ * t ^ 2 * Nf := by
        rw [hMdef]; field_simp
      rwa [e] at h
    -- the tangential part of `q`
    have hq' : (q - p) i = 0 := by simp [hpdef, unitVector]
    have hvalf : ∀ᵐ y ∂(volume.restrict (ball 0 (r / 2) ∩ {y | 0 < y i})), |f y| ≤ L * y i := by
      have hH := ae_restrict_of_ae_restrict_of_subset
        (halfBall_subset (R := r) (R' := r / 2) (by linarith) i) hvae
      filter_upwards [hH, ae_restrict_mem (measurableSet_halfBall (r / 2) i)] with y hy hyH
      rw [← hy]; exact hval y hyH
    have htan := scalarRms_le_of_tangential (K := C₁) hr hC₁ hL0 hf1.1 le_rfl hvalf hq'
    have e : (fun y => f y - dot (q - p) y) = fun y => w y - dot q y := by
      funext y
      have : dot q y = dot p y + dot (q - p) y := by rw [← dot_add_left_apply, add_sub_cancel]
      simp only [hfdef]; rw [this]; ring
    rw [e, ← hKtdef] at htan
    have hY := scalarRms_nonneg E (fun y => w y - dot q y)
    calc ⨅ q' : Vec d, scalarRms volume Et (fun y => w y - dot q' y) ≤ C₂ * t ^ 2 * Nf := hdecay
      _ ≤ C₂ * t ^ 2 * (Kt * scalarRms volume E (fun y => w y - dot q y)) :=
          mul_le_mul_of_nonneg_left htan (by positivity)
      _ ≤ C * t ^ 2 * scalarRms volume E (fun y => w y - dot q y) := by
          have : C₂ * Kt ≤ C := by rw [hCdef]; linarith [show (0 : ℝ) ≤ 16 * 2 ^ d by positivity]
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg t) hY)]

end Lemma329

end QSH
