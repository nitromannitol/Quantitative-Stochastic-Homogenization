import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep6
import QuantitativeStochasticHomogenization.Ch04.Sec04.MatchedColumnGaussian
import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec04.UncenteredSublinearity
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound

/-!
# Lemma 4.21, Step 6: the columns `∇u_j` span `∇A₁` and satisfy the frame bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.21, Step 6 (AKM 10461-10473): "Since by (4.88), we have that `r ⩾ Y_γs` implies
`dim(V_r^δ/ℝ) = dim(A₁/ℝ) = d`, we deduce that `T` is within `O_s(C r^{−γ})` of an isometry."

The hypotheses `hspan`, `hmem` and `hlow` of `localizationDistance491_le_of_matched'` for the
columns `G_j = √Φ_r ∇u_j` (`u_j = T(w_j) ∈ A₁`), from two inputs:
* the description of `A₁` of Theorem 3.8 for `k = 1` (`J1Structure`: the gradients of `A₁` are
  the corrected affine gradients, and every corrected affine gradient is one);
* the Gaussian Gram lower bound `m |c|² ≤ ∫_{B_T} Φ_r |∑ c_j ∇u_j|²` (from `heatGram_lower_bound`
  when the `u_j − x_j` are sublinear at scale `r`).

The dimension count `dim(A₁/ℝ) = d` is the linear algebra here: the Gram bound makes the slopes of
the `u_j` linearly independent, hence a basis, so every element of `A₁` is a combination of the
`u_j` (`hspan`); every combination is the gradient of an element of `A₁` (`hmem`); and the frame
bound is `(√m / d) ∑ |c_j| ≤ ‖∑ c_j G_j‖` (`hlow`, by `mul_sum_abs_le_norm_sum_scaledFieldTuple`).
With a frame bound in hand, `matchedColumns_of_frame` gives `hspan` and `hmem` alone.

Filled gap (qa-249h3): quantitative (4.88), the frame constant `√m/(2d)` on `{r ⩾ r₀ ∨ Y_γs}`, by
(4.87), minimality, corrector sublinearity (Theorem 3.8 (i)₁, library
`exists_ae_sublinearCorrectorFamily` at `γs`), Step 3 and Step 4 at `v = ℓ_{e_j} + φ_{e_j}`.
The deterministic parts in this file:
* `SublinearCorrectorFamily.heatGram_column_lower_bound` and `.frame_column`: above the scale of
  the family, where the corrector oscillation `C₁ r^{1−μ}` on `B_r` is at most `ε r` with
  `d ε² ≤ 4^{−d}/16`, the columns `G'_j = √Φ_r (e_j + ∇φ_{e_j})` have the frame constant `√m/d`;
* `frame_of_perturb`: `‖G_j − G'_j‖ ≤ η` lowers the frame constant by `η` (Step 5 of the route:
  `η = ρ + κ''`, with `ρ` the (4.102) quantity and `κ''` the deterministic Step 3-5 bound at
  `v = ℓ_{e_j} + φ_{e_j}`, `norm_heatTuple_sub_fieldColumn_le`);
* `SublinearCorrectorFamily.harmonicA1`: the function `v_j = ℓ_{e_j} + φ_{e_j}` of the family as an
  element of `A₁` (growth `o(R²)` from the oscillation bound, `growth_coordinate`), and
  `SublinearCorrectorFamily.vectorRms_column_le`: (4.87) for it,
  `‖e_j + ∇φ_{e_j}‖_{L̲²(B_T)} ≤ C(d, Λ)` above the scale of the family (Caccioppoli on
  `B_T ⊂ B_{2T}`).
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {T r : ℝ}

/-- The corrected affine gradient is linear in the slope. -/
theorem correctedAffineGrad_sum {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (a : CoefficientField d Λ) (c : Vec d) (ξ : Fin d → Vec d)
    (x : Vec d) :
    correctedAffineGrad H a (∑ i, c i • ξ i) x = ∑ i, c i • correctedAffineGrad H a (ξ i) x := by
  unfold correctedAffineGrad
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]

theorem correctedAffineGrad_zero {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (a : CoefficientField d Λ) (x : Vec d) :
    correctedAffineGrad H a 0 x = 0 := by
  simp [correctedAffineGrad]

/-- The rescaled gradient of an element of `A₁` whose gradient is, on `B_T`, a combination of the
gradients of the `u_i`, is the same combination of the columns `√Φ_r ∇u_i`. -/
theorem heatTuple_ballGrad_eq_sum {Λ : ℝ} {a : CoefficientField d Λ} (hr : r ≠ 0)
    (w : HarmonicA1 a) (u : Fin d → HarmonicA1 a) (c : Vec d)
    (hw : ∀ᵐ x ∂ballMeasure (0 : Vec d) T, w.grad x = ∑ i, c i • (u i).grad x) :
    heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T) := by
  have h := scaled_ballGrad_eq_sum hr w (fun i => (u i).grad)
    (fun i k => (u i).memLp_grad_ball k) c hw
  have e : heatTuple hr (w.ballGrad 0 T) =
      WithLp.toLp 2 (fun k => scaleLp hr (w.ballGrad 0 T k)) := rfl
  rw [e, h, WithLp.toLp_sum]
  rfl

/-- **The columns `√Φ_r ∇u_j` span the rescaled gradients of `A₁`** (the dimension count of
(4.88), `dim(A₁/ℝ) = d`), from the description of `A₁` (`J1Structure`) and a frame bound
`μ ∑ |c_j| ≤ ‖∑ c_j √Φ_r ∇u_j‖`, `μ > 0`: the frame bound makes the slopes of the `u_j` linearly
independent, hence a basis. -/
theorem matchedColumns_of_frame {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} (hJ : J1Structure H a)
    (hr : r ≠ 0) (u : Fin d → HarmonicA1 a) {μ : ℝ} (hμ : 0 < μ)
    (hlow : ∀ c : Vec d, μ * ∑ i, |c i| ≤ ‖∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)‖) :
    (∀ w : HarmonicA1 a, ∃ c : Vec d,
      heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)) ∧
    (∀ c : Vec d, ∃ w : HarmonicA1 a,
      heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)) := by
  -- the slopes of the `u_i`
  choose ξ hξ using fun i => hJ.liouville (u i)
  have hall :
      ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i, (u i).grad x = correctedAffineGrad H a (ξ i) x :=
    ae_all_iff.2 hξ
  -- a combination of the `u_i` has the combined slope
  have hcomb : ∀ c : Vec d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∑ i, c i • (u i).grad x = correctedAffineGrad H a (∑ i, c i • ξ i) x := fun c => by
    filter_upwards [hall] with x hx
    rw [correctedAffineGrad_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  -- the slope map `c ↦ ∑ c_i ξ_i` is injective, hence surjective
  let L : Vec d →ₗ[ℝ] Vec d :=
    { toFun := fun c => ∑ i, c i • ξ i
      map_add' := fun c c' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun c hc => ?_
    have hc' : ∑ i, c i • ξ i = 0 := hc
    have hz : heatTuple hr ((zeroHarmonicA1' a).ballGrad 0 T) =
        ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T) := by
      refine heatTuple_ballGrad_eq_sum hr _ u c (ae_restrict_of_ae ?_)
      filter_upwards [hcomb c] with x hx
      rw [hx, hc', correctedAffineGrad_zero]
      rfl
    have h0 : (zeroHarmonicA1' a).ballGrad 0 T = 0 := funext (ballGrad_zero a)
    have hn : ‖heatTuple hr ((zeroHarmonicA1' a).ballGrad 0 T)‖ = 0 := by
      rw [h0]
      simp [heatTuple, scaleLp_zero]
      rfl
    have h1 := hlow c
    rw [← hz, hn] at h1
    have hs0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg (c i)
    have h2 : ∑ i, |c i| = 0 := le_antisymm (by nlinarith) hs0
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (c i))).1 h2 j
      (Finset.mem_univ j)
    simpa using this
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  refine ⟨fun w => ?_, fun c => ?_⟩
  · obtain ⟨η, hη⟩ := hJ.liouville w
    obtain ⟨c, hc⟩ := hsurj η
    have hc' : ∑ i, c i • ξ i = η := hc
    refine ⟨c, heatTuple_ballGrad_eq_sum hr w u c (ae_restrict_of_ae ?_)⟩
    filter_upwards [hη, hcomb c] with x h1 h2
    rw [h1, h2, hc']
  · obtain ⟨w, hw⟩ := hJ.exists_affine (∑ i, c i • ξ i)
    refine ⟨w, heatTuple_ballGrad_eq_sum hr w u c (ae_restrict_of_ae ?_)⟩
    filter_upwards [hcomb c] with x hx
    rw [hw, hx]

/-- **The columns `√Φ_r ∇u_j` give the hypotheses `hspan`, `hmem`, `hlow` of Step 6** from the
description of `A₁` (`J1Structure`) and the Gaussian Gram lower bound
`m |c|² ≤ ∫_{B_T} Φ_r |∑ c_j ∇u_j|²`, `m > 0`; the frame constant is `√m / d`. -/
theorem matchedColumns_of_gram {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} (hJ : J1Structure H a) (hd : 0 < d)
    (hr : r ≠ 0) (u : Fin d → HarmonicA1 a) {m : ℝ} (hm : 0 < m)
    (hgram : ∀ c : Vec d, m * euclideanSq c ≤
      ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (∑ i, c i • (u i).grad x)) :
    (∀ w : HarmonicA1 a, ∃ c : Vec d,
      heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)) ∧
    (∀ c : Vec d, ∃ w : HarmonicA1 a,
      heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)) ∧
    (∀ c : Vec d, Real.sqrt m / d * ∑ i, |c i| ≤
      ‖∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)‖) := by
  have hlow : ∀ c : Vec d, Real.sqrt m / d * ∑ i, |c i| ≤
      ‖∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)‖ := by
    intro c
    have hlow := mul_sum_abs_le_norm_sum_scaledFieldTuple (z := (0 : Vec d)) (T := T) hr hd
        (fun i => (u i).grad) (fun i k => (u i).memLp_grad_ball k) hm.le hgram c
    refine hlow.trans ?_
    have e : ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T) =
        WithLp.toLp 2 (∑ i, c i • scaledFieldTuple hr ((u i).grad)
          (fun k => (u i).memLp_grad_ball k)) := by
      rw [WithLp.toLp_sum]
      rfl
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 _) k
  have hμ : 0 < Real.sqrt m / d := div_pos (Real.sqrt_pos.2 hm) (Nat.cast_pos.2 hd)
  obtain ⟨h1, h2⟩ := matchedColumns_of_frame hJ hr u hμ hlow
  exact ⟨h1, h2, hlow⟩

/-! ## The quantitative (4.88): the frame of the corrected coordinates and its perturbation -/

/-- **Perturbation of a frame bound**: if `μ ∑ |c_i| ≤ ‖∑ c_i G'_i‖` and `‖G_i − G'_i‖ ≤ η` for
each `i`, then `(μ − η) ∑ |c_i| ≤ ‖∑ c_i G_i‖`. -/
theorem frame_of_perturb {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (G G' : Fin d → E) {μ η : ℝ}
    (hlow : ∀ c : Vec d, μ * ∑ i, |c i| ≤ ‖∑ i, c i • G' i‖)
    (hclose : ∀ i, ‖G i - G' i‖ ≤ η) (c : Vec d) :
    (μ - η) * ∑ i, |c i| ≤ ‖∑ i, c i • G i‖ := by
  have e : ∑ i, c i • G' i = ∑ i, c i • G i - ∑ i, c i • (G i - G' i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_sub]; abel
  have h1 : ‖∑ i, c i • G' i‖ ≤ ‖∑ i, c i • G i‖ + (∑ i, |c i|) * η := by
    rw [e, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hclose i) (abs_nonneg _)
  have h2 := hlow c
  nlinarith

/-- The column `√Φ_r V` in `GradL2` of a field `V` whose components lie in `L²(B_T)`. -/
def fieldColumn (hr : r ≠ 0) (V : Vec d → Vec d)
    (hV : ∀ k, MemLp (fun x => V x k) 2 (ballMeasure (0 : Vec d) T)) : GradL2 d T :=
  heatTuple hr fun k => (hV k).toLp (fun x => V x k)

/-- **The frame bound of columns from their Gaussian Gram bound**: if
`m |c|² ≤ ∫_{B_T} Φ_r |∑ c_i V_i|²`, then `(√m / d) ∑ |c_i| ≤ ‖∑ c_i √Φ_r V_i‖`. -/
theorem frame_of_heatGram (hr : r ≠ 0) (hd : 0 < d) (V : Fin d → Vec d → Vec d)
    (hV : ∀ i k, MemLp (fun x => V i x k) 2 (ballMeasure (0 : Vec d) T)) {m : ℝ} (hm : 0 ≤ m)
    (hgram : ∀ c : Vec d, m * euclideanSq c ≤
      ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (∑ i, c i • V i x))
    (c : Vec d) :
    Real.sqrt m / d * ∑ i, |c i| ≤ ‖∑ i, c i • fieldColumn hr (V i) (hV i)‖ := by
  have hlow := mul_sum_abs_le_norm_sum_scaledFieldTuple (z := (0 : Vec d)) (T := T) hr hd V hV
    hm hgram c
  refine hlow.trans ?_
  have e : ∑ i, c i • fieldColumn hr (V i) (hV i) =
      WithLp.toLp 2 (∑ i, c i • scaledFieldTuple hr (V i) (hV i)) := by
    rw [WithLp.toLp_sum]
    rfl
  rw [e]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 _) k

/-- (4.102)-type bounds against a column: if the left side of `estimate_4_102_det` for
`F = |∇w − V|²` is at most `Q`, then `‖√Φ_r ∇w − √Φ_r V‖ ≤ Q^{1/2}`. -/
theorem norm_heatTuple_sub_fieldColumn_le {Λ : ℝ} {a : CoefficientField d Λ} (hr : r ≠ 0)
    (w : LocalHarmonic a 0 T) (V : Vec d → Vec d)
    (hV : ∀ k, MemLp (fun x => V x k) 2 (ballMeasure (0 : Vec d) T)) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x) * (ball (0 : Vec d) T).indicator
        (fun x => ENNReal.ofReal (euclideanSq (w.grad x - V x))) x ≤ ENNReal.ofReal Q) :
    ‖heatTuple hr w.toPair.2 - fieldColumn hr V hV‖ ≤ Real.sqrt Q := by
  rw [fieldColumn, ← heatTuple_sub, ← sqrt_truncatedHeatSq_eq hr (f := fun x => w.grad x - V x)]
  · exact Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff hQ0).1
      ((ofReal_truncatedHeatSq_le hr _).trans hQ))
  · intro k
    filter_upwards [Lp.coeFn_sub (w.toPair.2 k) ((hV k).toLp fun x => V x k), w.toPair_snd_ae k,
      (hV k).coeFn_toLp] with x h1 h2 h3
    rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]

/-- The corrected coordinate fields `e_i + ∇φ_{e_i}` of a corrector family have components in
`L²(B_T)`. -/
theorem SublinearCorrectorFamily.memLp_column {Λ : ℝ} {a : CoefficientField d Λ} {D : Mat d}
    {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hT : 0 < T) (i k : Fin d) :
    MemLp (fun x => (unitVector i + F.gφ i x) k) 2 (ballMeasure (0 : Vec d) T) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
  exact memLp_component ((memLp_const (unitVector i)).add (F.memLp i T hT).2.1) k

/-- **The Gaussian Gram bound of the corrected coordinates above the scale of the family**
(the quantitative (4.88) at `v = ℓ_{e_j} + φ_{e_j}`): if `r ≥ R₀` and the oscillation bound
`C₁ r^{1−μ}` of the correctors on `B_r` is at most `ε r` with `d ε² ≤ 4^{−d}/16`, then for
`r ≤ T` the Gaussian energy inside `B_T` of every combination `∑ ξ_i (e_i + ∇φ_{e_i})` is at
least `heatGramConstant d · |ξ|²` (`heatGram_lower_bound` with `u_i = x_i + φ_{e_i}`). -/
theorem SublinearCorrectorFamily.heatGram_column_lower_bound {Λ : ℝ} {a : CoefficientField d Λ}
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) {ε : ℝ} (hr : 0 < r)
    (hrT : r ≤ T) (hR : R₀ ≤ r) (hosc : C₁ * r ^ (1 - μ) ≤ ε * r)
    (hε : (d : ℝ) * ε ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16) (ξ : Vec d) :
    heatGramConstant d * euclideanSq ξ ≤
      ∫ x in ball (0 : Vec d) T, heatKernel 0 r x *
        euclideanSq (∑ i, ξ i • (unitVector i + F.gφ i x)) := by
  have hT : 0 < T := hr.trans_le hrT
  refine heatGram_lower_bound (z := 0) hr hrT (fun i x => x i + F.φ i x)
    (fun i x => unitVector i + F.gφ i x)
    (fun i => (memLp_coordinate_ball r i).add (F.memLp i r hr).1)
    (fun i k => F.memLp_column hT i k) (fun i => ?_) (fun i => ⨍ y in ball 0 r, F.φ i y)
    (fun i => ?_) hε ξ
  · have h := hasWeakGradient_add (hasWeakGradient_dot (unitVector i)) (F.weak_gradient_φ i)
    have e : (fun x => dot (unitVector i) x + F.φ i x) = fun x => x i + F.φ i x := by
      funext x
      rw [dot_unitVector_left]
    rw [e] at h
    exact hasWeakGradient_mono (Set.subset_univ _) h
  · have hs : 0 ≤ ∑ j, ∑ k, scalarRms volume (ball 0 r)
        (fun x => F.σ i x j k - ⨍ y in ball 0 r, F.σ i y j k) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    have hosc' : scalarRms volume (ball 0 r) (fun x => F.φ i x - ⨍ y in ball 0 r, F.φ i y) ≤
        ε * r := by
      have h := F.oscillation i r hR
      linarith
    have h := integral_sq_le_of_scalarRms_le (volume_real_ball_pos 0 hr) hosc'
    calc ∫ x in ball 0 r, (x i + F.φ i x - (x - 0) i - ⨍ y in ball 0 r, F.φ i y) ^ 2
        = ∫ x in ball 0 r, (F.φ i x - ⨍ y in ball 0 r, F.φ i y) ^ 2 := by
          congr 1
          funext x
          simp only [sub_zero]
          ring
      _ ≤ volume.real (ball (0 : Vec d) r) * (ε * r) ^ 2 := h
      _ = ε ^ 2 * r ^ 2 * volume.real (ball (0 : Vec d) r) := by ring

/-- **The frame bound of the corrected coordinates** above the scale of the family: the columns
`G'_i = √Φ_r (e_i + ∇φ_{e_i})` satisfy `(√m / d) ∑ |c_i| ≤ ‖∑ c_i G'_i‖`, `m = heatGramConstant d`
(deterministic on the event of the family, as (4.88) is "by (3.101) and (4.87)"). -/
theorem SublinearCorrectorFamily.frame_column {Λ : ℝ} {a : CoefficientField d Λ}
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hd : 0 < d) {ε : ℝ}
    (hr : 0 < r) (hrT : r ≤ T) (hR : R₀ ≤ r) (hosc : C₁ * r ^ (1 - μ) ≤ ε * r)
    (hε : (d : ℝ) * ε ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16) (c : Vec d) :
    Real.sqrt (heatGramConstant d) / d * ∑ i, |c i| ≤
      ‖∑ i, c i • fieldColumn hr.ne' (fun x => unitVector i + F.gφ i x)
        (F.memLp_column (hr.trans_le hrT) i)‖ :=
  frame_of_heatGram hr.ne' hd _ _ (heatGramConstant_pos d).le
    (F.heatGram_column_lower_bound hr hrT hR hosc hε) c

/-! ## The corrected coordinates `ℓ_{e_j} + φ_{e_j}` of a corrector family as elements of `A₁` -/

/-- **Sublinearity of the correctors of a family** (centered form), from the oscillation bound
`C₁ R^{1−μ}` on `B_R`, `R ≥ R₀`, when `μ > 0`. -/
theorem SublinearCorrectorFamily.tendsto_centered {Λ : ℝ} {a : CoefficientField d Λ} {D : Mat d}
    {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) (i : Fin d) :
    Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
      (F.φ i x - ⨍ y in ball 0 R, F.φ i y) ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => C₁ * R ^ (-μ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hμ).const_mul C₁
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (inv_nonneg.2 hR.le) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
    have hs : 0 ≤ ∑ j, ∑ k, scalarRms volume (ball 0 R)
        (fun x => F.σ i x j k - ⨍ y in ball 0 R, F.σ i y j k) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
    have h := F.oscillation i R ((le_max_left _ _).trans hR)
    have hφ : scalarRms volume (ball 0 R) (fun x => F.φ i x - ⨍ y in ball 0 R, F.φ i y) ≤
        C₁ * R ^ (1 - μ) := by linarith
    calc R⁻¹ * Real.sqrt (⨍ x in ball 0 R, (F.φ i x - ⨍ y in ball 0 R, F.φ i y) ^ 2)
        ≤ R⁻¹ * (C₁ * R ^ (1 - μ)) := mul_le_mul_of_nonneg_left hφ (inv_nonneg.2 hR0.le)
      _ = C₁ * R ^ (-μ) := by
          rw [show (1 - μ) = 1 + -μ by ring, Real.rpow_add hR0, Real.rpow_one, mul_left_comm,
            ← mul_assoc R⁻¹ R, inv_mul_cancel₀ hR0.ne', one_mul]

/-- **Growth `o(R²)` of the corrected coordinate `ℓ_{e_j} + φ_{e_j}`** of a family, `μ > 0`. -/
theorem SublinearCorrectorFamily.growth_coordinate {Λ : ℝ} {a : CoefficientField d Λ}
    {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ)
    (j : Fin d) :
    Tendsto (fun R : ℝ => R ^ (-2 : ℤ) *
      Real.sqrt (⨍ x in ball 0 R, |dot (unitVector j) x + F.φ j x| ^ 2)) atTop (𝓝 0) := by
  have hu := sublinear_uncentered_of_centered (F.φ j) (fun R hR => (F.memLp j R hR).1)
    (F.tendsto_centered hμ j)
  have hlim : Tendsto (fun R : ℝ => R⁻¹ * (1 + R⁻¹ * Real.sqrt (⨍ x in ball 0 R, F.φ j x ^ 2)))
      atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add hu)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (zpow_nonneg hR.le _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have h1 : Real.sqrt (⨍ x in ball 0 R, |dot (unitVector j) x + F.φ j x| ^ 2) ≤
        R + Real.sqrt (⨍ x in ball 0 R, F.φ j x ^ 2) := by
      have ha := scalarRms_add_le (memLp_dot_ball (unitVector j) R) (F.memLp j R hR).1
      have hb := scalarRms_dot_ball_le (unitVector j) hR.le
      rw [euclideanNorm_unitVector_eq_one_of_coord, one_mul] at hb
      simp only [scalarRms, sq_abs] at ha hb ⊢
      linarith
    calc R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |dot (unitVector j) x + F.φ j x| ^ 2)
        ≤ R ^ (-2 : ℤ) * (R + Real.sqrt (⨍ x in ball 0 R, F.φ j x ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (zpow_nonneg hR.le _)
      _ = R⁻¹ * (1 + R⁻¹ * Real.sqrt (⨍ x in ball 0 R, F.φ j x ^ 2)) := by
          rw [zpow_neg, zpow_two]
          field_simp

/-- **The corrected coordinate `ℓ_{e_j} + φ_{e_j}` of a corrector family as an element of `A₁`**
(notation (4.26); the function `v = ℓ_{e_j} + φ_{e_j}` of Steps 3 and 4 of the route of the
quantitative (4.88)), for `μ > 0`: the equation and the weak gradient are fields of the family,
the growth `o(R²)` comes from the oscillation bound (`growth_coordinate`). -/
def SublinearCorrectorFamily.harmonicA1 {Λ : ℝ} {a : CoefficientField d Λ} {D : Mat d}
    {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀) (hμ : 0 < μ) (j : Fin d) :
    HarmonicA1 a where
  potential x := dot (unitVector j) x + F.φ j x
  grad x := unitVector j + F.gφ j x
  weak_gradient := hasWeakGradient_add (hasWeakGradient_dot (unitVector j)) (F.weak_gradient_φ j)
  local_energy R hR := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    exact ⟨(memLp_dot_ball (unitVector j) R).add (F.memLp j R hR).1,
      memLp_euclideanNorm_of_coord fun k =>
        memLp_component ((memLp_const (unitVector j)).add (F.memLp j R hR).2.1) k⟩
  harmonic := F.harmonic j
  growth := F.growth_coordinate hμ j

@[simp] theorem SublinearCorrectorFamily.harmonicA1_potential {Λ : ℝ}
    {a : CoefficientField d Λ} {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀)
    (hμ : 0 < μ) (j : Fin d) :
    (F.harmonicA1 hμ j).potential = fun x => dot (unitVector j) x + F.φ j x := rfl

@[simp] theorem SublinearCorrectorFamily.harmonicA1_grad {Λ : ℝ}
    {a : CoefficientField d Λ} {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀)
    (hμ : 0 < μ) (j : Fin d) :
    (F.harmonicA1 hμ j).grad = fun x => unitVector j + F.gφ j x := rfl

/-- **(4.87) for the corrected coordinates of a family**: above the scale of the family
(`R₀ ≤ 2T`, `1 ≤ 2T`), `‖e_j + ∇φ_{e_j}‖_{L̲²(B_T)} ≤ 128 Λ^{1/2} 2^{d/2} (1 + C₁)`, by the
Caccioppoli inequality on `B_T ⊂ B_{2T}` and the oscillation bound of the corrector on `B_{2T}`. -/
theorem SublinearCorrectorFamily.vectorRms_column_le {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} {D : Mat d} {μ C₁ R₀ : ℝ} (F : SublinearCorrectorFamily a D μ C₁ R₀)
    (hμ : 0 < μ) (hC₁ : 0 ≤ C₁) (hT : 0 < T) (hR : R₀ ≤ 2 * T) (h1 : 1 ≤ 2 * T) (j : Fin d) :
    vectorRms volume (ball 0 T) (fun x => unitVector j + F.gφ j x) ≤
      128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C₁) := by
  set u := F.harmonicA1 hμ j with hu
  have h2T : 0 < 2 * T := by linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (2 * T))) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 (2 * T))
  set k : ℝ := ⨍ y in ball 0 (2 * T), F.φ j y with hk
  have hcac := caccioppoli_ball hΛ a (z := 0) (r := T) (R := 2 * T) hT (by linarith)
    (u.local_energy (2 * T) h2T).1
    (fun i => memLp_component ((memLp_const (unitVector j)).add (F.memLp j (2 * T) h2T).2.1) i)
    (hasWeakGradient_mono (Set.subset_univ _) u.weak_gradient)
    (u.harmonic.mono' (Set.subset_univ _)) k
  -- the oscillation of `ℓ_{e_j} + φ_{e_j}` on `B_{2T}`
  set M : ℝ := 2 * T + C₁ * (2 * T) ^ (1 - μ) with hM
  have hrms : scalarRms volume (ball 0 (2 * T)) (fun x => u.potential x - k) ≤ M := by
    have e : (fun x => u.potential x - k) = fun x => dot (unitVector j) x + (F.φ j x - k) := by
      funext x
      simp only [hu, SublinearCorrectorFamily.harmonicA1_potential]
      ring
    rw [e]
    have ha : scalarRms volume (ball 0 (2 * T)) (fun x => dot (unitVector j) x + (F.φ j x - k)) ≤
        scalarRms volume (ball 0 (2 * T)) (fun x => dot (unitVector j) x) +
          scalarRms volume (ball 0 (2 * T)) (fun x => F.φ j x - k) :=
      scalarRms_add_le (memLp_dot_ball (unitVector j) (2 * T))
        ((F.memLp j (2 * T) h2T).1.sub (memLp_const k))
    have hb := scalarRms_dot_ball_le (unitVector j) h2T.le
    rw [euclideanNorm_unitVector_eq_one_of_coord, one_mul] at hb
    have hs : 0 ≤ ∑ i, ∑ l, scalarRms volume (ball 0 (2 * T))
        (fun x => F.σ j x i l - ⨍ y in ball 0 (2 * T), F.σ j y i l) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _
    have hosc := F.oscillation j (2 * T) hR
    have hc :
        scalarRms volume (ball 0 (2 * T)) (fun x => F.φ j x - k) ≤ C₁ * (2 * T) ^ (1 - μ) := by
      rw [hk]
      linarith
    linarith [hM]
  have hint := integral_sq_le_of_scalarRms_le (volume_real_ball_pos 0 h2T) hrms
  have hvol : volume.real (ball (0 : Vec d) (2 * T)) = 2 ^ d * volume.real (ball (0 : Vec d) T) :=
    volume_real_ball_mul two_pos T
  have hvT : 0 < volume.real (ball (0 : Vec d) T) := volume_real_ball_pos 0 hT
  -- `M / T ≤ 2 (1 + C₁)`
  have hMT : M ≤ 2 * T * (1 + C₁) := by
    have hp : (2 * T) ^ (1 - μ) ≤ 2 * T := by
      calc (2 * T) ^ (1 - μ) ≤ (2 * T) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = 2 * T := Real.rpow_one _
    have := mul_le_mul_of_nonneg_left hp hC₁
    rw [hM]
    nlinarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    have := Real.rpow_nonneg h2T.le (1 - μ)
    positivity
  have hav : ⨍ x in ball 0 T, euclideanSq (unitVector j + F.gφ j x) ≤
      (128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C₁)) ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    replace hcac : ∫ x in ball 0 T, euclideanSq (unitVector j + F.gφ j x) ≤
        4 * Λ * (32 / (2 * T - T)) ^ 2 * ∫ x in ball 0 (2 * T), (u.potential x - k) ^ 2 := hcac
    have e2 : 2 * T - T = T := by ring
    rw [e2] at hcac
    calc (volume.real (ball (0 : Vec d) T))⁻¹ *
          ∫ x in ball 0 T, euclideanSq (unitVector j + F.gφ j x)
        ≤ (volume.real (ball (0 : Vec d) T))⁻¹ *
          (4 * Λ * (32 / T) ^ 2 * (volume.real (ball (0 : Vec d) (2 * T)) * M ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcac.trans (mul_le_mul_of_nonneg_left hint (by positivity)))
            (inv_nonneg.2 hvT.le)
      _ = 4 * Λ * 32 ^ 2 * 2 ^ d * (M / T) ^ 2 := by
          rw [hvol]
          field_simp
      _ ≤ 4 * Λ * 32 ^ 2 * 2 ^ d * (2 * (1 + C₁)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine pow_le_pow_left₀ (div_nonneg hM0 hT.le) ?_ 2
          rw [div_le_iff₀ hT]
          linarith
      _ = (128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C₁)) ^ 2 := by
          rw [show (128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C₁)) ^ 2 =
              128 ^ 2 * Real.sqrt Λ ^ 2 * Real.sqrt (2 ^ d) ^ 2 * (1 + C₁) ^ 2 by ring,
            Real.sq_sqrt (show (0 : ℝ) ≤ Λ by linarith),
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 ^ d by positivity)]
          ring
  unfold vectorRms
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C₁))]
  exact Real.sqrt_le_sqrt hav

end QSH
