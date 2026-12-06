import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability

/-!
# The skew flux representation of `a^ε ∇w^ε - ā ∇u - F^ε`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the identity (6.30) inside the proof of Lemma 6.7, in a form that can be
used again for the boundary-layer argument.

For a corrector datum `D`, `ε > 0` and `u ∈ H¹_loc(ℝ^d)` with weak gradient `Du`, put
`g_k = ζ_ε ∗ ∂_k u` (`mollifiedPartial ε Du k`). The matrix field
`M = ε ∑_k g_k S^ε_{e_k}` is `skewFluxField ε Du D` (it depends on `u` only through `Du`).

* `skewFluxField_skew`, `skewFluxField_transpose`: `Mᵀ = -M` pointwise;
* `hasWeakGradient_skewFluxField_entry`: the entry `M_{ij}` has the explicit weak gradient
  `skewFluxGradient ε Du D i j = ∑_k (g_k DS_{e_k, ij}(·/ε) + (ε S^ε_{e_k, ij}) ∇g_k)` in `ℝ^d`
  (product rule and rescaling), and `isH1Loc_skewFluxField_entry` says that the entry lies in
  `H¹_loc(ℝ^d)`;
* `skewFluxRowDiv ε Du D` is the row divergence of `M`,
  `(rowDiv M)_i = ∑_k (g_k (∇·S_{e_k})_i(·/ε) + ∑_j (ε S^ε_{e_k, ij}) ∂_j g_k)`, where
  `(∇·S_{e_k})(·/ε)` is written by the equation (6.6) as `a^ε (e_k + ∇φ_{e_k}(·/ε)) - ā e_k`;
  `skewFluxRowDiv_eq` is its vector form `∑_k g_k (∇·S_{e_k})(·/ε) + ε ∑_k S^ε_{e_k} ∇g_k`, and
  `hasWeakDivergence_skewFluxField_row` says that row `i` of `M` has weak divergence
  `(rowDiv M)_i`; consequently `rowDiv M` is weakly divergence free
  (`hasWeakDivergence_skewFluxRowDiv`);
* `skewFluxRowDiv_eq_twoScale_explicit`, `twoScale_flux_eq_skewFluxRowDiv_ae`: the identity
  `a^ε ∇w^ε - ā ∇u - F^ε = rowDiv M`, pointwise for the explicit gradient of the two-scale
  expansion and almost everywhere for every weak gradient of it;
* the cut-off form: for a smooth `η`, `η M` is skew and, with the sign convention
  `(rowDiv N)_i = ∑_m ∂_m N_{im}` and `(M ∇η)_i = ∑_m M_{im} ∂_m η` (`Matrix.mulVec`),
  `rowDiv (η M) = η rowDiv M + M ∇η` weakly (`hasWeakDivergence_row_cutoff`,
  `hasWeakDivergence_cutoff_skewFluxField_row`); the field `η rowDiv M + M ∇η` is weakly divergence
  free (`hasWeakDivergence_zero_cutoff_skewFluxField`), for `η` replaced by `1 - η` this is the
  statement that the row divergence of the skew field `(1 - η) M` is divergence free.
-/

open MeasureTheory

open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The matrix field `M` and its row divergence -/

/-- **The skew matrix field** `M = ε ∑_k (ζ_ε ∗ ∂_k u) S^ε_{e_k}` of the proof of Lemma 6.7;
`Du` is the weak gradient of `u`. -/
def skewFluxField {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ) (Du : Vec d → Vec d)
    (D : CorrectorData a aBar) (x : Vec d) : Mat d :=
  Matrix.of fun i m => ∑ k : Fin d,
    mollifiedPartial ε Du k x * (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)

/-- The explicit weak gradient of the entry `M_{im}`:
`∑_k (g_k DS_{e_k, im}(·/ε) + (ε S^ε_{e_k, im}) ∇g_k)`. -/
def skewFluxGradient {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ) (Du : Vec d → Vec d)
    (D : CorrectorData a aBar) (i m : Fin d) (x : Vec d) : Vec d :=
  ∑ k : Fin d, (mollifiedPartial ε Du k x • D.DS (unitVector k) i m (ε⁻¹ • x) +
    (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) •
      gradient (mollifiedPartial ε Du k) x)

/-- **The row divergence of `M`**:
`(rowDiv M)_i = ∑_k (g_k ((∇·S_{e_k})_i)(·/ε) + ∑_j (ε S^ε_{e_k, ij}) ∂_j g_k)`, where
`(∇·S_{e_k})_i(·/ε) = (a^ε (e_k + ∇φ_{e_k}(·/ε)) - ā e_k)_i` by (6.6). -/
def skewFluxRowDiv {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ) (Du : Vec d → Vec d)
    (D : CorrectorData a aBar) (x : Vec d) : Vec d := fun i =>
  ∑ k : Fin d, (mollifiedPartial ε Du k x *
    (((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))) i -
      (aBar.mulVec (unitVector k)) i) +
    ∑ j, (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i j) *
      gradient (mollifiedPartial ε Du k) x j)

theorem skewFluxField_apply {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ)
    (Du : Vec d → Vec d) (D : CorrectorData a aBar) (x : Vec d) (i m : Fin d) :
    skewFluxField ε Du D x i m = ∑ k : Fin d,
      mollifiedPartial ε Du k x * (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) :=
  rfl

/-- The entries of the rescaled flux corrector of a corrector datum are skew-symmetric. -/
theorem CorrectorData.rescaledFluxCorrector_skew {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) (ε : ℝ) (k : Fin d) (x : Vec d) (i m : Fin d) :
    rescaledFluxCorrector ε (D.S (unitVector k)) x i m =
      -rescaledFluxCorrector ε (D.S (unitVector k)) x m i := by
  have hs : ∀ y, D.S (unitVector k) y m i = -D.S (unitVector k) y i m := fun y =>
    D.flux_skew (unitVector k) (euclideanNorm_unitVector k) y i m
  simp only [rescaledFluxCorrector, Matrix.of_apply, hs, mul_neg, integral_neg]
  ring

/-- **`M` is skew-symmetric**, entrywise. -/
theorem skewFluxField_skew {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ)
    (Du : Vec d → Vec d) (D : CorrectorData a aBar) (x : Vec d) (i m : Fin d) :
    skewFluxField ε Du D x i m = -skewFluxField ε Du D x m i := by
  simp only [skewFluxField, Matrix.of_apply, D.rescaledFluxCorrector_skew ε _ x m i, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- **`Mᵀ = -M`** pointwise. -/
theorem skewFluxField_transpose {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ)
    (Du : Vec d → Vec d) (D : CorrectorData a aBar) (x : Vec d) :
    (skewFluxField ε Du D x).transpose = -skewFluxField ε Du D x := by
  ext i m
  rw [Matrix.transpose_apply, Matrix.neg_apply, skewFluxField_skew ε Du D x m i]

/-- A cut-off of the skew field `M` is skew-symmetric. -/
theorem cutoff_skewFluxField_skew {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ)
    (Du : Vec d → Vec d) (D : CorrectorData a aBar) (η : Vec d → ℝ) (x : Vec d) (i m : Fin d) :
    η x * skewFluxField ε Du D x i m = -(η x * skewFluxField ε Du D x m i) := by
  rw [skewFluxField_skew ε Du D x i m, mul_neg]

/-- The cut-off `η M` is skew-symmetric as a matrix. -/
theorem cutoff_skewFluxField_transpose {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ)
    (Du : Vec d → Vec d) (D : CorrectorData a aBar) (η : Vec d → ℝ) (x : Vec d) :
    (η x • skewFluxField ε Du D x).transpose = -(η x • skewFluxField ε Du D x) := by
  rw [Matrix.transpose_smul, skewFluxField_transpose, smul_neg]

/-- The vector form of the row divergence:
`rowDiv M = ∑_k g_k (a^ε (e_k + ∇φ_{e_k}(·/ε)) - ā e_k) + ε ∑_k S^ε_{e_k} ∇g_k`, that is
`∑_k g_k (∇·S_{e_k})(·/ε) + ε ∑_k S^ε_{e_k} ∇g_k`. -/
theorem skewFluxRowDiv_eq {a : CoefficientField d Λ} {aBar : Mat d} (ε : ℝ)
    (Du : Vec d → Vec d) (D : CorrectorData a aBar) (x : Vec d) :
    skewFluxRowDiv ε Du D x =
      (∑ k : Fin d, mollifiedPartial ε Du k x •
        ((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x)) -
          aBar.mulVec (unitVector k))) +
      ∑ k : Fin d, (ε • rescaledFluxCorrector ε (D.S (unitVector k)) x).mulVec
        (gradient (mollifiedPartial ε Du k) x) := by
  funext i
  simp only [skewFluxRowDiv, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.sum_add_distrib]

/-! ## Entries of `M`: weak gradients -/

/-- **The entries of `M` have weak gradients on `ℝ^d`** (product rule with the smooth factor
`g_k` and the rescaling of the flux corrector). -/
theorem hasWeakGradient_skewFluxField_entry {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) (i m : Fin d) :
    HasWeakGradient Set.univ (fun x => skewFluxField ε Du D x i m)
      (skewFluxGradient ε Du D i m) := by
  have hk : ∀ k : Fin d, HasWeakGradient Set.univ
      (fun x => (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) *
        mollifiedPartial ε Du k x)
      (fun x => mollifiedPartial ε Du k x • D.DS (unitVector k) i m (ε⁻¹ • x) +
        (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) •
          gradient (mollifiedPartial ε Du k) x) := fun k =>
    (D.hasWeakGradient_mul_rescaledFluxCorrector (euclideanNorm_unitVector k) hε i m).mul_smooth
      (contDiff_mollifiedPartial hε hu k)
  have h := HasWeakGradient.finsetSum Finset.univ (fun _ => (1 : ℝ)) (fun k _ => hk k)
  have e1 : (fun x => skewFluxField ε Du D x i m) = fun x => ∑ k : Fin d, 1 *
      ((ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) * mollifiedPartial ε Du k x) := by
    funext x
    simp only [skewFluxField, Matrix.of_apply, one_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have e2 : skewFluxGradient ε Du D i m = fun x => ∑ k : Fin d, (1 : ℝ) •
      (mollifiedPartial ε Du k x • D.DS (unitVector k) i m (ε⁻¹ • x) +
        (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) •
          gradient (mollifiedPartial ε Du k) x) := by
    funext x
    simp only [skewFluxGradient, one_smul]
  rw [e1, e2]
  exact h

/-! ## Entries of `M`: local square integrability -/

/-- A continuous scalar factor preserves `L²` of a ball. -/
private theorem memLp_continuous_smul_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → E} {h : Vec d → ℝ} (hh : Continuous h) {R : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => h x • f x) 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hh.continuousOn
  refine hf.of_le_mul (c := C) (hh.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero (d := d) R)] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall_zero R hx)) (norm_nonneg _)

/-- An `L²` scalar function times a continuous vector field is `L²` on a ball. -/
private theorem memLp_smul_continuous_ball {s : Vec d → ℝ} {v : Vec d → Vec d}
    (hv : Continuous v) {R : ℝ} (hs : MemLp s 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => s x • v x) 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hv.continuousOn
  refine hs.of_le_mul (c := C) (hs.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero (d := d) R)] with x hx
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall_zero R hx)) (norm_nonneg _)

/-- Dilation `x ↦ f(x/ε)` preserves local square integrability. -/
private theorem memLp_comp_inv_smul_ball {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 < R) : MemLp (fun x => f (ε⁻¹ • x)) 2 (volume.restrict (ball 0 R)) := by
  have hsub : ε⁻¹ • ball (0 : Vec d) R ⊆ ball 0 (ε⁻¹ * R) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : euclideanNorm x < R := by simpa [ball] using hx
    show euclideanNorm (ε⁻¹ • x - 0) < ε⁻¹ * R
    rw [sub_zero, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε.le)]
    exact mul_lt_mul_of_pos_left hx' (inv_pos.2 hε)
  exact MemLp.comp_smul_restrict (inv_pos.2 hε).ne' (measurableSet_ball_zero (d := d) R)
    ((hf (ε⁻¹ * R) (mul_pos (inv_pos.2 hε) hR)).mono_measure (Measure.restrict_mono hsub le_rfl))

/-- The rescaled flux corrector entry is `L²` on balls. -/
private theorem memLp_mul_rescaledFluxCorrector_apply {S : Vec d → Mat d} {i j : Fin d}
    {DSij : Vec d → Vec d} (h : IsH1Loc (fun x => S x i j) DSij) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 < R) :
    MemLp (fun x => ε * rescaledFluxCorrector ε S x i j) 2 (volume.restrict (ball 0 R)) := by
  have h1 := ((memLp_comp_inv_smul_ball (fun R hR => (h.1 R hR).1) hε hR).sub
    (memLp_const (∫ y, heatKernel 0 ε⁻¹ y * S y i j))).const_mul ε
  have e : (fun x => ε * rescaledFluxCorrector ε S x i j) =
      fun x => ε * (S (ε⁻¹ • x) i j - ∫ y, heatKernel 0 ε⁻¹ y * S y i j) := by
    funext x
    simp only [rescaledFluxCorrector, Matrix.of_apply]
  rw [e]
  exact h1

/-- **The entries of `M` lie in `H¹_loc(ℝ^d)`**, with the weak gradient `skewFluxGradient`. -/
theorem isH1Loc_skewFluxField_entry {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) (i m : Fin d) :
    IsH1Loc (fun x => skewFluxField ε Du D x i m) (skewFluxGradient ε Du D i m) := by
  refine ⟨fun R hR => ⟨?_, ?_⟩, hasWeakGradient_skewFluxField_entry D hε hu i m⟩
  · have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), MemLp (fun x => mollifiedPartial ε Du k x *
        (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)) 2
        (volume.restrict (ball 0 R)) := fun k _ =>
      memLp_continuous_smul_ball (contDiff_mollifiedPartial hε hu k).continuous
        (memLp_mul_rescaledFluxCorrector_apply (D.flux_h1 _ (euclideanNorm_unitVector k) i m) hε
          hR)
    exact memLp_finsetSum _ hk
  · have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)), MemLp
        (fun x => mollifiedPartial ε Du k x • D.DS (unitVector k) i m (ε⁻¹ • x) +
          (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) •
            gradient (mollifiedPartial ε Du k) x) 2 (volume.restrict (ball 0 R)) := by
      intro k _
      have hg := contDiff_mollifiedPartial hε hu k
      have hdg : Continuous (gradient (mollifiedPartial ε Du k)) :=
        continuous_pi fun j => (contDiff_coordinateDerivative_top hg j).continuous
      exact (memLp_continuous_smul_ball hg.continuous
        (memLp_comp_inv_smul_ball (fun R hR => (D.flux_h1 _ (euclideanNorm_unitVector k) i m).1 R hR
          |>.2) hε hR)).add
        (memLp_smul_continuous_ball hdg
          (memLp_mul_rescaledFluxCorrector_apply (D.flux_h1 _ (euclideanNorm_unitVector k) i m)
            hε hR))
    exact memLp_finsetSum _ hk

/-! ## The row divergence of `M` -/

/-- **Row `i` of `M` has weak divergence `(rowDiv M)_i`** in `ℝ^d`. -/
theorem hasWeakDivergence_skewFluxField_row {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) (i : Fin d) :
    HasWeakDivergence Set.univ (fun x m => skewFluxField ε Du D x i m)
      (fun x => skewFluxRowDiv ε Du D x i) := by
  have h := hasWeakDivergence_finset_sum_of Finset.univ
    (F := fun k x => mollifiedPartial ε Du k x • fun m =>
      ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)
    (f := fun k x => mollifiedPartial ε Du k x *
      (((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))) i -
        (aBar.mulVec (unitVector k)) i) +
      dot (fun m => ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)
        (gradient (mollifiedPartial ε Du k) x))
    fun k _ => (D.hasWeakDivergence_mul_rescaledFluxCorrector_row
      (euclideanNorm_unitVector k) hε i).smul_smooth (contDiff_mollifiedPartial hε hu k)
  have e1 : (fun x m => skewFluxField ε Du D x i m) = fun x => ∑ k : Fin d,
      mollifiedPartial ε Du k x • fun m =>
        ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m := by
    funext x m
    simp [skewFluxField, Finset.sum_apply]
  rw [e1]
  exact h

/-- **The row divergence of `M` is weakly divergence free** in `ℝ^d` (the skew cancellation). -/
theorem hasWeakDivergence_skewFluxRowDiv {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) :
    HasWeakDivergence Set.univ (skewFluxRowDiv ε Du D) (fun _ => 0) :=
  hasWeakDivergence_zero_of_skew_rows (M := skewFluxField ε Du D)
    (skewFluxField_skew ε Du D) (hasWeakDivergence_skewFluxField_row D hε hu)

/-! ## The identity `a^ε ∇w^ε - ā ∇u - F^ε = rowDiv M` -/

/-- **The identity (6.30), pointwise, for the explicit gradient of the two-scale expansion.** -/
theorem skewFluxRowDiv_eq_twoScale_explicit {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) (x : Vec d) :
    (a (ε⁻¹ • x)).mulVec (twoScaleExpansionGradient ε Du D.φ D.Dφ x) - aBar.mulVec (Du x) -
        twoScaleFlux a aBar ε u Du D.φ D.S x = skewFluxRowDiv ε Du D x := by
  have hd1 : ∀ (j : Fin d) (x : Vec d), coordinateDerivative j (mollifierConv ε u) x =
      mollifiedPartial ε Du j x := fun j x =>
    congrFun (coordinateDerivative_mollifierConv_of_isH1Loc hε hu j) x
  have hd2 : ∀ (j k : Fin d) (x : Vec d),
      coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x =
        gradient (mollifiedPartial ε Du k) x j := fun j k x =>
    congrFun (coordinateDerivative_coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu.2
      j k) x
  funext i
  have key := twoScale_pointwise_identity (a (ε⁻¹ • x)) aBar ε (Du x)
    (fun k => mollifiedPartial ε Du k x) (fun k => gradient (mollifiedPartial ε Du k) x)
    (fun k => rescaledCorrector ε (D.φ (unitVector k)) x)
    (fun k => D.Dφ (unitVector k) (ε⁻¹ • x))
    (fun k => rescaledFluxCorrector ε (D.S (unitVector k)) x) i
  simp only [skewFluxRowDiv, twoScaleFlux, twoScaleExpansionGradient, hd1, hd2, Pi.sub_apply]
  exact key

/-- **The identity (6.30), almost everywhere, for every weak gradient `Dw` of the two-scale
expansion `w^ε`:** `a^ε ∇w^ε - ā ∇u - F^ε = rowDiv M`. -/
theorem twoScale_flux_eq_skewFluxRowDiv_ae {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {Dw : Vec d → Vec d}
    (hDw : HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) - twoScaleFlux a aBar ε u Du D.φ D.S x =
        skewFluxRowDiv ε Du D x := by
  have hae : twoScaleExpansionGradient ε Du D.φ D.Dφ =ᵐ[volume] Dw :=
    hasWeakGradient_ae_eq (hasWeakGradient_twoScaleExpansion D hε hu) hDw
      (Filter.EventuallyEq.refl _ _)
  filter_upwards [hae] with x hx
  rw [← hx]
  exact skewFluxRowDiv_eq_twoScale_explicit D hε hu x

/-! ## Cut-off forms -/

/-- **Cut-off of the rows.** If the rows of a matrix field `N` have weak divergences `G_i` and `η`
is smooth, then row `i` of `η N` has weak divergence `η G_i + (N ∇η)_i`, where
`(N ∇η)_i = ∑_m N_{im} ∂_m η` is `Matrix.mulVec`. -/
theorem hasWeakDivergence_row_cutoff {N : Vec d → Mat d} {G : Vec d → Vec d} {i : Fin d}
    (H : HasWeakDivergence Set.univ (fun x m => N x i m) (fun x => G x i)) {η : Vec d → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    HasWeakDivergence Set.univ (fun x m => η x * N x i m)
      (fun x => η x * G x i + (N x).mulVec (gradient η x) i) := by
  have h := H.smul_smooth hη
  convert h using 1
  funext x
  rfl

/-- **Cut-off of the skew flux field.** Row `i` of `η M` has weak divergence
`η (rowDiv M)_i + (M ∇η)_i`. -/
theorem hasWeakDivergence_cutoff_skewFluxField_row {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (i : Fin d) :
    HasWeakDivergence Set.univ (fun x m => η x * skewFluxField ε Du D x i m)
      (fun x => η x * skewFluxRowDiv ε Du D x i +
        (skewFluxField ε Du D x).mulVec (gradient η x) i) :=
  hasWeakDivergence_row_cutoff (N := skewFluxField ε Du D) (G := skewFluxRowDiv ε Du D)
    (hasWeakDivergence_skewFluxField_row D hε hu i) hη

/-- **The row divergence of a cut-off of `M` is weakly divergence free:** for smooth `η`, the
field `η rowDiv M + M ∇η` (the row divergence of the skew field `η M`) has weak divergence `0`
in `ℝ^d`. -/
theorem hasWeakDivergence_zero_cutoff_skewFluxField {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    HasWeakDivergence Set.univ
      (fun x => η x • skewFluxRowDiv ε Du D x + (skewFluxField ε Du D x).mulVec (gradient η x))
      (fun _ => 0) :=
  hasWeakDivergence_zero_of_skew_rows
    (M := fun x => η x • skewFluxField ε Du D x)
    (fun x i m => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact cutoff_skewFluxField_skew ε Du D η x i m)
    (fun i => by
      simpa using hasWeakDivergence_cutoff_skewFluxField_row D hε hu hη i)

end QSH
