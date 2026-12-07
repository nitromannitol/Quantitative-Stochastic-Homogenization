import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerGeometry
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69

/-!
# Section 6.3: Lemma 6.13 from Lemma 6.14

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, Lemma 6.13 and its proof.

`lemma_6_13_of_lemma_6_14 : lemma_6_14_statement → lemma_6_13_statement`.

The proof follows the print. On the open layer `L = {x ∈ U : dist(x, ∂U) < 3R(ε)}` the explicit
weak gradient of `T_ε` (`boundaryLayerTestGradient`) is bounded pointwise by
`∑_k |∇φ_{e_k}(·/ε)| |ζ_ε ∗ ∂_k u| + ε |φ^ε_{e_k}| |∇(ζ_ε ∗ ∂_k u)| + C (ε/R) |φ^ε_{e_k}| |ζ_ε ∗ ∂_k u|`
(`euclideanNorm_boundaryLayerTestGradient_le`), and it vanishes on `U \ L`. Each term is bounded in
`L²(L)` by Lemma 6.9, (6.33) and (6.34), the sum over the lattice cubes being `R^{1/2-1/p}` times
the normalized layer norms `X¹_ε`, `X²_ε` (`latticeLqNorm_boundaryLayer_eq`), and
`‖∂_k u‖_{L^p(L + 3ε □₀)}` is bounded by Lemma 6.14 with `q = p`, `β = γ`
(`exists_eLpNorm_cubeThickening_boundaryLayer_le`), which is the estimate (6.49).

Two points of the proof need an argument that the print does not give.

* Radii above `1`. Lemma 6.14 is stated for `r ≤ 1`, and the radius `3R + 3ε/2 ≤ 6R` needed here
  can exceed `1`. For `q = p` the estimate for `r ≥ 1` is the trivial one,
  `‖f‖_{L^p(∂U + B_r)} ≤ ‖f‖_{L^p(ℝ^d)} ≤ r^β ‖f‖_{L^p(ℝ^d)}`
  (`exists_eLpNorm_thickening_le`), so the exponent `γ ≥ 0` is all that is used.
* The case `Z_ε = 0`. The right side of (6.45) is then `0 · ‖u‖ = 0` in `[0, ∞]`, also when
  `‖u‖ = ∞`. No estimate is multiplied by `‖u‖` after a division: the proof is a chain of
  inequalities in `[0, ∞]` whose last step is the distributive law, and every step is valid for
  `0` and `∞`. In particular the inequality of Lemma 6.9 holds when the lattice norm is `0` (its
  proof treats `0 · ∞ = 0`), which is the statement that a vanishing `X¹_ε`, `X²_ε` forces
  `φ^ε_{e_k}` and `∇φ_{e_k}(·/ε)` to vanish almost everywhere on the layer.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The width `R(ε)` -/

/-- `ε ≤ 2 R(ε)` for `ε ∈ (0, 1/2]`: for `d = 2`, `R(ε) = ε |log ε|^{1/2} ≥ ε (log 2)^{1/2} ≥ ε / 2`. -/
theorem le_two_mul_boundaryLayerWidth {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ε ≤ 2 * boundaryLayerWidth d ε := by
  unfold boundaryLayerWidth
  split_ifs
  · have hlog : Real.log ε ≤ -Real.log 2 := by
      have h := Real.log_le_log hε hε2
      rwa [one_div, Real.log_inv] at h
    have h2 := Real.log_two_gt_d9
    have habs : (1 / 4 : ℝ) ≤ |Real.log ε| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hs : (1 / 2 : ℝ) ≤ Real.sqrt |Real.log ε| := by
      have h3 : Real.sqrt (1 / 4) ≤ Real.sqrt |Real.log ε| := Real.sqrt_le_sqrt habs
      have e : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      linarith
    have h4 := mul_le_mul_of_nonneg_left hs hε.le
    linarith
  · linarith

/-! ## `‖f‖_{L^p}` on the thickened layer: (6.49) -/

private theorem compl_nonempty_of_isBounded_aux [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) : Uᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  exact NormedSpace.unbounded_univ ℝ (Vec d) (h ▸ hUb)

/-- **Lemma 6.14 for all radii, with `q = p` and `β = γ ≥ 0`**: for `r ≤ 1` this is
`lemma_6_14_statement`, for `r ≥ 1` it is the trivial bound `‖f‖_{L^p(A)} ≤ ‖f‖_{L^p(ℝ^d)}`
(and `γ = 0` is the trivial case). -/
theorem exists_eLpNorm_thickening_le (h14 : lemma_6_14_statement) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α γ : ℝ} {p : ℝ≥0∞} (hp : 2 < p)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγp : γ ≤ 1 / p.toReal) (hγα : γ < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), MemLp f p volume →
      (α = 1 → HasWeakGradient Set.univ f Df) → ∀ r : ℝ, 0 < r →
      eLpNorm f p (volume.restrict (Metric.thickening r (frontier U))) ≤
        ENNReal.ofReal (C * r ^ γ) *
          (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  rcases hγ0.eq_or_lt with h0 | hpos
  · refine ⟨1, one_pos, fun f Df _ _ r _ => ?_⟩
    rw [← h0, Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul]
    exact (eLpNorm_mono_measure f Measure.restrict_le_self).trans le_self_add
  · obtain ⟨C0, hC0, hC⟩ := h14 d U hU hb α γ p p hα0 hα1 hp1 hp1.le le_rfl hpos hγp
      (by rw [sub_self, zero_add]; exact hγα)
    refine ⟨max C0 1, lt_max_of_lt_left hC0, fun f Df hf hDf r hr => ?_⟩
    by_cases hr1 : r ≤ 1
    · refine (hC f Df hf hDf r hr hr1).trans ?_
      gcongr
      exact le_max_left _ _
    · have hr1' : 1 ≤ r := (not_le.1 hr1).le
      have h1 : (1 : ℝ) ≤ max C0 1 * r ^ γ :=
        one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_rpow hr1' hγ0)
      calc eLpNorm f p (volume.restrict (Metric.thickening r (frontier U)))
          ≤ eLpNorm f p volume := eLpNorm_mono_measure f Measure.restrict_le_self
        _ ≤ 1 * (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
          rw [one_mul]
          exact le_self_add
        _ ≤ _ := by
          gcongr
          exact ENNReal.one_le_ofReal.2 h1

/-- **(6.49)**: `‖∂_k u‖_{L^p(V_ε)} ≤ C R(ε)^γ ‖∂_k u‖_{W^{α,p}(ℝ^d)}` on the set
`V_ε = (boundaryLayer U 3R) + 3ε □₀` on which Lemma 6.9 integrates (`q = p`, `β = γ`,
`r = 3R + 3ε/2 ≤ 6R`). -/
theorem exists_eLpNorm_cubeThickening_boundaryLayer_le (h14 : lemma_6_14_statement) [NeZero d]
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α γ : ℝ}
    {p : ℝ≥0∞} (hp : 2 < p) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ)
    (hγp : γ ≤ 1 / p.toReal) (hγα : γ < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d),
      MemLp f p volume → (α = 1 → HasWeakGradient Set.univ f Df) →
      eLpNorm f p (volume.restrict
          (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) (3 * ε))) ≤
        ENNReal.ofReal (C * boundaryLayerWidth d ε ^ γ) *
          (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
  obtain ⟨C0, hC0, hC⟩ := exists_eLpNorm_thickening_le h14 hU hb hp hα0 hα1 hγ0 hγp hγα
  refine ⟨C0 * 6 ^ γ, by positivity, fun ε hε hε2 f Df hf hDf => ?_⟩
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hRe := le_two_mul_boundaryLayerWidth (d := d) hε hε2
  have hne := compl_nonempty_of_isBounded_aux hb
  have hsub : cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) (3 * ε) ⊆
      Metric.thickening (6 * boundaryLayerWidth d ε) (frontier U) :=
    (cubeThickening_boundaryLayer_subset_thickening_three_eps hU.1 hne _ hε).trans
      (Metric.thickening_mono (by linarith) _)
  have h6 : (6 * boundaryLayerWidth d ε) ^ γ = 6 ^ γ * boundaryLayerWidth d ε ^ γ :=
    Real.mul_rpow (by norm_num) hR.le
  refine (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)).trans ?_
  refine (hC f Df hf hDf _ (by positivity)).trans (le_of_eq ?_)
  rw [h6, mul_assoc]

/-! ## The lattice norms of the layer -/

/-- The lattice norm of the layer is `R^{1/2 - 1/p}` times the normalized one of
`boundaryLayerLatticeNorm`. -/
theorem latticeLqNorm_boundaryLayer_eq {U : Set (Vec d)} {ε : ℝ} {p : ℝ≥0∞} (hp : 2 < p)
    (hR : 0 < boundaryLayerWidth d ε) (A : Vec d → ℝ≥0∞) :
    latticeLqNorm ε (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) ε)
        (dualExponent p) A =
      ENNReal.ofReal (boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) *
        boundaryLayerLatticeNorm U ε p A := by
  unfold boundaryLayerLatticeNorm
  rw [one_div_dualExponent hp, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    ← Real.rpow_add hR]
  simp

/-- **The two estimates of Lemma 6.9 on the layer, with (6.49)**, for one function `f` (a
corrector, or the length of its gradient) and one derivative `g = ∂_k u`:
`‖f |ζ_ε ∗ g|‖_{L²(L)} ≤ C R^{1/2+γ-1/p} X(f) ‖g‖_{W^{α,p}}` and
`‖f |∇(ζ_ε ∗ g)|‖_{L²(L)} ≤ C ε^{α-1} R^{1/2-1/p} X(f) [g]_{W^{α,p}}`,
with `X(f)` the normalized layer norm `boundaryLayerLatticeNorm` of the cube norms of `f`. -/
theorem exists_eLpNorm_boundaryLayer_mul_le (h14 : lemma_6_14_statement) [NeZero d]
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α γ : ℝ}
    {p : ℝ≥0∞} (hp : 2 < p) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ)
    (hγp : γ ≤ 1 / p.toReal) (hγα : γ < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (f g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p volume → (α = 1 → HasWeakGradient Set.univ g Dg) →
      eLpNorm (fun x => f x * mollifierConv ε g x) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) ≤
        ENNReal.ofReal (C * boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal)) *
          boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε f) *
          (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg) ∧
      eLpNorm (fun x => f x * euclideanNorm (gradient (mollifierConv ε g) x)) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) ≤
        ENNReal.ofReal (C * ε ^ (α - 1) * boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) *
          boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε f) *
          sobolevSeminorm α p Set.univ g Dg := by
  obtain ⟨CL, hCL, hL⟩ :=
    exists_eLpNorm_cubeThickening_boundaryLayer_le h14 hU hb hp hα0 hα1 hγ0 hγp hγα
  obtain ⟨C69, hC69, h69⟩ :=
    lemma_6_9 d p α (Nat.pos_of_ne_zero (NeZero.ne d)) hp hα0.le hα1
  refine ⟨C69 * (1 + CL), by positivity, fun ε hε hε2 f g Dg hg hDg => ?_⟩
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hLo : IsOpen (boundaryLayer U (3 * boundaryLayerWidth d ε)) :=
    isOpen_boundaryLayer hU.1 _
  have hLb : Bornology.IsBounded (boundaryLayer U (3 * boundaryLayerWidth d ε)) :=
    hb.subset fun x hx => hx.1
  obtain ⟨h1, h2⟩ := h69 _ hLo hLb ε hε f g Dg
  rw [latticeLqNorm_boundaryLayer_eq hp hR] at h1 h2
  have hgV : MemLp g p (volume.restrict
      (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) (3 * ε))) := hg.restrict _
  have hDgV : α = 1 → HasWeakGradient
      (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) (3 * ε)) g Dg :=
    fun h => (hDg h).mono (Set.subset_univ _)
  have hLg := hL ε hε hε2 g Dg hg hDg
  have hsem : sobolevSeminorm α p
      (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) (3 * ε)) g Dg ≤
      sobolevSeminorm α p Set.univ g Dg := sobolevSeminorm_mono (Set.subset_univ _) g Dg
  have h2' := h2 hgV hDgV
  generalize boundaryLayerWidth d ε = R at h1 h2' hLg hR hsem ⊢
  have hθ : 0 < R ^ ((1 : ℝ) / 2 - 1 / p.toReal) := Real.rpow_pos_of_pos hR _
  have hγR : 0 < R ^ γ := Real.rpow_pos_of_pos hR _
  have hεα : 0 < ε ^ (α - 1) := Real.rpow_pos_of_pos hε _
  have hexp : R ^ ((1 : ℝ) / 2 - 1 / p.toReal) * R ^ γ = R ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  constructor
  · refine h1.trans ?_
    have e1 : ENNReal.ofReal (C69 * (CL * R ^ γ) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) =
        ENNReal.ofReal C69 * ENNReal.ofReal (CL * R ^ γ) *
          ENNReal.ofReal (R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC69.le (mul_nonneg hCL.le hγR.le)),
        ENNReal.ofReal_mul hC69.le]
    have hreal : C69 * (CL * R ^ γ) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal) ≤
        C69 * (1 + CL) * R ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal) := by
      rw [← hexp]
      have : C69 * CL ≤ C69 * (1 + CL) := by nlinarith
      calc C69 * (CL * R ^ γ) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal)
          = C69 * CL * (R ^ ((1 : ℝ) / 2 - 1 / p.toReal) * R ^ γ) := by ring
        _ ≤ C69 * (1 + CL) * (R ^ ((1 : ℝ) / 2 - 1 / p.toReal) * R ^ γ) :=
          mul_le_mul_of_nonneg_right this (mul_nonneg hθ.le hγR.le)
    calc _ ≤ ENNReal.ofReal C69 *
          (ENNReal.ofReal (R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) *
            boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε f)) *
          (ENNReal.ofReal (CL * R ^ γ) *
            (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg)) := by gcongr
      _ = ENNReal.ofReal (C69 * (CL * R ^ γ) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) *
          boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε f) *
          (eLpNorm g p volume + sobolevSeminorm α p Set.univ g Dg) := by
          rw [e1]
          ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl) le_rfl
  · refine h2'.trans ?_
    have e2 : ENNReal.ofReal (C69 * ε ^ (α - 1) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) =
        ENNReal.ofReal (C69 * ε ^ (α - 1)) *
          ENNReal.ofReal (R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) :=
      ENNReal.ofReal_mul (mul_nonneg hC69.le hεα.le)
    have hreal : C69 * ε ^ (α - 1) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal) ≤
        C69 * (1 + CL) * ε ^ (α - 1) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
      have : C69 ≤ C69 * (1 + CL) := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hεα.le) hθ.le
    calc _ ≤ ENNReal.ofReal (C69 * ε ^ (α - 1)) *
          (ENNReal.ofReal (R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) *
            boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε f)) *
          sobolevSeminorm α p Set.univ g Dg := by gcongr
      _ = ENNReal.ofReal (C69 * ε ^ (α - 1) * R ^ ((1 : ℝ) / 2 - 1 / p.toReal)) *
          boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε f) *
          sobolevSeminorm α p Set.univ g Dg := by
          rw [e2]
          ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl) le_rfl

/-! ## The three functions of the proof -/

/-- `|∇φ_{e_k}(·/ε)| · (ζ_ε ∗ ∂_k u)`, the first term of `∇T_ε`. -/
def boundaryLayerGradTerm (ε : ℝ) (Dφ : Vec d → Vec d → Vec d) (Du : Vec d → Vec d) (k : Fin d)
    (x : Vec d) : ℝ :=
  euclideanNorm (Dφ (unitVector k) (ε⁻¹ • x)) * mollifierConv ε (fun y => Du y k) x

/-- `φ^ε_{e_k} · |∇(ζ_ε ∗ ∂_k u)|`, the second term of `∇T_ε` (up to the factor `ε`). -/
def boundaryLayerHessTerm (ε : ℝ) (φ : Vec d → Vec d → ℝ) (Du : Vec d → Vec d) (k : Fin d)
    (x : Vec d) : ℝ :=
  rescaledCorrector ε (φ (unitVector k)) x *
    euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x)

/-- `φ^ε_{e_k} · (ζ_ε ∗ ∂_k u)`, the third term of `∇T_ε` and the term of `T_ε` (up to the factors
`ε`, `ε / R`). -/
def boundaryLayerPotTerm (ε : ℝ) (φ : Vec d → Vec d → ℝ) (Du : Vec d → Vec d) (k : Fin d)
    (x : Vec d) : ℝ :=
  rescaledCorrector ε (φ (unitVector k)) x * mollifierConv ε (fun y => Du y k) x

/-! ## Pointwise bounds -/

private theorem euclideanNorm_finsetSum_le_aux {ι : Type*} (S : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ n ∈ S, v n) ≤ ∑ n ∈ S, euclideanNorm (v n) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [euclideanNorm, euclideanSq, dot]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclideanNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem euclideanNorm_nonneg_aux (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

/-- **The gradient of the cutoff vanishes where the cutoff does** (the cutoff is `≥ 0`, so its zeros
are minima). -/
theorem gradient_boundaryLayerCutoff_eq_zero {U : Set (Vec d)} {R : ℝ}
    (hR : 0 < R) {x : Vec d} (hx : boundaryLayerCutoff U R x = 0) :
    gradient (boundaryLayerCutoff U R) x = 0 := by
  have hmin : IsLocalMin (boundaryLayerCutoff U R) x :=
    Filter.Eventually.of_forall fun y => by
      rw [hx]
      exact boundaryLayerCutoff_nonneg hR y
  have h0 : fderiv ℝ (boundaryLayerCutoff U R) x = 0 := hmin.fderiv_eq_zero
  funext i
  simp [gradient, coordinateDerivative, h0]

/-- **The pointwise bound of `∇T_ε`** (the second display of Step 1): with `|∂_k η| ≤ Cη`,
`|∇T_ε| ≤ ∑_k |∇φ_{e_k}(·/ε)| |ζ_ε ∗ ∂_k u| + ε |φ^ε_{e_k}| |∇(ζ_ε ∗ ∂_k u)|
  + d Cη ε |φ^ε_{e_k}| |ζ_ε ∗ ∂_k u|`. -/
theorem euclideanNorm_boundaryLayerTestGradient_le {Λ : ℝ} {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε) {Cη : ℝ}
    (hCη0 : 0 ≤ Cη)
    (hCη : ∀ (k : Fin d) (y : Vec d),
      |coordinateDerivative k (boundaryLayerCutoff U (boundaryLayerWidth d ε)) y| ≤ Cη)
    (hη0 : ∀ y, 0 ≤ boundaryLayerCutoff U (boundaryLayerWidth d ε) y)
    (hη1 : ∀ y, boundaryLayerCutoff U (boundaryLayerWidth d ε) y ≤ 1)
    (u : Vec d → ℝ) (Du : Vec d → Vec d) (x : Vec d) :
    euclideanNorm (boundaryLayerTestGradient U ε u Du D.φ D.Dφ x) ≤
      ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
        ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖ +
        (d * Cη) * ε * ‖boundaryLayerPotTerm ε D.φ Du k x‖) := by
  -- the three parts
  have hV : euclideanNorm (twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x) ≤
      ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
        ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖) := by
    rw [twoScaleExpansionGradient, add_sub_cancel_left]
    refine (euclideanNorm_finsetSum_le_aux _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (euclideanNorm_add_le _ _).trans (le_of_eq ?_)
    rw [euclideanNorm_smul_abs, euclideanNorm_smul_abs, abs_mul, abs_of_pos hε,
      boundaryLayerGradTerm, boundaryLayerHessTerm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_nonneg (euclideanNorm_nonneg_aux _),
      abs_of_nonneg (euclideanNorm_nonneg_aux (gradient (mollifierConv ε fun y => Du y k) x))]
    simp only [mollifiedPartial]
    ring
  have hS : |twoScaleExpansion ε u Du D.φ x - u x| ≤
      ε * ∑ k : Fin d, ‖boundaryLayerPotTerm ε D.φ Du k x‖ := by
    rw [twoScaleExpansion, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))) hε.le
    rw [boundaryLayerPotTerm, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm]
  have hgrad : euclideanNorm (gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x) ≤
      d * Cη := by
    refine (euclideanNorm_le_sum_abs_coord _).trans ?_
    calc ∑ j, |gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x j|
        ≤ ∑ _j : Fin d, Cη := Finset.sum_le_sum fun j _ => hCη j x
      _ = d * Cη := by simp
  have hdC : 0 ≤ (d : ℝ) * Cη := mul_nonneg (Nat.cast_nonneg _) hCη0
  have hPot : 0 ≤ ∑ k : Fin d, ‖boundaryLayerPotTerm ε D.φ Du k x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold boundaryLayerTestGradient
  calc _ ≤ euclideanNorm (boundaryLayerCutoff U (boundaryLayerWidth d ε) x •
        (twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x)) +
      euclideanNorm ((twoScaleExpansion ε u Du D.φ x - u x) •
        gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x) := euclideanNorm_add_le _ _
    _ = boundaryLayerCutoff U (boundaryLayerWidth d ε) x *
          euclideanNorm (twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x) +
        |twoScaleExpansion ε u Du D.φ x - u x| *
          euclideanNorm (gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x) := by
        rw [euclideanNorm_smul_abs, euclideanNorm_smul_abs,
          abs_of_nonneg (hη0 x)]
    _ ≤ 1 * ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
          ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖) +
        (ε * ∑ k : Fin d, ‖boundaryLayerPotTerm ε D.φ Du k x‖) * (d * Cη) := by
        refine add_le_add (mul_le_mul (hη1 x) hV (euclideanNorm_nonneg_aux _) zero_le_one) ?_
        exact mul_le_mul hS hgrad (euclideanNorm_nonneg_aux _)
          (mul_nonneg hε.le hPot)
    _ = _ := by
        rw [one_mul]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-- The explicit weak gradient vanishes on the part of `U` beyond the layer. -/
theorem boundaryLayerTestGradient_eq_zero_of_le_infDist {U : Set (Vec d)} {ε : ℝ} (hR : 0 < boundaryLayerWidth d ε) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d) {x : Vec d}
    (hx : 3 * boundaryLayerWidth d ε ≤ Metric.infDist x Uᶜ) :
    boundaryLayerTestGradient U ε u Du φ Dφ x = 0 := by
  have h0 := boundaryLayerCutoff_eq_zero_of_le_infDist (U := U) hR hx
  have h1 := gradient_boundaryLayerCutoff_eq_zero hR h0
  simp only [boundaryLayerTestGradient, h0, h1, zero_smul, smul_zero, add_zero]

/-- The test function vanishes on the part of `U` beyond the layer. -/
theorem boundaryLayerTest_eq_zero_of_le_infDist {U : Set (Vec d)} {ε : ℝ}
    (hR : 0 < boundaryLayerWidth d ε) (φ : Vec d → Vec d → ℝ) (u : Vec d → ℝ)
    (Du : Vec d → Vec d) {x : Vec d} (hx : 3 * boundaryLayerWidth d ε ≤ Metric.infDist x Uᶜ) :
    boundaryLayerTest U ε u Du φ x = 0 := by
  simp only [boundaryLayerTest, boundaryLayerCutoff_eq_zero_of_le_infDist (U := U) hR hx, zero_mul]

/-- The bound of `T_ε` (Step 2): `|T_ε| ≤ ε ∑_k |φ^ε_{e_k}| |ζ_ε ∗ ∂_k u|`. -/
theorem abs_boundaryLayerTest_le (φ : Vec d → Vec d → ℝ) {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε)
    (hη0 : ∀ y, 0 ≤ boundaryLayerCutoff U (boundaryLayerWidth d ε) y)
    (hη1 : ∀ y, boundaryLayerCutoff U (boundaryLayerWidth d ε) y ≤ 1)
    (u : Vec d → ℝ) (Du : Vec d → Vec d) (x : Vec d) :
    |boundaryLayerTest U ε u Du φ x| ≤ ε * ∑ k : Fin d, ‖boundaryLayerPotTerm ε φ Du k x‖ := by
  have hS : |twoScaleExpansion ε u Du φ x - u x| ≤
      ε * ∑ k : Fin d, ‖boundaryLayerPotTerm ε φ Du k x‖ := by
    rw [twoScaleExpansion, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))) hε.le
    rw [boundaryLayerPotTerm, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm]
  have hPot : 0 ≤ ε * ∑ k : Fin d, ‖boundaryLayerPotTerm ε φ Du k x‖ :=
    mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  unfold boundaryLayerTest
  rw [abs_mul, abs_of_nonneg (hη0 x)]
  calc _ ≤ 1 * |twoScaleExpansion ε u Du φ x - u x| :=
        mul_le_mul_of_nonneg_right (hη1 x) (abs_nonneg _)
    _ ≤ _ := by
        rw [one_mul]
        exact hS

/-! ## From pointwise bounds to `L²` bounds -/

private theorem aestronglyMeasurable_euclideanNorm_comp {μ : Measure (Vec d)} {G : Vec d → Vec d}
    (h : ∀ i, AEStronglyMeasurable (fun x => G x i) μ) :
    AEStronglyMeasurable (fun x => euclideanNorm (G x)) μ := by
  have hsq : AEStronglyMeasurable (fun x => euclideanSq (G x)) μ := by
    unfold euclideanSq dot
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h i).mul (h i)
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq

private theorem eLpNorm_norm_le_self (f : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => ‖f x‖) 2 μ ≤ eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_norm f hf).le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

private theorem eLpNorm_const_mul_norm_le {c : ℝ} (hc : 0 ≤ c) (f : Vec d → ℝ)
    (μ : Measure (Vec d)) :
    eLpNorm (fun x => c * ‖f x‖) 2 μ ≤ ENNReal.ofReal c * eLpNorm f 2 μ := by
  have h : (fun x => c * ‖f x‖) = c • fun x => ‖f x‖ := rfl
  rw [h, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  exact mul_le_mul' le_rfl (eLpNorm_norm_le_self f μ)

private theorem eLpNorm_sum_fun_le {ι : Type*} (s : Finset ι) (g : ι → Vec d → ℝ)
    (μ : Measure (Vec d)) :
    eLpNorm (fun x => ∑ i ∈ s, g i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (g i) 2 μ := by
  have h : (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, g i := by
    funext x
    simp [Finset.sum_apply]
  rw [h]
  exact eLpNorm_sum_le (by norm_num)

private theorem eLpNorm_add_add_le (f g h : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => f x + g x + h x) 2 μ ≤
      eLpNorm f 2 μ + eLpNorm g 2 μ + eLpNorm h 2 μ := by
  have h1 : eLpNorm (fun x => f x + g x + h x) 2 μ ≤
      eLpNorm (fun x => f x + g x) 2 μ + eLpNorm h 2 μ :=
    eLpNorm_add_le (f := fun x => f x + g x) (g := h) (by norm_num)
  have h2 : eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
    eLpNorm_add_le (f := f) (g := g) (by norm_num)
  exact h1.trans (by gcongr)

/-- A function bounded on `L ⊆ U` by `F` and vanishing on `U \ L` has `L²(U)` norm at most the
`L²(L)` norm of `F`. -/
theorem eLpNorm_restrict_le_of_forall {U L : Set (Vec d)} (hU : MeasurableSet U)
    (hL : MeasurableSet L) (hLU : L ⊆ U) {f F : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) (hin : ∀ x ∈ L, ‖f x‖ ≤ F x)
    (hout : ∀ x ∈ U, x ∉ L → f x = 0) :
    eLpNorm f 2 (volume.restrict U) ≤ eLpNorm F 2 (volume.restrict L) := by
  have h1 : eLpNorm f 2 (volume.restrict U) ≤ eLpNorm (L.indicator F) 2 (volume.restrict U) := by
    refine eLpNorm_mono_ae_real hf ?_
    refine (ae_restrict_iff' hU).2 (Filter.Eventually.of_forall fun x hx => ?_)
    by_cases hxL : x ∈ L
    · rw [Set.indicator_of_mem hxL]
      exact hin x hxL
    · rw [hout x hx hxL, norm_zero, Set.indicator_of_notMem hxL]
  refine h1.trans (le_of_eq ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hL, Measure.restrict_restrict hL,
    Set.inter_eq_left.2 hLU]

/-- **The `L²(U)` norm of `∇T_ε`**, as a sum over `k` of the `L²(L)` norms of the three functions,
`L = {x ∈ U : dist(x, ∂U) < 3R(ε)}` (the explicit weak gradient vanishes on `U \ L`). -/
theorem eLpNorm_boundaryLayerTestGradient_le {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {U : Set (Vec d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {Cη : ℝ} (hCη0 : 0 ≤ Cη)
    (hCη : ∀ (k : Fin d) (y : Vec d),
      |coordinateDerivative k (boundaryLayerCutoff U (boundaryLayerWidth d ε)) y| ≤ Cη)
    (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (hGm : AEStronglyMeasurable
      (fun x => euclideanNorm (boundaryLayerTestGradient U ε u Du D.φ D.Dφ x))
      (volume.restrict U)) :
    eLpNorm (fun x => euclideanNorm (boundaryLayerTestGradient U ε u Du D.φ D.Dφ x)) 2
        (volume.restrict U) ≤
      ∑ k : Fin d, (eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) +
        ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) +
        ENNReal.ofReal ((d * Cη) * ε) * eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)))) := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hLm : MeasurableSet (boundaryLayer U (3 * boundaryLayerWidth d ε)) :=
    (isOpen_boundaryLayer hU _).measurableSet
  have hLU : boundaryLayer U (3 * boundaryLayerWidth d ε) ⊆ U := fun x hx => hx.1
  refine (eLpNorm_restrict_le_of_forall hU.measurableSet hLm hLU hGm
    (F := fun x => ∑ k : Fin d, (‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
        ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖ +
        (d * Cη) * ε * ‖boundaryLayerPotTerm ε D.φ Du k x‖)) ?_ ?_).trans ?_
  · intro x _
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg_aux _)]
    exact euclideanNorm_boundaryLayerTestGradient_le D hε hCη0 hCη
      (boundaryLayerCutoff_nonneg hR) (boundaryLayerCutoff_le_one hU.measurableSet hR) u Du x
  · intro x hxU hxL
    have hx : 3 * boundaryLayerWidth d ε ≤ Metric.infDist x Uᶜ := by
      by_contra h
      exact hxL ⟨hxU, not_le.1 h⟩
    rw [boundaryLayerTestGradient_eq_zero_of_le_infDist hR D.φ D.Dφ u Du hx]
    simp [euclideanNorm, euclideanSq, dot]
  · refine (eLpNorm_sum_fun_le _ (fun k x => ‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
        ε * ‖boundaryLayerHessTerm ε D.φ Du k x‖ +
        (d * Cη) * ε * ‖boundaryLayerPotTerm ε D.φ Du k x‖) _).trans
      (Finset.sum_le_sum fun k _ => ?_)
    refine (eLpNorm_add_add_le _ _ _ _).trans ?_
    have hdC : 0 ≤ (d : ℝ) * Cη * ε := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCη0) hε.le
    exact add_le_add (add_le_add (eLpNorm_norm_le_self _ _)
      (eLpNorm_const_mul_norm_le hε.le _ _)) (eLpNorm_const_mul_norm_le hdC _ _)

/-- **The `L²(U)` norm of `T_ε`** (Step 2): `‖T_ε‖_{L²(U)} ≤ ∑_k ε ‖φ^ε_{e_k} (ζ_ε ∗ ∂_k u)‖_{L²(L)}`. -/
theorem eLpNorm_boundaryLayerTest_le (φ : Vec d → Vec d → ℝ) {U : Set (Vec d)} (hU : IsOpen U)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (hTm : AEStronglyMeasurable (boundaryLayerTest U ε u Du φ) (volume.restrict U)) :
    eLpNorm (boundaryLayerTest U ε u Du φ) 2 (volume.restrict U) ≤
      ∑ k : Fin d, ENNReal.ofReal ε * eLpNorm (boundaryLayerPotTerm ε φ Du k) 2
        (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hLm : MeasurableSet (boundaryLayer U (3 * boundaryLayerWidth d ε)) :=
    (isOpen_boundaryLayer hU _).measurableSet
  have hLU : boundaryLayer U (3 * boundaryLayerWidth d ε) ⊆ U := fun x hx => hx.1
  refine (eLpNorm_restrict_le_of_forall hU.measurableSet hLm hLU hTm
    (F := fun x => ∑ k : Fin d, ε * ‖boundaryLayerPotTerm ε φ Du k x‖) ?_ ?_).trans ?_
  · intro x _
    rw [Real.norm_eq_abs, ← Finset.mul_sum]
    exact abs_boundaryLayerTest_le φ hε (boundaryLayerCutoff_nonneg hR)
      (boundaryLayerCutoff_le_one hU.measurableSet hR) u Du x
  · intro x hxU hxL
    have hx : 3 * boundaryLayerWidth d ε ≤ Metric.infDist x Uᶜ := by
      by_contra h
      exact hxL ⟨hxU, not_le.1 h⟩
    exact boundaryLayerTest_eq_zero_of_le_infDist hR φ u Du hx
  · refine (eLpNorm_sum_fun_le _ (fun k x => ε * ‖boundaryLayerPotTerm ε φ Du k x‖) _).trans
      (Finset.sum_le_sum fun k _ => ?_)
    exact eLpNorm_const_mul_norm_le hε.le _ _

/-! ## The algebra of the last step -/

private theorem ofReal_mul_ofReal_mul {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (x * y * z) = ENNReal.ofReal x * ENNReal.ofReal y * ENNReal.ofReal z := by
  rw [ENNReal.ofReal_mul (mul_nonneg hx hy), ENNReal.ofReal_mul hx]

private theorem sum_mul_le {ι : Type*} [Fintype ι] (c : ℝ≥0∞) (X : ι → ℝ≥0∞) (s : ℝ≥0∞)
    (f : ι → ℝ≥0∞) (h : ∀ k, f k ≤ c * X k * s) : ∑ k, f k ≤ c * (∑ k, X k) * s :=
  (Finset.sum_le_sum fun k _ => h k).trans
    (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))

private theorem ofReal_identity_three {R ε C1 Cη E : ℝ} {n : ℕ} (hR : 0 < R) (hε : 0 < ε)
    (hC1 : 0 ≤ C1) (hCη : 0 ≤ Cη) :
    ENNReal.ofReal ((n : ℝ) * (Cη / R) * ε) * (ENNReal.ofReal C1 * ENNReal.ofReal E) =
      ENNReal.ofReal ((n : ℝ) * Cη * C1) * ENNReal.ofReal (ε / R) * ENNReal.ofReal E := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX : 0 ≤ (n : ℝ) * (Cη / R) * ε := by positivity
  have hK : 0 ≤ (n : ℝ) * Cη * C1 := by positivity
  have hq : 0 ≤ ε / R := by positivity
  have h1 : ENNReal.ofReal ((n : ℝ) * (Cη / R) * ε * (C1 * E)) =
      ENNReal.ofReal ((n : ℝ) * (Cη / R) * ε) * (ENNReal.ofReal C1 * ENNReal.ofReal E) := by
    rw [ENNReal.ofReal_mul hX, ENNReal.ofReal_mul hC1]
  have h2 : ENNReal.ofReal ((n : ℝ) * Cη * C1 * (ε / R) * E) =
      ENNReal.ofReal ((n : ℝ) * Cη * C1) * ENNReal.ofReal (ε / R) * ENNReal.ofReal E :=
    ofReal_mul_ofReal_mul hK hq
  rw [← h1, ← h2]
  congr 1
  ring

private theorem ofReal_identity_four {R ε C1 E : ℝ} (hR : 0 < R) (hε : 0 < ε) (hC1 : 0 ≤ C1) :
    ENNReal.ofReal R⁻¹ * (ENNReal.ofReal ε * (ENNReal.ofReal C1 * ENNReal.ofReal E)) =
      ENNReal.ofReal C1 * ENNReal.ofReal (ε / R) * ENNReal.ofReal E := by
  have hq : 0 ≤ ε / R := by positivity
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have h1 : ENNReal.ofReal (R⁻¹ * (ε * (C1 * E))) =
      ENNReal.ofReal R⁻¹ * (ENNReal.ofReal ε * (ENNReal.ofReal C1 * ENNReal.ofReal E)) := by
    rw [ENNReal.ofReal_mul hRi, ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul hC1]
  have h2 : ENNReal.ofReal (C1 * (ε / R) * E) =
      ENNReal.ofReal C1 * ENNReal.ofReal (ε / R) * ENNReal.ofReal E :=
    ofReal_mul_ofReal_mul hC1 hq
  rw [← h1, ← h2]
  congr 1
  ring

private theorem final_combination {C1 K : ℝ} (hC1 : 0 ≤ C1) (hK : 0 ≤ K)
    (a e q X1 X2 s : ℝ≥0∞) :
    ENNReal.ofReal C1 * q * e * X1 * s +
        (ENNReal.ofReal C1 * e * X2 * s + ENNReal.ofReal C1 * a * X1 * s +
          ENNReal.ofReal K * q * e * X1 * s) ≤
      ENNReal.ofReal (C1 * 3 + K) * ((a * X1 + e * (q * X1 + X2)) * s) := by
  have hc1 : ENNReal.ofReal C1 ≤ ENNReal.ofReal (C1 * 3 + K) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hc2 : ENNReal.ofReal C1 + ENNReal.ofReal K ≤ ENNReal.ofReal (C1 * 3 + K) := by
    rw [← ENNReal.ofReal_add hC1 hK]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc _ = (ENNReal.ofReal C1 + ENNReal.ofReal K) * q * e * X1 * s +
          ENNReal.ofReal C1 * e * X2 * s + ENNReal.ofReal C1 * a * X1 * s := by ring
    _ ≤ ENNReal.ofReal (C1 * 3 + K) * q * e * X1 * s +
          ENNReal.ofReal (C1 * 3 + K) * e * X2 * s +
          ENNReal.ofReal (C1 * 3 + K) * a * X1 * s := by gcongr
    _ = _ := by ring

/-! ## Lemma 6.13 -/

/-- **Lemma 6.13 from Lemma 6.14.** -/
theorem lemma_6_13_of_lemma_6_14 (h14 : lemma_6_14_statement) : lemma_6_13_statement := by
  intro d p α γ hd hp hα0 hα1 hγ0 hγp hγα U hU hb
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C1, hC1, hK⟩ := exists_eLpNorm_boundaryLayer_mul_le h14 hU hb hp hα0 hα1 hγ0 hγp hγα
  obtain ⟨Cη, hCη, hCηb⟩ := exists_abs_coordinateDerivative_boundaryLayerCutoff_le (d := d)
  refine ⟨C1 * (3 + d * Cη), by positivity, ?_⟩
  intro Λ a aBar D ε hε hε2 u Du D2u hu hD2u
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hG := hasWeakGradient_boundaryLayerTest_of_isW1p hUm D hε hε2 hp.le hu
  refine ⟨⟨_, hG⟩, ?_⟩
  intro DT hDT
  have hae : DT =ᵐ[volume.restrict U] boundaryLayerTestGradient U ε u Du D.φ D.Dφ :=
    hasWeakGradient_ae_eq_of_isOpen hUo hDT (hG.mono (Set.subset_univ U))
  have hDTeq : eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) =
      eLpNorm (fun x => euclideanNorm (boundaryLayerTestGradient U ε u Du D.φ D.Dφ x)) 2
        (volume.restrict U) :=
    eLpNorm_congr_ae (hae.mono fun x hx => by simp only [hx])
  have hGm : AEStronglyMeasurable
      (fun x => euclideanNorm (boundaryLayerTestGradient U ε u Du D.φ D.Dφ x))
      (volume.restrict U) :=
    aestronglyMeasurable_euclideanNorm_comp fun i =>
      ((hG i).2.1.mono_set (Set.subset_univ U)).aestronglyMeasurable
  have hTm : AEStronglyMeasurable (boundaryLayerTest U ε u Du D.φ) (volume.restrict U) :=
    ((hG ⟨0, by omega⟩).1.mono_set (Set.subset_univ U)).aestronglyMeasurable
  have hS1 := eLpNorm_boundaryLayerTestGradient_le D hUo hε hε2
    (Cη := Cη / boundaryLayerWidth d ε) (div_nonneg hCη.le hR.le)
    (fun k y => hCηb U hUm _ hR k y) u Du hGm
  have hS2 := eLpNorm_boundaryLayerTest_le D.φ hUo hε hε2 u Du hTm
  -- the data
  have hDuMem : MemLp Du p volume := by
    have h := hu.2.1
    rwa [Measure.restrict_univ] at h
  have hDuk : ∀ k, MemLp (fun x => Du x k) p volume := fun k =>
    hDuMem.of_le ((continuous_apply k).comp_aestronglyMeasurable hDuMem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_le_pi_norm (Du x) k)
  have hDwk : ∀ k, α = 1 → HasWeakGradient Set.univ (fun x => Du x k) (D2u k) :=
    fun k h => (hD2u h k).2.2
  obtain ⟨s, hs⟩ : ∃ s, s = sobolevOnePlusNorm α p u Du D2u := ⟨_, rfl⟩
  have hsemk : ∀ k, sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k) ≤ s := fun k => by
    rw [hs, sobolevOnePlusNorm]
    exact (Finset.single_le_sum
      (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k))
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self
  have hNk : ∀ k, eLpNorm (fun x => Du x k) p volume +
      sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k) ≤ s := fun k => by
    rw [hs, sobolevOnePlusNorm]
    have h1 := Finset.single_le_sum (f := fun k => eLpNorm (fun x => Du x k) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum
      (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k))
      (fun _ _ => zero_le) (Finset.mem_univ k)
    refine (add_le_add h1 h2).trans ?_
    gcongr
    exact le_add_self
  obtain ⟨A, hA⟩ : ∃ A : Fin d → ℝ≥0∞, ∀ k, A k = boundaryLayerLatticeNorm U ε p
      (cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin d → ℝ≥0∞, ∀ k, B k = boundaryLayerLatticeNorm U ε p
      (cubeMeanL2 ε fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x))) := ⟨_, fun _ => rfl⟩
  have hX1 : boundaryLayerCorrectorX U ε p D.φ = ∑ k, A k := by
    simp only [boundaryLayerCorrectorX, hA]
  have hX2 : boundaryLayerCorrectorGradX U ε p D.Dφ = ∑ k, B k := by
    simp only [boundaryLayerCorrectorGradX, hB]
  -- the three terms
  have e1 : ∀ k, eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
      (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) ≤
      ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
        ((1 : ℝ) / 2 + γ - 1 / p.toReal)) * B k * s := fun k => by
    have h := (hK ε hε hε2 (fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)))
      (fun y => Du y k) (D2u k) (hDuk k) (hDwk k)).1
    rw [← hB k, ENNReal.ofReal_mul hC1.le] at h
    exact h.trans (mul_le_mul' le_rfl (hNk k))
  have e3 : ∀ k, eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
      (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) ≤
      ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
        ((1 : ℝ) / 2 + γ - 1 / p.toReal)) * A k * s := fun k => by
    have h := (hK ε hε hε2 (rescaledCorrector ε (D.φ (unitVector k)))
      (fun y => Du y k) (D2u k) (hDuk k) (hDwk k)).1
    rw [← hA k, ENNReal.ofReal_mul hC1.le] at h
    exact h.trans (mul_le_mul' le_rfl (hNk k))
  have e2 : ∀ k, eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
      (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) ≤
      ENNReal.ofReal (C1 * ε ^ (α - 1) *
        boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) * A k * s := fun k => by
    have h := (hK ε hε hε2 (rescaledCorrector ε (D.φ (unitVector k)))
      (fun y => Du y k) (D2u k) (hDuk k) (hDwk k)).2
    rw [← hA k] at h
    exact h.trans (mul_le_mul' le_rfl (hsemk k))
  -- the real identities
  have hRpos : 0 ≤ ε / boundaryLayerWidth d ε := div_nonneg hε.le hR.le
  have hK0 : 0 ≤ (d : ℝ) * Cη * C1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCη.le) hC1.le
  have eq2 : ENNReal.ofReal ε * ENNReal.ofReal (C1 * ε ^ (α - 1) *
        boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) =
      ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α *
        boundaryLayerWidth d ε ^ (-(1 / p.toReal))) := by
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hC1.le]
    congr 1
    have h1 : ε * ε ^ (α - 1) = ε ^ α := by
      rw [Real.rpow_sub_one hε.ne']
      field_simp
    have h2 : boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * boundaryLayerWidth d ε ^ (-(1 / p.toReal)) =
        boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
      rw [← Real.rpow_add hR, sub_eq_add_neg]
    calc ε * (C1 * ε ^ (α - 1) * boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal))
        = C1 * (ε * ε ^ (α - 1)) * boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
          ring
      _ = C1 * ε ^ α * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
            boundaryLayerWidth d ε ^ (-(1 / p.toReal))) := by rw [h1, h2]
      _ = _ := by ring
  have eq3 := ofReal_identity_three (n := d)
    (E := boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal)) hR hε hC1.le hCη.le
  have eq4 := ofReal_identity_four (E := boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal)) hR hε
    hC1.le
  -- the sums
  have s1 := sum_mul_le (ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
    ((1 : ℝ) / 2 + γ - 1 / p.toReal))) B s _ e1
  have s2 := sum_mul_le (ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
      (1 / 2 : ℝ) * ε ^ α * boundaryLayerWidth d ε ^ (-(1 / p.toReal)))) A s
    (fun k => ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
      (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)))) fun k => by
    calc _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal (C1 * ε ^ (α - 1) *
          boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) * A k * s) :=
          mul_le_mul' le_rfl (e2 k)
      _ = (ENNReal.ofReal ε * ENNReal.ofReal (C1 * ε ^ (α - 1) *
          boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal))) * A k * s := by ring
      _ = _ := by rw [eq2]
  have s3 := sum_mul_le (ENNReal.ofReal ((d : ℝ) * Cη * C1) *
      ENNReal.ofReal (ε / boundaryLayerWidth d ε) *
      ENNReal.ofReal (boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal))) A s
    (fun k => ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
      eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
        (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)))) fun k => by
    calc _ ≤ ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
          (ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
            ((1 : ℝ) / 2 + γ - 1 / p.toReal)) * A k * s) := mul_le_mul' le_rfl (e3 k)
      _ = (ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
          (ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
            ((1 : ℝ) / 2 + γ - 1 / p.toReal)))) * A k * s := by ring
      _ = _ := by rw [eq3]
  have s4 := sum_mul_le (ENNReal.ofReal C1 * ENNReal.ofReal (ε / boundaryLayerWidth d ε) *
      ENNReal.ofReal (boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal))) A s
    (fun k => ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
      (ENNReal.ofReal ε * eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
        (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))))) fun k => by
    calc _ ≤ ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
          (ENNReal.ofReal ε * (ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
            ((1 : ℝ) / 2 + γ - 1 / p.toReal)) * A k * s)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (e3 k))
      _ = (ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
          (ENNReal.ofReal ε * (ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^
            ((1 : ℝ) / 2 + γ - 1 / p.toReal))))) * A k * s := by ring
      _ = _ := by rw [eq4]
  rw [hDTeq, ← hs, boundaryLayerZ, boundaryLayerBound, hX1, hX2]
  have hC : C1 * (3 + d * Cη) = C1 * 3 + (d : ℝ) * Cη * C1 := by ring
  rw [hC]
  calc _ ≤ ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
        (∑ k : Fin d, ENNReal.ofReal ε * eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)))) +
      ∑ k : Fin d, (eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) +
        ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
          (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) +
        ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
          eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
            (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)))) :=
        add_le_add (mul_le_mul' le_rfl hS2) hS1
    _ = (∑ k : Fin d, ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
          (ENNReal.ofReal ε * eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
            (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))))) +
        (∑ k : Fin d, eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2
            (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) +
          ∑ k : Fin d, ENNReal.ofReal ε * eLpNorm (boundaryLayerHessTerm ε D.φ Du k) 2
            (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε))) +
          ∑ k : Fin d, ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
            eLpNorm (boundaryLayerPotTerm ε D.φ Du k) 2
              (volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)))) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add s4 (add_le_add (add_le_add s1 s2) s3)
    _ ≤ _ := final_combination hC1.le hK0 _ _ _ _ _ _
    _ = _ := by ring

end QSH
