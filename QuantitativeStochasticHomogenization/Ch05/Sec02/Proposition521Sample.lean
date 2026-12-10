import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Center
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521HeatMeasurability
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseDistribution

/-!
# Proposition 5.21: the limit field as a random distribution

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21 (AKM 13366-13371 with the
translation-invariance remark). The bounds (5.50) and (5.51) give the limit `r → ∞` of the
localized field near the origin (`exists_tendsto_cutoffGradientField_dyadicRadius`); seen from a
center `p`, through the shifted sample `W(·(· − p))`, they give it near `p`
(`exists_osBound_dyadicSeries_center`). A partition of unity on the grid `p_z = z/(d + 1)`,
`z ∈ ℤ^d`, glues these limits into one random distribution.

Filled gap: the book takes the limit field to be a random element of `W^{-α,∞}_loc` without writing
the gluing. Here, with `θ` the lattice partition of unity (`latticePartition`) and
`ψ(x) = θ((d + 1) x)`, the piece of a test `f` at the center `p_z` is `ψ · f(· + p_z)`, supported
in the Euclidean ball `{|x| ≤ 3/4}`; its limit `lim_k ∇_{r_k}[W(·(· − p_z))](ψ f(· + p_z) e_j)`
exists almost surely for all `z, j, f` at once and is `≤ M_z ‖ψ f(· + p_z)‖_{W^{α,1}}`, `M_z ≤ O₂(C)`.
The sum over `z` is locally finite; it is continuous on every `𝓓_K` (the `W^{α,1}` norm on a fixed
ball by the sup norms of the derivatives, `exists_smoothSobolevOneNorm_le`), so `TestFunction.mkCLM`
gives a distribution, and the sample is measurable for the evaluation σ-algebra.

* `testListSup`, `exists_smoothSobolevOneNorm_le_testListSup`: the test norm by sup norms;
* `gridCenter`, `gridWeight`, `gridPieceCLM`: the grid and the pieces of a test;
* `gridLimit`: the limit at a grid center;
* `exists_measurable_gradientSample`: the sample.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The test norm by the sup norms of the derivatives -/

/-- The sum over the lists `l` of length `≤ n` of `sup |∂_l f|`, a continuous function on tests. -/
def testListSup (n : ℕ) (f : NoiseTest d) : ℝ :=
  ∑ l ∈ (List.finite_length_le (Fin d) n).toFinset,
    ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)‖

theorem continuous_testListSup (n : ℕ) : Continuous (testListSup (d := d) n) :=
  continuous_finsetSum _ fun l _ => continuous_norm.comp
    ((TestFunction.toBoundedContinuousFunctionCLM ℝ).continuous.comp
      (foldrLineDeriv l).continuous)

theorem testListSup_nonneg (n : ℕ) (f : NoiseTest d) : 0 ≤ testListSup n f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem testListSup_zero (n : ℕ) : testListSup (d := d) n 0 = 0 := by
  rw [testListSup]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_zero, map_zero, norm_zero]

theorem abs_foldr_coordinateDerivative_le_testListSup {n : ℕ} {l : List (Fin d)}
    (hl : l.length ≤ n) (f : NoiseTest d) (x : Vec d) :
    |l.foldr coordinateDerivative (f : Vec d → ℝ) x| ≤ testListSup n f := by
  have hx : |l.foldr coordinateDerivative (f : Vec d → ℝ) x| ≤
      ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)‖ := by
    have h := BoundedContinuousFunction.norm_coe_le_norm
      (TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)) x
    rw [Real.norm_eq_abs] at h
    convert h using 2
    rw [TestFunction.toBoundedContinuousFunctionCLM_apply,
      TestFunction.coe_toBoundedContinuousFunction,
      coe_foldrLineDeriv]
    rfl
  exact hx.trans (Finset.single_le_sum (f := fun l =>
    ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)‖)
    (fun _ _ => norm_nonneg _) ((List.finite_length_le (Fin d) n).mem_toFinset.2 hl))

/-- **The `W^{α,1}` norm on a fixed ball by the sup norms of the derivatives** of order
`≤ ⌊α⌋ + 1`. -/
theorem exists_smoothSobolevOneNorm_le_testListSup (hd : 0 < d) (α : ℝ≥0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R →
      smoothSobolevOneNorm α f ≤ ENNReal.ofReal (C * testListSup (⌊(α : ℝ)⌋₊ + 1) f) := by
  obtain ⟨C, hC0, hC⟩ := exists_smoothSobolevOneNorm_le hd α R
  exact ⟨C, hC0, fun f hf => hC f hf _ (testListSup_nonneg _ f) fun l hl x =>
    abs_foldr_coordinateDerivative_le_testListSup hl f x⟩

/-! ## The grid and the pieces of a test -/

/-- The grid centers `p_z = z/(d + 1)`, `z ∈ ℤ^d`. -/
def gridCenter (z : Fin d → ℤ) : Vec d := ((d : ℝ) + 1)⁻¹ • intVec z

/-- The weight `ψ(x) = θ((d + 1) x)`; the `ψ(· − p_z)` sum to `1`. -/
def gridWeight (x : Vec d) : ℝ := latticePartition d (((d : ℝ) + 1) • x)

theorem contDiff_gridWeight : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gridWeight (d := d)) :=
  contDiff_latticePartition.comp (contDiff_const_smul _)

/-- The weight is supported in the Euclidean ball `{|x| ≤ 3/4}`. -/
theorem tsupport_gridWeight_subset :
    tsupport (gridWeight (d := d)) ⊆ {x | euclideanNorm x ≤ 3 / 4} := by
  have hs : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hcl : IsClosed {x : Vec d | euclideanNorm x ≤ 3 / 4} :=
    isClosed_le continuous_euclideanNorm_on_vec continuous_const
  refine closure_minimal (fun x hx => ?_) hcl
  have h := tsupport_latticePartition_subset (d := d) (subset_tsupport _ hx)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h
  change euclideanNorm x ≤ 3 / 4
  calc euclideanNorm x ≤ (d + 1) * ‖x‖ := euclideanNorm_le_succ_mul_norm x
    _ ≤ 3 / 4 := h

/-- The piece `ψ · f(· + p_z)` of a test at the center `p_z`, a continuous linear map. -/
def gridPieceCLM (z : Fin d → ℤ) : NoiseTest d →L[ℝ] NoiseTest d :=
  (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_gridWeight).comp
    (translateNoiseCLM (gridCenter z))

theorem gridPieceCLM_apply (z : Fin d → ℤ) (f : NoiseTest d) (x : Vec d) :
    gridPieceCLM z f x = f (x + gridCenter z) * gridWeight x := rfl

theorem tsupport_gridPieceCLM_subset (z : Fin d → ℤ) (f : NoiseTest d) :
    tsupport (gridPieceCLM z f : Vec d → ℝ) ⊆ {x | euclideanNorm x ≤ 3 / 4} :=
  (tsupport_mul_subset_right (f := fun x => f (x + gridCenter z))
    (g := gridWeight)).trans tsupport_gridWeight_subset

theorem tsupport_gridPieceCLM_subset_ball (z : Fin d → ℤ) (f : NoiseTest d) :
    tsupport (gridPieceCLM z f : Vec d → ℝ) ⊆ ball 0 1 := fun x hx => by
  have h : euclideanNorm x ≤ 3 / 4 := tsupport_gridPieceCLM_subset z f hx
  change euclideanNorm (x - 0) < 1
  rw [sub_zero]
  linarith

theorem norm_le_one_of_mem_tsupport_gridPieceCLM (z : Fin d → ℤ) (f : NoiseTest d) {x : Vec d}
    (hx : x ∈ tsupport (gridPieceCLM z f : Vec d → ℝ)) : ‖x‖ ≤ 1 := by
  have h : euclideanNorm x ≤ 3 / 4 := tsupport_gridPieceCLM_subset z f hx
  linarith [norm_le_euclideanNorm x]

/-- The box of grid indices that meet the ball `{‖x‖ ≤ R}`. -/
def gridBox (R : ℝ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun _ => -⌈((d : ℝ) + 1) * (R + 1)⌉) (fun _ => ⌈((d : ℝ) + 1) * (R + 1)⌉)

/-- The pieces of a test supported in `{‖x‖ ≤ R}` vanish off `gridBox R`. -/
theorem gridPieceCLM_eq_zero {f : NoiseTest d} {R : ℝ}
    (hf : tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R) {z : Fin d → ℤ}
    (hz : z ∉ gridBox R) : gridPieceCLM z f = 0 := by
  have hs : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set T : ℝ := ((d : ℝ) + 1) * (R + 1)
  -- the index is far
  have hfar : T < ‖intVec z‖ := by
    by_contra hle
    push Not at hle
    apply hz
    rw [gridBox, Finset.mem_Icc]
    have hi : ∀ i, |(z i : ℝ)| ≤ ⌈T⌉ := fun i => by
      have h1 : |(z i : ℝ)| ≤ ‖intVec z‖ := by
        have := norm_le_pi_norm (intVec z) i
        simpa [intVec, Real.norm_eq_abs] using this
      exact h1.trans (hle.trans (Int.le_ceil T))
    have hi' : ∀ i, -⌈T⌉ ≤ z i ∧ z i ≤ ⌈T⌉ := fun i => by
      have h1 := (abs_le.1 (hi i)).1
      have h2 := (abs_le.1 (hi i)).2
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact ⟨fun i => (hi' i).1, fun i => (hi' i).2⟩
  refine TestFunction.ext fun x => ?_
  rw [gridPieceCLM_apply]
  change f (x + gridCenter z) * gridWeight x = 0
  by_cases hw : gridWeight x = 0
  · rw [hw, mul_zero]
  have hx : euclideanNorm x ≤ 3 / 4 := tsupport_gridWeight_subset (subset_tsupport _ hw)
  have hx1 : ‖x‖ ≤ 1 := by linarith [norm_le_euclideanNorm x]
  have hp : ‖gridCenter z‖ = ‖intVec z‖ / ((d : ℝ) + 1) := by
    rw [gridCenter, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div]
  have hpR : R + 1 < ‖gridCenter z‖ := by
    rw [hp, lt_div_iff₀ hs]
    linarith
  have hnot : x + gridCenter z ∉ tsupport (f : Vec d → ℝ) := fun hmem => by
    have h := hf hmem
    rw [mem_closedBall_zero_iff] at h
    have : ‖gridCenter z‖ ≤ ‖x + gridCenter z‖ + ‖x‖ := by
      calc ‖gridCenter z‖ = ‖(x + gridCenter z) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

theorem exists_tsupport_subset_closedBall (f : NoiseTest d) :
    ∃ R : ℝ, tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R :=
  f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Vec d)

/-! ## The limits at the grid centers -/

section Limit

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- The limit `lim_k ∇_{r_k}[W(·(· − p_z))](ψ f(· + p_z) e_j)` at the grid center `p_z`. -/
def gridLimit (z : Fin d → ℤ) (j : Fin d) (w : VecNoiseSample d) (f : NoiseTest d) : ℝ :=
  limUnder atTop fun k => cutoffGradientFieldCLM hd hsym ha (dyadicRadius_pos k)
    (shiftSample (gridCenter z) w) j (gridPieceCLM z f)

theorem gridLimit_eq_zero {z : Fin d → ℤ} {f : NoiseTest d} (hf : gridPieceCLM z f = 0)
    (j : Fin d) (w : VecNoiseSample d) : gridLimit hd hsym ha z j w f = 0 := by
  simp only [gridLimit, hf, map_zero]
  exact tendsto_const_nhds.limUnder_eq

theorem support_gridLimit_subset {f : NoiseTest d} {R : ℝ}
    (hf : tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R) (j : Fin d) (w : VecNoiseSample d) :
    (Function.support fun z => gridLimit hd hsym ha z j w f) ⊆ ↑(gridBox (d := d) R) :=
  fun z hz => by
    by_contra hzb
    exact hz (gridLimit_eq_zero hd hsym ha (gridPieceCLM_eq_zero hf hzb) j w)

theorem measurable_gridLimit (z : Fin d → ℤ) (j : Fin d) (f : NoiseTest d) :
    Measurable fun w : VecNoiseSample d => gridLimit hd hsym ha z j w f :=
  (StronglyMeasurable.limUnder fun k =>
    ((measurable_cutoffGradientFieldCLM hd hsym ha (dyadicRadius_pos k) j _).comp
      (measurable_shiftSample _)).stronglyMeasurable).measurable

/-- **The limit field is a random distribution** (AKM 13366-13371 with the translation-invariance
remark; filled gap). For `α > d/2` there is `C` such that, for every `Q ⪰ 0` with `|Q| ≤ 1`, a
joint law `P` of a vector white noise `W` of covariance `Q` (the first coordinate) and of the
majorants carries random variables `M_z ≤ O₂(C)`, `z ∈ ℤ^d`, and a measurable vector sample `S`
such that almost surely, for every `z`, `j` and test `f`:
* `∇_{r_k}[W(·(· − p_z))](ψ f(· + p_z) e_j)` converges, as `k → ∞`, to `gridLimit z j W f`, and
  `|gridLimit z j W f| ≤ M_z ‖ψ f(· + p_z)‖_{W^{α,1}}`;
* `S_j(f) = Σ_z gridLimit z j W f` (a finite sum). -/
theorem exists_measurable_gradientSample (α : ℝ≥0) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 →
      ∃ P : Measure (VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)), IsProbabilityMeasure P ∧
        IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧
        ∃ (M : (Fin d → ℤ) → VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) → ℝ)
          (S : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) → VecNoiseSample d),
          (∀ z, OsBound P (M z) 2 C) ∧ Measurable S ∧
          ∀ᵐ w ∂P, (∀ z j f, Tendsto (fun k => cutoffGradientField hd hsym ha (dyadicRadius_pos k)
              (shiftSample (gridCenter z) w.1) (Pi.single j (gridPieceCLM z f))) atTop
              (𝓝 (gridLimit hd hsym ha z j w.1 f)) ∧
            ENNReal.ofReal |gridLimit hd hsym ha z j w.1 f| ≤
              ENNReal.ofReal (M z w) * smoothSobolevOneNorm α (gridPieceCLM z f)) ∧
            ∀ j f, S w j f = ∑ᶠ z, gridLimit hd hsym ha z j w.1 f := by
  classical
  obtain ⟨C, hC, h⟩ := exists_osBound_dyadicSeries_center hd hsym ha α hα
  obtain ⟨Cs, hCs0, hCs⟩ := exists_smoothSobolevOneNorm_le_testListSup hd α 1
  refine ⟨C, hC, fun {Q} hQ hQ1 => ?_⟩
  obtain ⟨P, hP, hlaw, hM⟩ := h hQ hQ1
  choose M hMos hMae using fun z : Fin d → ℤ => hM (gridCenter z)
  obtain ⟨G, hGae, hGm, hgood⟩ := (ae_all_iff.2 hMae).exists_measurable_mem
  set n := ⌊(α : ℝ)⌋₊ + 1
  -- the limits and their bounds on the good event
  have hlim : ∀ w ∈ G, ∀ z j f,
      Tendsto (fun k => cutoffGradientFieldCLM hd hsym ha (dyadicRadius_pos k)
        (shiftSample (gridCenter z) w.1) j (gridPieceCLM z f)) atTop
        (𝓝 (gridLimit hd hsym ha z j w.1 f)) ∧
      ENNReal.ofReal |gridLimit hd hsym ha z j w.1 f| ≤
        ENNReal.ofReal (M z w) * smoothSobolevOneNorm α (gridPieceCLM z f) := by
    intro w hw z j f
    have hb := hgood w hw z j (ρ := 1) zero_le_one (gridPieceCLM z f)
      fun y hy => norm_le_one_of_mem_tsupport_gridPieceCLM z f hy
    obtain ⟨L, hL, hLb, -⟩ := exists_tendsto_cutoffGradientField_dyadicRadius hd hsym ha α
      (shiftSample (gridCenter z) w.1) (M := M z w) j (gridPieceCLM z f)
      (smoothSobolevOneNorm_ne_top hd α _) hb
    rw [cutoffTest_eq_of_tsupport_subset (tsupport_gridPieceCLM_subset_ball z f)] at hL
    have hL' : Tendsto (fun k => cutoffGradientFieldCLM hd hsym ha (dyadicRadius_pos k)
        (shiftSample (gridCenter z) w.1) j (gridPieceCLM z f)) atTop (𝓝 L) := by
      simpa only [cutoffGradientFieldCLM_apply] using hL
    have e : gridLimit hd hsym ha z j w.1 f = L := hL'.limUnder_eq
    rw [e]
    exact ⟨hL', hLb⟩
  -- linearity on the good event
  have hadd : ∀ w ∈ G, ∀ z j f g, gridLimit hd hsym ha z j w.1 (f + g) =
      gridLimit hd hsym ha z j w.1 f + gridLimit hd hsym ha z j w.1 g := by
    intro w hw z j f g
    refine tendsto_nhds_unique (hlim w hw z j (f + g)).1 ?_
    simp only [map_add]
    exact (hlim w hw z j f).1.add (hlim w hw z j g).1
  have hsmul : ∀ w ∈ G, ∀ z j (c : ℝ) f, gridLimit hd hsym ha z j w.1 (c • f) =
      c * gridLimit hd hsym ha z j w.1 f := by
    intro w hw z j c f
    refine tendsto_nhds_unique (hlim w hw z j (c • f)).1 ?_
    simp only [map_smul, smul_eq_mul]
    exact (hlim w hw z j f).1.const_mul c
  -- the bound by sup norms
  have hbound : ∀ w ∈ G, ∀ z j f, ‖gridLimit hd hsym ha z j w.1 f‖ ≤
      max (M z w) 0 * Cs * testListSup n (gridPieceCLM z f) := by
    intro w hw z j f
    have h1 := (hlim w hw z j f).2
    have hsub : tsupport (gridPieceCLM z f : Vec d → ℝ) ⊆ Metric.closedBall 0 1 :=
      fun y hy => mem_closedBall_zero_iff.2 (norm_le_one_of_mem_tsupport_gridPieceCLM z f hy)
    have h2 := hCs _ hsub
    have hB0 : 0 ≤ Cs * testListSup n (gridPieceCLM z f) :=
      mul_nonneg hCs0 (testListSup_nonneg _ _)
    have h3 : ENNReal.ofReal |gridLimit hd hsym ha z j w.1 f| ≤
        ENNReal.ofReal (max (M z w) 0 * (Cs * testListSup n (gridPieceCLM z f))) := by
      rw [ENNReal.ofReal_mul (le_max_right _ _)]
      exact h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) h2)
    rw [Real.norm_eq_abs, mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hB0)).1 h3
  -- continuity of each limit on the good event
  have hcont : ∀ w ∈ G, ∀ z j, Continuous (gridLimit hd hsym ha z j w.1) := by
    intro w hw z j
    let F := AddMonoidHom.mk' (gridLimit hd hsym ha z j w.1) (hadd w hw z j)
    have hF : Continuous F := by
      refine continuous_of_tendsto_nhds_zero F ?_
      have hz : Tendsto (fun f => max (M z w) 0 * Cs * testListSup n (gridPieceCLM z f))
          (𝓝 0) (𝓝 0) := by
        have := ((continuous_testListSup n).comp (gridPieceCLM z).continuous).tendsto 0
        simpa [testListSup_zero] using this.const_mul (max (M z w) 0 * Cs)
      exact squeeze_zero_norm (hbound w hw z j) hz
    exact hF
  -- the components of the sample on the good event
  have hfinite : ∀ j (w : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ)) (f : NoiseTest d),
      (Function.support fun z => gridLimit hd hsym ha z j w.1 f).Finite := fun j w f => by
    obtain ⟨R, hR⟩ := exists_tsupport_subset_closedBall f
    exact (gridBox R).finite_toSet.subset (support_gridLimit_subset hd hsym ha hR j w.1)
  have hcomp : ∀ w ∈ G, ∀ j (K : TopologicalSpace.Compacts (Vec d))
      (hK : (K : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d))),
      Continuous ((fun f => ∑ᶠ z, gridLimit hd hsym ha z j w.1 f) ∘
        TestFunction.ofSupportedIn (n := ⊤) hK) := by
    intro w hw j K hK
    obtain ⟨R, hR⟩ := exists_norm_le_of_compacts K
    set ι := TestFunction.ofSupportedInCLM ℝ (n := ⊤) (F := ℝ) hK
    have hsupp : ∀ g, tsupport (ι g : Vec d → ℝ) ⊆ Metric.closedBall 0 R := fun g y hy =>
      mem_closedBall_zero_iff.2 (hR y (g.tsupport_subset hy))
    have e : ((fun f => ∑ᶠ z, gridLimit hd hsym ha z j w.1 f) ∘
        TestFunction.ofSupportedIn (n := ⊤) hK) =
        fun g => ∑ z ∈ gridBox R, gridLimit hd hsym ha z j w.1 (ι g) :=
      funext fun g => finsum_eq_sum_of_support_subset _
        (support_gridLimit_subset hd hsym ha (hsupp g) j w.1)
    rw [e]
    exact continuous_finsetSum _ fun z _ => (hcont w hw z j).comp ι.continuous
  let S : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) → VecNoiseSample d := fun w =>
    if hw : w ∈ G then fun j =>
      TestFunction.mkCLM ℝ (fun f => ∑ᶠ z, gridLimit hd hsym ha z j w.1 f)
        (fun f g => by
          simp only [hadd w hw]
          exact finsum_add_distrib (hfinite j w f) (hfinite j w g))
        (fun c f => by
          simp only [hsmul w hw, smul_eq_mul]
          exact (mul_finsum _ c).symm)
        (hcomp w hw j)
    else 0
  have hSf : ∀ w j f, S w j f = if w ∈ G then ∑ᶠ z, gridLimit hd hsym ha z j w.1 f else 0 := by
    intro w j f
    by_cases hw : w ∈ G
    · simp only [S, hw, ↓reduceDIte, ↓reduceIte]
      rfl
    · simp [S, hw]
  refine ⟨P, hP, hlaw, M, S, hMos, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun j => measurable_noiseSample_of_eval fun f => ?_
    simp only [hSf]
    obtain ⟨R, hR⟩ := exists_tsupport_subset_closedBall f
    have e : (fun w : VecNoiseSample d × (ℝ≥0 → (Fin d → ℤ) → ℝ) =>
        ∑ᶠ z, gridLimit hd hsym ha z j w.1 f) =
        fun w => ∑ z ∈ gridBox R, gridLimit hd hsym ha z j w.1 f :=
      funext fun w => finsum_eq_sum_of_support_subset _
        (support_gridLimit_subset hd hsym ha hR j w.1)
    refine Measurable.ite hGm ?_ measurable_const
    rw [e]
    exact Finset.measurable_sum _ fun z _ =>
      (measurable_gridLimit hd hsym ha z j f).comp measurable_fst
  · filter_upwards [hGae] with w hw
    refine ⟨fun z j f => ?_, fun j f => by simp [hSf, hw]⟩
    obtain ⟨h1, h2⟩ := hlim w hw z j f
    exact ⟨by simpa only [cutoffGradientFieldCLM_apply] using h1, h2⟩

end Limit

end QSH.WhiteNoise
