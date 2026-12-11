import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821RegimeLBall
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821StepThree
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridge

/-!
# Corollary 8.21, (8.75) for large radii (regime L, item L4)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, the last step of Step 3 in the proof of Theorem 8.20 in elliptic form (AKM.txt
21428–21432: "For `r ∈ [X ∨ t^{1/2−δ(d−σ)/2}, ½√t]` … follows from the Caccioppoli inequality,
(8.70) and Lemma 8.24"), as used for (8.75) (AKM.txt 21443–21445). Filled gap: the details,
deterministic, for a fixed coefficient field and `d ⩾ 2` (the `_of_two_le` statements; the
statements without the suffix are their cases `d > 2`). For `d = 2`, `Ḡ` is the limit (8.50)
and its derivatives obey the same bounds (`Corollary821GreenBar.lean`), and the combination applies
these bounds to `G(·, y) − c(y)`, which has the same weak gradient (erratum E3,
`vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le` in `Corollary821Combination.lean`).

With `R = |x − y|`, constants `m_k` and skew matrices `c_k`, the frozen expansion
`F̃ = Ḡ(· − y) + ∑_k (φ_k − m_k) ∂_kḠ(· − y)` has the weak gradient `regLFrozenGrad` and
`∇·(a∇F̃ + 𝐅) = 0` on `B_{|z−y|/2}(z)` for every centre `z ≠ y`, `𝐅 = regLFrozenFlux`
(`regL_frozenExpansion_ball_correctorData_of_two_le`, the elliptic Lemma 8.24, items L1-L2). With
the equation of `G(·, y)` (`greenGradient_equation_of_nashAronson`), `v = G(·, y) − F̃` solves
`−∇·(a∇v) = ∇·𝐅` there, and the Caccioppoli inequality with a right side
(`vectorRms_le_caccioppoli_of_flux`, item L3) bounds `∇v` on `B_s(z)` by `s⁻¹ sup|v| + ‖𝐅‖`.

* `vectorRms_grad_sub_frozen_ball_le`: that bound on one ball `B_s(z)` with `4s ⩽ |z − y|`;
* `vectorRms_ball_le_of_small_balls`: from balls `B_{R/16}(z)`, `|z − x| < 9R/16`, to `B_r(x)`,
  `r ⩽ R/2`: the balls of the lattice cover of `B_{R/2}(x)` that meet `B_r(x)` (their outer balls
  `B_{R/8}(z)` stay at distance `⩾ 5R/16` from `y`; audit ra170 N1), and monotonicity for
  `r < R/16`;
* `vectorRms_grad_sub_frozen_smallBall_le`: on each `B_{R/16}(z)`, with `m_k = (φ_{e_k})_{B_R(y)}`
  and `c_k = (S_{e_k})_{B_{2R}(y)}` (skew): `|u − F̃| ⩽ V` from the bound of `u − Ḡ(· − y)`
  ((8.74)),
  the oscillation of `φ_k` at `y` (Remark 3.19, (3.94), `ae_abs_sub_setAverage_le`) and
  `|∂_kḠ| ⩽ M₁|·|^{1−d}`; `‖𝐅‖_{L̲²(B_{R/8}(z))}` from the flux correctors at `y` on `B_{2R}(y)`
  (Proposition 6.2, (6.13), `FluxCorrectorL2Above`), `|a_{ij}| ⩽ Λ`, `|∂_i∂_kḠ| ⩽ M₂|·|^{−d}`;
  then the Caccioppoli step above: `C (R^{−δ} + R^{−θ}) R^{1−d}`;
* `vectorRms_grad_sub_ellipticTwoScale_large_le`: (8.75) on `B_r(x)`, `r ⩽ R/2`, against the
  statement's `∇F`: the cover gives `C (R/r)^{d/2} (R^{−δ} + R^{−θ}) R^{1−d}` for `g − ∇F̃`, and
  `∇F̃ − ∇F = ∑_k (h_k − m_k)∇∂_kḠ(· − y)`, `h_k` the heat average at the scale `|· − y|²`, is
  bounded pointwise by `abs_setAverage_sub_heatKernelConvolution_le` ((8.82)).
-/

open MeasureTheory Set Filter
open QSH.Lemma415Iteration

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The frozen expansion `F̃(z) = Ḡ(z − y) + ∑_k (φ_k(z) − m_k) ∂_kḠ(z − y)` of a
`CorrectorData`. -/
def frozenGreenExpansion {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} (D : CorrectorData a A)
    (m : Fin d → ℝ) (y z : Vec d) : ℝ :=
  homogenizedEllipticGreen A (z - y) + ∑ k : Fin d,
    (D.φ (unitVector k) z - m k) * coordinateDerivative k (homogenizedEllipticGreen A) (z - y)

/-- The weak gradient of `frozenGreenExpansion` (`regLFrozenGrad`). -/
def frozenGreenGrad {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} (D : CorrectorData a A)
    (m : Fin d → ℝ) (y z : Vec d) : Vec d :=
  regLFrozenGrad A (fun k z => D.φ (unitVector k) z - m k) (fun k => D.Dφ (unitVector k)) y z

/-- The field `𝐅` of the elliptic Lemma 8.24 for the frozen expansion (`regLFrozenFlux`). -/
def frozenGreenFlux {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d} (D : CorrectorData a A)
    (m : Fin d → ℝ) (c : Fin d → Mat d) (y z : Vec d) : Vec d :=
  regLFrozenFlux (fun z => a z) A (fun k z => D.φ (unitVector k) z - m k)
    (fun k z => D.S (unitVector k) z - c k) y z

private theorem ball_subset_ball_c821l {x : Vec d} {r s : ℝ} (h : r ≤ s) : ball x r ⊆ ball x s :=
  fun w (hw : euclideanNorm (w - x) < r) => show euclideanNorm (w - x) < s from lt_of_lt_of_le hw h

private theorem vectorRms_neg_c821l {U : Set (Vec d)} (F : Vec d → Vec d) :
    vectorRms volume U (fun z => -F z) = vectorRms volume U F := by
  unfold vectorRms
  congr 2
  funext z
  unfold euclideanSq dot
  congr 1
  funext i
  simp

/-- **Caccioppoli for `G(·, y) − F̃` on one ball** (`d ⩾ 2`): there is `C(d, Λ)` such that, if
`4s ⩽ |z − y|`, `u` has the weak gradient `g` on `B_{2s}(z)` with `∇·(a g) = 0` there,
`|u − F̃| ⩽ V` a.e. on `B_{2s}(z)` and `u − F̃`, `g − ∇F̃`, `𝐅` are in `L²(B_{2s}(z))`, then
`‖g − ∇F̃‖_{L̲²(B_s(z))} ⩽ C ((2s)⁻¹ V + ‖𝐅‖_{L̲²(B_{2s}(z))})`. From the elliptic Lemma 8.24 at
the centre `z` (`regL_frozenExpansion_ball_correctorData`, valid on `B_{|z−y|/2}(z) ⊇ B_{2s}(z)`)
and
`vectorRms_le_caccioppoli_of_flux` with `k = 0`. -/
theorem vectorRms_grad_sub_frozen_ball_le_of_two_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      ∀ {Λ' : ℝ}, HomogenizedMatrixBounds A Λ' → ∀ (D : CorrectorData a A) (m : Fin d → ℝ)
      (c : Fin d → Mat d), (∀ k i j, c k j i = -c k i j) →
      ∀ (y z : Vec d) (s : ℝ), 0 < s → 4 * s ≤ euclideanNorm (z - y) →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), HasWeakGradient (ball z (2 * s)) u g →
      HasWeakDivergence (ball z (2 * s)) (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      MemLp (fun w => u w - frozenGreenExpansion D m y w) 2
        (volume.restrict (ball z (2 * s))) →
      (∀ i, MemLp (fun w => g w i - frozenGreenGrad D m y w i) 2
        (volume.restrict (ball z (2 * s)))) →
      (∀ i, MemLp (fun w => frozenGreenFlux D m c y w i) 2
        (volume.restrict (ball z (2 * s)))) →
      ∀ V : ℝ, 0 ≤ V → (∀ᵐ w ∂(volume.restrict (ball z (2 * s))),
        |u w - frozenGreenExpansion D m y w| ≤ V) →
      vectorRms volume (ball z s) (fun w => g w - frozenGreenGrad D m y w) ≤
        C * ((2 * s)⁻¹ * V + vectorRms volume (ball z (2 * s)) (frozenGreenFlux D m c y)) := by
  obtain ⟨C, hC, hcac⟩ := vectorRms_le_caccioppoli_of_flux (d := d) hΛ
  refine ⟨C, hC, fun a A hsymm Λ' hA D m c hc y z s hs hzy u g hug hdiv hv hgv hF V hV hVb => ?_⟩
  have hR : 0 < euclideanNorm (z - y) := by linarith
  have hsub : ball z (2 * s) ⊆ ball z (euclideanNorm (z - y) / 2) :=
    ball_subset_ball_c821l (by linarith)
  obtain ⟨hFg, hFd⟩ :=
    regL_frozenExpansion_ball_correctorData_of_two_le hd hsymm hA D m c hc (x := z)
    (y := y) hR
  have hw : HasWeakGradient (ball z (2 * s)) (fun w => u w - frozenGreenExpansion D m y w)
      (fun w => g w - frozenGreenGrad D m y w) :=
    hasWeakGradient_sub hug (hFg.mono hsub)
  have hdv : HasWeakDivergence (ball z (2 * s))
      (fun w => (a w).mulVec (g w - frozenGreenGrad D m y w) + -frozenGreenFlux D m c y w)
      (fun _ => 0) := by
    have h := hdiv.sub (hFd.mono' hsub)
    convert h using 1
    · funext w
      rw [Matrix.mulVec_sub]
      unfold frozenGreenGrad frozenGreenFlux
      abel
    · funext w
      simp
  have hF' : ∀ i, MemLp (fun w => (-frozenGreenFlux D m c y w) i) 2
      (volume.restrict (ball z (2 * s))) := fun i => by
    exact (hF i).neg
  have h := hcac a z (2 * s) (by positivity) _ _ _ hv hgv hw hF' hdv 0
  rw [show 2 * s / 2 = s by ring, vectorRms_neg_c821l] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC.le)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  simp only [sub_zero]
  exact scalarRms_le_of_ae_abs_le_const (by positivity) hV hVb

/-- **From small balls to `B_r(x)`** (the cover of audit ra170 N1): if `0 < r ⩽ R/2` and every ball
`B_{R/16}(z)` with `|z − x| < 9R/16` carries `‖G‖_{L̲²} ⩽ M` (with `G ∈ L²` there), then
`‖G‖_{L̲²(B_r(x))} ⩽ √((16d+1)^d) √((R/r)^d) M`. For `r ⩾ R/16`, the balls `B_{R/16}(c_i)` of the
lattice cover of `B_{R/2}(x)` (`ball_subset_iUnion_latticeCentre`) that meet `B_r(x)` have
`|c_i − x| < r + R/16 ⩽ 9R/16` (`vectorRms_le_of_cover`); for `r < R/16`, `vectorRms_ball_le_of_le`
from `B_{R/16}(x)`. -/
theorem vectorRms_ball_le_of_small_balls (hd : 0 < d) {x : Vec d} {R r M : ℝ} (hr : 0 < r)
    (hrR : r ≤ R / 2) (hM : 0 ≤ M) {G : Vec d → Vec d}
    (hG : ∀ z : Vec d, euclideanNorm (z - x) < 9 * R / 16 →
      (∀ j, MemLp (fun w => G w j) 2 (volume.restrict (ball z (R / 16)))) ∧
        vectorRms volume (ball z (R / 16)) G ≤ M) :
    vectorRms volume (ball x r) G ≤
      Real.sqrt ((16 * d + 1) ^ d) * Real.sqrt ((R / r) ^ d) * M := by
  classical
  have hR : 0 < R := by linarith
  set s := R / 16 with hsdef
  have hs : 0 < s := by positivity
  have hRr1 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
  have hpow1 : 1 ≤ Real.sqrt ((R / r) ^ d) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ hRr1
  have hN1 : 1 ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hN0 : 0 ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) := Real.sqrt_nonneg _
  rcases le_or_gt s r with hsr | hsr
  · -- the cover
    set c := fun i : Fin d → Fin (16 * d + 1) => latticeCentre x s i with hc
    let ι := {i : Fin d → Fin (16 * d + 1) // ∃ w, w ∈ ball (c i) s ∧ w ∈ ball x r}
    have hcov : ball x r ⊆ ⋃ i : ι, ball (c i.1) s := by
      intro w hw
      have hw8 : w ∈ ball x (8 * s) := by
        have : euclideanNorm (w - x) < r := hw
        show euclideanNorm (w - x) < 8 * s
        rw [hsdef]
        linarith
      obtain ⟨i, hi⟩ := mem_iUnion.1 (ball_subset_iUnion_latticeCentre hd x hs hw8)
      exact mem_iUnion.2 ⟨⟨i, w, hi, hw⟩, hi⟩
    have hnear : ∀ i : ι, euclideanNorm (c i.1 - x) < 9 * R / 16 := by
      intro ⟨i, w, hw1, hw2⟩
      have h1 : euclideanNorm (w - c i) < s := hw1
      have h2 : euclideanNorm (w - x) < r := hw2
      have htri := euclideanNorm_add_le (c i - w) (w - x)
      rw [show c i - w + (w - x) = c i - x by abel] at htri
      have hsym : euclideanNorm (c i - w) = euclideanNorm (w - c i) := by
        unfold euclideanNorm euclideanSq dot
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      show euclideanNorm (c i - x) < 9 * R / 16
      rw [hsdef] at h1
      linarith
    have h := vectorRms_le_of_cover (ι := ι) (volBallPos_t815 x hr) hcov
      (fun i => volBallLe_t815 _ _ hs hsr) (fun i => volBallPos_t815 _ hs)
      (fun i j => ((hG _ (hnear i)).1 j)) hM (fun i => (hG _ (hnear i)).2)
    refine h.trans ?_
    have hcard : (Fintype.card ι : ℝ) ≤ (16 * d + 1 : ℝ) ^ d := by
      have h1 := Fintype.card_subtype_le (fun i : Fin d → Fin (16 * d + 1) =>
        ∃ w, w ∈ ball (c i) s ∧ w ∈ ball x r)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hsq : Real.sqrt (Fintype.card ι) ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) :=
      Real.sqrt_le_sqrt hcard
    calc Real.sqrt (Fintype.card ι) * M ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) * M :=
          mul_le_mul_of_nonneg_right hsq hM
      _ ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) * Real.sqrt ((R / r) ^ d) * M := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM hpow1) hN0
  · -- monotonicity from `B_{R/16}(x)`
    obtain ⟨hmem, hb⟩ := hG x (by rw [sub_self]; simp [euclideanNorm, euclideanSq, dot]; positivity)
    have hint : IntegrableOn (fun w => euclideanSq (G w)) (ball x s) := by
      unfold euclideanSq dot
      exact integrable_finsetSum _ fun j _ => (hmem j).integrable_mul (hmem j)
    have h := vectorRms_ball_le_of_le x hr hsr.le hint
    have hratio : Real.sqrt ((s / r) ^ d) ≤ Real.sqrt ((R / r) ^ d) := by
      refine Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ?_ d)
      exact div_le_div_of_nonneg_right (by rw [hsdef]; linarith) hr.le
    calc vectorRms volume (ball x r) G ≤ Real.sqrt ((s / r) ^ d) * M :=
          h.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt ((R / r) ^ d) * M := mul_le_mul_of_nonneg_right hratio hM
      _ ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) * Real.sqrt ((R / r) ^ d) * M := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) hM) hN1

/-! ## The bounds on the balls `B_{R/8}(z)` and the assembly on `B_r(x)` (L4, second part) -/

private theorem norm_sub_comm_c821m (v w : Vec d) :
    euclideanNorm (v - w) = euclideanNorm (w - v) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem norm_sub_le_c821m (u v w : Vec d) :
    euclideanNorm (u - w) ≤ euclideanNorm (u - v) + euclideanNorm (v - w) := by
  have h := euclideanNorm_add_le (u - v) (v - w)
  rwa [show u - v + (v - w) = u - w by abel] at h

private theorem norm_sum_le_c821m {ι : Type*} (s : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ k ∈ s, v k) ≤ ∑ k ∈ s, euclideanNorm (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold euclideanNorm euclideanSq dot
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (euclideanNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem norm_le_sum_abs_c821m (v : Vec d) : euclideanNorm v ≤ ∑ j, |v j| := by
  rw [euclideanNorm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |v j|)
    fun j _ => abs_nonneg _
  simp only [sq_abs] at h
  simpa [euclideanSq, dot, pow_two] using h

private theorem isFiniteMeasure_ball_c821m (x : Vec d) (ρ : ℝ) :
    IsFiniteMeasure (volume.restrict (ball x ρ)) :=
  isFiniteMeasure_restrict.2 (volume_ball_lt_top x ρ).ne

private theorem ball_subset_ball_c821m {x : Vec d} {r s : ℝ} (h : r ≤ s) :
    ball x r ⊆ ball x s :=
  fun w (hw : euclideanNorm (w - x) < r) => show euclideanNorm (w - x) < s from
    lt_of_lt_of_le hw h

private theorem measurable_coordDeriv_sub_c821m (f : Vec d → ℝ) (y : Vec d) (k : Fin d) :
    Measurable (fun w => coordinateDerivative k f (w - y)) :=
  (measurable_fderiv_apply_const ℝ f (unitVector k)).comp (measurable_id.sub_const y)

private theorem memLp_abs_c821m {μ : Measure (Vec d)} {f : Vec d → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun w => |f w|) 2 μ := by
  simpa only [Real.norm_eq_abs] using hf.norm

private theorem memLp_mul_of_abs_le_c821m {μ : Measure (Vec d)} {f h : Vec d → ℝ} {c : ℝ}
    (hh : MemLp h 2 μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ w ∂μ, |f w| ≤ c) :
    MemLp (fun w => f w * h w) 2 μ := by
  refine (hh.const_mul c).of_le (hf.mul hh.aestronglyMeasurable) (hb.mono fun w hw => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw.trans (le_abs_self c)) (abs_nonneg _)

private theorem memLp_mul_of_abs_le_right_c821m {μ : Measure (Vec d)} {f h : Vec d → ℝ} {c : ℝ}
    (hh : MemLp h 2 μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ w ∂μ, |f w| ≤ c) :
    MemLp (fun w => h w * f w) 2 μ := by
  refine (hh.const_mul c).of_le (hh.aestronglyMeasurable.mul hf) (hb.mono fun w hw => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hw.trans (le_abs_self c)) (abs_nonneg _)

private theorem memLp_ball_of_isH1Loc_c821m {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsH1Loc u Du) (z : Vec d) (ρ : ℝ) :
    MemLp u 2 (volume.restrict (ball z ρ)) ∧ MemLp Du 2 (volume.restrict (ball z ρ)) := by
  have h0 : 0 ≤ euclideanNorm (z - 0) := Real.sqrt_nonneg _
  have hR : 0 < euclideanNorm (z - 0) + |ρ| + 1 := by positivity
  obtain ⟨h1, h2⟩ := h.1 _ hR
  have hsub : ball z ρ ⊆ ball 0 (euclideanNorm (z - 0) + |ρ| + 1) := fun w hw => by
    have hw' : euclideanNorm (w - z) < ρ := hw
    have := norm_sub_le_c821m w z 0
    show euclideanNorm (w - 0) < _
    linarith [le_abs_self ρ]
  exact ⟨h1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

private theorem scalarRms_sum_le_c821m {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    {F : ι → Vec d → ℝ} (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)) :
    scalarRms volume U (fun w => ∑ i ∈ s, F i w) ≤ ∑ i ∈ s, scalarRms volume U (F i) := by
  simpa using scalarRms_finset_sum_le s hF (fun _ => 1)

private theorem scalarRms_abs_c821m (U : Set (Vec d)) (f : Vec d → ℝ) :
    scalarRms volume U (fun w => |f w|) = scalarRms volume U f := by
  show Real.sqrt (⨍ w in U, |f w| ^ 2) = Real.sqrt (⨍ w in U, f w ^ 2)
  simp only [sq_abs]

private theorem scalarRms_const_c821m (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    scalarRms volume (ball z ρ) (fun _ => c) = |c| := by
  show Real.sqrt (⨍ _ in ball z ρ, c ^ 2) = |c|
  rw [setAverage_const (volume_ball_pos z hρ).ne' (volume_ball_lt_top z ρ).ne,
    Real.sqrt_sq_eq_abs]

/-- `‖f‖_{L̲²(B_ρ(z))} ⩽ ((ρ'/ρ)^d)^{1/2} ‖f‖_{L̲²(B_{ρ'}(y))}` for `B_ρ(z) ⊆ B_{ρ'}(y)`. -/
private theorem scalarRms_ball_le_of_subset_c821m {f : Vec d → ℝ} {z y : Vec d} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hsub : ball z ρ ⊆ ball y ρ')
    (hf : MemLp f 2 (volume.restrict (ball y ρ'))) :
    scalarRms volume (ball z ρ) f ≤
      Real.sqrt ((ρ' / ρ) ^ d) * scalarRms volume (ball y ρ') f := by
  have hI : ∫ w in ball z ρ, f w ^ 2 ≤ ∫ w in ball y ρ', f w ^ 2 :=
    setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun w => sq_nonneg _)
      hsub.eventuallyLE
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) := volBallPos_t815 (0 : Vec d) one_pos
  show Real.sqrt (⨍ w in ball z ρ, f w ^ 2) ≤
    Real.sqrt ((ρ' / ρ) ^ d) * Real.sqrt (⨍ w in ball y ρ', f w ^ 2)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, volume_real_ball_eq_mul z hρ,
    volume_real_ball_eq_mul y hρ']
  have hρd : 0 < ρ ^ d := pow_pos hρ d
  have hρd' : 0 < ρ' ^ d := pow_pos hρ' d
  calc (ρ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ w in ball z ρ, f w ^ 2
      ≤ (ρ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ w in ball y ρ', f w ^ 2 :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (ρ' / ρ) ^ d * ((ρ' ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
          ∫ w in ball y ρ', f w ^ 2) := by
        rw [div_pow]
        field_simp

/-- The bounds of `∂_kḠ` and `∂_i∂_kḠ` at distance `⩾ 5R/16` from the pole, in powers of `R`. -/
private theorem greenBar_bounds_c821m (hd : 2 ≤ d) {Λ' α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) :
    ∃ g1 g2 : ℝ, 0 ≤ g1 ∧ 0 ≤ g2 ∧ ∀ A : Mat d, A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (R : ℝ) (w : Vec d), 0 < R →
        5 * R / 16 ≤ euclideanNorm w →
        (∀ k, |coordinateDerivative k (homogenizedEllipticGreen A) w| ≤
          g1 * R ^ (1 - (d : ℝ))) ∧
        (∀ i k, |coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) w| ≤
          g2 * R ^ (-(d : ℝ))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M₁, hM₁, hb1⟩ := abs_coordinateDerivative_homogenizedEllipticGreen_le hd hα
  obtain ⟨M₂, hM₂, hb2⟩ := abs_coordinateDerivative_two_homogenizedEllipticGreen_le hd hα
  refine ⟨M₁ * (5 / 16 : ℝ) ^ (1 - (d : ℝ)), M₂ * (5 / 16 : ℝ) ^ (-(d : ℝ)),
    mul_nonneg hM₁ (Real.rpow_nonneg (by norm_num) _),
    mul_nonneg hM₂ (Real.rpow_nonneg (by norm_num) _), fun A hsymm hA R w hR hw => ?_⟩
  have h5 : 0 < 5 * R / 16 := by positivity
  have hw0 : 0 < euclideanNorm w := h5.trans_le hw
  have he : ∀ e : ℝ, (5 * R / 16) ^ e = (5 / 16 : ℝ) ^ e * R ^ e := fun e => by
    rw [show 5 * R / 16 = 5 / 16 * R by ring, Real.mul_rpow (by norm_num) hR.le]
  refine ⟨fun k => ?_, fun i k => ?_⟩
  · refine (hb1 A hsymm hA w hw0 k).trans ?_
    rw [mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h5 hw (by linarith)) hM₁
  · refine (hb2 A hsymm hA w hw0 i k).trans ?_
    rw [mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h5 hw (by linarith)) hM₂

/-- `∇F̃` is in `L²` where `∂_kḠ(· − y)` and `∂_i∂_kḠ(· − y)` are bounded. -/
private theorem memLp_frozenGreenGrad_c821m {Λ : ℝ} {a : CoefficientField d Λ} {A : Mat d}
    (D : CorrectorData a A) (m : Fin d → ℝ) (y : Vec d) {μ : Measure (Vec d)}
    [IsFiniteMeasure μ] {B1 B2 : ℝ}
    (hφ : ∀ k, MemLp (D.φ (unitVector k)) 2 μ) (hDφ : ∀ k, MemLp (D.Dφ (unitVector k)) 2 μ)
    (hb1 : ∀ᵐ w ∂μ, ∀ k, |coordinateDerivative k (homogenizedEllipticGreen A) (w - y)| ≤ B1)
    (hb2 : ∀ᵐ w ∂μ, ∀ i k,
      |coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y)| ≤ B2)
    (i : Fin d) :
    MemLp (fun w => frozenGreenGrad D m y w i) 2 μ := by
  have hm : ∀ (f : Vec d → ℝ) (j : Fin d),
      AEStronglyMeasurable (fun w => coordinateDerivative j f (w - y)) μ := fun f j =>
    (measurable_coordDeriv_sub_c821m f y j).aestronglyMeasurable
  have e : (fun w => frozenGreenGrad D m y w i) = fun w =>
      coordinateDerivative i (homogenizedEllipticGreen A) (w - y) + ∑ k,
        (coordinateDerivative k (homogenizedEllipticGreen A) (w - y) * D.Dφ (unitVector k) w i +
          (D.φ (unitVector k) w - m k) *
            coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A))
              (w - y)) := by
    funext w
    simp only [frozenGreenGrad, regLFrozenGrad, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, gradient]
  rw [e]
  refine (MemLp.of_bound (hm (homogenizedEllipticGreen A) i) B1
    (hb1.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw i)).add
    (memLp_finsetSum _ fun k _ => ?_)
  refine (memLp_mul_of_abs_le_c821m ((hDφ k).eval i) (hm (homogenizedEllipticGreen A) k)
    (hb1.mono fun w hw => hw k)).add ?_
  exact memLp_mul_of_abs_le_right_c821m ((hφ k).sub (memLp_const (m k)))
    (hm (coordinateDerivative k (homogenizedEllipticGreen A)) i) (hb2.mono fun w hw => hw i k)

/-- **L4 on one ball `B_{R/16}(z)`, `|z − x| < 9R/16`** (`d ⩾ 2`). The constant `C` depends on
`d, Λ, Λ', α, θ, K, C_E` only. Let `R = |x − y| > 0`, `X ⩽ R`, the correctors and flux correctors of
`D` satisfy (3.94) and (6.13) at `y` above `X` (exponent `θ ⩾ 0`, constant `K ⩾ 0`), `u` have the
weak gradient `g ∈ L²` on `B_{11R/16}(x)` with `∇·(a g) = 0` there and
`|u − Ḡ(· − y)| ⩽ C_E R^{−δ} R^{2−d}` a.e. there ((8.74)). With `m_k = (φ_{e_k})_{B_R(y)}`:
`‖g − ∇F̃‖_{L̲²(B_{R/16}(z))} ⩽ C (R^{−δ} + R^{−θ}) R^{1−d}`. -/
theorem vectorRms_grad_sub_frozen_smallBall_le_of_two_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Λ' α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {θ K CE δ : ℝ} (hθ0 : 0 ≤ θ) (hK : 0 ≤ K)
    (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (D : CorrectorData a A) (x y : Vec d) (R X : ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d),
      R = euclideanNorm (x - y) → 0 < R → X ≤ R →
      CorrectorOscillationAbove D.φ y X θ K → FluxCorrectorL2Above D.S y X θ K →
      HasWeakGradient (ball x (11 * R / 16)) u g →
      HasWeakDivergence (ball x (11 * R / 16)) (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ i, MemLp (fun w => g w i) 2 (volume.restrict (ball x (11 * R / 16)))) →
      AEStronglyMeasurable u (volume.restrict (ball x (11 * R / 16))) →
      (∀ᵐ w ∂(volume.restrict (ball x (11 * R / 16))),
        |u w - homogenizedEllipticGreen A (w - y)| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      ∀ z : Vec d, euclideanNorm (z - x) < 9 * R / 16 →
        (∀ i, MemLp (fun w => (g w - frozenGreenGrad D
            (fun k => ⨍ w in ball y R, D.φ (unitVector k) w) y w) i) 2
          (volume.restrict (ball z (R / 16)))) ∧
        vectorRms volume (ball z (R / 16)) (fun w => g w - frozenGreenGrad D
            (fun k => ⨍ w in ball y R, D.φ (unitVector k) w) y w) ≤
          C * (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨Cc, hCc, hcac⟩ := vectorRms_grad_sub_frozen_ball_le_of_two_le hd hΛ
  obtain ⟨g1, g2, hg1, hg2, hbnd⟩ := greenBar_bounds_c821m hd hα
  have hΛ0 : 0 ≤ Λ := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨Cc * (8 * CE + 48 * d * K * g1 +
      g2 * d ^ 3 * (2 * Real.sqrt (16 ^ d) + 6 * Λ) * K), by positivity,
    fun a A hsymm hA D x y R X u g hRxy hR hXR hosc hflux hug hdiv hgL hum hE z hz => ?_⟩
  set m : Fin d → ℝ := fun k => ⨍ w in ball y R, D.φ (unitVector k) w with hm
  set c : Fin d → Mat d := fun k => Matrix.of fun i j =>
    ⨍ w in ball y (2 * R), D.S (unitVector k) w i j with hc
  have hX2 : X ≤ 2 * R := by linarith
  have hxy : euclideanNorm (x - y) = R := hRxy.symm
  -- the skew constants `c_k`
  have hcskew : ∀ k i j, c k j i = -c k i j := fun k i j => by
    have e : (fun w => D.S (unitVector k) w j i) = fun w => -D.S (unitVector k) w i j :=
      funext fun w => D.flux_skew (unitVector k) (euclideanNorm_unitVector k) w i j
    show (⨍ w in ball y (2 * R), D.S (unitVector k) w j i) =
      -⨍ w in ball y (2 * R), D.S (unitVector k) w i j
    rw [e]
    exact average_neg (volume.restrict (ball y (2 * R))) fun w => D.S (unitVector k) w i j
  -- the geometry of `B_{R/8}(z)`
  have hgeo : ∀ w ∈ ball z (2 * (R / 16)), 5 * R / 16 ≤ euclideanNorm (w - y) ∧
      euclideanNorm (w - y) < 2 * R ∧ w ∈ ball x (11 * R / 16) := by
    intro w hw
    have hwz : euclideanNorm (w - z) < 2 * (R / 16) := hw
    have h1 := norm_sub_le_c821m w z x
    have h2 := norm_sub_le_c821m x w y
    have h3 := norm_sub_le_c821m w x y
    rw [norm_sub_comm_c821m x w] at h2
    exact ⟨by linarith, by linarith, show euclideanNorm (w - x) < 11 * R / 16 by linarith⟩
  have hzy : 4 * (R / 16) ≤ euclideanNorm (z - y) := by
    have h := norm_sub_le_c821m x z y
    rw [norm_sub_comm_c821m x z] at h
    have hzx : euclideanNorm (z - x) < 9 * R / 16 := hz
    linarith
  have hBx : ball z (2 * (R / 16)) ⊆ ball x (11 * R / 16) := fun w hw => (hgeo w hw).2.2
  have hBy : ball z (2 * (R / 16)) ⊆ ball y (2 * R) := fun w hw => (hgeo w hw).2.1
  have hfin := isFiniteMeasure_ball_c821m z (2 * (R / 16))
  -- powers of `R`
  have hP2 : R ^ (2 - (d : ℝ)) = R * R ^ (1 - (d : ℝ)) := by
    rw [show (2 : ℝ) - d = 1 + (1 - d) by ring, Real.rpow_add hR, Real.rpow_one]
  have hQ1 : R ^ (1 - θ) = R * R ^ (-θ) := by
    rw [show 1 - θ = 1 + -θ by ring, Real.rpow_add hR, Real.rpow_one]
  have hPd : R ^ (-(d : ℝ)) = R⁻¹ * R ^ (1 - (d : ℝ)) := by
    rw [show -(d : ℝ) = -1 + (1 - d) by ring, Real.rpow_add hR, Real.rpow_neg_one]
  have h2R : (2 * R) ^ (1 - θ) ≤ 2 * R ^ (1 - θ) := by
    rw [Real.mul_rpow (by norm_num) hR.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)
    calc (2 : ℝ) ^ (1 - θ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hRθ : 0 ≤ R ^ (1 - θ) := Real.rpow_nonneg hR.le _
  have hW0 : 0 ≤ 6 * K * R ^ (1 - θ) := by positivity
  -- the correctors on `B_{R/8}(z)`
  have hφm : ∀ k, AEStronglyMeasurable (D.φ (unitVector k))
      (volume.restrict (ball z (2 * (R / 16)))) := fun k =>
    Integrable.aestronglyMeasurable ((hosc (2 * R) hX2 k).1.mono_set hBy)
  have hφb : ∀ k, ∀ᵐ w ∂(volume.restrict (ball z (2 * (R / 16)))),
      |D.φ (unitVector k) w - m k| ≤ 6 * K * R ^ (1 - θ) := fun k => by
    have h := ae_abs_sub_setAverage_le hθ0 hosc hR hXR k
    rw [ae_restrict_iff' (measurableSet_ball _ _)]
    filter_upwards [h] with w hw hwB
    have hwy := (hgeo w hwB).2.1
    have hq : euclideanNorm (w - y) / R ≤ 2 := by rw [div_le_iff₀ hR]; linarith
    rw [abs_of_nonneg hK] at hw
    calc |D.φ (unitVector k) w - m k|
        ≤ 2 * K * R ^ (1 - θ) * (1 + euclideanNorm (w - y) / R) := hw
      _ ≤ 2 * K * R ^ (1 - θ) * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 6 * K * R ^ (1 - θ) := by ring
  -- (V) the sup of `u − F̃`
  have hVb : ∀ᵐ w ∂(volume.restrict (ball z (2 * (R / 16)))),
      |u w - frozenGreenExpansion D m y w| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) +
        d * (6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ)))) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBx hE, ae_all_iff.2 hφb,
      ae_restrict_mem (measurableSet_ball z _)] with w h1 h2 hwB
    have hb1 := (hbnd A hsymm hA R (w - y) hR (hgeo w hwB).1).1
    have hsum : |∑ k, (D.φ (unitVector k) w - m k) *
        coordinateDerivative k (homogenizedEllipticGreen A) (w - y)| ≤
        d * (6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ)))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k, |(D.φ (unitVector k) w - m k) *
            coordinateDerivative k (homogenizedEllipticGreen A) (w - y)|
          ≤ ∑ _k : Fin d, 6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ))) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              exact mul_le_mul (h2 k) (hb1 k) (abs_nonneg _) hW0
        _ = d * (6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ)))) := by simp
    unfold frozenGreenExpansion
    calc |u w - (homogenizedEllipticGreen A (w - y) + ∑ k, (D.φ (unitVector k) w - m k) *
          coordinateDerivative k (homogenizedEllipticGreen A) (w - y))|
        = |(u w - homogenizedEllipticGreen A (w - y)) - ∑ k, (D.φ (unitVector k) w - m k) *
          coordinateDerivative k (homogenizedEllipticGreen A) (w - y)| := by
          congr 1
          ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add h1 hsum
  have hV0 : 0 ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) +
      d * (6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ)))) := by positivity
  have hGc : ContinuousOn (fun w => homogenizedEllipticGreen A (w - y))
      (ball z (2 * (R / 16))) := fun w hw => by
    have hw0 : 0 < euclideanNorm (w - y) := lt_of_lt_of_le (by positivity) (hgeo w hw).1
    exact (ContinuousAt.comp (f := fun w : Vec d => w - y) (x := w)
      (regL_contDiffAt_homogenizedEllipticGreen_of_two_le hd hsymm hA hw0).continuousAt
      (by fun_prop)).continuousWithinAt
  have hGm' : AEStronglyMeasurable (fun w => frozenGreenExpansion D m y w)
      (volume.restrict (ball z (2 * (R / 16)))) :=
    (hGc.aestronglyMeasurable (measurableSet_ball z _)).add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ => ((hφm k).sub aestronglyMeasurable_const).mul
        (measurable_coordDeriv_sub_c821m (homogenizedEllipticGreen A) y k).aestronglyMeasurable)
  have hv : MemLp (fun w => u w - frozenGreenExpansion D m y w) 2
      (volume.restrict (ball z (2 * (R / 16)))) :=
    MemLp.of_bound ((hum.mono_measure (Measure.restrict_mono hBx le_rfl)).sub hGm') _
      (hVb.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw)
  -- `∇F̃ ∈ L²(B_{R/8}(z))`
  have hb1B : ∀ᵐ w ∂(volume.restrict (ball z (2 * (R / 16)))), ∀ k,
      |coordinateDerivative k (homogenizedEllipticGreen A) (w - y)| ≤
        g1 * R ^ (1 - (d : ℝ)) :=
    (ae_restrict_iff' (measurableSet_ball _ _)).2 (Eventually.of_forall fun w hw =>
      (hbnd A hsymm hA R (w - y) hR (hgeo w hw).1).1)
  have hb2B : ∀ᵐ w ∂(volume.restrict (ball z (2 * (R / 16)))), ∀ i k,
      |coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y)| ≤
        g2 * R ^ (-(d : ℝ)) :=
    (ae_restrict_iff' (measurableSet_ball _ _)).2 (Eventually.of_forall fun w hw =>
      (hbnd A hsymm hA R (w - y) hR (hgeo w hw).1).2)
  have hFG := memLp_frozenGreenGrad_c821m D m y
    (fun k => (memLp_ball_of_isH1Loc_c821m
      (D.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)) z (2 * (R / 16))).1)
    (fun k => (memLp_ball_of_isH1Loc_c821m
      (D.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)) z (2 * (R / 16))).2)
    hb1B hb2B
  have hgv : ∀ i, MemLp (fun w => g w i - frozenGreenGrad D m y w i) 2
      (volume.restrict (ball z (2 * (R / 16)))) := fun i =>
    ((hgL i).mono_measure (Measure.restrict_mono hBx le_rfl)).sub (hFG i)
  -- (Φ) the flux `𝐅` on `B_{R/8}(z)`
  have hfm : ∀ k i j, MemLp (fun w => D.S (unitVector k) w i j - c k i j) 2
      (volume.restrict (ball y (2 * R))) := fun k i j =>
    (hflux (2 * R) hX2 k i j).1.sub (memLp_const _)
  have hfmB : ∀ k i j, MemLp (fun w => D.S (unitVector k) w i j - c k i j) 2
      (volume.restrict (ball z (2 * (R / 16)))) := fun k i j =>
    (hfm k i j).mono_measure (Measure.restrict_mono hBy le_rfl)
  have hhm : ∀ k i j, MemLp (fun w => |D.S (unitVector k) w i j - c k i j| +
      Λ * (6 * K * R ^ (1 - θ))) 2 (volume.restrict (ball z (2 * (R / 16)))) := fun k i j =>
    (memLp_abs_c821m (hfmB k i j)).add (memLp_const _)
  have h16 : 2 * R / (2 * (R / 16)) = 16 := by
    rw [div_eq_iff (by positivity)]
    ring
  have hT : ∀ k i j, scalarRms volume (ball z (2 * (R / 16)))
      (fun w => |D.S (unitVector k) w i j - c k i j| + Λ * (6 * K * R ^ (1 - θ))) ≤
        Real.sqrt (16 ^ d) * (K * (2 * R ^ (1 - θ))) + Λ * (6 * K * R ^ (1 - θ)) :=
    fun k i j => by
      refine (scalarRms_add_le (memLp_abs_c821m (hfmB k i j)) (memLp_const _)).trans ?_
      rw [scalarRms_abs_c821m, scalarRms_const_c821m z (by positivity),
        abs_of_nonneg (by positivity)]
      refine add_le_add ?_ le_rfl
      refine (scalarRms_ball_le_of_subset_c821m (by positivity) (by positivity) hBy
        (hfm k i j)).trans ?_
      rw [h16]
      exact mul_le_mul_of_nonneg_left ((hflux (2 * R) hX2 k i j).2.trans
        (mul_le_mul_of_nonneg_left h2R hK)) (Real.sqrt_nonneg _)
  set b : Vec d → ℝ := fun w => g2 * R ^ (-(d : ℝ)) * ∑ i, ∑ j, ∑ k,
    (|D.S (unitVector k) w i j - c k i j| + Λ * (6 * K * R ^ (1 - θ))) with hbdef
  have hbm : MemLp b 2 (volume.restrict (ball z (2 * (R / 16)))) :=
    (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      memLp_finsetSum _ fun k _ => hhm k i j).const_mul _
  have hbr : scalarRms volume (ball z (2 * (R / 16))) b ≤ g2 * R ^ (-(d : ℝ)) *
      (d * (d * (d * (Real.sqrt (16 ^ d) * (K * (2 * R ^ (1 - θ))) +
        Λ * (6 * K * R ^ (1 - θ)))))) := by
    rw [hbdef, scalarRms_const_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (scalarRms_sum_le_c821m _ fun i => memLp_finsetSum _ fun j _ =>
      memLp_finsetSum _ fun k _ => hhm k i j).trans ?_
    calc _ ≤ ∑ _i : Fin d, (d : ℝ) * (d * (Real.sqrt (16 ^ d) * (K * (2 * R ^ (1 - θ))) +
          Λ * (6 * K * R ^ (1 - θ)))) := Finset.sum_le_sum fun i _ => by
          refine (scalarRms_sum_le_c821m _ fun j => memLp_finsetSum _ fun k _ =>
            hhm k i j).trans ?_
          calc _ ≤ ∑ _j : Fin d, (d : ℝ) * (Real.sqrt (16 ^ d) * (K * (2 * R ^ (1 - θ))) +
                Λ * (6 * K * R ^ (1 - θ))) := Finset.sum_le_sum fun j _ => by
                refine (scalarRms_sum_le_c821m _ fun k => hhm k i j).trans ?_
                calc _ ≤ ∑ _k : Fin d, (Real.sqrt (16 ^ d) * (K * (2 * R ^ (1 - θ))) +
                      Λ * (6 * K * R ^ (1 - θ))) := Finset.sum_le_sum fun k _ => hT k i j
                  _ = _ := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFpt : ∀ w ∈ ball z (2 * (R / 16)),
      (∀ k, |D.φ (unitVector k) w - m k| ≤ 6 * K * R ^ (1 - θ)) →
      euclideanNorm (frozenGreenFlux D m c y w) ≤ b w := by
    intro w hw hφw
    have hb2 := (hbnd A hsymm hA R (w - y) hR (hgeo w hw).1).2
    refine (norm_le_sum_abs_c821m _).trans ?_
    rw [hbdef]
    show _ ≤ g2 * R ^ (-(d : ℝ)) * ∑ i, ∑ j, ∑ k,
      (|D.S (unitVector k) w i j - c k i j| + Λ * (6 * K * R ^ (1 - θ)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    show |∑ j, ∑ k, coordinateDerivative j (coordinateDerivative k (homogenizedEllipticGreen A))
        (w - y) * ((D.S (unitVector k) w - c k) i j - a w i j * (D.φ (unitVector k) w - m k))| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (hb2 j k) ?_ (abs_nonneg _) (by positivity)
    rw [Matrix.sub_apply]
    calc |D.S (unitVector k) w i j - c k i j - a w i j * (D.φ (unitVector k) w - m k)|
        ≤ |D.S (unitVector k) w i j - c k i j| + |a w i j * (D.φ (unitVector k) w - m k)| :=
          abs_sub _ _
      _ ≤ |D.S (unitVector k) w i j - c k i j| + Λ * (6 * K * R ^ (1 - θ)) := by
          rw [abs_mul]
          have ha := abs_coefficientField_apply_le a w i j
          rw [abs_of_nonneg hΛ0] at ha
          exact add_le_add le_rfl (mul_le_mul ha (hφw k) (abs_nonneg _) hΛ0)
  have hFm : AEStronglyMeasurable (frozenGreenFlux D m c y)
      (volume.restrict (ball z (2 * (R / 16)))) := by
    refine (aemeasurable_pi_iff.2 fun i => ?_).aestronglyMeasurable
    show AEMeasurable (fun w => ∑ j, ∑ k, coordinateDerivative j
      (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y) *
        ((D.S (unitVector k) w - c k) i j - a w i j * (D.φ (unitVector k) w - m k))) _
    refine Finset.aemeasurable_fun_sum _ fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => ?_
    refine (measurable_coordDeriv_sub_c821m _ y j).aemeasurable.mul ?_
    refine AEMeasurable.sub ?_ ((((a.locally_integrable i j).aestronglyMeasurable.aemeasurable
      ).mono_measure Measure.restrict_le_self).mul ((hφm k).aemeasurable.sub_const _))
    exact (hfmB k i j).aestronglyMeasurable.aemeasurable
  have hFae : ∀ᵐ w ∂(volume.restrict (ball z (2 * (R / 16)))),
      euclideanNorm (frozenGreenFlux D m c y w) ≤ b w := by
    filter_upwards [ae_all_iff.2 hφb, ae_restrict_mem (measurableSet_ball z _)] with w hw hwB
    exact hFpt w hwB hw
  obtain ⟨hFmem, hFle⟩ := vectorRms_le_scalarRms_of_ae_le hFm hbm hFae
  -- the Caccioppoli step
  have hmain := hcac a A hsymm hA D m c hcskew y z (R / 16) (by positivity) hzy u g
    (hug.mono hBx) (hdiv.mono' hBx) hv hgv (fun i => hFmem.eval i) _ hV0 hVb
  refine ⟨fun i => (hgv i).mono_measure
    (Measure.restrict_mono (ball_subset_ball_c821m (by linarith)) le_rfl), ?_⟩
  refine hmain.trans ?_
  have hE0 : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR.le _
  have hQ0 : 0 ≤ R ^ (-θ) := Real.rpow_nonneg hR.le _
  have hP0 : 0 ≤ R ^ (1 - (d : ℝ)) := Real.rpow_nonneg hR.le _
  have hsq0 : 0 ≤ Real.sqrt (16 ^ d) := Real.sqrt_nonneg _
  calc Cc * ((2 * (R / 16))⁻¹ * (CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) +
        d * (6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ))))) +
        vectorRms volume (ball z (2 * (R / 16))) (frozenGreenFlux D m c y))
      ≤ Cc * ((2 * (R / 16))⁻¹ * (CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) +
        d * (6 * K * R ^ (1 - θ) * (g1 * R ^ (1 - (d : ℝ))))) +
        g2 * R ^ (-(d : ℝ)) * (d * (d * (d * (Real.sqrt (16 ^ d) * (K * (2 * R ^ (1 - θ))) +
          Λ * (6 * K * R ^ (1 - θ))))))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hFle.trans hbr)) hCc.le
    _ = Cc * (8 * CE * R ^ (-δ) * R ^ (1 - (d : ℝ)) +
        48 * d * K * g1 * R ^ (-θ) * R ^ (1 - (d : ℝ)) +
        g2 * d ^ 3 * (2 * Real.sqrt (16 ^ d) + 6 * Λ) * K * R ^ (-θ) * R ^ (1 - (d : ℝ))) := by
        rw [hP2, hQ1, hPd]
        field_simp
        ring
    _ ≤ Cc * (8 * CE + 48 * d * K * g1 + g2 * d ^ 3 * (2 * Real.sqrt (16 ^ d) + 6 * Λ) * K) *
        (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ)) := by
        have h1 : 0 ≤ Cc * (8 * CE) * R ^ (-θ) * R ^ (1 - (d : ℝ)) := by positivity
        have h2 : 0 ≤ Cc * (48 * d * K * g1) * R ^ (-δ) * R ^ (1 - (d : ℝ)) := by positivity
        have h3 : 0 ≤ Cc * (g2 * d ^ 3 * (2 * Real.sqrt (16 ^ d) + 6 * Λ) * K) * R ^ (-δ) *
          R ^ (1 - (d : ℝ)) := by positivity
        nlinarith [h1, h2, h3]

/-- **L4: (8.75) for large radii, per realization** (`d ⩾ 2`; AKM.txt 21428–21432 in elliptic
form). The constant `C` depends on `d, Λ, Λ', α, θ, K, C_E` only. Let `R = |x − y| > 0`,
`X ⩽ R/2`, `0 < r ⩽ R/2`; the correctors and flux correctors of `D` satisfy (3.94) and (6.13) at `y`
above `X` (exponent `θ ∈ [0, 1]`, constant `K ⩾ 0`), the correctors are measurable; `u` has the
weak gradient `g ∈ L²` on `B_{11R/16}(x)` with `∇·(a g) = 0` there and
`|u − Ḡ(· − y)| ⩽ C_E R^{−δ} R^{2−d}` a.e. there. Then, with `∇F` the gradient of the two-scale
expansion (8.73), `g − ∇F ∈ L²(B_r(x))` and
`‖g − ∇F‖_{L̲²(B_r(x))} ⩽ C (R/r)^{d/2} (R^{−δ} + R^{−θ}) R^{1−d}`. -/
theorem vectorRms_grad_sub_ellipticTwoScale_large_le_of_two_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Λ' α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {θ K CE δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hK : 0 ≤ K) (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (D : CorrectorData a A) (x y : Vec d) (R X r : ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d),
      R = euclideanNorm (x - y) → 0 < R → X ≤ R / 2 → 0 < r → r ≤ R / 2 →
      CorrectorOscillationAbove D.φ y X θ K → FluxCorrectorL2Above D.S y X θ K →
      (∀ k, Measurable (D.φ (unitVector k))) →
      HasWeakGradient (ball x (11 * R / 16)) u g →
      HasWeakDivergence (ball x (11 * R / 16)) (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ i, MemLp (fun w => g w i) 2 (volume.restrict (ball x (11 * R / 16)))) →
      AEStronglyMeasurable u (volume.restrict (ball x (11 * R / 16))) →
      (∀ᵐ w ∂(volume.restrict (ball x (11 * R / 16))),
        |u w - homogenizedEllipticGreen A (w - y)| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      MemLp (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r)
            (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) ≤
          C * Real.sqrt ((R / r) ^ d) * (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨C₁, hC₁, hsmall⟩ :=
    vectorRms_grad_sub_frozen_smallBall_le_of_two_le hd hΛ hα hθ0 hK hCE
    (δ := δ)
  obtain ⟨g1, g2, -, hg2, hbnd⟩ := greenBar_bounds_c821m hd hα
  have hd0 : 0 < d := by omega
  have hCW0 : 0 ≤ 4 + 9 * (1 + correctorHeatAverageConst d) := by
    have := correctorHeatAverageConst_nonneg (d := d)
    linarith
  have hCd0 : 0 ≤ (d : ℝ) * (d * ((4 + 9 * (1 + correctorHeatAverageConst d)) * K * g2)) := by
    positivity
  refine ⟨Real.sqrt ((16 * d + 1) ^ d) * C₁ +
      (d : ℝ) * (d * ((4 + 9 * (1 + correctorHeatAverageConst d)) * K * g2)), by positivity,
    fun a A hsymm hA D x y R X r u g hRxy hR hXR hr hrR hosc hflux hφmeas hug hdiv hgL hum hE =>
      ?_⟩
  set m : Fin d → ℝ := fun k => ⨍ w in ball y R, D.φ (unitVector k) w with hm
  have hxy : euclideanNorm (x - y) = R := hRxy.symm
  have hgeo : ∀ w ∈ ball x r, R / 2 ≤ euclideanNorm (w - y) ∧
      euclideanNorm (w - y) ≤ 3 * R / 2 ∧ w ∈ ball x (11 * R / 16) := by
    intro w hw
    have hwx : euclideanNorm (w - x) < r := hw
    have h2 := norm_sub_le_c821m x w y
    have h3 := norm_sub_le_c821m w x y
    rw [norm_sub_comm_c821m x w] at h2
    exact ⟨by linarith, by linarith, show euclideanNorm (w - x) < 11 * R / 16 by linarith⟩
  have hBx : ball x r ⊆ ball x (11 * R / 16) := fun w hw => (hgeo w hw).2.2
  have hfin := isFiniteMeasure_ball_c821m x r
  have hE0 : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR.le _
  have hQ0 : 0 ≤ R ^ (-θ) := Real.rpow_nonneg hR.le _
  have hP0 : 0 ≤ R ^ (1 - (d : ℝ)) := Real.rpow_nonneg hR.le _
  -- the frozen expansion on `B_r(x)`, by the cover
  have hG := vectorRms_ball_le_of_small_balls hd0 hr hrR
    (mul_nonneg (mul_nonneg hC₁ (add_nonneg hE0 hQ0)) hP0)
    (G := fun w => g w - frozenGreenGrad D m y w)
    (fun z hz => hsmall a A hsymm hA D x y R X u g hRxy hR (by linarith) hosc hflux hug hdiv hgL
      hum hE z hz)
  have hb1 : ∀ᵐ w ∂(volume.restrict (ball x r)), ∀ k,
      |coordinateDerivative k (homogenizedEllipticGreen A) (w - y)| ≤
        g1 * R ^ (1 - (d : ℝ)) :=
    (ae_restrict_iff' (measurableSet_ball _ _)).2 (Eventually.of_forall fun w hw =>
      (hbnd A hsymm hA R (w - y) hR (by linarith [(hgeo w hw).1])).1)
  have hb2 : ∀ᵐ w ∂(volume.restrict (ball x r)), ∀ i k,
      |coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y)| ≤
        g2 * R ^ (-(d : ℝ)) :=
    (ae_restrict_iff' (measurableSet_ball _ _)).2 (Eventually.of_forall fun w hw =>
      (hbnd A hsymm hA R (w - y) hR (by linarith [(hgeo w hw).1])).2)
  have hFG := memLp_frozenGreenGrad_c821m D m y
    (fun k => (memLp_ball_of_isH1Loc_c821m
      (D.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)) x r).1)
    (fun k => (memLp_ball_of_isH1Loc_c821m
      (D.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)) x r).2)
    hb1 hb2
  have hGm : MemLp (fun w => g w - frozenGreenGrad D m y w) 2 (volume.restrict (ball x r)) :=
    memLp_pi_iff.2 fun i => ((hgL i).mono_measure (Measure.restrict_mono hBx le_rfl)).sub (hFG i)
  -- the frozen scale against the scale `|· − y|²`
  have hdiff : ∀ w, frozenGreenGrad D m y w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y =
      ∑ k, (heatKernelConvolution (euclideanSq (w - y)) (D.φ (unitVector k)) y - m k) •
        gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y) := by
    intro w
    simp only [frozenGreenGrad, regLFrozenGrad, ellipticGreenTwoScaleExpansionGrad]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sub_smul]
    abel
  have hHm : AEStronglyMeasurable
      (fun w => frozenGreenGrad D m y w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y)
      (volume.restrict (ball x r)) := by
    rw [funext hdiff]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (((measurable_heatKernelConvolution_euclideanSq (hφmeas k) y).sub_const
        _).aestronglyMeasurable).smul (Measurable.of_eval fun i =>
          measurable_coordDeriv_sub_c821m _ y i).aestronglyMeasurable
  have hHb : ∀ᵐ w ∂(volume.restrict (ball x r)),
      euclideanNorm (frozenGreenGrad D m y w -
        ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) ≤
      d * ((4 + 9 * (1 + correctorHeatAverageConst d)) * K * R ^ (1 - θ) *
        (d * (g2 * R ^ (-(d : ℝ))))) := by
    refine (ae_restrict_iff' (measurableSet_ball x r)).2 (Eventually.of_forall fun w hw => ?_)
    obtain ⟨hw1, hw2, -⟩ := hgeo w hw
    have hwpos : 0 < euclideanNorm (w - y) := by linarith
    have hb2w := (hbnd A hsymm hA R (w - y) hR (by linarith)).2
    rw [hdiff w]
    refine (norm_sum_le_c821m _ _).trans ?_
    calc ∑ k, euclideanNorm ((heatKernelConvolution (euclideanSq (w - y)) (D.φ (unitVector k)) y -
          m k) • gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y))
        ≤ ∑ _k : Fin d, (4 + 9 * (1 + correctorHeatAverageConst d)) * K * R ^ (1 - θ) *
          (d * (g2 * R ^ (-(d : ℝ)))) := Finset.sum_le_sum fun k _ => by
          rw [euclideanNorm_smul_abs]
          refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
          · rw [abs_sub_comm]
            have h := abs_setAverage_sub_heatKernelConvolution_le hθ0 hθ1 hosc hR hXR k
              (s := euclideanSq (w - y)) (Real.sqrt_pos.1 hwpos) hw1 hw2
            rw [abs_of_nonneg hK] at h
            exact h
          · refine (norm_le_sum_abs_c821m _).trans ?_
            calc ∑ i, |gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (w - y) i|
                ≤ ∑ _i : Fin d, g2 * R ^ (-(d : ℝ)) := Finset.sum_le_sum fun i _ => hb2w i k
              _ = d * (g2 * R ^ (-(d : ℝ))) := by simp
      _ = _ := by simp
  obtain ⟨hHmem, hHle⟩ := vectorRms_le_scalarRms_of_ae_le hHm (memLp_const _) hHb
  have hRθ : 0 ≤ R ^ (1 - θ) := Real.rpow_nonneg hR.le _
  rw [scalarRms_const_c821m x hr, abs_of_nonneg (by positivity)] at hHle
  -- the sum
  have hsplit : (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) =
      fun w => (g w - frozenGreenGrad D m y w) +
        (frozenGreenGrad D m y w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) :=
    funext fun w => by abel
  rw [hsplit]
  refine ⟨hGm.add hHmem, ?_⟩
  refine (vectorRms_add_le (volume_ball_pos x hr).ne' (volume_ball_lt_top x r).ne hGm
    hHmem).trans ?_
  have hQ1 : R ^ (1 - θ) = R * R ^ (-θ) := by
    rw [show 1 - θ = 1 + -θ by ring, Real.rpow_add hR, Real.rpow_one]
  have hPd : R ^ (-(d : ℝ)) = R⁻¹ * R ^ (1 - (d : ℝ)) := by
    rw [show -(d : ℝ) = -1 + (1 - d) by ring, Real.rpow_add hR, Real.rpow_neg_one]
  have hDb : (d : ℝ) * ((4 + 9 * (1 + correctorHeatAverageConst d)) * K * R ^ (1 - θ) *
      (d * (g2 * R ^ (-(d : ℝ))))) =
      (d : ℝ) * (d * ((4 + 9 * (1 + correctorHeatAverageConst d)) * K * g2)) * R ^ (-θ) *
        R ^ (1 - (d : ℝ)) := by
    rw [hQ1, hPd]
    field_simp
  have hsq1 : 1 ≤ Real.sqrt ((R / r) ^ d) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ (by rw [le_div_iff₀ hr]; linarith)
  have hQle : R ^ (-θ) ≤ Real.sqrt ((R / r) ^ d) * (R ^ (-δ) + R ^ (-θ)) :=
    (le_add_of_nonneg_left hE0).trans (le_mul_of_one_le_left (add_nonneg hE0 hQ0) hsq1)
  have hfin2 := mul_le_mul_of_nonneg_left hQle (mul_nonneg hCd0 hP0)
  have hN0 : 0 ≤ Real.sqrt ((16 * d + 1 : ℝ) ^ d) := Real.sqrt_nonneg _
  calc vectorRms volume (ball x r) (fun w => g w - frozenGreenGrad D m y w) +
        vectorRms volume (ball x r)
          (fun w => frozenGreenGrad D m y w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y)
      ≤ Real.sqrt ((16 * d + 1) ^ d) * Real.sqrt ((R / r) ^ d) *
          (C₁ * (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ))) +
        (d : ℝ) * (d * ((4 + 9 * (1 + correctorHeatAverageConst d)) * K * g2)) * R ^ (-θ) *
          R ^ (1 - (d : ℝ)) := add_le_add hG (hHle.trans_eq hDb)
    _ ≤ _ := by nlinarith [hfin2]

/-! ## The statements for `d > 2` -/

/-- The case `d > 2` of `vectorRms_grad_sub_frozen_ball_le_of_two_le`. -/
theorem vectorRms_grad_sub_frozen_ball_le (hd : 2 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      ∀ {Λ' : ℝ}, HomogenizedMatrixBounds A Λ' → ∀ (D : CorrectorData a A) (m : Fin d → ℝ)
      (c : Fin d → Mat d), (∀ k i j, c k j i = -c k i j) →
      ∀ (y z : Vec d) (s : ℝ), 0 < s → 4 * s ≤ euclideanNorm (z - y) →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), HasWeakGradient (ball z (2 * s)) u g →
      HasWeakDivergence (ball z (2 * s)) (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      MemLp (fun w => u w - frozenGreenExpansion D m y w) 2
        (volume.restrict (ball z (2 * s))) →
      (∀ i, MemLp (fun w => g w i - frozenGreenGrad D m y w i) 2
        (volume.restrict (ball z (2 * s)))) →
      (∀ i, MemLp (fun w => frozenGreenFlux D m c y w i) 2
        (volume.restrict (ball z (2 * s)))) →
      ∀ V : ℝ, 0 ≤ V → (∀ᵐ w ∂(volume.restrict (ball z (2 * s))),
        |u w - frozenGreenExpansion D m y w| ≤ V) →
      vectorRms volume (ball z s) (fun w => g w - frozenGreenGrad D m y w) ≤
        C * ((2 * s)⁻¹ * V + vectorRms volume (ball z (2 * s)) (frozenGreenFlux D m c y)) :=
  vectorRms_grad_sub_frozen_ball_le_of_two_le hd.le hΛ

/-- The case `d > 2` of `vectorRms_grad_sub_frozen_smallBall_le_of_two_le`. -/
theorem vectorRms_grad_sub_frozen_smallBall_le (hd : 2 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {Λ' α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {θ K CE δ : ℝ} (hθ0 : 0 ≤ θ) (hK : 0 ≤ K) (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (D : CorrectorData a A) (x y : Vec d) (R X : ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d),
      R = euclideanNorm (x - y) → 0 < R → X ≤ R →
      CorrectorOscillationAbove D.φ y X θ K → FluxCorrectorL2Above D.S y X θ K →
      HasWeakGradient (ball x (11 * R / 16)) u g →
      HasWeakDivergence (ball x (11 * R / 16)) (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ i, MemLp (fun w => g w i) 2 (volume.restrict (ball x (11 * R / 16)))) →
      AEStronglyMeasurable u (volume.restrict (ball x (11 * R / 16))) →
      (∀ᵐ w ∂(volume.restrict (ball x (11 * R / 16))),
        |u w - homogenizedEllipticGreen A (w - y)| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      ∀ z : Vec d, euclideanNorm (z - x) < 9 * R / 16 →
        (∀ i, MemLp (fun w => (g w - frozenGreenGrad D
            (fun k => ⨍ w in ball y R, D.φ (unitVector k) w) y w) i) 2
          (volume.restrict (ball z (R / 16)))) ∧
        vectorRms volume (ball z (R / 16)) (fun w => g w - frozenGreenGrad D
            (fun k => ⨍ w in ball y R, D.φ (unitVector k) w) y w) ≤
          C * (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ)) :=
  vectorRms_grad_sub_frozen_smallBall_le_of_two_le hd.le hΛ hα hθ0 hK hCE

/-- The case `d > 2` of `vectorRms_grad_sub_ellipticTwoScale_large_le_of_two_le`. -/
theorem vectorRms_grad_sub_ellipticTwoScale_large_le (hd : 2 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Λ' α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {θ K CE δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hK : 0 ≤ K) (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (D : CorrectorData a A) (x y : Vec d) (R X r : ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d),
      R = euclideanNorm (x - y) → 0 < R → X ≤ R / 2 → 0 < r → r ≤ R / 2 →
      CorrectorOscillationAbove D.φ y X θ K → FluxCorrectorL2Above D.S y X θ K →
      (∀ k, Measurable (D.φ (unitVector k))) →
      HasWeakGradient (ball x (11 * R / 16)) u g →
      HasWeakDivergence (ball x (11 * R / 16)) (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ i, MemLp (fun w => g w i) 2 (volume.restrict (ball x (11 * R / 16)))) →
      AEStronglyMeasurable u (volume.restrict (ball x (11 * R / 16))) →
      (∀ᵐ w ∂(volume.restrict (ball x (11 * R / 16))),
        |u w - homogenizedEllipticGreen A (w - y)| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      MemLp (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r)
            (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) ≤
          C * Real.sqrt ((R / r) ^ d) * (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ)) :=
  vectorRms_grad_sub_ellipticTwoScale_large_le_of_two_le hd.le hΛ hα hθ0 hθ1 hK hCE

end QSH
