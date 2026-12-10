import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821RegimeLBall
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821StepThree
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius

/-!
# Corollary 8.21, (8.75) for large radii (regime L, item L4)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, the last step of Step 3 in the proof of Theorem 8.20 in elliptic form (AKM.txt
21428–21432: "For `r ∈ [X ∨ t^{1/2−δ(d−σ)/2}, ½√t]` … follows from the Caccioppoli inequality, (8.70)
and Lemma 8.24"), as used for (8.75) (AKM.txt 21443–21445). Filled gap: the details, deterministic,
for a fixed coefficient field and `d > 2`.

With `R = |x − y|`, constants `m_k` and skew matrices `c_k`, the frozen expansion
`F̃ = Ḡ(· − y) + ∑_k (φ_k − m_k) ∂_kḠ(· − y)` has the weak gradient `regLFrozenGrad` and
`∇·(a∇F̃ + 𝐅) = 0` on `B_{|z−y|/2}(z)` for every centre `z ≠ y`, `𝐅 = regLFrozenFlux`
(`regL_frozenExpansion_ball_correctorData`, the elliptic Lemma 8.24, items L1-L2). With the equation
of `G(·, y)` (`greenGradient_equation_of_nashAronson`), `v = G(·, y) − F̃` solves
`−∇·(a∇v) = ∇·𝐅` there, and the Caccioppoli inequality with a right side
(`vectorRms_le_caccioppoli_of_flux`, item L3) bounds `∇v` on `B_s(z)` by `s⁻¹ sup|v| + ‖𝐅‖`.

* `vectorRms_grad_sub_frozen_ball_le`: that bound on one ball `B_s(z)` with `4s ⩽ |z − y|`;
* `vectorRms_ball_le_of_small_balls`: from balls `B_{R/16}(z)`, `|z − x| < 9R/16`, to `B_r(x)`,
  `r ⩽ R/2`: the balls of the lattice cover of `B_{R/2}(x)` that meet `B_r(x)` (their outer balls
  `B_{R/8}(z)` stay at distance `⩾ 5R/16` from `y`; audit ra170 N1), and monotonicity for `r < R/16`.
-/

open MeasureTheory Set Filter
open QSH.Lemma415Iteration

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The frozen expansion `F̃(z) = Ḡ(z − y) + ∑_k (φ_k(z) − m_k) ∂_kḠ(z − y)` of a `CorrectorData`. -/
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

/-- **Caccioppoli for `G(·, y) − F̃` on one ball** (`d > 2`): there is `C(d, Λ)` such that, if
`4s ⩽ |z − y|`, `u` has the weak gradient `g` on `B_{2s}(z)` with `∇·(a g) = 0` there,
`|u − F̃| ⩽ V` a.e. on `B_{2s}(z)` and `u − F̃`, `g − ∇F̃`, `𝐅` are in `L²(B_{2s}(z))`, then
`‖g − ∇F̃‖_{L̲²(B_s(z))} ⩽ C ((2s)⁻¹ V + ‖𝐅‖_{L̲²(B_{2s}(z))})`. From the elliptic Lemma 8.24 at
the centre `z` (`regL_frozenExpansion_ball_correctorData`, valid on `B_{|z−y|/2}(z) ⊇ B_{2s}(z)`) and
`vectorRms_le_caccioppoli_of_flux` with `k = 0`. -/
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
        C * ((2 * s)⁻¹ * V + vectorRms volume (ball z (2 * s)) (frozenGreenFlux D m c y)) := by
  obtain ⟨C, hC, hcac⟩ := vectorRms_le_caccioppoli_of_flux (d := d) hΛ
  refine ⟨C, hC, fun a A hsymm Λ' hA D m c hc y z s hs hzy u g hug hdiv hv hgv hF V hV hVb => ?_⟩
  have hR : 0 < euclideanNorm (z - y) := by linarith
  have hsub : ball z (2 * s) ⊆ ball z (euclideanNorm (z - y) / 2) :=
    ball_subset_ball_c821l (by linarith)
  obtain ⟨hFg, hFd⟩ := regL_frozenExpansion_ball_correctorData hd hsymm hA D m c hc (x := z)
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

end QSH
