import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem816Mixed
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeTime
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeMixedDiv

/-!
# Theorem 8.16 for the elliptic Green function `G = ellipticGreenOf P`, `d ≥ 3`

`theorem_8_16` takes the elliptic Green function through its gradients `DG`, `DDG` and their
clauses (weak gradient, weak divergence, `L²` off the pole, joint measurability). For `d ≥ 3` the
bridges of plan task M10 supply them for `G = ∫_0^∞ P dt` (`ellipticGreenOf`, (8.49)) with
`DG = ∫_0^∞ ∇ₓP dt` (`greenGradOf`) and `DDG = ∫_0^∞ ∇_y∇ₓP dt` (`greenMixedOf`), AKM 20070:

* the `DG` clause: `greenGradOf_theorem_8_16_clause` (from (8.47) and (E.8));
* the `DDG` clause: `greenMixedOf_clause`;
* joint measurability: `aestronglyMeasurable_greenGradOf_joint`,
  `aestronglyMeasurable_greenMixedOf_of_joint`.

Open inputs, kept as named hypotheses (properties of the Green function of Proposition E.1 that
are not yet derived on this base):
* `GreenGradJointMeasurable DxP`, `GreenMixedJointMeasurable DDP`: joint measurability of the
  derivatives of `P` in `(x, y, t)`, by the construction of Proposition E.1;
* `MixedTimeSq DxP DDP x` and `MixedTimeWeighted DxP x` for a.e. `x`: the space-time bounds of
  `∂_{x_i}P(·, x, ·)` and `∇_y∂_{x_i}P(·, x, ·)` on annuli around `x` (q30m10b, Q2: they need the
  identification `∇ₓP(t, x, y) = ∇_yP(t, y, x)` and a Caccioppoli step, not on this base);
* (E.8) (`GreenGradientEnergyBound`) at some exponent `α₂ > 0`.

`d = 2` is not covered: (8.50) is a renormalised limit and the time integral of `∇ₓP` is not
shown to converge (route question, report q30m10d).
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- **Theorem 8.16 for `G = ellipticGreenOf P`, `d ≥ 3`**, (8.55)-(8.57) with `DG = greenGradOf DxP`
and `DDG = greenMixedOf DDP`: `theorem_8_16` with its `DG`/`DDG` clauses and joint measurability
discharged by the M10 bridges. The constant is that of `theorem_8_16`. Open inputs (named
hypotheses, see the module docstring): the joint measurability of `∇ₓP` and `∇_y∇ₓP`,
`MixedTimeSq`, `MixedTimeWeighted` and (E.8). -/
theorem theorem_8_16_ellipticGreenOf (d : ℕ) (Λ α₁ K γ KH CL : ℝ) (hd : 2 < d) (hΛ : 1 ≤ Λ)
    (hα₁ : 0 < α₁) (hK : 0 < K) (hγ : 0 < γ) (hKH : 0 < KH) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d)
      (X : Vec d → ℝ) (α₂ K₂ : ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → NashHolderOscillation P γ KH →
      GreenGradientEnergyBound DxP DyP α₂ K₂ → 0 ≤ K₂ → 0 < α₂ →
      GreenGradJointMeasurable DxP → GreenMixedJointMeasurable DDP →
      (∀ᵐ x, MixedTimeSq DxP DDP x) → (∀ᵐ x, MixedTimeWeighted DxP x) →
      (∀ x, 1 ≤ X x) → LipschitzEstimateAbove a X CL →
      (∀ x y : Vec d, X x < euclideanNorm (x - y) / 2 →
        ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun x' => greenGradOf DxP x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (greenGradOf DxP x' y)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
      (∀ x y : Vec d, X y < euclideanNorm (y - x) / 2 →
        ∀ r : ℝ, X y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
          MemLp (fun y' => greenGradOf DxP y' x) 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (greenGradOf DxP y' x)) ≤
            ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) ∧
      ∀ x y : Vec d, max (X x) (X y) < euclideanNorm (x - y) / 4 →
        ∀ r r' : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
          X y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
          MemLp (fun q : Vec d × Vec d => fun i j => greenMixedOf DDP q.1 q.2 i j) 2
            (volume.restrict (ball x r ×ˢ ball y r')) ∧
          setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
              (fun q => matFrobeniusNorm (greenMixedOf DDP q.1 q.2)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ))) := by
  obtain ⟨C, hC, h⟩ := theorem_8_16 d Λ α₁ K γ KH CL (by omega) hΛ hα₁ hK hγ hKH hCL
  refine ⟨C, hC, fun a P DxP DyP DDP X α₂ K₂ hP hR hNA hH hE8 hK₂ hα₂ hJ hJM hT hW hX1 hL => ?_⟩
  exact h a P DxP DyP DDP (greenGradOf DxP) (greenMixedOf DDP) X hP hR hNA hH
    (greenGradOf_theorem_8_16_clause hd hP hR hNA hK.le hα₁ hE8 hK₂ hα₂)
    (greenMixedOf_clause (by omega) hR (fun _ _ _ => rfl) hT hW)
    (aestronglyMeasurable_greenGradOf_joint hJ) (aestronglyMeasurable_greenMixedOf_of_joint hJM)
    hX1 hL

end QSH
