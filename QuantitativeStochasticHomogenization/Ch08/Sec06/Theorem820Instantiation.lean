import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse

/-!
# Theorem 8.20: (8.70) above the random scale, for one realization

Armstrong–Kuusi–Mourrat, Section 8.6, proof of Theorem 8.20 (AKM.txt 21119-21153, 21262-21265).
The deterministic form of (8.70) (`theorem_8_20_pointwise_of_scale`, Steps 1-2) holds above a
scale `X` with `X² ⩽ t^{1-κ}`, `κ = θ/(2(d + 2))` (`theorem820SplitExponent`). This file gives the
input `Theorem820PointwiseAbove` of `theorem_8_20_of_inputs` for one realization `a`, with the
lattice family `Yl`:

* `X = latticeSupScale (Yl a)` (Remark 8.14) is the scale of the hypotheses (3.94), (3.85), (6.8)
  at every `y` and of (8.52) (`GreenGradientDecayAbove`, with `Xf = X`, 1-Lipschitz);
* `√t ⩾ Y_σ(y) = X(y)^p` gives `X(y)² ⩽ t^{1/p} ⩽ t^{1-κ}` when `p(1 - κ) ⩾ 1` (Step 1 of the
  print with `s = t^{1-κ}`; erratum 8.20-s, fix (a): `p = 1/(1 - κ)`, `exists_theorem820Power`);
* the rate `t^{-κ/(2(d + 2))}` of `theorem_8_20_pointwise_of_scale` is at most `t^{-δ(d - σ)}` for
  `t ⩾ 1` when `δ(d - σ) ⩽ κ/(2(d + 2))`;
* the potentials of `S` are those of a `CorrectorData` (`cd.φ`), continuous for this realization.

Filled gap: the heat average `(φ_{e_k} ∗ Φ(t, ·))(y)` of `Theorem820PointwiseAbove` is asked for
every `t > 0`, also below the scale. For `t ⩽ s`, `Φ(t, w) ⩽ (t/s)^{-d/2} Φ(s, w)`, so it exists
at `t` when it exists at `s = X(y)²` (`hasHeatAverage_of_le`), where (3.94) gives it
(`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`).

Lemmas 8.22 and 8.25 are hypotheses (`lemma_8_22_statement`, `lemma_8_25_statement`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `Φ(t, w) ⩽ (t/s)^{-d/2} Φ(s, w)` for `0 < t ⩽ s`. -/
theorem euclideanHeatKernel_le_rpow_mul_of_le {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (w : Vec d) :
    euclideanHeatKernel t w ≤ (t / s) ^ (-(d : ℝ) / 2) * euclideanHeatKernel s w := by
  have hs : 0 < s := ht.trans_le hts
  rw [euclideanHeatKernel_eq_mul_gaussianDecay ht, euclideanHeatKernel_eq_mul_gaussianDecay hs]
  unfold gaussianDecay
  have hS : 0 ≤ euclideanSq w := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have he : Real.exp (-(1 * euclideanSq w) / (4 * t)) ≤
      Real.exp (-(1 * euclideanSq w) / (4 * s)) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff, one_mul]
    exact div_le_div_of_nonneg_left hS (by linarith) (by linarith)
  have ht' : t ^ (-(d : ℝ) / 2) = (t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow (div_pos ht hs).le hs.le, div_mul_cancel₀ t hs.ne']
  rw [ht']
  have h0 : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have h1 : 0 ≤ (t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (div_pos ht hs).le _) (Real.rpow_nonneg hs.le _)
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 * euclideanSq w) / (4 * t)))
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 * euclideanSq w) / (4 * s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h1) h0
    _ = _ := by ring

/-- **The heat average at smaller times** (filled gap): if `(f ∗ Φ(s, ·))(y)` exists, so does
`(f ∗ Φ(t, ·))(y)` for `0 < t ⩽ s`. -/
theorem hasHeatAverage_of_le {f : Vec d → ℝ} {y : Vec d} {t s : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hf : AEStronglyMeasurable f volume) (h : HasHeatAverage f s y) : HasHeatAverage f t y := by
  have hs : 0 < s := ht.trans_le hts
  unfold HasHeatAverage at h ⊢
  have hΦc : Continuous fun x : Vec d => euclideanHeatKernel t (x - y) := by
    unfold euclideanHeatKernel euclideanSq dot
    fun_prop
  refine Integrable.mono' (h.norm.const_mul ((t / s) ^ (-(d : ℝ) / 2)))
    (hf.mul hΦc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (euclideanHeatKernel_nonneg ht.le _),
    Real.norm_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
  calc ‖f x‖ * euclideanHeatKernel t (x - y)
      ≤ ‖f x‖ * ((t / s) ^ (-(d : ℝ) / 2) * euclideanHeatKernel s (x - y)) :=
        mul_le_mul_of_nonneg_left (euclideanHeatKernel_le_rpow_mul_of_le ht hts _) (norm_nonneg _)
    _ = (t / s) ^ (-(d : ℝ) / 2) * (‖f x‖ * euclideanHeatKernel s (x - y)) := by ring

/-- **The power of the scale** (erratum 8.20-s, fix (a)): for `κ ∈ (0, (d - σ)/(2d)]`, the power
`p = 1/(1 - κ)` satisfies `1 < p`, `pσ ⩽ (σ + d)/2` (the conditions of `Theorem820Inputs`) and
`p(1 - κ) ⩾ 1` (the condition of `theorem820PointwiseAbove_of_scale`). -/
theorem exists_theorem820Power {σ κ : ℝ} (hσ : 0 < σ) (hσd : σ < d) (hκ0 : 0 < κ)
    (hκ : κ ≤ ((d : ℝ) - σ) / (2 * d)) :
    ∃ p : ℝ, 1 < p ∧ p * σ ≤ (σ + d) / 2 ∧ 1 ≤ p * (1 - κ) := by
  have hd0 : (0 : ℝ) < d := hσ.trans hσd
  have h1 : κ * (2 * d) ≤ d - σ := (le_div_iff₀ (by positivity)).1 hκ
  have hκ1 : κ < 1 := by nlinarith
  have hpos : 0 < 1 - κ := by linarith
  refine ⟨1 / (1 - κ), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (show σ + d ≤ 2 * d by linarith) hκ0.le]
  · rw [div_mul_cancel₀ (1 : ℝ) hpos.ne']

/-- **(8.70) above `Y_σ = X^p` for one realization** (Theorem 8.20, Steps 1-2, with the lattice
scale `X = latticeSupScale (Yl a)` of Remark 8.14). The hypotheses on the realization `a` are
those of `theorem_8_20_pointwise_of_scale` with `X(y)` at every `y`: (3.94), (3.85), (6.8) at `y`
above `X(y)`, (8.52) above `X`, (E.8), the Green function properties and continuous correctors.
`X ⩾ 1` comes from `Yl ⩾ 1` and the finiteness of the supremum (Remark 8.14, almost surely).
The exponents: `p(1 - κ) ⩾ 1` (erratum 8.20-s) and `δ(d - σ) ⩽ κ/(2(d + 2))`, `κ = θ/(2(d + 2))`. -/
theorem theorem820PointwiseAbove_of_scale (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (d : ℕ) (Λ : ℝ) (hd : 2 ≤ d) (θ : ℝ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (α : ℝ) (hα : 0 < α) (hαΛ : α < Λ⁻¹) (CA CG CE : ℝ → ℝ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p δ σ : ℝ), 1 ≤ p * (1 - theorem820SplitExponent d θ) →
      δ * ((d : ℝ) - σ) ≤ theorem820SplitExponent d θ / (2 * ((d : ℝ) + 2)) →
      ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
        (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
        (Yl : CoefficientField d Λ → LatticeIndex d → ℝ) (a : CoefficientField d Λ),
      (homogenizedMatrix Pr).transpose = homogenizedMatrix Pr →
      HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ →
      ∀ cd : CorrectorData a (homogenizedMatrix Pr),
      (∀ k : Fin d, cd.φ (unitVector k) = (S.corrector (unitVector k)).potential a) →
      (∀ k : Fin d, Continuous (cd.φ (unitVector k))) →
      IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => Pg a t w x) (fun w => DPg a t w x)) →
      HasGreenSemigroupProperty (Pg a) → IsNashAronsonBounded Λ (Pg a) CA →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound (DPg a) (DyPg a) α' (CE α')) →
      (∀ z, 1 ≤ Yl a z) →
      BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      GreenGradientDecayAbove Λ (DPg a) (latticeSupScale (Yl a)) CG →
      (∀ y, CorrectorOscillationAbove cd.φ y (latticeSupScale (Yl a) y) θ K ∧
        CorrectorL2Above cd.φ y (latticeSupScale (Yl a) y) θ K ∧
        FluxCorrectorL2Above cd.S y (latticeSupScale (Yl a) y) θ K) →
      Theorem820PointwiseAbove S Pg (theorem820Scale p Yl) δ σ C α a := by
  obtain ⟨C, hC, hmain⟩ := theorem_8_20_pointwise_of_scale h822 h825 d Λ hd θ hθ hθ1 α hα hαΛ
    CA CG CE K
  refine ⟨C, hC, ?_⟩
  intro p δ σ hp hδ Pr S Pg DPg DyPg Yl a hsymm hbd cd hcd hφc hP hgrad hsemi hNA hGE hY1 hbdd
    hGD hcorr
  set X := latticeSupScale (Yl a) with hXdef
  set κ := theorem820SplitExponent d θ with hκ
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ1 : κ < 1 := by
    rw [hκ, theorem820SplitExponent, div_lt_one (by linarith)]
    linarith
  have hp0 : 0 < p := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hX1 : ∀ y, 1 ≤ X y := one_le_latticeSupScale hd1 hbdd hY1
  have hXlip : ∀ z w : Vec d, X z ≤ X w + euclideanNorm (z - w) := fun z w => by
    have h := abs_latticeSupScale_sub_le (Yl a) z w
    linarith [le_abs_self (X z - X w)]
  intro x y t ht
  obtain ⟨hosc, hL2, hflux⟩ := hcorr y
  have hy := hmain a (homogenizedMatrix Pr) hsymm hbd cd (Pg a) (DPg a) (DyPg a) hP hgrad hsemi
    hNA hGE X hXlip hGD hφc y (X y) (hX1 y) (by linarith [hX1 y]) le_rfl hosc hL2 hflux
  refine ⟨fun k => ?_, fun hYt => ?_⟩
  · -- the heat average at every time
    have hk : HasHeatAverage (cd.φ (unitVector k)) t y := by
      rcases le_total (X y ^ 2) t with h | h
      · have hs : X y ≤ Real.sqrt t := (le_abs_self _).trans (Real.abs_le_sqrt h)
        exact (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ.le hosc ht hs k).1
      · have hs0 : 0 < X y ^ 2 := by nlinarith [hX1 y]
        have hXs : X y ≤ Real.sqrt (X y ^ 2) := by rw [Real.sqrt_sq (by linarith [hX1 y])]
        exact hasHeatAverage_of_le ht h (aestronglyMeasurable_of_correctorOscillationAbove hosc k)
          (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ.le hosc hs0 hXs k).1
    rw [hcd k] at hk
    exact hk
  · -- `√t ⩾ X(y)^p` gives `X(y)² ⩽ t^{1-κ}` and `t ⩾ 1`
    change X y ^ p ≤ Real.sqrt t at hYt
    have hX0 : 0 ≤ X y := by linarith [hX1 y]
    have hXp1 : 1 ≤ X y ^ p := Real.one_le_rpow (hX1 y) hp0.le
    have ht1 : 1 ≤ t := by
      have h1 : 1 ≤ Real.sqrt t := hXp1.trans hYt
      have h2 := Real.sq_sqrt ht.le
      nlinarith
    have hpne : p ≠ 0 := hp0.ne'
    have hXp : X y ^ (2 : ℝ) ≤ t ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hX0 p) hYt (by positivity : (0 : ℝ) ≤ 2 / p)
      rw [← Real.rpow_mul hX0, show p * (2 / p) = 2 by field_simp, Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * (2 / p) = 1 / p by field_simp] at h1
      exact h1
    have h1p : 1 / p ≤ 1 - κ := by
      rw [div_le_iff₀ hp0]
      linarith
    have hXt : X y ^ 2 ≤ t ^ (1 - κ) := by
      rw [← Real.rpow_two]
      exact hXp.trans (Real.rpow_le_rpow_of_exponent_le ht1 h1p)
    have hb := (hy t ht hXt).2 x
    have hH : greenTwoScaleExpansion (homogenizedMatrix Pr) cd.φ t x y =
        greenTwoScaleExpansion (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a) t x
          y := by
      unfold greenTwoScaleExpansion
      simp only [hcd]
    rw [← hH]
    refine hb.trans ?_
    have hexp : t ^ (-(κ / (2 * ((d : ℝ) + 2)))) ≤ t ^ (-δ * ((d : ℝ) - σ)) := by
      apply Real.rpow_le_rpow_of_exponent_le ht1
      have : -δ * ((d : ℝ) - σ) = -(δ * ((d : ℝ) - σ)) := by ring
      rw [this]
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le)
      (gaussianDecay_nonneg ht _)

/-! ## The random layer: `theorem_8_20_statement` from Lemmas 8.22, 8.25 and the named inputs -/

/-- **The bounds above the lattice scale, for one realization**: with `X = latticeSupScale (Yl a)`
(Remark 8.14),
* the correctors of `S` at the unit slopes are those of a `CorrectorData` `cd` (built from `S` and
  its flux correctors, `Theorem820CorrectorScale.lean`), and at every `y`, above `X(y)`, (3.94)
  (Remark 3.19), (3.85) (Lemma 3.17) and (6.8) (Proposition 6.2) hold with exponent `θ` and
  constant `K`;
* (8.52) holds above `X` (`GreenGradientDecayAbove`, the scale of Theorem 8.15);
* (E.8) of Proposition E.1 holds (`GreenGradientEnergyBound`, constant `CE α'`). -/
def Theorem820ScaleAt {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (Yl : CoefficientField d Λ → LatticeIndex d → ℝ) (θ K : ℝ) (CG CE : ℝ → ℝ)
    (a : CoefficientField d Λ) : Prop :=
  (∃ cd : CorrectorData a (homogenizedMatrix Pr),
    (∀ k : Fin d, cd.φ (unitVector k) = (S.corrector (unitVector k)).potential a) ∧
    ∀ y, CorrectorOscillationAbove cd.φ y (latticeSupScale (Yl a) y) θ K ∧
      CorrectorL2Above cd.φ y (latticeSupScale (Yl a) y) θ K ∧
      FluxCorrectorL2Above cd.S y (latticeSupScale (Yl a) y) θ K) ∧
  GreenGradientDecayAbove Λ (DPg a) (latticeSupScale (Yl a)) CG ∧
  ∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound (DPg a) (DyPg a) α' (CE α')

/-- **Named input: the lattice family** (the minimal scales of Remark 3.19, Lemma 3.17,
Proposition 6.2 and Theorem 8.15 at the lattice points, AKM 19935-19960, and (E.8) of
Proposition E.1). For `d ⩾ 2`, `Λ > 1` there is `β ∈ (0, 1/d]` such that for `σ ∈ (0, d)` there
are `C₀, K` and, after the Nash–Aronson constants `CA`, constants `CG, CE`, such that for every law
and family `P_a` as in `theorem_8_20_statement` there is a lattice family `Yl ⩾ 1`,
`Yl(z) ≤ O_{((σ+d)/2+d)/2}(C₀)`, with `Theorem820ScaleAt` almost surely at the corrector exponent
`θ = β(d - σ)` (the print's `δ(d - σ)` read at the scale `X_{(σ+d)/2}`).

When this input was introduced, three of its parts were not consequences of the hypotheses of
`theorem_8_20_statement` in the library: (3.94) at every centre (Remark 3.19), (8.52) (Theorem
8.15 and the scale of Theorem 8.7) and (E.8) (Proposition E.1, the construction of `P`). (3.94)
and (8.52) are now proved (`theorem820NamedScaleInputs_of_green`,
`theorem820LipschitzScaleInput_holds`), and `theorem820ScaleInputs_of`
(`Theorem820ScaleInputsProved.lean`) reduces the whole input to `propositionE1_statement`. -/
def Theorem820ScaleInputs : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ β : ℝ, 0 < β ∧ β * d ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ C₀ K : ℝ, 0 < C₀ ∧ ∀ CA : ℝ → ℝ, ∃ CG CE : ℝ → ℝ,
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Yl : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Yl a z) ∧
    (∀ z, OsBound Pr (fun a => Yl a z) (((σ + d) / 2 + d) / 2) C₀) ∧
    ∀ᵐ a ∂Pr, Theorem820ScaleAt S DPg DyPg Yl (β * ((d : ℝ) - σ)) K CG CE a

/-- **Named input: (8.71) above the scale** (Theorem 8.20, Step 3, AKM 21266-21300, plan row G10,
which needs Theorem 8.12): for every realization with the bounds `Theorem820ScaleAt` above a
lattice family and with `Y_σ = X^p`, `p(1 - κ) ⩾ 1`, `δ(d - σ) ⩽ κ/(2(d + 2))`, the gradient bound
`Theorem820GradientAbove` holds, with a constant `Cg(α)` chosen before the law. -/
def Theorem820GradientInput : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ β : ℝ, 0 < β → β * d ≤ 1 → ∀ σ : ℝ, 0 < σ → σ < d →
  ∀ (K : ℝ) (CA CG CE : ℝ → ℝ), ∃ Cg : ℝ → ℝ, (∀ α, 0 < Cg α) ∧
  ∀ p δ : ℝ, 1 ≤ p * (1 - theorem820SplitExponent d (β * ((d : ℝ) - σ))) →
    δ * ((d : ℝ) - σ) ≤ theorem820SplitExponent d (β * ((d : ℝ) - σ)) / (2 * ((d : ℝ) + 2)) →
  ∀ (Pr : Measure (CoefficientField d Λ)) (S : HomogenizationData Pr)
    (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (Yl : CoefficientField d Λ → LatticeIndex d → ℝ) (α : ℝ) (a : CoefficientField d Λ),
    LawHypotheses Pr → 0 < α → α < Λ⁻¹ →
    (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
    IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a) →
    (∀ t : ℝ, 0 < t → ∀ x : Vec d,
      HasWeakGradient univ (fun w => Pg a t w x) (fun w => DPg a t w x)) →
    HasGreenSemigroupProperty (Pg a) → IsNashAronsonBounded Λ (Pg a) CA →
    (∀ z, 1 ≤ Yl a z) →
    BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
    Theorem820ScaleAt S DPg DyPg Yl (β * ((d : ℝ) - σ)) K CG CE a →
    Theorem820GradientAbove S DPg (theorem820Scale p Yl) δ σ (Cg α) α a

theorem Theorem820PointwiseAbove.mono {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {Y : Vec d → CoefficientField d Λ → ℝ} {δ σ c c' α : ℝ} {a : CoefficientField d Λ}
    (h : Theorem820PointwiseAbove S Pg Y δ σ c α a) (hc : c ≤ c') :
    Theorem820PointwiseAbove S Pg Y δ σ c' α a := by
  intro x y t ht
  obtain ⟨h1, h2⟩ := h x y t ht
  exact ⟨h1, fun hY => (h2 hY).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)) (gaussianDecay_nonneg ht _))⟩

theorem Theorem820GradientAbove.mono {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    {S : HomogenizationData Pr} {DPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Y : Vec d → CoefficientField d Λ → ℝ} {δ σ c c' α : ℝ} {a : CoefficientField d Λ}
    (h : Theorem820GradientAbove S DPg Y δ σ c α a) (hc : c ≤ c') :
    Theorem820GradientAbove S DPg Y δ σ c' α a := by
  intro x y t ht hY r hr1 hr2
  obtain ⟨h1, h2⟩ := h x y t ht hY r hr1 hr2
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg ht.le _))
    (gaussianDecay_nonneg ht _))⟩

/-- **Theorem 8.20 from Lemmas 8.22, 8.25 and the named inputs**: `Theorem820Inputs`, hence
`theorem_8_20_statement` (`theorem_8_20_of_inputs`). The constants: `δ = β/(4(d + 2)²)` before
`σ`; for `σ`, the corrector exponent `θ = β(d - σ) ⩽ 1`, `κ = θ/(2(d + 2)) ⩽ (d - σ)/(2d)` and the
power `p = 1/(1 - κ)` (`exists_theorem820Power`), so that `δ(d - σ) = κ/(2(d + 2))` (the print's
"after shrinking δ", AKM 21225); `C(α)` is the constant of `theorem820PointwiseAbove_of_scale` plus
the constant of the (8.71) input. Almost surely: the lattice supremum is finite (Remark 8.14), and
the correctors are continuous (a hypothesis of the statement). -/
theorem theorem820Inputs_of_lemmas (h822 : lemma_8_22_statement) (h825 : lemma_8_25_statement)
    (hS : Theorem820ScaleInputs) (hG : Theorem820GradientInput) : Theorem820Inputs := by
  intro d Λ hd hΛ
  obtain ⟨β, hβ, hβd, hS1⟩ := hS d Λ hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  refine ⟨β / (4 * ((d : ℝ) + 2) ^ 2), by positivity, fun σ hσ hσd => ?_⟩
  set θ := β * ((d : ℝ) - σ) with hθdef
  set κ := theorem820SplitExponent d θ with hκ
  have hθ : 0 < θ := mul_pos hβ (by linarith)
  have hθ1 : θ ≤ 1 := by
    have : β * ((d : ℝ) - σ) ≤ β * d := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  have hκ0 : 0 < κ := div_pos hθ (by positivity)
  have hκd : κ * (2 * ((d : ℝ) + 2)) = θ := by
    rw [hκ, theorem820SplitExponent]
    exact div_mul_cancel₀ θ (by positivity)
  have hκσ : κ ≤ ((d : ℝ) - σ) / (2 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : κ * (2 * d) ≤ κ * (2 * ((d : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ0.le
    have h2 : θ ≤ (d : ℝ) - σ := by
      have : β * ((d : ℝ) - σ) ≤ (1 / d) * ((d : ℝ) - σ) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 (by linarith)) (by linarith)
      have h3 : (1 / d) * ((d : ℝ) - σ) ≤ (d : ℝ) - σ := by
        rw [one_div_mul_eq_div]
        exact div_le_self (by linarith) (by linarith)
      linarith
    linarith
  obtain ⟨p, hp1, hpσ, hpκ⟩ := exists_theorem820Power (d := d) hσ hσd hκ0 hκσ
  have hδ : β / (4 * ((d : ℝ) + 2) ^ 2) * ((d : ℝ) - σ) ≤ κ / (2 * ((d : ℝ) + 2)) := by
    apply le_of_eq
    rw [hκ, theorem820SplitExponent, hθdef]
    field_simp
    try ring
  obtain ⟨C₀, K, hC₀, hS2⟩ := hS1 σ hσ hσd
  refine ⟨p, hp1, hpσ, C₀, hC₀, fun CA => ?_⟩
  obtain ⟨CG, CE, hS3⟩ := hS2 CA
  obtain ⟨Cg, hCg, hG1⟩ := hG d Λ hd hΛ β hβ hβd σ hσ hσd K CA CG CE
  have hB := fun α (h : 0 < α ∧ α < Λ⁻¹) =>
    theorem820PointwiseAbove_of_scale h822 h825 d Λ hd θ hθ hθ1 α h.1 h.2 CA CG CE K
  set Cb : ℝ → ℝ := fun α => if h : 0 < α ∧ α < Λ⁻¹ then Classical.choose (hB α h) else 1
    with hCb
  have hCb0 : ∀ α, 0 < Cb α := fun α => by
    rw [hCb]
    dsimp only
    split_ifs with h
    · exact (Classical.choose_spec (hB α h)).1
    · exact one_pos
  refine ⟨fun α => Cb α + Cg α, fun α => add_pos (hCb0 α) (hCg α),
    fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  obtain ⟨Yl, hY1, hYos, hae⟩ := hS3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  have hσ' : 0 < (σ + d) / 2 := by linarith
  have hσ'd : (σ + d) / 2 < d := by linarith
  obtain ⟨C814, -, h814⟩ := remark_8_14 d ((σ + d) / 2) C₀ hd1 hσ' hσ'd hC₀
  obtain ⟨hbdd, -⟩ := h814 Pr hLaw.1 Yl (fun a z => zero_le_one.trans (hY1 a z)) hYos
  have hcont' : ∀ᵐ a ∂Pr, ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a) :=
    ae_all_iff.2 fun k => hcont (unitVector k)
  refine ⟨Yl, hY1, hYos, fun α hα hαΛ => ?_⟩
  filter_upwards [hae, hbdd, hcont'] with a ha hb hc
  have hα' : 0 < α ∧ α < Λ⁻¹ := ⟨hα, hαΛ⟩
  have hCbα : Cb α = Classical.choose (hB α hα') := by
    rw [hCb]
    dsimp only
    split_ifs
    rfl
  have hspec := (Classical.choose_spec (hB α hα')).2
  obtain ⟨⟨cd, hcd, hcorr⟩, hGD, hGE⟩ := ha
  have hφc : ∀ k : Fin d, Continuous (cd.φ (unitVector k)) := fun k => by
    rw [hcd k]
    exact hc k
  have hsymm := homogenizedMatrix_transpose hLaw (by linarith : (0 : ℝ) ≤ Λ)
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hLaw (by linarith) ξ,
      (homogenizedMatrix_dot_bounds hLaw (by linarith) ξ).2⟩
  refine ⟨?_, ?_⟩
  · have h1 := hspec p (β / (4 * ((d : ℝ) + 2) ^ 2)) σ hpκ hδ S Pg DPg DyPg Yl a hsymm hbd cd hcd
      hφc (hgreen a) (fun t ht x => hgrad a t ht x) (hsemi a) (hNA a) hGE (hY1 a) hb hGD hcorr
    rw [← hCbα] at h1
    exact h1.mono (le_add_of_nonneg_right (hCg α).le)
  · have h2 := hG1 p (β / (4 * ((d : ℝ) + 2) ^ 2)) hpκ hδ Pr S Pg DPg DyPg Yl α a hLaw hα hαΛ
      hc (hgreen a) (fun t ht x => hgrad a t ht x) (hsemi a) (hNA a) (hY1 a) hb
      ⟨⟨cd, hcd, hcorr⟩, hGD, hGE⟩
    exact h2.mono (le_add_of_nonneg_left (hCb0 α).le)

/-- **Theorem 8.20** from Lemmas 8.22 and 8.25 and the named inputs `Theorem820ScaleInputs`
(the lattice family of the minimal scales, with (3.94), (8.52) and (E.8)) and
`Theorem820GradientInput` ((8.71), Step 3). -/
theorem theorem_8_20_of_lemmas_and_inputs (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hS : Theorem820ScaleInputs) (hG : Theorem820GradientInput) :
    theorem_8_20_statement :=
  theorem_8_20_of_inputs (theorem820Inputs_of_lemmas h822 h825 hS hG)

end QSH
