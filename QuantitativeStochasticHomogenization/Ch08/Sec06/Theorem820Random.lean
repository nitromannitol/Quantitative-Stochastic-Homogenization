import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec05.Remark814

/-!
# Theorem 8.20: the random scale `Y_σ` and (8.76)

Armstrong–Kuusi–Mourrat, Section 8.6, proof of Theorem 8.20 (AKM.txt 21119-21137) and (8.76)
(AKM.txt 20706-20715).

"Fix `σ ∈ (0, d)` and `α ∈ (0, Λ⁻¹)`. Also take a parameter `θ ∈ (0, (d-σ)/(2σ) ∧ ½]` to be
selected below, and define `Y_σ(y) := X_{(σ+d)/2}(y)^{1+θ}`. Observe that
`Y_σ = O_{(σ+d)/(2(1+θ))}(C)`. Since `θ ⩽ (d-σ)/(2σ)`, we see that `(σ+d)/(2(1+θ)) ⩾ σ` and thus
`Y_σ = O_σ(C)`." (the extraction prints `⩽` in the last inequality; the inequality used, and
true, is `⩾`.)

"For future reference, we observe that, by the symmetry of the parabolic Green function, the
estimate of the second term on the left-hand side of (8.70) also holds if `√t ⩾ Y_σ(x) ∧ Y_σ(y)`."

The parameter `θ` of the print is named `κ` here, and the power of the scale is a parameter `p` with
`1 < p` and `p σ ≤ (σ + d)/2`. Three exponents: the `θ` of `lemma_8_22_statement` and of the other
statements of Section 8.6 is the corrector exponent (the print's `β(d - σ)`); the `θ` of
`theorem_8_20_statement` is the exposure exponent of `Y_σ`, here `p - 1`; the print's `θ` is `κ`.

ROUTE DEVIATION (erratum 8.20-s): the print sets `Y_σ := X^{1+κ}` and uses "`√t ⩾ Y_σ(y)` implies
`√s ⩾ X_{(σ+d)/2}(y)`" with `s = t^{1-κ}` (AKM 21125, 21146-21153); from `√t ⩾ X^{1+κ}` only
`√s ⩾ X^{1-κ²}` follows. Ruled fix (a): `p = 1/(1 - κ)`, with `κ ⩽ (d - σ)/(4σ) ∧ ½`, so that
`pσ ⩽ (1 + 2κ)σ ⩽ (σ + d)/2`; Step 1 is then verbatim. The exposure of the statement holds with
`θ = p - 1 = κ/(1 - κ)`.

The statement asks `Y_σ ≥ 1` at every realization; the scale is `max 1 (X^p)`, equal to `X^p`
almost surely (Remark 8.14: the supremum is finite almost surely, and then `X ≥ 1`).

* `theorem820Scale p Yl y = X(y)^p`, with `X = latticeSupScale Yl` the scale of Remark 8.14
  built on a lattice family `Yl(z) ≤ O_{((σ+d)/2 + d)/2}(C₀)` (so that `X = X_{(σ+d)/2}`);
* `measurable_theorem820Scale`, `continuous_theorem820Scale`, `one_le_theorem820Scale`: joint
  measurability, continuity in `y` (Remark 8.14: `X` is 1-Lipschitz), `Y ≥ 1`;
* `osBound_theorem820Scale`: `Y_σ ≤ O_σ(C)`, by Remark 8.14, the power rule
  (`OsBound.rpow`: `O_{(σ+d)/(2p)}`) and `O_{(σ+d)/(2p)} ⊆ O_σ` (`OsBound.mono_exponent`);
* `abs_sub_homogenizedHeatKernel_le_of_min_le`: (8.76) from the `|P - P̄|` part of (8.70), by the
  symmetry `P(t, x, y) = P(t, y, x)` and the evenness of `P̄(t, ·)` and of the Gaussian;
* `rpow_max_one_rpow`, `abs_max_one_theorem820Scale_rpow_sub_le`: `max 1 (X^p)^{1/p} = max 1 X`
  is 1-Lipschitz;
* `theorem_8_20_of_inputs`: `theorem_8_20_statement` from the inputs `Theorem820Inputs`: a lattice
  family with the bounds above, and above the scale `X^p` the conclusions (8.70)
  (`Theorem820PointwiseAbove`, Steps 1-2 of the proof) and (8.71) (`Theorem820GradientAbove`,
  Step 3).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The scale -/

/-- **The random scale of Theorem 8.20**, `Y_σ(y) := X_{(σ+d)/2}(y)^p`, where
`X = latticeSupScale Yl` is the scale of Remark 8.14 of the lattice family `Yl` (erratum 8.20-s:
`p = 1/(1 - θ)` with `θ ⩽ (d - σ)/(4σ) ∧ ½`, the print's `θ`; the print has `p = 1 + θ`). -/
def theorem820Scale {Ω : Type*} (p : ℝ) (Yl : Ω → LatticeIndex d → ℝ) (y : Vec d) (ω : Ω) :
    ℝ :=
  latticeSupScale (Yl ω) y ^ p

private theorem continuous_euclideanNorm_t820 : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- `X ≥ 0` for a family `Y ≥ 1`: `X ≥ 1` when the supremum is finite (Remark 8.14), and the
value of the empty supremum, `0`, otherwise. -/
theorem latticeSupScale_nonneg (hd : 1 ≤ d) {Y : LatticeIndex d → ℝ} (hY : ∀ z, 1 ≤ Y z)
    (x : Vec d) : 0 ≤ latticeSupScale Y x := by
  by_cases h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z))
  · exact zero_le_one.trans (one_le_latticeSupScale hd h hY x)
  · have h' : ¬BddAbove (range fun z => 2 * d * Y z - euclideanNorm (x - latticeShift z)) :=
      fun hb => h (by simpa only [zero_sub, euclideanNorm_neg_vec] using
        bddAbove_supTerm_shift hb 0)
    unfold latticeSupScale
    rw [ciSup_of_not_bddAbove h', Real.sSup_empty]

/-- **Joint measurability** of `(y, ω) ↦ X(y)`: a countable supremum of measurable functions. -/
theorem measurable_latticeSupScale {Ω : Type*} [MeasurableSpace Ω]
    {Yl : Ω → LatticeIndex d → ℝ} (hm : ∀ z, Measurable fun ω => Yl ω z) :
    Measurable fun q : Vec d × Ω => latticeSupScale (Yl q.2) q.1 := by
  unfold latticeSupScale
  refine Measurable.iSup fun z => ?_
  refine (measurable_const.mul ((hm z).comp measurable_snd)).sub ?_
  exact continuous_euclideanNorm_t820.measurable.comp (measurable_fst.sub measurable_const)

/-- **Joint measurability** of `(y, ω) ↦ Y_σ(y)`. -/
theorem measurable_theorem820Scale {Ω : Type*} [MeasurableSpace Ω]
    {Yl : Ω → LatticeIndex d → ℝ} (hm : ∀ z, Measurable fun ω => Yl ω z) (p : ℝ) :
    Measurable fun q : Vec d × Ω => theorem820Scale p Yl q.1 q.2 :=
  (measurable_latticeSupScale hm).pow_const p

/-- **Continuity in `y`** of `Y_σ(y)` for every realization: `X` is 1-Lipschitz (Remark 8.14). -/
theorem continuous_theorem820Scale {p : ℝ} (hp : 0 ≤ p) {Ω : Type*}
    {Yl : Ω → LatticeIndex d → ℝ} (ω : Ω) : Continuous fun y => theorem820Scale p Yl y ω := by
  have hc : Continuous fun y => latticeSupScale (Yl ω) y := by
    rw [continuous_iff_continuousAt]
    intro x
    have hg : Tendsto (fun x' => euclideanNorm (x' - x)) (𝓝 x) (𝓝 0) := by
      have hct : Continuous fun x' : Vec d => euclideanNorm (x' - x) :=
        continuous_euclideanNorm_t820.comp (continuous_id.sub continuous_const)
      have h0 : euclideanNorm (x - x) = 0 := by
        simp [euclideanNorm, euclideanSq, dot]
      have := hct.tendsto x
      rwa [h0] at this
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun x' => ?_) hg
    rw [Real.dist_eq]
    exact abs_latticeSupScale_sub_le (Yl ω) x' x
  exact hc.rpow_const fun _ => Or.inr hp

/-- `Y_σ ≥ 1` where the supremum of Remark 8.14 is finite, for a family `Y ≥ 1`. -/
theorem one_le_theorem820Scale (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) {Ω : Type*}
    {Yl : Ω → LatticeIndex d → ℝ} {ω : Ω}
    (h : BddAbove (range fun z => 2 * d * Yl ω z - euclideanNorm (latticeShift z)))
    (hY : ∀ z, 1 ≤ Yl ω z) (y : Vec d) : 1 ≤ theorem820Scale p Yl y ω :=
  Real.one_le_rpow (one_le_latticeSupScale hd h hY y) hp

/-- **`Y_σ = O_σ(C)`** (AKM 21128-21137). For `0 < σ ≤ σ' < d`, `C₀ > 0` and a power `p ≥ 1`
with `p σ ≤ σ'`, there is `C` such that, for every probability measure and every lattice family
`Y(z) ≥ 1` with `Y(z) ≤ O_{(σ'+d)/2}(C₀)`, `Y_σ(y) = X_{σ'}(y)^p ≤ O_σ(C)` at every `y`: Remark 8.14
gives `X_{σ'}(y) ≤ O_{σ'}(C₁)`, the power rule `X^p ≤ O_{σ'/p}(C₁^p)`, and `σ ≤ σ'/p`. -/
theorem osBound_theorem820Scale {σ σ' C₀ p : ℝ} (hd : 1 ≤ d) (hσ : 0 < σ) (hσ' : 0 < σ')
    (hσ'd : σ' < d) (hC₀ : 0 < C₀) (hp : 1 ≤ p) (hpσ : p * σ ≤ σ') :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω), IsProbabilityMeasure Pr →
      ∀ Yl : Ω → LatticeIndex d → ℝ, (∀ ω z, 1 ≤ Yl ω z) →
      (∀ z, OsBound Pr (fun ω => Yl ω z) ((σ' + d) / 2) C₀) →
      ∀ y, OsBound Pr (theorem820Scale p Yl y) σ C := by
  obtain ⟨C₁, hC₁, h⟩ := remark_8_14 d σ' C₀ hd hσ' hσ'd hC₀
  refine ⟨(2 * Real.exp 1 - 1) ^ σ⁻¹ * C₁ ^ p, ?_, ?_⟩
  · have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : 0 < 2 * Real.exp 1 - 1 := by linarith
    positivity
  intro Ω _ Pr hPr Yl hY1 hY y
  obtain ⟨-, hae, -, -, -⟩ := h Pr hPr Yl (fun ω z => zero_le_one.trans (hY1 ω z)) hY
  have hm : Measurable fun ω => latticeSupScale (Yl ω) y :=
    (measurable_latticeSupScale fun z => (hY z).1).comp (measurable_const.prodMk measurable_id)
  have hos : OsBound Pr (fun ω => latticeSupScale (Yl ω) y) σ' C₁ := ⟨hm, (hae y).2⟩
  have hp0 : 0 < p := by linarith
  have h2 := hos.rpow (fun ω => latticeSupScale_nonneg hd (hY1 ω) y) hp0
  have hσp : σ ≤ σ' / p := by
    rw [le_div_iff₀ hp0]
    linarith
  exact h2.mono_exponent hσ hσp

/-! ## (8.76) by symmetry -/

/-- `P̄(t, ·)` is even. -/
theorem homogenizedHeatKernel_neg (A : Mat d) (t : ℝ) (w : Vec d) :
    homogenizedHeatKernel A t (-w) = homogenizedHeatKernel A t w := by
  have h : dot (-w) (A⁻¹.mulVec (-w)) = dot w (A⁻¹.mulVec w) := by
    simp only [Matrix.mulVec_neg, dot, Pi.neg_apply, neg_mul_neg]
  simp only [homogenizedHeatKernel, h]

/-- The Gaussian `t^{-d/2} exp(-α|w|²/(4t))` is even. -/
theorem gaussianDecay_neg (α t : ℝ) (w : Vec d) :
    gaussianDecay α t (-w) = gaussianDecay α t w := by
  have h : euclideanSq (-w) = euclideanSq w := by
    simp only [euclideanSq, dot, Pi.neg_apply, neg_mul_neg]
  simp only [gaussianDecay, h]

/-- **(8.76)** (AKM 20706-20715): if the bound `|P(t, x, y) - P̄(t, x - y)| ≤ c g(x - y)` of
(8.70) holds for every pair `x, y` with `√t ⩾ Y(y)`, then it holds when
`√t ⩾ Y(x) ∧ Y(y)`, by the symmetry of `P` (E.3) and the evenness of `P̄(t, ·)` and `g`. -/
theorem abs_sub_homogenizedHeatKernel_le_of_min_le {P : ℝ → Vec d → Vec d → ℝ} {A : Mat d}
    {Y : Vec d → ℝ} {α t c : ℝ} (hsymm : ∀ x y : Vec d, P t x y = P t y x)
    (h : ∀ x y : Vec d, Y y ≤ Real.sqrt t →
      |P t x y - homogenizedHeatKernel A t (x - y)| ≤ c * gaussianDecay α t (x - y))
    {x y : Vec d} (hmin : min (Y x) (Y y) ≤ Real.sqrt t) :
    |P t x y - homogenizedHeatKernel A t (x - y)| ≤ c * gaussianDecay α t (x - y) := by
  rcases min_le_iff.1 hmin with hx | hy
  · have h1 := h y x hx
    rw [← hsymm x y, show y - x = -(x - y) by abel, homogenizedHeatKernel_neg,
      gaussianDecay_neg] at h1
    exact h1
  · exact h x y hy

/-! ## The reduction -/

/-- **(8.70) above the scale `Y`** (Steps 1-2 of the proof of Theorem 8.20, AKM 21138-21265), for
the realization `a`, the constant `c`, the exponent `δ(d - σ)` and `α`: for every `x, y` and
`t > 0`, the heat averages of the correctors at `(t, y)` exist and, if `√t ⩾ Y(y)`,
`|H(t, x, y) - P(t, x, y)| + |P(t, x, y) - P̄(t, x - y)| ≤ c t^{-δ(d-σ)} t^{-d/2}
exp(-α|x - y|²/(4t))`. -/
def Theorem820PointwiseAbove {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (Y : Vec d → CoefficientField d Λ → ℝ) (δ σ c α : ℝ) (a : CoefficientField d Λ) : Prop :=
  ∀ (x y : Vec d) (t : ℝ), 0 < t →
    (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
    (Y y a ≤ Real.sqrt t →
      |greenTwoScaleExpansion (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) t x y - Pg a t x y| +
        |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
      c * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))

/-- **(8.71) above the scale `Y`** (Step 3 of the proof of Theorem 8.20, AKM 21266-21300; plan
row G10, which uses Theorem 8.12), for the realization `a`: if `√t ⩾ Y(y)` and
`r ∈ [Y(x), √t/2]`, then `‖∇_xP(t, ·, y) - ∇_xH(t, ·, y)‖_{L̲²(B_r(x))} ≤
c t^{-δ(d-σ)} t^{-1/2} t^{-d/2} exp(-α|x - y|²/(4t))`. -/
def Theorem820GradientAbove {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) (DPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (Y : Vec d → CoefficientField d Λ → ℝ) (δ σ c α : ℝ) (a : CoefficientField d Λ) : Prop :=
  ∀ (x y : Vec d) (t : ℝ), 0 < t → Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r →
    r ≤ Real.sqrt t / 2 →
    MemLp (fun z => DPg a t z y -
      greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
      (volume.restrict (ball x r)) ∧
    vectorRms volume (ball x r) (fun z => DPg a t z y -
      greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
    c * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)

/-- **The inputs of Theorem 8.20** not proved in this module, in the order of the constants of
`theorem_8_20_statement`: `δ(d, Λ)`; for `σ`, the power `p` of the scale (erratum 8.20-s:
`p = 1/(1 - θ)` with `θ ⩽ (d - σ)/(4σ) ∧ ½`, the print's `θ`; AKM 21120-21127) and the
constant `C₀` of the lattice family; `C(α)` after the Nash–Aronson constants; then, for every law
and family `P_a` as in the theorem, a lattice family `Y(z) ≥ 1` with
`Y(z) ≤ O_{((σ+d)/2+d)/2}(C₀)` (the minimal scales of Lemma 3.17, Remark 3.19, Proposition 6.2 and
Theorem 8.15 at the lattice points, so that Remark 8.14 gives `X_{(σ+d)/2}`) such that, almost
surely, (8.70) and (8.71) hold above `X_{(σ+d)/2}^p`. -/
def Theorem820Inputs : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ p : ℝ, 1 < p ∧ p * σ ≤ (σ + d) / 2 ∧
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ CA : ℝ → ℝ, ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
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
    ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂Pr,
      Theorem820PointwiseAbove S Pg (theorem820Scale p Yl) δ σ (C α) α a ∧
      Theorem820GradientAbove S DPg (theorem820Scale p Yl) δ σ (C α) α a

/-- `max 1 (X^p)^{1/p} = max 1 X` for `X ≥ 0`, `p > 0`. -/
theorem rpow_max_one_rpow {p X : ℝ} (hp : 0 < p) (hX : 0 ≤ X) :
    max 1 (X ^ p) ^ (1 / p) = max 1 X := by
  rcases le_total X 1 with h | h
  · rw [max_eq_left (Real.rpow_le_one hX h hp.le), max_eq_left h, Real.one_rpow]
  · rw [max_eq_right (Real.one_le_rpow h hp.le), max_eq_right h, ← Real.rpow_mul hX,
      mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **The exposure of `Y_σ`**: `max 1 (X^p)^{1/p} = max 1 X` is 1-Lipschitz for every realization
(Remark 8.14: `X` is 1-Lipschitz). -/
theorem abs_max_one_theorem820Scale_rpow_sub_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {Ω : Type*}
    {Yl : Ω → LatticeIndex d → ℝ} (hY : ∀ ω z, 1 ≤ Yl ω z) (ω : Ω) (x x' : Vec d) :
    |max 1 (theorem820Scale p Yl x ω) ^ (1 / p) - max 1 (theorem820Scale p Yl x' ω) ^ (1 / p)| ≤
      euclideanNorm (x - x') := by
  unfold theorem820Scale
  rw [rpow_max_one_rpow hp (latticeSupScale_nonneg hd (hY ω) x),
    rpow_max_one_rpow hp (latticeSupScale_nonneg hd (hY ω) x')]
  have h := abs_max_sub_max_le_abs (latticeSupScale (Yl ω) x) (latticeSupScale (Yl ω) x') 1
  rw [max_comm (latticeSupScale (Yl ω) x), max_comm (latticeSupScale (Yl ω) x')] at h
  exact h.trans (abs_latticeSupScale_sub_le _ x x')

/-- **Theorem 8.20 from its inputs**: the random scale `Y_σ = max 1 (X_{(σ+d)/2}^p)` is jointly
measurable, continuous in `y`, at least `1`, `O_σ(C₀)` (it equals `X^p` almost surely) and
`Y_σ^{1/p}` is 1-Lipschitz (this module; the exposure exponent is `θ = p - 1`); (8.70) and (8.71)
hold above it by the inputs, since `Y_σ ⩾ X^p`, and (8.76) follows from (8.70) by symmetry. -/
theorem theorem_8_20_of_inputs (h : Theorem820Inputs) : theorem_8_20_statement := by
  intro d Λ hd hΛ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ, hδ, h1⟩ := h d Λ hd hΛ
  refine ⟨δ, hδ, fun σ hσ hσd => ?_⟩
  obtain ⟨p, hp1, hpσ, C₀', hC₀', h2⟩ := h1 σ hσ hσd
  have hp0 : 0 < p := by linarith
  have hσ' : 0 < (σ + d) / 2 := by linarith
  have hσ'd : (σ + d) / 2 < d := by linarith
  obtain ⟨C₀, hC₀, hscale⟩ := osBound_theorem820Scale hd1 hσ hσ' hσ'd hC₀' hp1.le hpσ
  obtain ⟨C814, -, h814⟩ := remark_8_14 d ((σ + d) / 2) C₀' hd1 hσ' hσ'd hC₀'
  refine ⟨C₀, p - 1, hC₀, by linarith, fun CA => ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 CA
  refine ⟨C, hC, fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  obtain ⟨Yl, hY1, hYos, hbounds⟩ := h3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨hbdd, -⟩ := h814 Pr hLaw.1 Yl (fun a z => zero_le_one.trans (hY1 a z)) hYos
  have hm := measurable_theorem820Scale (fun z => (hYos z).1) p
  refine ⟨fun y a => max 1 (theorem820Scale p Yl y a), measurable_const.max hm,
    fun a => continuous_const.max (continuous_theorem820Scale hp0.le a), fun y => ?_,
    fun y a => le_max_left _ _, fun a x x' => ?_, fun α hα hαΛ => ?_⟩
  · have hmy : Measurable fun a => theorem820Scale p Yl y a :=
      hm.comp (measurable_const.prodMk measurable_id)
    refine (hscale Pr hLaw.1 Yl hY1 hYos y).of_le_ae (measurable_const.max hmy) ?_
    filter_upwards [hbdd] with a ha
    exact max_le (one_le_theorem820Scale hd1 hp0.le ha (hY1 a) y) le_rfl
  · rw [show (1 : ℝ) + (p - 1) = p by ring]
    exact abs_max_one_theorem820Scale_rpow_sub_le hd1 hp0 hY1 a x x'
  filter_upwards [hbounds α hα hαΛ] with a ha
  obtain ⟨hP, hG⟩ := ha
  have hle : ∀ y, theorem820Scale p Yl y a ≤ max 1 (theorem820Scale p Yl y a) :=
    fun y => le_max_right _ _
  intro x y t ht
  obtain ⟨hH, h870⟩ := hP x y t ht
  refine ⟨hH, fun hy => h870 ((hle y).trans hy),
    fun hy r hr1 hr2 => hG x y t ht ((hle y).trans hy) r ((hle x).trans hr1) hr2,
    fun hmin => ?_⟩
  have hdiff : ∀ x' y' : Vec d, theorem820Scale p Yl y' a ≤ Real.sqrt t →
      |Pg a t x' y' - homogenizedHeatKernel (homogenizedMatrix Pr) t (x' - y')| ≤
        C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x' - y') := by
    intro x' y' hy'
    have hb := (hP x' y' t ht).2 hy'
    have h0 : 0 ≤ |greenTwoScaleExpansion (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) t x' y' - Pg a t x' y'| := abs_nonneg _
    linarith
  have hmin' : min (theorem820Scale p Yl x a) (theorem820Scale p Yl y a) ≤ Real.sqrt t :=
    (min_le_min (hle x) (hle y)).trans hmin
  exact abs_sub_homogenizedHeatKernel_le_of_min_le (A := homogenizedMatrix Pr)
    (Y := fun y' => theorem820Scale p Yl y' a)
    (c := C α * t ^ (-δ * ((d : ℝ) - σ))) ((hgreen a).symm t ht) hdiff hmin'

end QSH
