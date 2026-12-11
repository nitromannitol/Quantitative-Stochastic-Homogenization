import QuantitativeStochasticHomogenization.AppE.GreenColumn
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatKernelMass

/-!
# Proposition E.1 from Lemma E.8: the columns and the function `P`

Second piece of the proof of Proposition E.1 from Lemma E.8 (AKM.txt 30754-30790, Step 1): "we
define P(t, x, y) := u(t, x), where u is the solution of Lemma E.8 with pole y".

* `E8Column`: the conclusion of Lemma E.8 for one coefficient field and one pole, with
  `lemmaE8_iff` (definitional) and its projections.
* `E8Column.isGreenColumn`: such a `u` is a column (`IsGreenColumn`, AppE/GreenColumn.lean):
  continuity from the Hölder continuity in (E.28), the bound from (E.30).
* `green u t x y := u_y(x, t)` (`0` for `t ≤ 0`) for a family of columns: the symmetry (E.3)
  (`green_symm`, the duality of AKM.txt 30757-30790), the Chapman-Kolmogorov identity
  `green_add`, and the continuity on `(0, ∞) × ℝ^d × ℝ^d` (`continuousOn_green`: by
  `P(t, x, y) = ∫ P(t/2, w, x) P(t/2, w, y) dw` and dominated convergence with the Gaussian bound
  (E.30)).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ}

/-- **The conclusion of Lemma E.8** (AKM.txt 30603-30660) for the coefficient field `a`, the pole
`y`, the Hölder exponent `β` and the constants `C α`: (E.27)-(E.33) for `u` with spatial gradient
`Du`. -/
def E8Column (β : ℝ) (C : ℝ → ℝ) (a : CoefficientField d Λ) (y : Vec d)
    (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d) : Prop :=
  (∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z) ∧ IsHalfSpaceParabolicSolution a u Du ∧
  HasInitialDirac u y ∧
  (∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) ∧
  (∀ ε : ℝ, 0 < ε →
    (∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, ε ^ 2 < t₀ → t₀ < t₁ →
      ∃ v : PDE.ParH1Function (ball y R) (Icc t₀ t₁),
        ∀ z ∈ ball y R ×ˢ Icc t₀ t₁, v.toFun z = u z ∧ v.grad z = Du z) ∧
    (∀ R : ℝ, 0 < R → ∀ t₁ : ℝ, 0 < t₁ →
      ∃ v : PDE.ParH1Function (ball y R \ {x : Vec d | euclideanNorm (x - y) ≤ ε}) (Ioc 0 t₁),
        ∀ z ∈ (ball y R \ {x : Vec d | euclideanNorm (x - y) ≤ ε}) ×ˢ Ioc 0 t₁,
          v.toFun z = u z ∧ v.grad z = Du z) ∧
    IsParabolicHolder β ((univ ×ˢ Ioi 0) \ (ball y ε ×ˢ Ioo 0 (ε ^ 2))) u) ∧
  (∀ t : ℝ, 0 < t →
    ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 ∧
    ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ x : Vec d,
      |u (x, t)| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) ∧
      (∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
        ENNReal.ofReal r *
            normalizedLqNorm (ball x r) 2 (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
          ENNReal.ofReal
            (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))))) ∧
  ∀ (f : Vec d → ℝ) (k : ℝ), 0 < k → Integrable f volume →
    Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - y))) volume →
    Tendsto (fun h => ⨍ x in ball y h, |f x - f y|) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun t => ∫ x, u (x, t) * f x) (𝓝[>] 0) (𝓝 (f y))

/-- `lemmaE8_statement` in terms of `E8Column`. -/
theorem lemmaE8_iff :
    lemmaE8_statement d Λ ↔ ∃ β ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ → ℝ,
      ∀ (a : CoefficientField d Λ) (y : Vec d), ∃ (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
        E8Column β C a y u Du :=
  Iff.rfl

namespace E8Column

variable {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {y : Vec d} {u : Vec d × ℝ → ℝ}
  {Du : Vec d × ℝ → Vec d}

/-- (E.27): `u ≥ 0`. -/
theorem nonneg (h : E8Column β C a y u Du) : ∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z := h.1

/-- (E.27): the equation. -/
theorem solves (h : E8Column β C a y u Du) : IsHalfSpaceParabolicSolution a u Du := h.2.1

/-- (E.27): `u(0, ·) = δ_y`. -/
theorem initial (h : E8Column β C a y u Du) : HasInitialDirac u y := h.2.2.1

/-- The weak gradient of `u(t, ·)` at every `t > 0`. -/
theorem weakGrad (h : E8Column β C a y u Du) {t : ℝ} (ht : 0 < t) :
    HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t) := h.2.2.2.1 t ht

/-- (E.28): the Hölder continuity away from `(0, ε²) × B_ε(y)`. -/
theorem holder (h : E8Column β C a y u Du) {ε : ℝ} (hε : 0 < ε) :
    IsParabolicHolder β ((univ ×ˢ Ioi 0) \ (ball y ε ×ˢ Ioo 0 (ε ^ 2))) u :=
  (h.2.2.2.2.1 ε hε).2.2

/-- (E.29). -/
theorem mass (h : E8Column β C a y u Du) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 := (h.2.2.2.2.2.1 t ht).1

/-- (E.30). -/
theorem gauss (h : E8Column β C a y u Du) {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    (x : Vec d) :
    |u (x, t)| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) :=
  ((h.2.2.2.2.2.1 t ht).2 α hα x).1

/-- (E.31). -/
theorem grad (h : E8Column β C a y u Du) {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    (x : Vec d) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    ENNReal.ofReal r *
        normalizedLqNorm (ball x r) 2 (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
      ENNReal.ofReal
        (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :=
  ((h.2.2.2.2.2.1 t ht).2 α hα x).2 r hr

/-- (E.32)-(E.33). -/
theorem lebesgue (h : E8Column β C a y u Du) {f : Vec d → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : Integrable f volume)
    (hfk : Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - y))) volume)
    (hy : Tendsto (fun h => ⨍ x in ball y h, |f x - f y|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ x, u (x, t) * f x) (𝓝[>] 0) (𝓝 (f y)) :=
  h.2.2.2.2.2.2 f k hk hf hfk hy

/-- `u` is continuous at positive times: at `(x, t)` the set of (E.28) with `ε = √t / 2`
contains the neighbourhood `ℝ^d × (t/4, ∞)`. -/
theorem continuousOn (h : E8Column β C a y u Du) : ContinuousOn u (univ ×ˢ Ioi 0) := by
  rintro ⟨x, t⟩ ⟨-, ht⟩
  have ht : 0 < t := ht
  set ε : ℝ := Real.sqrt t / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hε2 : ε ^ 2 = t / 4 := by
    rw [hεdef, div_pow, Real.sq_sqrt ht.le]; norm_num
  have hsub : (univ : Set (Vec d)) ×ˢ Ioi (t / 4) ⊆
      (univ ×ˢ Ioi 0) \ (ball y ε ×ˢ Ioo 0 (ε ^ 2)) := by
    rintro ⟨x', t'⟩ ⟨-, ht'⟩
    have ht' : t / 4 < t' := ht'
    refine ⟨⟨mem_univ _, show (0 : ℝ) < t' by linarith⟩, fun hm => ?_⟩
    have := hm.2.2
    rw [hε2] at this
    linarith
  have hnhds : (univ : Set (Vec d)) ×ˢ Ioi (t / 4) ∈ 𝓝 (x, t) :=
    (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, show t / 4 < t by linarith⟩
  exact ((h.holder hε).1.continuousAt (Filter.mem_of_superset hnhds hsub)).continuousWithinAt

/-- The mass (E.29) without the absolute value. -/
theorem lintegral_eq_one (h : E8Column β C a y u Du) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (u (x, t)) = 1 := by
  rw [← h.mass ht]
  exact lintegral_congr fun x => by rw [abs_of_nonneg (h.nonneg (x, t) ht)]

end E8Column

/-- `Λ ≥ 1` in positive dimension (ellipticity at `ξ = (1, …, 1)`). -/
theorem one_le_of_coefficientField' (hd : 0 < d) (a : CoefficientField d Λ) : 1 ≤ Λ := by
  have h := (a.elliptic 0 (fun _ => 1)).1.trans (a.elliptic 0 (fun _ => 1)).2
  have e : euclideanSq (fun _ : Fin d => (1 : ℝ)) = d := by simp [euclideanSq, dot]
  rw [e] at h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  nlinarith

/-- The exponent `α = (2Λ)⁻¹ ∈ (0, Λ⁻¹)` for `Λ > 0`. -/
theorem half_inv_mem (hΛ : 0 < Λ) : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
  ⟨by positivity, inv_strictAnti₀ hΛ (by linarith)⟩

/-- In dimension `0`, a function with `∫ (f)₊ = 1` is `1`. -/
theorem eq_one_of_dim_zero {f : Vec 0 → ℝ} (h : ∫⁻ x, ENNReal.ofReal (f x) = 1) (x : Vec 0) :
    f x = 1 := by
  have hvol : (volume : Measure (Vec 0)) univ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]; simp
  rw [lintegral_unique, hvol, mul_one] at h
  obtain ⟨z, hz⟩ : ∃ z : Vec 0, ENNReal.ofReal (f z) = 1 := ⟨_, h⟩
  rwa [Subsingleton.elim z x, ENNReal.ofReal_eq_one] at hz

/-- **A solution of Lemma E.8 is a column with pole `y`.** -/
theorem E8Column.isGreenColumn {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {y : Vec d}
    {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d} (h : E8Column β C a y u Du) :
    IsGreenColumn a u Du y := by
  refine ⟨h.continuousOn, h.nonneg, h.solves, h.initial, fun t ht => h.lintegral_eq_one ht,
    fun τ₀ hτ₀ => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, fun t ht x => le_of_eq ?_⟩
    exact eq_one_of_dim_zero (f := fun x => u (x, t)) (h.lintegral_eq_one (hτ₀.trans_le ht)) x
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (one_le_of_coefficientField' hd a)
  refine ⟨|C (2 * Λ)⁻¹| * τ₀ ^ (-(d : ℝ) / 2), fun t ht x => ?_⟩
  have ht0 : 0 < t := hτ₀.trans_le ht
  have hg := h.gauss ht0 (half_inv_mem hΛ) x
  have hexp : Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ euclideanSq (x - y) := by
      unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have : 0 ≤ (2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t) := by positivity
    rw [neg_mul, neg_div]; linarith
  have hpow : t ^ (-(d : ℝ) / 2) ≤ τ₀ ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hτ₀ ht (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  calc u (x, t) ≤ |u (x, t)| := le_abs_self _
    _ ≤ C (2 * Λ)⁻¹ * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t)) := hg
    _ ≤ |C (2 * Λ)⁻¹| * t ^ (-(d : ℝ) / 2) * 1 := by
        gcongr
        exact le_abs_self _
    _ ≤ |C (2 * Λ)⁻¹| * τ₀ ^ (-(d : ℝ) / 2) := by rw [mul_one]; gcongr

section Family

variable {a : CoefficientField d Λ} {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- **The function `P` of the printed proof** (AKM.txt 30757): `P(t, x, y) := u_y(x, t)` for
`t > 0`, `u_y` the column with pole `y`; `0` for `t ≤ 0`. -/
def green (u : Vec d → Vec d × ℝ → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  if 0 < t then u y (x, t) else 0

/-- `P(t, x, y) = u_y(x, t)` at positive times. -/
theorem green_of_pos {t : ℝ} (ht : 0 < t) (x y : Vec d) : green u t x y = u y (x, t) := by
  simp [green, ht]

/-- `P ≥ 0`. -/
theorem green_nonneg (hcol : ∀ y, IsGreenColumn a (u y) (Du y) y) (t : ℝ) (x y : Vec d) :
    0 ≤ green u t x y := by
  unfold green
  split_ifs with ht
  · exact (hcol y).nonneg (x, t) ht
  · exact le_rfl

/-- **The symmetry (E.3)** (AKM.txt 30757-30790): `P(t, x, y) = P(t, y, x)`. -/
theorem green_symm (hcol : ∀ y, IsGreenColumn a (u y) (Du y) y) {t : ℝ} (ht : 0 < t)
    (x y : Vec d) : green u t x y = green u t y x := by
  rw [green_of_pos ht, green_of_pos ht]
  exact ((hcol y).symm (hcol x) ht).symm

/-- **The Chapman-Kolmogorov identity** `P(s + t, x, y) = ∫ P(s, x, w) P(t, w, y) dw`. -/
theorem green_add (hcol : ∀ y, IsGreenColumn a (u y) (Du y) y) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x y : Vec d) :
    green u (s + t) x y = ∫ w, green u s x w * green u t w y := by
  rw [green_of_pos (add_pos hs ht), (hcol x).semigroup (hcol y) hs ht]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [green_symm hcol hs x w, green_of_pos hs, green_of_pos ht, mul_comm]

private theorem euclideanSq_nonneg_c (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem euclideanSq_sub_le_two_c (a b : Vec d) :
    euclideanSq (a - b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (a i + b i)]

private theorem euclideanSq_sub_comm_c (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- **The continuity of `P` on `(0, ∞) × ℝ^d × ℝ^d`** (part of Proposition E.1): by the symmetry
and the Chapman-Kolmogorov identity `P(t, x, y) = ∫ u_w(x, t/2) u_w(y, t/2) dw`; each integrand
is continuous in `(t, x, y)` and, near `(t₀, x₀, y₀)`, it is at most a Gaussian centred at `x₀`
by (E.30) (dominated convergence). -/
theorem continuousOn_green (hcol : ∀ y, IsGreenColumn a (u y) (Du y) y) {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α)
    (hG : ∀ (y x : Vec d) (t : ℝ), 0 < t →
      u y (x, t) ≤ C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :
    ContinuousOn (fun p : ℝ × Vec d × Vec d => green u p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t₀, x₀, y₀⟩ ⟨ht₀, -⟩
  have ht₀ : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  set U : Set (ℝ × Vec d × Vec d) :=
    Ioo (t₀ / 2) (2 * t₀) ×ˢ ({x | euclideanNorm (x - x₀) < 1} ×ˢ univ) with hUdef
  have hUo : IsOpen U := isOpen_Ioo.prod ((isOpen_lt
    (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const).prod isOpen_univ)
  have hx₀ : euclideanNorm (x₀ - x₀) < 1 := by
    rw [sub_self]
    simp [euclideanNorm, euclideanSq, dot]
  have hU : U ∈ 𝓝 (t₀, x₀, y₀) := hUo.mem_nhds ⟨⟨by linarith, by linarith⟩, hx₀, mem_univ _⟩
  set F : ℝ × Vec d × Vec d → Vec d → ℝ := fun p w => u w (p.2.1, p.1 / 2) * u w (p.2.2, p.1 / 2)
    with hFdef
  have hFeq : ∀ p : ℝ × Vec d × Vec d, 0 < p.1 → ∀ w,
      F p w = green u (p.1 / 2) p.2.1 w * green u (p.1 / 2) w p.2.2 := by
    intro p hp w
    have hp2 : 0 < p.1 / 2 := half_pos hp
    rw [green_symm hcol hp2 w p.2.2, green_of_pos hp2, green_of_pos hp2]
  have heq : (fun p : ℝ × Vec d × Vec d => ∫ w, F p w) =ᶠ[𝓝 (t₀, x₀, y₀)]
      fun p => green u p.1 p.2.1 p.2.2 := by
    filter_upwards [hU] with p hp
    have hp : 0 < p.1 := by have := hp.1.1; linarith
    have hp2 : 0 < p.1 / 2 := half_pos hp
    rw [show p.1 = p.1 / 2 + p.1 / 2 by ring, green_add hcol hp2 hp2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hFeq p hp w]
  refine ContinuousAt.congr ?_ heq
  set b : ℝ := α / (8 * t₀) with hbdef
  have hb : 0 < b := by positivity
  set K₀ : ℝ := (C * (t₀ / 4) ^ (-(d : ℝ) / 2)) ^ 2 * Real.exp (α / (4 * t₀)) with hK₀def
  set bound : Vec d → ℝ := fun w => K₀ * Real.exp (-b * euclideanSq (w - x₀)) with hbounddef
  have hbound_int : Integrable bound :=
    ((integrable_exp_neg_mul_euclideanSq hb).comp_sub_right x₀).const_mul K₀
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [hU] with p hp
    have hp : 0 < p.1 := by have := hp.1.1; linarith
    have hp2 : 0 < p.1 / 2 := half_pos hp
    have hc : Continuous (fun w => u p.2.1 (w, p.1 / 2) * u p.2.2 (w, p.1 / 2)) :=
      ((hcol p.2.1).continuous_slice hp2).mul ((hcol p.2.2).continuous_slice hp2)
    refine hc.aestronglyMeasurable.congr (Eventually.of_forall fun w => ?_)
    simp only [hFeq p hp w, green_of_pos hp2]
    rw [(hcol w).symm (hcol p.2.1) hp2]
  · filter_upwards [hU] with p hp
    refine Eventually.of_forall fun w => ?_
    have h1 := hp.1.1
    have h2 := hp.1.2
    have hx : euclideanNorm (p.2.1 - x₀) < 1 := hp.2.1
    have hp0 : 0 < p.1 := by linarith
    have hp2 : 0 < p.1 / 2 := half_pos hp0
    have hq := euclideanSq_nonneg_c (p.2.1 - w)
    have hx2 : euclideanSq (p.2.1 - x₀) < 1 := by
      have e : euclideanSq (p.2.1 - x₀) = euclideanNorm (p.2.1 - x₀) ^ 2 :=
        (Real.sq_sqrt (euclideanSq_nonneg_c _)).symm
      have hn : 0 ≤ euclideanNorm (p.2.1 - x₀) := Real.sqrt_nonneg _
      rw [e]
      nlinarith
    have htri : euclideanSq (w - x₀) ≤
        2 * euclideanSq (p.2.1 - w) + 2 * euclideanSq (p.2.1 - x₀) := by
      have h := euclideanSq_sub_le_two_c (w - p.2.1) (x₀ - p.2.1)
      rw [show w - p.2.1 - (x₀ - p.2.1) = w - x₀ by abel, euclideanSq_sub_comm_c w p.2.1,
        euclideanSq_sub_comm_c x₀ p.2.1] at h
      exact h
    have hexp : Real.exp (-α * euclideanSq (p.2.1 - w) / (4 * (p.1 / 2))) ≤
        Real.exp (α / (4 * t₀)) * Real.exp (-b * euclideanSq (w - x₀)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : -α * euclideanSq (p.2.1 - w) / (4 * (p.1 / 2)) ≤
          -α * euclideanSq (p.2.1 - w) / (4 * t₀) := by
        rw [neg_mul, neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith))
      have key : α / (4 * t₀) + -b * euclideanSq (w - x₀) -
          (-α * euclideanSq (p.2.1 - w) / (4 * t₀)) =
          α * (2 * euclideanSq (p.2.1 - w) + 2 - euclideanSq (w - x₀)) / (8 * t₀) := by
        rw [hbdef]
        field_simp
        ring
      have hk : 0 ≤ α * (2 * euclideanSq (p.2.1 - w) + 2 - euclideanSq (w - x₀)) / (8 * t₀) :=
        div_nonneg (mul_nonneg hα.le (by linarith)) (by positivity)
      linarith
    have hpow : (p.1 / 2) ^ (-(d : ℝ) / 2) ≤ (t₀ / 4) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
    have hu1 : u w (p.2.1, p.1 / 2) ≤
        C * (t₀ / 4) ^ (-(d : ℝ) / 2) *
          (Real.exp (α / (4 * t₀)) * Real.exp (-b * euclideanSq (w - x₀))) :=
      (hG w p.2.1 (p.1 / 2) hp2).trans (by gcongr)
    have hexp1 : Real.exp (-α * euclideanSq (p.2.2 - w) / (4 * (p.1 / 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ α * euclideanSq (p.2.2 - w) / (4 * (p.1 / 2)) :=
        div_nonneg (mul_nonneg hα.le (euclideanSq_nonneg_c _)) (by positivity)
      rw [neg_mul, neg_div]; linarith
    have hu2 : u w (p.2.2, p.1 / 2) ≤ C * (t₀ / 4) ^ (-(d : ℝ) / 2) :=
      (hG w p.2.2 (p.1 / 2) hp2).trans (by
        calc C * (p.1 / 2) ^ (-(d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (p.2.2 - w) / (4 * (p.1 / 2)))
            ≤ C * (t₀ / 4) ^ (-(d : ℝ) / 2) * 1 := by gcongr
          _ = C * (t₀ / 4) ^ (-(d : ℝ) / 2) := mul_one _)
    have hn1 := (hcol w).nonneg (p.2.1, p.1 / 2) hp2
    have hn2 := (hcol w).nonneg (p.2.2, p.1 / 2) hp2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn1 hn2)]
    calc u w (p.2.1, p.1 / 2) * u w (p.2.2, p.1 / 2)
        ≤ (C * (t₀ / 4) ^ (-(d : ℝ) / 2) *
            (Real.exp (α / (4 * t₀)) * Real.exp (-b * euclideanSq (w - x₀)))) *
          (C * (t₀ / 4) ^ (-(d : ℝ) / 2)) :=
          mul_le_mul hu1 hu2 hn2 (by positivity)
      _ = bound w := by
          simp only [hbounddef, hK₀def]
          ring
  · refine Eventually.of_forall fun w => ?_
    have hc : ContinuousAt (u w) (x₀, t₀ / 2) :=
      (hcol w).continuousOn.continuousAt (prod_mem_nhds univ_mem (Ioi_mem_nhds (half_pos ht₀)))
    have hc' : ContinuousAt (u w) (y₀, t₀ / 2) :=
      (hcol w).continuousOn.continuousAt (prod_mem_nhds univ_mem (Ioi_mem_nhds (half_pos ht₀)))
    have g1 : ContinuousAt (fun p : ℝ × Vec d × Vec d => (p.2.1, p.1 / 2)) (t₀, x₀, y₀) := by
      fun_prop
    have g2 : ContinuousAt (fun p : ℝ × Vec d × Vec d => (p.2.2, p.1 / 2)) (t₀, x₀, y₀) := by
      fun_prop
    exact (hc.comp_of_eq g1 rfl).mul (hc'.comp_of_eq g2 rfl)

/-- `P` is measurable on `ℝ × ℝ^d × ℝ^d`. -/
theorem measurable_green (hcol : ∀ y, IsGreenColumn a (u y) (Du y) y) {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α)
    (hG : ∀ (y x : Vec d) (t : ℝ), 0 < t →
      u y (x, t) ≤ C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :
    Measurable (fun p : ℝ × Vec d × Vec d => green u p.1 p.2.1 p.2.2) := by
  have h := (continuousOn_green hcol hC hα hG).measurable_piecewise (continuousOn_const (c := 0))
    (measurableSet_Ioi.prod MeasurableSet.univ)
  convert h using 1
  funext p
  by_cases hp : 0 < p.1
  · simp [Set.piecewise, hp]
  · simp [Set.piecewise, hp, green]

end Family

end PropositionE1

end QSH
