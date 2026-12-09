import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Section 9.1: the computation of the proof of Lemma 9.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 9.1, proof of Lemma 9.8, AKM.txt 22376-22405. The printed proof is a computation for the
solution `u` of (9.1): with
`f(t) := ∫_{ℝ^d} u(t, y) P̄(s + t₂ - t, x - y) dy` for `t ∈ (0, s + t₂)`,
* (22381-22383) `∂ₜf(t) = ∫ ∂ₜu(t, y) P̄(s + t₂ - t, x - y) - u(t, y) ∂ₜP̄(s + t₂ - t, x - y) dy`;
* (22386-22390) by the equation for `u`,
  `∫ ∂ₜu P̄ = ∫ (ā - a(y))∇u · ∇P̄ - ∫ ∇u · ā∇P̄`;
* (22391-22393) `- ∫ ∇u · ā∇P̄ = ∫ u ∂ₜP̄`;
* (22403-22404) "combining the two previous displays and integrating over the interval `(t₁, t₂)`".

`lemma98_computation` is this computation for a function `u` with a time derivative `ut` and a
spatial gradient `Du`, a coefficient field `a`, a constant symmetric matrix `Ā`, and a kernel `Pb`
(to be `homogenizedHeatKernel ā`) with time derivative `Pbt`. Every property the computation uses
is a hypothesis, named with the book line where it is used:
* `hu_t`, `hPb_t`, `hu_meas`, `hut_meas`, `hPb_cont`, `hf_int`, `hbound`, `hF_int`: the
  differentiation under the integral of 22381-22383 (the book does not state the bounds; for the
  solution (9.2) they come from the bounds of Appendix E on `P` and `∇_yP`). FILL: `f` is
  differentiated on the open interval `(t₁/2, t₂ + s/2)` around `[t₁, t₂]`, where `s + t₂ - t > s/2`;
  the book's `(0, s + t₂)` is only where `f` is defined, and a bound uniform up to `t = s + t₂` would
  fail for `P̄`, whose time derivative blows up as its time argument tends to `0`;
* `heq`: the equation (9.1) for `u` tested with `y ↦ P̄(s + t₂ - t, x - y)` (22386-22388);
* `hint_a`, `hint_A`, `huPbt_int`: the integrability of the terms of the split (22388-22393);
* `hA`: `ā` is symmetric (22390: `∇u · a∇P̄` read as `a∇u · ∇P̄`);
* `hweak`: `Du` is the gradient of `u` tested with the field `ā∇[P̄(s + t₂ - t, x - ·)]`
  (22391-22393, the integration by parts);
* `hkernel`: the equation of `P̄`, `∇_y · (ā∇_y[P̄(τ, x - y)]) = ∂_τP̄(τ, x - y)` (22391-22393);
* `hderiv_int`: the integrability in time of `∂ₜf` on `(t₁, t₂)` (22404).
The gradient of `y ↦ P̄(s + t₂ - t, x - y)` is taken in `y`, as in `lemma_9_8_statement` (the
sign of lc-coord's ruling on (9.38)).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `dot (A *ᵥ v) w = dot v (A *ᵥ w)` for a symmetric matrix `A`. -/
private theorem dot_mulVec_left_eq_of_transpose_eq {A : Mat d} (hA : A.transpose = A) (v w : Vec d) :
    dot (A.mulVec v) w = dot v (A.mulVec w) := by
  have h : dot (A.mulVec v) w = dot v (A.transpose.mulVec w) := by
    unfold dot Matrix.mulVec dotProduct
    simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, hA]

/-- `dot ((B - C) *ᵥ v) w = dot (B *ᵥ v) w - dot (C *ᵥ v) w`. -/
private theorem dot_sub_mulVec (B C : Mat d) (v w : Vec d) :
    dot ((B - C).mulVec v) w = dot (B.mulVec v) w - dot (C.mulVec v) w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_mulVec]
  simp only [Pi.sub_apply]
  ring

/-- **The computation of the proof of Lemma 9.8** (AKM.txt 22376-22405), (9.38):
`∫ u(t₂, y) P̄(s, x - y) dy = ∫ u(t₁, y) P̄(s + t₂ - t₁, x - y) dy
  + ∫_{t₁}^{t₂} ∫ (ā - a(y)) ∇u(t, y) · ∇_y[P̄(s + t₂ - t, x - y)] dy dt`,
for a function `u` with the properties the printed computation uses (see the module docstring). -/
theorem lemma98_computation (u ut : ℝ → Vec d → ℝ) (Du : ℝ → Vec d → Vec d) (a : Vec d → Mat d)
    (A : Mat d) (Pb Pbt : ℝ → Vec d → ℝ) {t₁ s t₂ : ℝ} (ht₁ : 0 < t₁) (hs : 0 < s)
    (h12 : t₁ ≤ t₂) (x : Vec d)
    -- 22381-22383: differentiation under the integral
    (hu_t : ∀ y, ∀ t ∈ Ioo (t₁ / 2) (t₂ + s / 2), HasDerivAt (fun τ => u τ y) (ut t y) t)
    (hPb_t : ∀ z, ∀ τ : ℝ, 0 < τ → HasDerivAt (fun σ => Pb σ z) (Pbt τ z) τ)
    (hu_meas : ∀ t ∈ Ioo (t₁ / 2) (t₂ + s / 2), AEStronglyMeasurable (u t) volume)
    (hut_meas : ∀ t ∈ Ioo (t₁ / 2) (t₂ + s / 2), AEStronglyMeasurable (ut t) volume)
    (hPb_cont : ∀ τ : ℝ, 0 < τ → Continuous (Pb τ) ∧ Continuous (Pbt τ))
    (hf_int : ∀ t ∈ Ioo (t₁ / 2) (t₂ + s / 2), Integrable (fun y => u t y * Pb (s + t₂ - t) (x - y)))
    (F : Vec d → ℝ) (hF_int : Integrable F)
    (hbound : ∀ y, ∀ t ∈ Ioo (t₁ / 2) (t₂ + s / 2),
      |ut t y * Pb (s + t₂ - t) (x - y) - u t y * Pbt (s + t₂ - t) (x - y)| ≤ F y)
    -- 22386-22388: the equation for `u`
    (heq : ∀ t ∈ Icc t₁ t₂, ∫ y, ut t y * Pb (s + t₂ - t) (x - y) =
      -∫ y, dot ((a y).mulVec (Du t y)) (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y))
    -- 22388-22390: the split, with `ā` symmetric
    (hint_a : ∀ t ∈ Icc t₁ t₂, Integrable (fun y =>
      dot ((a y).mulVec (Du t y)) (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y)))
    (hint_A : ∀ t ∈ Icc t₁ t₂, Integrable (fun y =>
      dot (Du t y) (A.mulVec (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y))))
    (hA : A.transpose = A)
    (huPbt_int : ∀ t ∈ Icc t₁ t₂, Integrable (fun y => u t y * Pbt (s + t₂ - t) (x - y)))
    -- 22391-22393: the integration by parts and the equation of `P̄`
    (hweak : ∀ t ∈ Icc t₁ t₂,
      ∫ y, dot (Du t y) (A.mulVec (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y)) =
        -∫ y, u t y * ∑ i : Fin d, coordinateDerivative i
          (fun y' => A.mulVec (gradient (fun y'' => Pb (s + t₂ - t) (x - y'')) y') i) y)
    (hkernel : ∀ τ : ℝ, 0 < τ → ∀ y, ∑ i : Fin d, coordinateDerivative i
        (fun y' => A.mulVec (gradient (fun y'' => Pb τ (x - y'')) y') i) y = Pbt τ (x - y))
    -- 22404: integrating over `(t₁, t₂)`
    (hderiv_int : IntervalIntegrable (fun t => ∫ y, dot ((A - a y).mulVec (Du t y))
        (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y)) volume t₁ t₂) :
    ∫ y, u t₂ y * Pb s (x - y) =
      (∫ y, u t₁ y * Pb (s + t₂ - t₁) (x - y)) +
        ∫ t in t₁..t₂, ∫ y, dot ((A - a y).mulVec (Du t y))
          (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y) := by
  set f : ℝ → ℝ := fun t => ∫ y, u t y * Pb (s + t₂ - t) (x - y) with hf
  set g : ℝ → ℝ := fun t => ∫ y, dot ((A - a y).mulVec (Du t y))
    (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y) with hg
  have hI : Icc t₁ t₂ ⊆ Ioo (t₁ / 2) (t₂ + s / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- 22381-22383: `∂ₜf = ∫ ∂ₜu P̄ - u ∂ₜP̄`
  have hdf : ∀ t ∈ Ioo (t₁ / 2) (t₂ + s / 2),
      Integrable (fun y => ut t y * Pb (s + t₂ - t) (x - y) - u t y * Pbt (s + t₂ - t) (x - y)) ∧
      HasDerivAt f
        (∫ y, (ut t y * Pb (s + t₂ - t) (x - y) - u t y * Pbt (s + t₂ - t) (x - y))) t := by
    intro t ht
    have hτ : ∀ r ∈ Ioo (t₁ / 2) (t₂ + s / 2), 0 < s + t₂ - r := fun r hr => by
      linarith [hr.2]
    have hmeasF : ∀ r ∈ Ioo (t₁ / 2) (t₂ + s / 2),
        AEStronglyMeasurable (fun y => u r y * Pb (s + t₂ - r) (x - y)) volume := fun r hr =>
      (hu_meas r hr).mul ((hPb_cont _ (hτ r hr)).1.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hmeasF' : AEStronglyMeasurable (fun y => ut t y * Pb (s + t₂ - t) (x - y) -
        u t y * Pbt (s + t₂ - t) (x - y)) volume :=
      ((hut_meas t ht).mul ((hPb_cont _ (hτ t ht)).1.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).sub
      ((hu_meas t ht).mul ((hPb_cont _ (hτ t ht)).2.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t₁ / 2) (t₂ + s / 2))
      (F := fun r y => u r y * Pb (s + t₂ - r) (x - y))
      (F' := fun r y => ut r y * Pb (s + t₂ - r) (x - y) - u r y * Pbt (s + t₂ - r) (x - y))
      (bound := F) (isOpen_Ioo.mem_nhds ht)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hmeasF) (hf_int t ht) hmeasF'
      (Eventually.of_forall fun y r hr => by
        rw [Real.norm_eq_abs]; exact hbound y r hr) hF_int
      (Eventually.of_forall fun y r hr => ?_)
    have hP : HasDerivAt (fun σ => Pb (s + t₂ - σ) (x - y)) (Pbt (s + t₂ - r) (x - y) * (-1)) r :=
      (hPb_t (x - y) _ (hτ r hr)).comp r ((hasDerivAt_id r).const_sub (s + t₂))
    convert (hu_t y r hr).mul hP using 1
    ring
  -- 22386-22393: `∂ₜf = ∫ (ā - a)∇u · ∇P̄` on `[t₁, t₂]`
  have hval : ∀ t ∈ Icc t₁ t₂,
      ∫ y, (ut t y * Pb (s + t₂ - t) (x - y) - u t y * Pbt (s + t₂ - t) (x - y)) = g t := by
    intro t ht
    have hτ : 0 < s + t₂ - t := by linarith [ht.2]
    have hD := (hdf t (hI ht)).1
    have hut_int : Integrable (fun y => ut t y * Pb (s + t₂ - t) (x - y)) := by
      convert hD.add (huPbt_int t ht) using 1
      funext y
      simp only [Pi.add_apply]
      ring
    -- the equation for `u` (22386-22388)
    rw [integral_sub hut_int (huPbt_int t ht), heq t ht]
    -- the split (22388-22390)
    have hsplit : (fun y => dot ((A - a y).mulVec (Du t y))
        (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y)) = fun y =>
        dot (Du t y) (A.mulVec (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y)) -
          dot ((a y).mulVec (Du t y)) (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y) := by
      funext y
      rw [dot_sub_mulVec, dot_mulVec_left_eq_of_transpose_eq hA]
    have hg' : g t = (∫ y, dot (Du t y) (A.mulVec (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y))) -
        ∫ y, dot ((a y).mulVec (Du t y)) (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y) := by
      rw [hg]
      simp only
      rw [hsplit, integral_sub (hint_A t ht) (hint_a t ht)]
    -- the integration by parts and the equation of `P̄` (22391-22393)
    have hibp : ∫ y, dot (Du t y) (A.mulVec (gradient (fun y' => Pb (s + t₂ - t) (x - y')) y)) =
        -∫ y, u t y * Pbt (s + t₂ - t) (x - y) := by
      rw [hweak t ht]
      simp_rw [hkernel _ hτ]
    rw [hg', hibp]
    ring
  -- 22403-22404: integrating over `(t₁, t₂)`
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := g)
    (fun t ht => by
      rw [uIcc_of_le h12] at ht
      exact hval t ht ▸ (hdf t (hI ht)).2) hderiv_int
  have hf2 : f t₂ = ∫ y, u t₂ y * Pb s (x - y) := by
    rw [hf]
    simp only [add_sub_cancel_right]
  rw [← hf2, hFTC]
  change f t₂ = f t₁ + (f t₂ - f t₁)
  exact (add_sub_cancel (f t₁) (f t₂)).symm

end QSH
