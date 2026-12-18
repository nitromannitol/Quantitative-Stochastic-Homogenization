import QuantitativeStochasticHomogenization.AppB.DirichletCone
import QuantitativeStochasticHomogenization.AppB.DirichletStrip
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch04.Sec01.EuclideanLipschitz
import QuantitativeStochasticHomogenization.Ch04.Sec01.GramSpace
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import PDEFoundation.Sobolev.Cutoff.Ball

/-!
# Exceptional sets at the boundary of a Lipschitz domain

In Proposition B.16, a strip accounting for at most a fraction θ of the
energy leaves an interior radius proportional to θ. The proportion depends
only on dimension and the chart. There is no boundary Hölder exponent.
-/

open MeasureTheory Set
namespace QSH.Dirichlet

variable {d : ℕ} {U N : Set (Vec d)} {z e : Vec d} {L r : ℝ}

private theorem cutoff (z : Vec d) (hr : 0 < r) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ ball z (5*r/4) ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ball z r, χ x = 1) ∧ ∀ x, euclideanNorm (gradient χ x) ≤ 128/r := by
  let c := PDE.quantitativeBallCutoff z hr.le (show r < 5*r/4 by linarith)
  refine ⟨c.toFun, c.smooth, ?_, fun x => ⟨c.nonneg x, c.le_one x⟩, ?_, ?_⟩
  · rw [ball_eq_euclideanBall z (show 0 < 5*r/4 by positivity)]
    exact c.tsupport_subset
  · rw [ball_eq_euclideanBall z hr]
    exact c.eq_one_on_inner
  · intro x
    rw [euclideanNorm_eq_vecEuclideanNorm, ← classicalGradient_eq_gradient]
    exact (c.gradient_bound x).trans_eq (by field_simp; ring)

private theorem shift_margin {v : Vec d} (_hr : 0 < r)
    (hv : ((d : ℝ) + 1) * ‖v‖ ≤ r/4) :
    ∀ x ∈ ball z (3*r/2), ∀ y : Vec d, ‖y‖ ≤ 2 * ‖v‖ → x + y ∈ ball z (2*r) := by
  intro x hx y hy
  have h := (euclideanNorm_le_dimension_mul_norm y).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))
  have ht := euclideanNorm_sub_le_sub_add (x+y) z x
  rw [add_sub_cancel_left] at ht
  change euclideanNorm (x-z) < 3*r/2 at hx
  change euclideanNorm (x+y-z) < 2*r
  linarith

private theorem cutoff_shift {v : Vec d} (hv : euclideanNorm v ≤ r/4)
    {χ : Vec d → ℝ} (hc : tsupport χ ⊆ ball z (5*r/4)) :
    ∀ x, x + v ∈ tsupport χ → x ∈ ball z (3*r/2) := by
  intro x hx
  have h := euclideanNorm_sub_le_sub_add x z (x+v)
  rw [euclideanNorm_sub_comm x (x+v), add_sub_cancel_left] at h
  have hx' : euclideanNorm (x+v-z) < 5*r/4 := hc hx
  change euclideanNorm (x-z) < 3*r/2
  linarith

private theorem cutoff_increment {v : Vec d} {h : ℝ} (hr : 0 < r) (hv : euclideanNorm v ≤ h)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hd : ∀ x, euclideanNorm (gradient χ x) ≤ 128/r) (x : Vec d) :
    χ (x+v) - χ x ≤ 128/r * h := by
  have h' := abs_sub_le_of_euclideanNorm_gradient_le (x := x) (y := x+v)
    (fun _ _ => (hχ.differentiable (by simp)) _) (fun _ _ => hd _)
  rw [add_sub_cancel_left, mul_comm] at h'
  exact (le_abs_self _).trans (h'.trans (mul_le_mul_of_nonneg_left hv (by positivity)))

/-- The inner radius at displacement fraction θ. -/
noncomputable def layerRadius (d : ℕ) (L r θ : ℝ) : ℝ :=
  (θ*r/384/((d : ℝ)+1))/L

theorem layer (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (h : Inward U N L e) (hL : 1 ≤ L) (he : euclideanNorm e = 1)
    (hr : 0 < r) (hn : ball z (3*r) ⊆ N)
    {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 univ u g) (h0 : ∀ x ∉ U, u x = 0 ∧ g x = 0)
    (hh : ∀ w G, H01 (ball z (2*r) ∩ U) w G →
      (∫ x in ball z (2*r) ∩ U, dot (g x) (G x)) = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ E : Set (Vec d), MeasurableSet E ∧
      (∫ x in E, euclideanSq (g x)) ≤ θ * ∫ x in ball z (2*r), euclideanSq (g x) ∧
      ∀ x ∈ ball z r, x ∉ E → ball x (layerRadius d L r θ) ⊆ U := by
  let b := θ*r/384
  let t := b / ((d : ℝ) + 1)
  let v := t • e
  have hb0 : 0 < b := by unfold b; positivity
  have hb1 : b ≤ r/4 := by unfold b; nlinarith
  have ht : 0 < t := by unfold t; positivity
  have htb : t ≤ b := div_le_self hb0.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have htr : t ≤ r := by linarith
  have hv : euclideanNorm v = t := by
    rw [show v = t • e from rfl, euclideanNorm_smul_abs, abs_of_pos ht, he, mul_one]
  have hvb : ((d : ℝ)+1) * ‖v‖ ≤ b := by
    refine (mul_le_mul_of_nonneg_left ((pi_norm_le_euclideanNorm v).trans_eq hv)
      (by positivity : (0 : ℝ) ≤ (d : ℝ)+1)).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hinside (x : Vec d) (hx : x ∈ ball z (2*r)) (hm : x-v ∈ U) :
      ball x (t/L) ⊆ U := h.interior_ball hL he hn hx ht htr hm
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have htL : 0 < t/L := div_pos ht hL0
  let E := ball z r \ ((fun x => x-v) ⁻¹' U)
  have hE : MeasurableSet E :=
    (measurableSet_ball _ _).diff (hU.1.measurableSet.preimage (measurable_id.sub measurable_const))
  refine ⟨E, hE, ?_, ?_⟩
  · obtain ⟨χ, hχ, hc, hp, hone, hd⟩ := cutoff z hr
    have hc' : tsupport χ ⊆ ball z (3*r/2) :=
      fun x hx => (show euclideanNorm (x-z) < 5*r/4 from hc hx).trans (by linarith)
    have hle : (d : ℝ) * ‖v‖ ≤ b := by nlinarith [norm_nonneg v]
    have hest := strip_energy hU hb (isOpen_ball z (2*r)) (isBounded_ball _ _) hu h0 hh
      (v := v) (fun x hx hm => hinside x hx hm (mem_ball_self x htL)) hb0
      (show 0 ≤ 128/r by positivity) hle hE (fun _ hx => hx.2)
      (measurableSet_ball z (3*r/2)) (shift_margin hr (hvb.trans hb1)) hχ hc'
      (cutoff_shift (hv.le.trans (htb.trans hb1)) hc) hp (fun x hx => hone x hx.1)
      (cutoff_increment hr (hv.le.trans htb) hχ hd) hd
    rwa [show 3 * (128/r) * b = θ by unfold b; field_simp; ring] at hest
  · intro x hx hxE
    have hx' : x ∈ ball z (2*r) :=
      (show euclideanNorm (x-z) < r from hx).trans (by linarith)
    exact hinside x hx' (by by_contra hn'; exact hxE ⟨hx, hn'⟩)

end QSH.Dirichlet
