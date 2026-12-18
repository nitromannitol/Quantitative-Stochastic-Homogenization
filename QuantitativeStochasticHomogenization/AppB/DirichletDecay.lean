import QuantitativeStochasticHomogenization.AppB.DirichletPointwise
import QuantitativeStochasticHomogenization.AppB.DirichletLayers
import QuantitativeStochasticHomogenization.AppB.DirichletExterior
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds

/-!
# Pointwise control off an exceptional set of prescribed energy

For Proposition B.16 the factor θ⁻¹ arises from the single scale ratio in
the gradient estimate. Interior points use the gradient mean inequality
directly. When the fixed interior ball fails, use the exterior portion and
the mean inequality for the square of the solution across the boundary.
-/

open MeasureTheory Set Filter

namespace QSH.Dirichlet

variable {d : ℕ} {z : Vec d} {L r : ℝ}

private theorem interior_case {g : Vec d → Vec d} {x : Vec d}
    (hr : 0 < r) (hx : x ∈ ball z r)
    (hg : MemLp g 2 (volume.restrict (ball z (2*r))))
    (hm : euclideanSq (g x) ≤ ⨍ y in ball x (r/4), euclideanSq (g y)) :
    euclideanNorm (g x) ≤ Real.sqrt (8^d) * vectorRms volume (ball z (2*r)) g := by
  have h := rms_small (memLp_two_euclideanNorm hg) hr hx
  rw [scalarRms_euclideanNorm_eq_vectorRms, scalarRms_euclideanNorm_eq_vectorRms] at h
  exact (Real.sqrt_le_sqrt hm).trans h

private theorem radius_le {d : ℕ} {θ : ℝ} (hL : 1 ≤ L) (hr : 0 < r)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) : 0 < layerRadius d L r θ ∧ layerRadius d L r θ ≤ r/4 := by
  have hl := zero_lt_one.trans_le hL
  unfold layerRadius
  refine ⟨by positivity, (div_le_self (by positivity) hL).trans ?_⟩
  exact (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    (by nlinarith)

private theorem boundary_factor {d : ℕ} {C P J θ M : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hl : 0 < L) :
    C * ((layerRadius d L r θ)⁻¹ * (J * (P * (2 ^ d * 2 * (2*r) * M)))) =
      (C * (384 * ((d : ℝ)+1) * L) * J * P * (2 ^ d * 4)) * θ⁻¹ * M := by
  unfold layerRadius
  field_simp
  ring

theorem energy_tail (d : ℕ) [NeZero d] {L : ℝ} (hL : 1 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U N : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
      ∀ e : Vec d, euclideanNorm e = 1 → Inward U N L e →
      ∀ (z : Vec d) (r : ℝ), 0 < r → ball z (3*r) ⊆ N →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 univ u g → (∀ y ∉ U, u y = 0 ∧ g y = 0) →
      (∀ w G, H01 (ball z (2*r) ∩ U) w G →
        (∫ y in ball z (2*r) ∩ U, dot (g y) (G y)) = 0) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ E : Set (Vec d), MeasurableSet E ∧
        (∫ y in E, euclideanSq (g y)) ≤ θ * ∫ y in ball z (2*r), euclideanSq (g y) ∧
        ∀ᵐ x ∂volume.restrict (ball z r), x ∉ E →
          euclideanNorm (g x) ≤ K * θ⁻¹ * vectorRms volume (ball z (2*r)) g := by
  obtain ⟨C,hC,hgrad⟩ := gradient_bound (d := d)
  have hl := zero_lt_one.trans_le hL
  let J := Real.sqrt ((8 : ℝ)^d)
  let P := 1 + ((1/(8*L)) ^ d) ^ (-(1 : ℝ)/2)
  let A := C * (384 * ((d : ℝ)+1) * L) * J * P * ((2 : ℝ)^d * 4)
  refine ⟨max J A, lt_max_of_lt_left (by unfold J; positivity), ?_⟩
  intro V W hV hb ν hν h y R hR hn f G hf h0 hh θ hθ hθ1
  obtain ⟨E,hE,he,hs⟩ := layer hV hb h hL hν hR hn hf.h1 h0 hh hθ hθ1
  refine ⟨E,hE,he,?_⟩
  have hpt := hgrad V _ hV hb (isOpen_ball y (2*R)) (isBounded_ball _ _) f G hf h0 hh
  have hpt' := interior_gradient_mean hf.h1 hh
  have hbig := hf.h1.mono (subset_univ (ball y (2*R)))
  have hM := vectorRms_nonneg (ball y (2*R)) G
  filter_upwards [ae_restrict_mem (measurableSet_ball y R), ae_restrict_of_ae hpt,
    ae_restrict_of_ae hpt'] with x hx h1 h2
  intro hne
  have hx' : euclideanNorm (x-y) < R := hx
  have hsub : ball x (R/2) ⊆ ball y (2*R) := ball_subset_ball_of_norm (by linarith)
  by_cases hi : ball x (R/4) ⊆ V
  · have hsub' : ball x (R/4) ⊆ ball y (2*R) ∩ V :=
      subset_inter (ball_subset_ball_of_norm (by linarith)) hi
    refine (interior_case hR hx hbig.2.1 (h2 _ (by positivity) hsub')).trans ?_
    apply mul_le_mul_of_nonneg_right _ hM
    exact (le_max_left J A).trans (le_mul_of_one_le_right
      ((Real.sqrt_nonneg _).trans (le_max_left J A)) ((one_le_inv₀ hθ).mpr hθ1))
  · have hp := exterior_poincare hL hR (h.exterior hL hν hR hn hx hi) hbig
      (fun w hw => (h0 w hw).1)
    obtain ⟨ha,hab⟩ := radius_le (d := d) hL hR hθ hθ1
    refine (h1 _ _ _ ha hab (by linarith) hsub (hs x hx hne)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((rms_small hbig.1 hR hx).trans
        (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))) (inv_nonneg.mpr ha.le)) hC.le).trans ?_
    rw [boundary_factor hR hθ hl]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right J A) (by positivity)) hM

end QSH.Dirichlet
