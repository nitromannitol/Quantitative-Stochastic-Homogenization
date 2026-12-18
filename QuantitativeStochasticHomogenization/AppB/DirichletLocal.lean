import QuantitativeStochasticHomogenization.AppB.DirichletApproximation
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma72Center

/-!
# Higher integrability on a chart for Proposition B.16

Apply Lemma 7.2 at an intermediate exponent between p and 3. Work with
unnormalized norms after the lemma, keeping the radius dependence explicit
in a finite constant for each fixed chart.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {z : Vec d} {R : ℝ}

private theorem raw_bound (z : Vec d) (hR : 0 < R) (p C : ℝ≥0∞) (hc : C ≠ ⊤) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g : Vec d → ℝ,
      PDE.eLpMeanNormOn (ball z (R/2)) p f ≤ C * (PDE.eLpMeanNormOn (ball z R) 2 f +
        PDE.eLpMeanNormOn (ball z R) p g) →
      eLpNorm f p (volume.restrict (ball z (R/2))) ≤
        D * (eLpNorm f 2 volume + eLpNorm g p volume) := by
  let A := volume (ball z (R/2)) ^ (1 / p).toReal
  let B := fun q : ℝ≥0∞ => (volume (ball z R))⁻¹ ^ (1 / q).toReal
  have ha : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (volume_ball_ne_top' _ _)
  have hb (q : ℝ≥0∞) : B q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.inv_ne_top.mpr (volume_ball_ne_zero' _ hR))
  refine ⟨A * (C * (B 2 + B p)), ENNReal.mul_ne_top ha (ENNReal.mul_ne_top hc
    (ENNReal.add_ne_top.mpr ⟨hb _,hb _⟩)), fun f g h => ?_⟩
  change PDE.eLpNormOn _ _ _ ≤ _
  rw [PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn (volume_ball_pos _ (by positivity))
    (volume_ball_lt_top _ _), mul_assoc A, mul_assoc C]
  refine mul_le_mul_right (h.trans (mul_le_mul_right ?_ _)) _
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (volume_ball_lt_top _ _),
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (volume_ball_lt_top _ _), add_mul]
  exact add_le_add (mul_le_mul_right ((eLpNorm_restrict_le _ _ _ _).trans
      (le_add_right le_rfl)) _)
    (mul_le_mul_right ((eLpNorm_restrict_le _ _ _ _).trans (le_add_left le_rfl)) _)

theorem local_bound [NeZero d] {U N : Set (Vec d)} {e : Vec d} {p L : ℝ}
    (hp : 2 < p) (hp3 : p < 3) (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hL : 1 ≤ L) (he : euclideanNorm e = 1) (hn : Inward U N L e)
    (hR : 0 < R) (hN : ball z (3*R) ⊆ N) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      MemLp F 2 volume → MemLp F (ENNReal.ofReal p) volume → H01 U u g →
      (∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) →
      eLpNorm (fun x => euclideanNorm (U.indicator g x)) (ENNReal.ofReal p)
        (volume.restrict (ball z (R/2))) ≤
      D * (eLpNorm (fun x => euclideanNorm (U.indicator g x)) 2 volume +
        eLpNorm (fun x => euclideanNorm (F x)) (ENNReal.ofReal p) volume) := by
  obtain ⟨q,hpq,hq3⟩ := exists_between hp3
  obtain ⟨A,hA,ha⟩ := approximations d hL (hp.trans hpq) hq3
  have hpq' := ENNReal.ofReal_lt_ofReal_iff (show 0 < q by linarith) |>.mpr hpq
  obtain ⟨δ,C,hδ,_,h⟩ := lemma_7_2_ball_center (d := d) hp hpq' hA
  obtain ⟨D,hD,hraw⟩ := raw_bound z hR (ENNReal.ofReal p) (ENNReal.ofReal C) ENNReal.ofReal_ne_top
  refine ⟨D,hD,fun u g F hF hFp hu heq => hraw _ _ ?_⟩
  have hg : MemLp (U.indicator g) 2 volume := by
    simpa using (zero_extend_univ hU.1 hb hu).2.1
  have hg' := memLp_two_euclideanNorm (hg.restrict (ball z R))
  have hF' := (memLp_euclideanNorm_of_coord (G := F) fun i => hFp.eval i).restrict (ball z R)
  refine (h δ hδ le_rfl z R hR _ _ hg' hF' ?_).2
  intro x r hr hrR hsub
  have hx : euclideanNorm (x-z) < R := hsub (mem_ball_self x (by positivity))
  have hs : ball x (3*r) ⊆ N :=
    (ball_subset_ball_of_norm (by linarith : euclideanNorm (x-z) + 3*r ≤ 3*R)).trans hN
  obtain ⟨f,hf,hbnd,herr⟩ := ha U N hU hb e he hn u g F hF hu heq x r hr hs
  exact ⟨f,hf,hbnd,herr.trans (le_add_right le_rfl)⟩

end QSH.Dirichlet
