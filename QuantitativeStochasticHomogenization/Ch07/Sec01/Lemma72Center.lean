import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma72
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation

/-!
# Lemma 7.2 on a ball with an arbitrary centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, Lemma 7.2. `lemma_7_2_ball` is stated on `B_R = B_R(0)`. Lemma 7.6 applies the lemma on
balls `B_R(z)` with `z` arbitrary: `lemma_7_2_ball_center` is the translated statement, with
hypotheses (7.6) and (7.7) on every ball `B_r(x)` with `B_{2r}(x) ⊆ B_R(z)` and conclusion (7.8) on
`B_{R/2}(z)`, and with the same constants `δ₀` and `C` (they depend on neither `z` nor `R`).

The proof composes `f`, `g` and the approximations `f_{x,r}` with the translation `y ↦ z + y`, which
preserves the normalized `L^p` norms (`eLpMeanNormOn_ball_add`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized `L^p` norm of `f(c + ·)` on `B_R(z')` is that of `f` on `B_R(z)`, `c + z' = z`. -/
theorem eLpMeanNormOn_ball_add {c z z' : Vec d} (hz : c + z' = z) (R : ℝ) (p : ℝ≥0∞)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (ball z R))) :
    PDE.eLpMeanNormOn (ball z' R) p (fun y => f (c + y)) = PDE.eLpMeanNormOn (ball z R) p f := by
  have hpre : (fun x : Vec d => x + c) ⁻¹' ball z R = ball z' R := by
    rw [← preimage_add_ball hz R]
    ext y
    simp [add_comm]
  have hf' : AEStronglyMeasurable f (PDE.normalizedVolumeOn (ball z R)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hf.smul_measure _
  have h := eLpMeanNormOn_comp_add c (measurableSet_ball' z R) p hf'
  rw [hpre] at h
  simpa only [add_comm c] using h

/-- Membership in `L^p` of `f(c + ·)` on `B_R(z')`, `c + z' = z`. -/
theorem memLp_ball_add {c z z' : Vec d} (hz : c + z' = z) {R : ℝ} {p : ℝ≥0∞} {f : Vec d → ℝ}
    (hf : MemLp f p (volume.restrict (ball z R))) :
    MemLp (fun y => f (c + y)) p (volume.restrict (ball z' R)) :=
  hf.comp_measurePreserving (measurePreserving_add_ball hz R)

/-- **Lemma 7.2 on `B_R(z)`.** The conclusion of `lemma_7_2_ball` holds on `B_{R/2}(z)` for the
hypotheses (7.6), (7.7) on every ball `B_r(x)` with `2r < R` and `B_{2r}(x) ⊆ B_R(z)`; the
constants `δ₀`, `C` are those of `lemma_7_2_ball`. -/
theorem lemma_7_2_ball_center {p A : ℝ} {q : ℝ≥0∞} (hp : 2 < p) (hpq : ENNReal.ofReal p < q)
    (hA : 1 ≤ A) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ f g : Vec d → ℝ, MemLp f 2 (volume.restrict (ball z R)) →
      MemLp g (ENNReal.ofReal p) (volume.restrict (ball z R)) →
      (∀ (x : Vec d) (r : ℝ), 0 < r → 2 * r < R → ball x (2 * r) ⊆ ball z R →
        ∃ fxr : Vec d → ℝ, MemLp fxr q (volume.restrict (ball x r)) ∧
          PDE.eLpMeanNormOn (ball x r) q fxr ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 g +
              ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 f ∧
          PDE.eLpMeanNormOn (ball x r) 2 (f - fxr) ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 g +
              ENNReal.ofReal δ * PDE.eLpMeanNormOn (ball x (2 * r)) 2 f) →
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball z (R / 2))) ∧
        PDE.eLpMeanNormOn (ball z (R / 2)) (ENNReal.ofReal p) f ≤
          ENNReal.ofReal C * (PDE.eLpMeanNormOn (ball z R) 2 f +
            PDE.eLpMeanNormOn (ball z R) (ENNReal.ofReal p) g) := by
  obtain ⟨δ₀, C, hδ₀, hC, hmain⟩ := lemma_7_2_ball (d := d) hp hpq hA
  refine ⟨δ₀, C, hδ₀, hC, fun δ hδ hδδ₀ z R hR f g hf hg hhyp => ?_⟩
  -- the translated functions
  have hsub : ∀ {x : Vec d} {ρ : ℝ}, ball x ρ ⊆ ball (0 : Vec d) R →
      ball (z + x) ρ ⊆ ball z R := by
    intro x ρ h y hy
    have hy' : y - z ∈ ball x ρ := by
      show euclideanNorm (y - z - x) < ρ
      rw [sub_sub]
      exact hy
    have := h hy'
    show euclideanNorm (y - z) < R
    simpa [ball] using this
  have hf' : MemLp (fun y => f (z + y)) 2 (volume.restrict (ball 0 R)) :=
    memLp_ball_add (add_zero z) hf
  have hg' : MemLp (fun y => g (z + y)) (ENNReal.ofReal p) (volume.restrict (ball 0 R)) :=
    memLp_ball_add (add_zero z) hg
  have hmeas : ∀ {h : Vec d → ℝ} {R' : ℝ} {x : Vec d} {ρ : ℝ},
      AEStronglyMeasurable h (volume.restrict (ball z R')) → ball (z + x) ρ ⊆ ball z R' →
      AEStronglyMeasurable h (volume.restrict (ball (z + x) ρ)) :=
    fun hh hs => hh.mono_measure (Measure.restrict_mono hs le_rfl)
  have key := hmain δ hδ hδδ₀ R hR (fun y => f (z + y)) (fun y => g (z + y)) hf' hg'
    (by
      intro x r hr hrR hball
      have hb := hsub hball
      obtain ⟨fxr, hfxr, hn1, hn2⟩ := hhyp (z + x) r hr hrR hb
      refine ⟨fun y => fxr (z + y), memLp_ball_add rfl hfxr, ?_, ?_⟩
      · have e1 := eLpMeanNormOn_ball_add (c := z) (z := z + x) (z' := x) rfl r q
          hfxr.aestronglyMeasurable
        have e2 := eLpMeanNormOn_ball_add (c := z) (z := z + x) (z' := x) rfl (2 * r) 2
          (hmeas hg.aestronglyMeasurable hb)
        have e3 := eLpMeanNormOn_ball_add (c := z) (z := z + x) (z' := x) rfl (2 * r) 2
          (hmeas hf.aestronglyMeasurable hb)
        rw [e1, e2, e3]
        exact hn1
      · have hfm : AEStronglyMeasurable (f - fxr) (volume.restrict (ball (z + x) r)) :=
          (hmeas hf.aestronglyMeasurable
            ((ball_subset_ball_two_mul (z + x) hr).trans hb)).sub hfxr.aestronglyMeasurable
        have e1 := eLpMeanNormOn_ball_add (c := z) (z := z + x) (z' := x) rfl r 2 hfm
        have e2 := eLpMeanNormOn_ball_add (c := z) (z := z + x) (z' := x) rfl (2 * r) 2
          (hmeas hg.aestronglyMeasurable hb)
        have e3 := eLpMeanNormOn_ball_add (c := z) (z := z + x) (z' := x) rfl (2 * r) 2
          (hmeas hf.aestronglyMeasurable hb)
        rw [e2, e3]
        refine le_of_eq_of_le ?_ hn2
        exact e1)
  obtain ⟨hmem, hnorm⟩ := key
  have hhalf : ball z (R / 2) ⊆ ball z R := by
    intro y hy
    have : euclideanNorm (y - z) < R / 2 := hy
    show euclideanNorm (y - z) < R
    linarith
  refine ⟨?_, ?_⟩
  · have h := memLp_ball_add (c := -z) (z := 0) (z' := z) (by simp) hmem
    simpa using h
  · have e0 := eLpMeanNormOn_ball_add (c := z) (z := z) (z' := 0) (add_zero z) (R / 2)
      (ENNReal.ofReal p) (f := f) (hf.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hhalf le_rfl))
    have e1 := eLpMeanNormOn_ball_add (c := z) (z := z) (z' := 0) (add_zero z) R 2
      hf.aestronglyMeasurable
    have e2 := eLpMeanNormOn_ball_add (c := z) (z := z) (z' := 0) (add_zero z) R
      (ENNReal.ofReal p) hg.aestronglyMeasurable
    rw [e0, e1, e2] at hnorm
    exact hnorm

end QSH
