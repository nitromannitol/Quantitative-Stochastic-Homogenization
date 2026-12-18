import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532TestDiscretization
import QuantitativeStochasticHomogenization.AppB.FractionalEmbedding

/-!
# Total boundedness of the derivatives of bounded Sobolev tests

The lower derivatives have a bounded ordinary gradient, so the translation
estimate gives a fractional bound on the whole space. For the highest
fractional derivative use a smaller positive order below 1/2, where the
zero-extension estimate holds. The fractional Rellich lemma then gives an
L² finite net for each derivative on the original ball.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Derivatives of smooth tests are smooth tests on the same open set. -/
theorem listDerivative_isSpatialTest {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : IsSpatialTest U f) (l : List (Fin d)) : IsSpatialTest U (listDerivative l f) := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact isSpatialTest_coordinateDerivative ih j

/-- A derivative of order strictly below the available integer order has a
fractional seminorm on the whole space controlled by the integer norm. -/
theorem exists_fractionalSeminormOn_listDerivative_le_wkpNorm (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (U : Set (Vec d)) (f : Vec d → ℝ), IsSpatialTest U f →
      ∀ l : List (Fin d), l.length < k →
      fractionalSeminormOn s 2 univ (listDerivative l f) ≤
        C * wkpNorm U 2 k (fun l => listDerivative l f) := by
  obtain ⟨c, hc, hfrac⟩ := exists_fractionalSeminormOn_le_of_translation (d := d) (α := s)
    (p := 2) (q := 2) (θ := 1) hd hs hs1 (by norm_num) le_rfl hs1 le_rfl (by norm_num)
  refine ⟨ENNReal.ofReal c * (2 + d), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp),
    fun k U f hf l hl => ?_⟩
  let W := wkpNorm univ 2 k (fun l => listDerivative l f)
  let g := listDerivative l f
  have hg := listDerivative_isSpatialTest hf l
  have hL : eLpNorm g 2 volume ≤ W := by
    simpa only [W, Measure.restrict_univ] using eLpNorm_listDerivative_le_wkpNorm univ f l hl.le
  have hG : eLpNorm (fun x => euclideanNorm (gradient g x)) 2 volume ≤ (d : ℝ≥0∞) * W := by
    have hm : AEStronglyMeasurable (gradient g) volume :=
      (continuous_pi fun i => (contDiff_coordinateDerivative hg.1 i).continuous).aestronglyMeasurable
    refine (eLpNorm_euclideanNorm_le_sum one_le_two hm).trans ?_
    calc _ ≤ ∑ _i : Fin d, W := Finset.sum_le_sum fun i _ => by
          simpa only [W, gradient, g, listDerivative, List.foldr_cons, Measure.restrict_univ] using
            eLpNorm_listDerivative_le_wkpNorm univ f (i :: l) (by simpa using hl)
      _ = _ := by simp [nsmul_eq_mul]
  have h := hfrac g _ hg.1.continuous.measurable (fun h => eLpNorm_translate_sub_le_of_contDiff
    (hg.1.of_le (by simp)) hg.2.1 h)
  rw [ENNReal.ofReal_ofNat] at h
  refine h.trans ?_
  calc _ ≤ ENNReal.ofReal c * (W + (d : ℝ≥0∞) * W + W) := by gcongr
    _ = ENNReal.ofReal c * (2 + d) * W := by ring
    _ = _ := by
      dsimp only [W]
      rw [wkpNorm_univ_eq_of_tsupport_subset hf.1 hf.2.1 hf.2.2]

/-- Uniform integer norms and a bound on the highest fractional derivatives
imply the derivative total boundedness required for the finite test net. -/
theorem totallyBounded_testDerivative_range (hd : 1 ≤ d) {ι : Type*} {m : ℕ} {b R : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hR : 0 < R)
    (f : ι → Vec d → ℝ) (hf : ∀ i, IsSpatialTest (ball 0 R) (f i)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hW : ∀ i, wkpNorm (ball 0 R) 2 m (fun l => listDerivative l (f i)) ≤ M)
    (hF : ∀ i (w : Fin m → Fin d), fractionalSeminormOn b 2 (ball 0 R)
      (listDerivative (List.ofFn w) (f i)) ≤ M)
    (hLp : ∀ (i : ι) (k : SobolevDerivativeIndex d m),
      MemLp (listDerivative (List.ofFn k.2) (f i)) 2 (volume.restrict (ball 0 R))) :
    ∀ k, TotallyBounded (range fun i => (hLp i k).toLp (listDerivative (List.ofFn k.2) (f i))) := by
  classical
  let s := min b (1/4)
  have hs : 0 < s := lt_min hb0 (by norm_num)
  have hs2 : s*2 < 1 := by have := min_le_right b (1/4 : ℝ); dsimp [s]; linarith
  have hsb : s ≤ b := min_le_left _ _
  obtain ⟨K, hK, hZ⟩ := exists_fractionalSeminormOn_univ_le hd hs hs2 hR
  obtain ⟨C, hC, hlow⟩ := exists_fractionalSeminormOn_listDerivative_le_wkpNorm (d := d) (by omega) hs
    (by linarith)
  let A := ENNReal.ofReal ((1 - s) / (1 - b) * (2 * R) ^ ((b - s) * 2))
  let N := M + C * M + K * (1 + A) * M^2 + 1
  have hN : N ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top hC hM⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)) (ENNReal.pow_ne_top hM)⟩, ENNReal.one_ne_top⟩
  have hN1 : 1 ≤ N := le_add_self
  intro k
  let l := List.ofFn k.2
  let g (i : ι) := listDerivative l (f i)
  have hl : l.length ≤ m := by dsimp [l]; rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 k.1.isLt
  have hg (i : ι) := listDerivative_isSpatialTest (hf i) l
  have hgu (i : ι) : MemLp (g i) 2 volume := (hg i).1.continuous.memLp_of_hasCompactSupport (hg i).2.1
  have hL (i : ι) : eLpNorm (g i) 2 (volume.restrict (ball 0 R)) ≤ M :=
    (eLpNorm_listDerivative_le_wkpNorm (ball 0 R) (f i) l hl).trans (hW i)
  have hsN (i : ι) : fractionalSeminormOn s 2 univ (g i) ≤ N := by
    rcases hl.lt_or_eq with hlt | heq
    · exact (hlow m (ball 0 R) (f i) (hf i) l hlt).trans
        ((mul_le_mul' le_rfl (hW i)).trans (by dsimp [N]; exact le_trans le_add_self (le_trans le_self_add le_self_add)))
    · have hk : (k.1 : ℕ) = m := by simpa [l] using heq
      have htop : fractionalSeminormOn b 2 (ball 0 R) (g i) ≤ M := by
        rcases k with ⟨⟨j, hj⟩, w⟩
        change j = m at hk
        subst j
        exact hF i w
      have hle := hZ (g i) (hg i)
      have hlower := fractionalSeminormOn_ball_rpow_two_le hs hsb hb1 hR (g i)
      simp only [ENNReal.rpow_two] at hle hlower
      have hsq : fractionalSeminormOn s 2 univ (g i) ^ 2 ≤ K * (1+A) * M^2 := by
        calc _ ≤ K * (eLpNorm (g i) 2 (volume.restrict (ball 0 R)) ^ 2 +
            fractionalSeminormOn s 2 (ball 0 R) (g i) ^ 2) := hle
          _ ≤ K * (M^2 + A * M^2) := by
            have hLpSq : eLpNorm (g i) 2 (volume.restrict (ball 0 R)) ^ 2 ≤ M^2 := by
              simpa only [ENNReal.rpow_two] using ENNReal.rpow_le_rpow (hL i) (by norm_num : 0 ≤ (2 : ℝ))
            have hTopSq : fractionalSeminormOn b 2 (ball 0 R) (g i) ^ 2 ≤ M^2 := by
              simpa only [ENNReal.rpow_two] using ENNReal.rpow_le_rpow htop (by norm_num : 0 ≤ (2 : ℝ))
            have hFracSq : fractionalSeminormOn s 2 (ball 0 R) (g i) ^ 2 ≤ A*M^2 :=
              hlower.trans (mul_le_mul' le_rfl hTopSq)
            exact mul_le_mul' le_rfl (add_le_add hLpSq hFracSq)
          _ = _ := by ring
      have hN2 : K * (1+A) * M^2 ≤ N ^ 2 := by
        calc _ ≤ N := by dsimp [N]; exact le_trans le_add_self le_self_add
          _ ≤ N ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right' hN1
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hsq.trans hN2)
  have hrad : (2*R)/2 = R := by ring
  have hBounded (r : ℝ) (hr : (2*R)/2 = r)
      (hLp' : ∀ i, MemLp (g i) 2 (volume.restrict (ball 0 r))) :
      TotallyBounded (range fun i => (hLp' i).toLp (g i)) := by
    subst r
    exact totallyBounded_range_toLp_ball_fractional (R := 2*R) (M := N.toReal) (θ := s)
      (by positivity) hs (by linarith) hLp' (fun i => (hgu i).restrict _)
      (fun i => by rw [hrad, ENNReal.ofReal_toReal hN]; exact (hL i).trans (by dsimp [N]; exact le_trans le_self_add (le_trans le_self_add le_self_add)))
      (fun i => by rw [ENNReal.ofReal_toReal hN]; exact (fractionalSeminormOn_mono (subset_univ _) (g i)).trans (hsN i))
  exact hBounded R hrad (fun i => hLp i k)

end QSH
