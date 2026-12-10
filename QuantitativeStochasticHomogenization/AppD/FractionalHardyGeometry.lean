import QuantitativeStochasticHomogenization.AppD.FractionalZeroExtension
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# The zero extension from `B₁`, step c52b: the volume of a cone piece of a spherical shell

FILL (library, D6-frac repair (i), card c52b), for the fractional Hardy inequality on `B₁` with
`βq < 1` (AppD/FractionalZeroExtension.lean, module docstring). The averaging argument of that
inequality needs the volume of the points of a thin shell `a ≤ |x| < b` near a direction `u`:
`|{x : a ≤ |x| < b, |x - |x| u| ≤ η |x|}| ≤ (b^d - a^d) 2^d η^{d-1} |B₁|` (`volume_hardyCone_shell_le`).
The proof uses scaling only (no polar coordinates): the cone `{x : |x - |x| u| ≤ η |x|}` is invariant
under dilations, so its part in `B_r` has volume `r^d V`; the part in the shell `1 - η ≤ |x| < 1`
lies in the ball `B_{2η}(u)`, which gives `V ≤ 2^d η^{d-1} |B₁|`.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The cone of the points `x` whose direction is within `η` of `u`: `|x - |x| u| ≤ η |x|`. -/
def hardyCone (u : Vec d) (η : ℝ) : Set (Vec d) :=
  {x | euclideanNorm (x - euclideanNorm x • u) ≤ η * euclideanNorm x}

private theorem continuous_euclideanNorm_fhg : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem measurableSet_hardyCone (u : Vec d) (η : ℝ) : MeasurableSet (hardyCone u η) :=
  measurableSet_le
    (continuous_euclideanNorm_fhg.comp (continuous_id.sub
      (continuous_euclideanNorm_fhg.smul continuous_const))).measurable
    (continuous_const.mul continuous_euclideanNorm_fhg).measurable

private theorem measurableSet_originBall_fhg (r : ℝ) : MeasurableSet (originBall d r) :=
  measurableSet_lt continuous_euclideanNorm_fhg.measurable measurable_const

private theorem volume_ball_eq_fhg (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball z r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall z hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos z hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

private theorem volume_ball_ne_top_fhg : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

/-- The cone is invariant under dilations: `K ∩ B_r = r • (K ∩ B₁)` for `r > 0`. -/
theorem hardyCone_inter_originBall_eq_smul (u : Vec d) (η : ℝ) {r : ℝ} (hr : 0 < r) :
    hardyCone u η ∩ originBall d r = r • (hardyCone u η ∩ originBall d 1) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hn : euclideanNorm (r⁻¹ • x) = r⁻¹ * euclideanNorm x := by
    rw [euclideanNorm_smul_abs, abs_of_pos hri]
  have hv : r⁻¹ • x - euclideanNorm (r⁻¹ • x) • u = r⁻¹ • (x - euclideanNorm x • u) := by
    rw [hn, smul_sub, smul_smul]
  simp only [mem_inter_iff, hardyCone, originBall, mem_ofPred_eq]
  rw [hv, euclideanNorm_smul_abs, abs_of_pos hri, hn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc r⁻¹ * euclideanNorm (x - euclideanNorm x • u) ≤ r⁻¹ * (η * euclideanNorm x) := by
            gcongr
        _ = η * (r⁻¹ * euclideanNorm x) := by ring
    · rw [inv_mul_lt_iff₀ hr, mul_one]
      exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left h1 hr.le
      have e1 : r * (r⁻¹ * euclideanNorm (x - euclideanNorm x • u)) =
          euclideanNorm (x - euclideanNorm x • u) := by field_simp
      have e2 : r * (η * (r⁻¹ * euclideanNorm x)) = η * euclideanNorm x := by field_simp
      rwa [e1, e2] at this
    · rwa [inv_mul_lt_iff₀ hr, mul_one] at h2

/-- `|K ∩ B_r| = r^d |K ∩ B₁|` for `r > 0`. -/
theorem volume_hardyCone_inter_originBall (u : Vec d) (η : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (hardyCone u η ∩ originBall d r) =
      ENNReal.ofReal (r ^ d) * volume (hardyCone u η ∩ originBall d 1) := by
  rw [hardyCone_inter_originBall_eq_smul u η hr, Measure.addHaar_smul_of_nonneg _ hr.le,
    Module.finrank_fin_fun]

/-- **The cone in the unit ball**: for `|u| = 1` and `η ∈ (0, 1)`,
`|K ∩ B₁| ≤ 2^d η^{d-1} |B₁|` (its part in the shell `1 - η ≤ |x| < 1` lies in `B_{2η}(u)`). -/
theorem volume_hardyCone_inter_unitBall_le (hd : 1 ≤ d) {u : Vec d} (hu : euclideanNorm u = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    volume (hardyCone u η ∩ originBall d 1) ≤
      ENNReal.ofReal (2 ^ d * η ^ (d - 1)) * volume (ball (0 : Vec d) 1) := by
  set K := hardyCone u η with hK
  set V := volume (K ∩ originBall d 1) with hV
  set s := 1 - η with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsub : K ∩ originBall d s ⊆ K ∩ originBall d 1 := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le (show euclideanNorm x < s from hx.2) hs1⟩
  have hVfin : V ≠ ⊤ := by
    refine ne_top_of_le_ne_top volume_ball_ne_top_fhg (measure_mono fun x hx => ?_)
    show euclideanNorm (x - 0) < 1
    rw [sub_zero]
    exact hx.2
  have hdiff : (K ∩ originBall d 1) \ (K ∩ originBall d s) ⊆ ball u (2 * η) := by
    rintro x ⟨⟨hxK, hx1⟩, hxs⟩
    have hx1' : euclideanNorm x < 1 := hx1
    have hxs' : s ≤ euclideanNorm x := by
      by_contra h
      exact hxs ⟨hxK, not_le.1 h⟩
    have hxK' : euclideanNorm (x - euclideanNorm x • u) ≤ η * euclideanNorm x := hxK
    show euclideanNorm (x - u) < 2 * η
    have htri := PDE.vecEuclideanNorm_add_le (x - euclideanNorm x • u) ((euclideanNorm x - 1) • u)
    have he : x - euclideanNorm x • u + (euclideanNorm x - 1) • u = x - u := by
      rw [sub_smul, one_smul]; abel
    rw [he] at htri
    have h2 : euclideanNorm ((euclideanNorm x - 1) • u) = 1 - euclideanNorm x := by
      rw [euclideanNorm_smul_abs, hu, mul_one, abs_of_nonpos (by linarith)]
      ring
    have h3 : euclideanNorm (x - u) ≤ η * euclideanNorm x + (1 - euclideanNorm x) := by
      have := htri
      change euclideanNorm (x - u) ≤ euclideanNorm (x - euclideanNorm x • u) +
        euclideanNorm ((euclideanNorm x - 1) • u) at this
      rw [h2] at this
      linarith
    nlinarith
  have hmeas : MeasurableSet (K ∩ originBall d s) :=
    (measurableSet_hardyCone u η).inter (measurableSet_originBall_fhg s)
  have hD : V - ENNReal.ofReal (s ^ d) * V ≤
      ENNReal.ofReal ((2 * η) ^ d) * volume (ball (0 : Vec d) 1) := by
    rw [← volume_hardyCone_inter_originBall u η hs0, ← measure_sdiff hsub hmeas.nullMeasurableSet
      (ne_top_of_le_ne_top hVfin (measure_mono hsub)), ← volume_ball_eq_fhg u (by positivity)]
    exact measure_mono hdiff
  have hsd : s ^ d ≤ s := pow_le_of_le_one hs0.le hs1 (by omega)
  have hlow : V * ENNReal.ofReal η ≤ V - ENNReal.ofReal (s ^ d) * V := by
    have : ENNReal.ofReal η ≤ 1 - ENNReal.ofReal (s ^ d) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc V * ENNReal.ofReal η ≤ V * (1 - ENNReal.ofReal (s ^ d)) := by gcongr
      _ = V - ENNReal.ofReal (s ^ d) * V := by
        rw [ENNReal.mul_sub (fun _ _ => hVfin), mul_one, mul_comm]
  have hpow : (2 * η) ^ d = 2 ^ d * η ^ (d - 1) * η := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [mul_pow, Nat.add_sub_cancel, pow_succ]
    ring
  have hfin : V * ENNReal.ofReal η ≤
      ENNReal.ofReal (2 ^ d * η ^ (d - 1)) * volume (ball (0 : Vec d) 1) * ENNReal.ofReal η := by
    calc V * ENNReal.ofReal η ≤ ENNReal.ofReal ((2 * η) ^ d) * volume (ball (0 : Vec d) 1) :=
          hlow.trans hD
      _ = _ := by
        rw [hpow, ENNReal.ofReal_mul (by positivity)]
        ring
  exact (ENNReal.mul_le_mul_iff_left (by simpa using hη0) ENNReal.ofReal_ne_top).1 hfin

/-- **A cone piece of a spherical shell**: for `|u| = 1`, `η ∈ (0, 1)` and `0 < a ≤ b`,
`|{x : a ≤ |x| < b, |x - |x| u| ≤ η |x|}| ≤ (b^d - a^d) 2^d η^{d-1} |B₁|`. -/
theorem volume_hardyCone_shell_le (hd : 1 ≤ d) {u : Vec d} (hu : euclideanNorm u = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume (hardyCone u η ∩ {x | a ≤ euclideanNorm x ∧ euclideanNorm x < b}) ≤
      ENNReal.ofReal (b ^ d - a ^ d) * ENNReal.ofReal (2 ^ d * η ^ (d - 1)) *
        volume (ball (0 : Vec d) 1) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set K := hardyCone u η with hK
  have hsub : K ∩ originBall d a ⊆ K ∩ originBall d b := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le (show euclideanNorm x < a from hx.2) hab⟩
  have heq : K ∩ {x | a ≤ euclideanNorm x ∧ euclideanNorm x < b} =
      (K ∩ originBall d b) \ (K ∩ originBall d a) := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq, originBall, not_and, not_lt]
    tauto
  have hVfin : volume (K ∩ originBall d 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top volume_ball_ne_top_fhg (measure_mono fun x hx => ?_)
    show euclideanNorm (x - 0) < 1
    rw [sub_zero]
    exact hx.2
  have hafin : volume (K ∩ originBall d a) ≠ ⊤ := by
    rw [volume_hardyCone_inter_originBall u η ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin
  rw [heq, measure_sdiff hsub ((measurableSet_hardyCone u η).inter
    (measurableSet_originBall_fhg a)).nullMeasurableSet hafin,
    volume_hardyCone_inter_originBall u η hb, volume_hardyCone_inter_originBall u η ha,
    ← ENNReal.sub_mul (fun _ _ => hVfin), ← ENNReal.ofReal_sub _ (by positivity), mul_assoc]
  gcongr
  exact volume_hardyCone_inter_unitBall_le hd hu hη0 hη1

end QSH
