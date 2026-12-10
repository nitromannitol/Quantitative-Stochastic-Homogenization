import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero
import QuantitativeStochasticHomogenization.Ch06.Sec04.DualProblem
import QuantitativeStochasticHomogenization.Ch01.Sec05.LinearImage
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestCorrectorTranslation
import QuantitativeStochasticHomogenization.AppC.VitaliCovering
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# `H¹₀` on a domain star-shaped with respect to a ball, by dilation

This is the standard fill behind (3.115)/(3.136) of Theorem 3.26 (the boundary Caccioppoli
inequality used there needs the cut-off solution in `H¹₀(B_R ∩ U)`): if `U` is bounded, open and
star-shaped with respect to a ball `B_ρ(p) ⊆ U`, and `u ∈ H¹(ℝ^d)` vanishes with its gradient
outside `U`, then `u ∈ H¹₀(U)`.

The proof dilates about `p`: `u_c(x) = u(p + c(x - p))`, `c > 1`, vanishes outside the compact
`p + c⁻¹(Ū - p) ⊆ U` (this is where the star shape with respect to a ball enters), so it is in
`H¹₀(U)` (`H01_of_ae_eq_zero_off_compact`); and `u_c → u` in `H¹` as `c → 1` by the continuity of
dilations in `L²` (`H01_of_tendsto_L2`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal Matrix

noncomputable section

namespace QSH

namespace StarShapedH01

variable {d : ℕ}

/-- **Continuity of dilations in `L²`**, at the centre `0`: for `f ∈ L²(ℝ^d)` and `c_n → 1` with
`c_n ≥ 1`, `∫ (f(c_n x) - f(x))² dx → 0`. -/
theorem tendsto_integral_sq_comp_smul_sub {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) (hc1 : ∀ n, 1 ≤ c n) :
    Tendsto (fun n => ∫ x, (f (c n • x) - f x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact hf
  obtain ⟨g, hgc, hfg, hgcont, hgL⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) two_pos (ε := ε / 9) (by positivity)
  have hfg' : ∫ x, (f x - g x) ^ 2 ≤ ε / 9 := by
    refine le_trans (le_of_eq ?_) hfg
    congr 1
    funext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hgL2 : MemLp g 2 volume := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact hgL
  have hfgI : Integrable (fun x => (f x - g x) ^ 2) volume := (hf.sub hgL2).integrable_sq
  -- the continuous compactly supported part
  obtain ⟨M, hM⟩ := hgcont.bounded_above_of_compact_support hgc
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  have hg0 : ∀ y : Vec d, R < ‖y‖ → g y = 0 := fun y hy => by
    by_contra hne
    have := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hgn : ∀ n x, (g (c n • x) - g x) ^ 2 ≤
      (Metric.closedBall (0 : Vec d) R).indicator (fun _ => (2 * M) ^ 2) x := by
    intro n x
    by_cases hx : x ∈ Metric.closedBall (0 : Vec d) R
    · rw [indicator_of_mem hx]
      have h1 := hM (c n • x)
      have h2 := hM x
      rw [Real.norm_eq_abs] at h1 h2
      have : |g (c n • x) - g x| ≤ 2 * M := by
        calc |g (c n • x) - g x| ≤ |g (c n • x)| + |g x| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      calc (g (c n • x) - g x) ^ 2 = |g (c n • x) - g x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    · rw [indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hcx : R < ‖c n • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hc1 n])]
        nlinarith [hc1 n, norm_nonneg x]
      rw [hg0 _ hcx, hg0 _ hx]
      norm_num
  have hbound : Integrable ((Metric.closedBall (0 : Vec d) R).indicator fun _ => (2 * M) ^ 2)
      volume :=
    (integrableOn_const
      (measure_closedBall_lt_top (x := (0 : Vec d)) (r := R)).ne).integrable_indicator
        measurableSet_closedBall
  have hI : Tendsto (fun n => ∫ x, (g (c n • x) - g x) ^ 2) atTop (𝓝 0) := by
    have hlim : ∀ x, Tendsto (fun n => (g (c n • x) - g x) ^ 2) atTop (𝓝 0) := fun x => by
      have h1 : Tendsto (fun n => c n • x) atTop (𝓝 x) := by
        simpa using hc.smul_const x
      have h2 := ((hgcont.tendsto x).comp h1).sub_const (g x)
      simpa using h2.pow 2
    have := tendsto_integral_of_dominated_convergence _
      (fun n => ((hgcont.comp (continuous_const_smul (c n))).sub hgcont).pow 2
        |>.aestronglyMeasurable) hbound
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hgn n x)
      (Eventually.of_forall hlim)
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hI (ε / 9) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hIn := hN n hn
  rw [Real.dist_eq, sub_zero] at hIn ⊢
  have hcn : c n ≠ 0 := by linarith [hc1 n]
  -- the three pieces
  have hA : ∫ x, (f (c n • x) - g (c n • x)) ^ 2 ≤ ε / 9 := by
    have := Measure.integral_comp_smul volume (fun x => (f x - g x) ^ 2) (c n)
    rw [this, smul_eq_mul]
    have hpow : |(c n ^ Module.finrank ℝ (Vec d))⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_pos (pow_pos (by linarith [hc1 n]) _)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (hc1 n))
    have h0 : 0 ≤ ∫ x, (f x - g x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    calc |(c n ^ Module.finrank ℝ (Vec d))⁻¹| * ∫ x, (f x - g x) ^ 2
        ≤ 1 * ∫ x, (f x - g x) ^ 2 := mul_le_mul_of_nonneg_right hpow h0
      _ ≤ ε / 9 := by linarith
  have hAI : Integrable (fun x => (f (c n • x) - g (c n • x)) ^ 2) volume :=
    hfgI.comp_smul hcn
  have hBI : Integrable (fun x => (g (c n • x) - g x) ^ 2) volume :=
    hbound.mono' (((hgcont.comp (continuous_const_smul (c n))).sub hgcont).pow 2
      |>.aestronglyMeasurable) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hgn n x)
  have hAB : Integrable (fun x => (f (c n • x) - g (c n • x)) ^ 2 + (g (c n • x) - g x) ^ 2)
      volume := hAI.add hBI
  have hABC : Integrable (fun x => (f (c n • x) - g (c n • x)) ^ 2 + (g (c n • x) - g x) ^ 2 +
      (f x - g x) ^ 2) volume := hAB.add hfgI
  have hsum : Integrable (fun x => 3 * ((f (c n • x) - g (c n • x)) ^ 2 +
      (g (c n • x) - g x) ^ 2 + (f x - g x) ^ 2)) volume :=
    hABC.const_mul 3
  have hle : ∫ x, (f (c n • x) - f x) ^ 2 ≤ ∫ x, 3 * ((f (c n • x) - g (c n • x)) ^ 2 +
      (g (c n • x) - g x) ^ 2 + (f x - g x) ^ 2) :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hsum
      (Eventually.of_forall fun x => by
        simp only
        nlinarith [sq_nonneg ((f (c n • x) - g (c n • x)) - (g (c n • x) - g x)),
          sq_nonneg ((f (c n • x) - g (c n • x)) + (f x - g x)),
          sq_nonneg ((g (c n • x) - g x) + (f x - g x))])
  rw [integral_const_mul, integral_add hAB hfgI, integral_add hAI hBI] at hle
  have hBn : ∫ x, (g (c n • x) - g x) ^ 2 < ε / 9 := by
    have h0 : 0 ≤ ∫ x, (g (c n • x) - g x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    rw [abs_of_nonneg h0] at hIn
    exact hIn
  have h0 : 0 ≤ ∫ x, (f (c n • x) - f x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [abs_of_nonneg h0]
  linarith

/-- Dilations about `p` preserve `L²(ℝ^d)`. -/
theorem memLp_comp_dilate {f : Vec d → ℝ} (hf : MemLp f 2 volume) (p : Vec d) {c : ℝ}
    (hc : c ≠ 0) : MemLp (fun x => f (p + c • (x - p))) 2 volume := by
  have h1 : MemLp (fun z => f (p + z)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_left volume p)
  have h2 : MemLp (fun y => f (p + c • y)) 2 volume := by
    have hm : AEStronglyMeasurable (fun y => f (p + c • y)) volume :=
      h1.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (μ := volume) hc)
    rw [memLp_two_iff_integrable_sq hm]
    exact h1.integrable_sq.comp_smul hc
  exact h2.comp_measurePreserving (measurePreserving_sub_right volume p)

/-- **Continuity of dilations in `L²`**, about a centre `p` and with a factor `a_n → 1`:
`∫ (a_n f(p + c_n(x - p)) - f(x))² dx → 0`. -/
theorem tendsto_integral_sq_dilate_sub {f : Vec d → ℝ} (hf : MemLp f 2 volume) (p : Vec d)
    {c a : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) (hc1 : ∀ n, 1 ≤ c n)
    (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, (a n * f (p + c n • (x - p)) - f x) ^ 2) atTop (𝓝 0) := by
  have hk : MemLp (fun z => f (p + z)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_left volume p)
  have hT := tendsto_integral_sq_comp_smul_sub hk hc hc1
  have htr : ∀ n, ∫ x, (f (p + c n • (x - p)) - f x) ^ 2 =
      ∫ y, (f (p + c n • y) - f (p + y)) ^ 2 := fun n => by
    rw [← integral_add_right_eq_self (fun x => (f (p + c n • (x - p)) - f x) ^ 2) p]
    congr 1
    funext y
    rw [add_sub_cancel_right, add_comm y p]
  have hcn : ∀ n, c n ≠ 0 := fun n => (zero_lt_one.trans_le (hc1 n)).ne'
  have hI : ∀ n, Integrable (fun x => (f (p + c n • (x - p)) - f x) ^ 2) volume := fun n =>
    ((memLp_comp_dilate hf p (hcn n)).sub hf).integrable_sq
  have hupper : Tendsto (fun n => 2 * a n ^ 2 * (∫ x, (f (p + c n • (x - p)) - f x) ^ 2) +
      2 * (a n - 1) ^ 2 * ∫ x, f x ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ x, (f (p + c n • (x - p)) - f x) ^ 2) atTop (𝓝 0) := by
      simp only [htr]
      exact hT
    have h2 : Tendsto (fun n => (a n - 1) ^ 2) atTop (𝓝 0) := by
      simpa using (ha.sub_const 1).pow 2
    have := (((tendsto_const_nhds (x := (2 : ℝ))).mul (ha.pow 2)).mul h1).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul h2).mul
        (tendsto_const_nhds (x := ∫ x, f x ^ 2)))
    simp only [one_pow, mul_one, mul_zero, zero_mul, add_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_)
  have hJ : Integrable (fun x => 2 * a n ^ 2 * (f (p + c n • (x - p)) - f x) ^ 2 +
      2 * (a n - 1) ^ 2 * f x ^ 2) volume :=
    ((hI n).const_mul _).add (hf.integrable_sq.const_mul _)
  calc ∫ x, (a n * f (p + c n • (x - p)) - f x) ^ 2
      ≤ ∫ x, (2 * a n ^ 2 * (f (p + c n • (x - p)) - f x) ^ 2 + 2 * (a n - 1) ^ 2 * f x ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hJ
          (Eventually.of_forall fun x => by
            simp only
            nlinarith [sq_nonneg (a n * (f (p + c n • (x - p)) - f x) - (a n - 1) * f x)])
    _ = _ := by
        rw [integral_add ((hI n).const_mul _) (hf.integrable_sq.const_mul _), integral_const_mul,
          integral_const_mul]

/-- **The cone of a set star-shaped with respect to a ball**: if every segment from a point of
`B_ρ(p)` to a point of `U` lies in `U`, then `p + t(y - p) ∈ U` for `y ∈ Ū` and `0 ≤ t < 1`. -/
theorem mem_of_mem_closure_cone {U : Set (Vec d)} {p : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hstar : ∀ y ∈ U, ∀ w ∈ ball p ρ, segment ℝ w y ⊆ U) (hpU : p ∈ U)
    {y : Vec d} (hy : y ∈ closure U) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    p + t • (y - p) ∈ U := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simpa using hpU
  have h1t : 0 < 1 - t := by linarith
  have hδ : 0 < ρ * (1 - t) / t := by positivity
  obtain ⟨y', hy'B, hy'U⟩ := mem_closure_iff.1 hy (ball y (ρ * (1 - t) / t))
    (isOpen_ball_vitali y _) (mem_ball_self_of_pos y hδ)
  have hw : p + (t / (1 - t)) • (y - y') ∈ ball p ρ := by
    show euclideanNorm (p + (t / (1 - t)) • (y - y') - p) < ρ
    rw [add_sub_cancel_left, euclideanNorm_smul_abs, abs_of_pos (by positivity)]
    have h2 : euclideanNorm (y - y') < ρ * (1 - t) / t := by
      have : euclideanNorm (y' - y) < ρ * (1 - t) / t := hy'B
      rwa [euclideanNorm_sub_comm] at this
    calc t / (1 - t) * euclideanNorm (y - y') < t / (1 - t) * (ρ * (1 - t) / t) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ρ := by field_simp
  refine hstar y' hy'U _ hw ⟨1 - t, t, h1t.le, htpos.le, by ring, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **`H¹₀` by dilation** (the standard fill behind (3.115)/(3.136)): if `U` is bounded, open and
star-shaped with respect to a ball `B_ρ(p) ⊆ U`, and `u ∈ H¹(ℝ^d)` (with weak gradient `g`)
vanishes with `g` outside `U`, then `u ∈ H¹₀(U)`. -/
theorem H01_of_starShaped {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (hpU : ball p ρ ⊆ U)
    (hstar : ∀ y ∈ U, ∀ w ∈ ball p ρ, segment ℝ w y ⊆ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hw : HasWeakGradient Set.univ u g)
    (h0 : ∀ x ∉ U, u x = 0 ∧ g x = 0) : H01 U u g := by
  have hp : p ∈ U := hpU (mem_ball_self_of_pos p hρ)
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => 1 + 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hc1' : ∀ n, 1 < c n := fun n => by
    rw [hcdef]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hc1 : ∀ n, 1 ≤ c n := fun n => (hc1' n).le
  have hc0 : ∀ n, c n ≠ 0 := fun n => (zero_lt_one.trans (hc1' n)).ne'
  have hc : Tendsto c atTop (𝓝 1) := by
    rw [hcdef]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  -- the dilated functions are in `H¹₀(U)`
  have hH : ∀ n, H01 U (fun x => u (p + c n • (x - p)))
      (fun x => c n • g (p + c n • (x - p))) := by
    intro n
    set K := (fun y => p + (c n)⁻¹ • (y - p)) '' closure U with hKdef
    have hK : IsCompact K := hUb.isCompact_closure.image (by fun_prop)
    have hKU : K ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_of_mem_closure_cone hρ hstar hp hy (inv_nonneg.2 (zero_le_one.trans (hc1 n)))
        (inv_lt_one_of_one_lt₀ (hc1' n))
    have hgn : ∀ i, MemLp (fun x => (c n • g (p + c n • (x - p))) i) 2 (volume.restrict U) :=
      fun i => ((memLp_comp_dilate (hg i) p (hc0 n)).const_mul (c n)).restrict U
    -- the weak gradient, from the whole space
    have hW : HasWeakGradient Set.univ (fun x => u (p + c n • (x - p)))
        (fun x => c n • g (p + c n • (x - p))) := by
      have h1 := hw.comp_add_left (p - c n • p)
      have hdet : (c n • (1 : Mat d)).det ≠ 0 := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]
        exact pow_ne_zero _ (hc0 n)
      have himg : Matrix.toLin' (c n • (1 : Mat d)) '' Set.univ = Set.univ := by
        rw [Set.image_univ, Set.range_eq_univ]
        intro y
        refine ⟨(c n)⁻¹ • y, ?_⟩
        rw [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
          mul_inv_cancel₀ (hc0 n), one_smul]
      have h2 := TwoScale.HasWeakGradient.comp_linearImage hdet isOpen_univ (himg ▸ h1)
      have hM : ∀ y : Vec d, (c n • (1 : Mat d)) *ᵥ y = c n • y := fun y => by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hMt : ∀ y : Vec d, Matrix.transpose (c n • (1 : Mat d)) *ᵥ y = c n • y := fun y => by
        rw [Matrix.transpose_smul, Matrix.transpose_one, hM]
      have harg : ∀ x : Vec d, p - c n • p + c n • x = p + c n • (x - p) := fun x => by
        rw [smul_sub]
        abel
      simp only [hM, hMt, harg] at h2
      exact h2
    refine H01_of_ae_eq_zero_off_compact hUo hK hKU
      ((memLp_comp_dilate hu p (hc0 n)).restrict U) hgn (HasWeakGradient.mono_univ hW) ?_
    refine ae_restrict_of_forall_mem (hUm.diff hK.isClosed.measurableSet) fun x hx => ?_
    have hD : p + c n • (x - p) ∉ U := by
      intro hDU
      apply hx.2
      refine ⟨p + c n • (x - p), subset_closure hDU, ?_⟩
      show p + (c n)⁻¹ • (p + c n • (x - p) - p) = x
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hc0 n), one_smul, add_sub_cancel]
    obtain ⟨hu0, hg0⟩ := h0 _ hD
    exact ⟨hu0, by rw [hg0, smul_zero]⟩
  -- the limit `c → 1`
  have hg₀ : MemLp g 2 (volume.restrict U) := MemLp.of_eval fun i => (hg i).restrict U
  refine H01_of_tendsto_L2 hUfin hH (hu.restrict U) hg₀ ?_ ?_
  · have hT := tendsto_integral_sq_dilate_sub hu p hc hc1 (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [one_mul] at hT
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
      (fun n => setIntegral_nonneg hUm fun x _ => sq_nonneg _) (fun n => ?_)
    exact setIntegral_le_integral
      (((memLp_comp_dilate hu p (hc0 n)).sub hu).integrable_sq)
      (Eventually.of_forall fun x => sq_nonneg _)
  · have hE : ∀ n x, euclideanSq (c n • g (p + c n • (x - p)) - g x) =
        ∑ i, (c n * g (p + c n • (x - p)) i - g x i) ^ 2 := fun n x => by
      simp only [euclideanSq, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq]
    have hIi : ∀ n i, Integrable (fun x => (c n * g (p + c n • (x - p)) i - g x i) ^ 2) volume :=
      fun n i => (((memLp_comp_dilate (hg i) p (hc0 n)).const_mul (c n)).sub (hg i)).integrable_sq
    have hT : Tendsto (fun n => ∑ i, ∫ x, (c n * g (p + c n • (x - p)) i - g x i) ^ 2) atTop
        (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin d))
        fun i _ => tendsto_integral_sq_dilate_sub (hg i) p hc hc1 hc
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
      (fun n => setIntegral_nonneg hUm fun x _ => ?_) (fun n => ?_)
    · rw [hE]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · simp only [hE]
      rw [← integral_finsetSum _ fun i _ => hIi n i]
      exact setIntegral_le_integral (integrable_finsetSum _ fun i _ => hIi n i)
        (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)

end StarShapedH01

end QSH
