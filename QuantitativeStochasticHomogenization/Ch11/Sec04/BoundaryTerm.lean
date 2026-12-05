import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111
import QuantitativeStochasticHomogenization.Ch11.Sec04.MinimizerNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchOverlap
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangian
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientDilation

/-!
# The boundary layer term of the two-scale expansion

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Steps 5–6, the term (11.93).

The cutoff `η = Σₙ θₙ` equals `1` farther than `3r` from `∂U`, so the factor `(1 - η)²` restricts
the integral to the layer `U ∩ {infDist ≤ 3r}`. On the layer the integrand is bounded by the sum of
`A²`, `|∇u|²` and the squared patch gradients `Gₙ`, each `θₙ` being supported in the cube
`{|xᵢ - ρ nᵢ| ≤ ρ}` of side `2ρ = 2 · 3ᵏ ε`. The energy of the patch minimizer
(`Lagrangian.IsMinimizer.average_euclideanSq_sub_le`) bounds `∫ |Gₙ(ε⁻¹ ·)|²` on that cube by
`C (K + |pₙ|)²` times its volume. The slope `pₙ` is controlled on the cube by the local value of
`g` (the gradient of `u`) up to an error `R`, so `|pₙ|² |cube|` is at most `2 ∫_cube |g|²` plus
`2 R² |cube|`. The cubes meeting the layer lie in `U ∩ {infDist ≤ 4r}`, and at most `3 ^ d` of them
contain a given point, which sums the volumes and the integrals of `|g|²` over the cubes.

* `QSH.exists_boundary_term_le`: the resulting bound, with a constant depending only on `d` and
  `Λ`.
-/

open MeasureTheory

open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The cube `{x | ∀ i, |xᵢ - ρ nᵢ| ≤ ρ}`, the closed ball of radius `ρ` about `ρ n`. -/
private def boundaryBox (ρ : ℝ) (n : Fin d → ℤ) : Set (Vec d) :=
  Metric.closedBall (fun i => ρ * (n i : ℝ)) ρ

private theorem mem_boundaryBox {ρ : ℝ} (hρ : 0 ≤ ρ) {n : Fin d → ℤ} {x : Vec d} :
    x ∈ boundaryBox ρ n ↔ ∀ i, |x i - ρ * (n i : ℝ)| ≤ ρ := by
  rw [boundaryBox, Metric.mem_closedBall, dist_pi_le_iff hρ]
  simp only [Real.dist_eq]

private theorem measurableSet_boundaryBox (ρ : ℝ) (n : Fin d → ℤ) :
    MeasurableSet (boundaryBox ρ n) :=
  Metric.isClosed_closedBall.measurableSet

private theorem volumeReal_boundaryBox {ρ : ℝ} (hρ : 0 ≤ ρ) (n : Fin d → ℤ) :
    volume.real (boundaryBox ρ n) = (2 * ρ) ^ d := by
  rw [measureReal_def, boundaryBox, Real.volume_pi_closedBall _ hρ, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

private theorem volume_boundaryBox_ne_top (ρ : ℝ) (n : Fin d → ℤ) :
    volume (boundaryBox ρ n) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- A cube of side `2ρ ≤ r` containing a point at distance between `2r` and `3r` from `Uᶜ`
lies in `U ∩ {infDist ≤ 4r}`. -/
private theorem boundaryBox_subset {U : Set (Vec d)} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : 2 * ρ ≤ r)
    {n : Fin d → ℤ} {y : Vec d} (hy : y ∈ boundaryBox ρ n)
    (hy2 : 2 * r ≤ Metric.infDist y Uᶜ) (hy3 : Metric.infDist y Uᶜ ≤ 3 * r) :
    boundaryBox ρ n ⊆ U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r} := by
  intro z hz
  have hdist : dist z y ≤ r := by
    have h1 : dist z (fun i => ρ * (n i : ℝ)) ≤ ρ := hz
    have h2 : dist y (fun i => ρ * (n i : ℝ)) ≤ ρ := hy
    have := dist_triangle_right z y (fun i => ρ * (n i : ℝ))
    linarith
  have h3 := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := Uᶜ)
  have h4 := Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := Uᶜ)
  rw [dist_comm] at h4
  refine ⟨?_, show Metric.infDist z Uᶜ ≤ 4 * r by linarith⟩
  by_contra hzU
  have h0 := Metric.infDist_zero_of_mem (show z ∈ Uᶜ from hzU)
  have hr : 0 < r := by linarith
  linarith

private theorem boundaryBox_subset_smul {ε : ℝ} (hε : 0 < ε) (k : ℕ) (z : Fin d → ℤ) :
    boundaryBox ((3 : ℝ) ^ k * ε) z ⊆
      ε • {y | y - latticeShift ((3 ^ k : ℤ) • z) ∈ triadicCube d (k + 2)} := by
  intro x hx
  have hx' := (mem_boundaryBox (by positivity)).1 hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hε.ne']
  show ε⁻¹ • x - latticeShift ((3 ^ k : ℤ) • z) ∈ triadicCube d (k + 2)
  rw [mem_triadicCube_iff]
  intro i
  have e : (ε⁻¹ • x - latticeShift ((3 ^ k : ℤ) • z)) i =
      ε⁻¹ * (x i - (3 : ℝ) ^ k * ε * (z i : ℝ)) := by
    simp only [latticeShift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hε)]
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  calc ε⁻¹ * |x i - (3 : ℝ) ^ k * ε * (z i : ℝ)| ≤ ε⁻¹ * ((3 : ℝ) ^ k * ε) :=
        mul_le_mul_of_nonneg_left (hx' i) (inv_nonneg.2 hε.le)
    _ = 3 ^ k := by field_simp
    _ < 3 ^ (k + 2) / 2 := by rw [pow_add]; nlinarith

private theorem boundary_euclideanSq_add_le (u w : Vec d) :
    euclideanSq (u + w) ≤ 2 * euclideanSq u + 2 * euclideanSq w := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - w i)]

private theorem integrableOn_restrict_of_subset {s U : Set (Vec d)} (hs : MeasurableSet s)
    (hsU : s ⊆ U) {f : Vec d → ℝ} (hf : IntegrableOn f s) :
    IntegrableOn f s (volume.restrict U) := by
  unfold IntegrableOn at *
  rwa [Measure.restrict_restrict hs, Set.inter_eq_left.2 hsU]

private theorem integral_indicator_restrict {s U : Set (Vec d)} (hs : MeasurableSet s)
    (hsU : s ⊆ U) (f : Vec d → ℝ) : ∫ x in U, s.indicator f x = ∫ x in s, f x := by
  rw [integral_indicator hs, Measure.restrict_restrict hs, Set.inter_eq_left.2 hsU]

private theorem boundary_sq_sum_mul_le {ι : Type*} (S : Finset ι) (θ c : ι → ℝ)
    (hθ : ∀ n, 0 ≤ θ n) :
    (∑ n ∈ S, θ n * c n) ^ 2 ≤ (∑ n ∈ S, θ n) * ∑ n ∈ S, θ n * c n ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => √(θ n)) (fun n => √(θ n) * c n)
  have e1 : ∑ n ∈ S, √(θ n) * (√(θ n) * c n) = ∑ n ∈ S, θ n * c n :=
    Finset.sum_congr rfl fun n _ => by rw [← mul_assoc, Real.mul_self_sqrt (hθ n)]
  have e2 : ∑ n ∈ S, √(θ n) ^ 2 = ∑ n ∈ S, θ n :=
    Finset.sum_congr rfl fun n _ => Real.sq_sqrt (hθ n)
  have e3 : ∑ n ∈ S, (√(θ n) * c n) ^ 2 = ∑ n ∈ S, θ n * c n ^ 2 :=
    Finset.sum_congr rfl fun n _ => by rw [mul_pow, Real.sq_sqrt (hθ n)]
  rwa [e1, e2, e3] at h

/-- The pointwise bound on the layer: for weights `θₙ ≥ 0` with `Σ θₙ ≤ 1`,
`(1 - Σ θₙ)² (A + γ + Σ θₙ cₙ)² ≤ 3 A² + 3 γ² + 6 Σ θₙ eₙ` whenever `cₙ² ≤ 2 eₙ`. -/
private theorem boundary_pointwise {ι : Type*} (S : Finset ι) (θ c e : ι → ℝ) (A γ : ℝ)
    (hθ : ∀ n, 0 ≤ θ n) (hsum : ∑ n ∈ S, θ n ≤ 1) (hc : ∀ n ∈ S, c n ^ 2 ≤ 2 * e n) :
    (1 - ∑ n ∈ S, θ n) ^ 2 * (A + γ + ∑ n ∈ S, θ n * c n) ^ 2 ≤
      3 * A ^ 2 + 3 * γ ^ 2 + 6 * ∑ n ∈ S, θ n * e n := by
  have hη0 : 0 ≤ ∑ n ∈ S, θ n := Finset.sum_nonneg fun n _ => hθ n
  have hT := boundary_sq_sum_mul_le S θ c hθ
  have hnn : 0 ≤ ∑ n ∈ S, θ n * c n ^ 2 :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hθ n) (sq_nonneg _)
  have h1 : (∑ n ∈ S, θ n) * ∑ n ∈ S, θ n * c n ^ 2 ≤ ∑ n ∈ S, θ n * c n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hsum) hnn]
  have h2 : ∑ n ∈ S, θ n * c n ^ 2 ≤ 2 * ∑ n ∈ S, θ n * e n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => by
      have := mul_le_mul_of_nonneg_left (hc n hn) (hθ n)
      linarith
  have h3 : (1 - ∑ n ∈ S, θ n) ^ 2 ≤ 1 := by nlinarith
  have h4 : (A + γ + ∑ n ∈ S, θ n * c n) ^ 2 ≤
      3 * A ^ 2 + 3 * γ ^ 2 + 3 * (∑ n ∈ S, θ n * c n) ^ 2 := by
    nlinarith [sq_nonneg (A - γ), sq_nonneg (A - ∑ n ∈ S, θ n * c n),
      sq_nonneg (γ - ∑ n ∈ S, θ n * c n)]
  calc (1 - ∑ n ∈ S, θ n) ^ 2 * (A + γ + ∑ n ∈ S, θ n * c n) ^ 2
      ≤ 1 * (A + γ + ∑ n ∈ S, θ n * c n) ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ ≤ _ := by linarith

/-- **The energy of a patch minimizer at unit scale**: for a minimizer `(v, G)` of `μ(y₀ + □_m, p)`,
`∫_{y₀ + □_m} |G|² ≤ 2 (Λ + 1) |□_m| (K + R)²` whenever `|p| ≤ R`. -/
private theorem boundary_patch_energy [NeZero d] {Λ K : ℝ} (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (L : Lagrangian d Λ K) (m : ℕ) (y₀ : Vec d) {p : Vec d} {v : Vec d → ℝ} {G : Vec d → Vec d}
    (hv : L.IsMinimizer {y | y - y₀ ∈ triadicCube d m} p v G) {R : ℝ}
    (hR : euclideanNorm p ≤ R) :
    MemLp G 2 (volume.restrict {y | y - y₀ ∈ triadicCube d m}) ∧
      ∫ y in {y | y - y₀ ∈ triadicCube d m}, euclideanSq (G y) ≤
        2 * (Λ + 1) * ((3 : ℝ) ^ m) ^ d * (K + R) ^ 2 := by
  have hPm : MeasurableSet {y : Vec d | y - y₀ ∈ triadicCube d m} :=
    ((isOpen_triadicCube (d := d) m).preimage (continuous_id.sub continuous_const)).measurableSet
  have hvolP : volume {y : Vec d | y - y₀ ∈ triadicCube d m} = volume (triadicCube d m) :=
    (measurePreserving_sub_right volume y₀).measure_preimage
      (isOpen_triadicCube (d := d) m).measurableSet.nullMeasurableSet
  have hPt : volume {y : Vec d | y - y₀ ∈ triadicCube d m} ≠ ⊤ := by
    rw [hvolP]
    exact volume_triadicCube_ne_top d m
  have hVol : volume.real {y : Vec d | y - y₀ ∈ triadicCube d m} = ((3 : ℝ) ^ m) ^ d := by
    rw [measureReal_def, hvolP, ← measureReal_def, volumeReal_triadicCube]
  have : IsFiniteMeasure (volume.restrict {y : Vec d | y - y₀ ∈ triadicCube d m}) :=
    isFiniteMeasure_restrict.mpr hPt
  have hG : MemLp G 2 (volume.restrict {y : Vec d | y - y₀ ∈ triadicCube d m}) := by
    convert hv.1.2.1.add (memLp_const p) using 1
    funext x
    simp
  refine ⟨hG, ?_⟩
  have hint1 := integrable_euclideanSq_of_memLp hG
  have hint2 := integrable_euclideanSq_of_memLp hv.1.2.1
  have hmin := Lagrangian.IsMinimizer.translate (isOpen_triadicCube' (d := d) m) hv
  have havg := Lagrangian.IsMinimizer.average_euclideanSq_sub_le (L.translate y₀) m p _ _ hmin
  have hshift := setAverage_preimage_sub y₀ (triadicCube d m)
    (fun u => euclideanSq (G (u + y₀) - p))
  simp only [sub_add_cancel] at hshift
  have havg' := hshift.trans_le havg
  have hV : 0 < volume.real {y : Vec d | y - y₀ ∈ triadicCube d m} := by
    rw [hVol]
    positivity
  have hIav : ∫ y in {y : Vec d | y - y₀ ∈ triadicCube d m}, euclideanSq (G y - p) =
      volume.real {y : Vec d | y - y₀ ∈ triadicCube d m} *
        ⨍ y in {y : Vec d | y - y₀ ∈ triadicCube d m}, euclideanSq (G y - p) := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hpt : ∀ y, euclideanSq (G y) ≤ 2 * euclideanSq (G y - p) + 2 * euclideanSq p := fun y => by
    have := boundary_euclideanSq_add_le (G y - p) p
    simpa using this
  have hs0 : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hs2 : euclideanNorm p ^ 2 = euclideanSq p := Real.sq_sqrt (euclideanSq_nonneg p)
  have hmain : ∫ y in {y : Vec d | y - y₀ ∈ triadicCube d m}, euclideanSq (G y) ≤
      2 * (volume.real {y : Vec d | y - y₀ ∈ triadicCube d m} *
        ⨍ y in {y : Vec d | y - y₀ ∈ triadicCube d m}, euclideanSq (G y - p)) +
      2 * euclideanSq p * volume.real {y : Vec d | y - y₀ ∈ triadicCube d m} := by
    calc ∫ y in {y : Vec d | y - y₀ ∈ triadicCube d m}, euclideanSq (G y)
        ≤ ∫ y in {y : Vec d | y - y₀ ∈ triadicCube d m},
            (2 * euclideanSq (G y - p) + 2 * euclideanSq p) :=
          integral_mono hint1 ((hint2.const_mul 2).add (integrable_const _)) hpt
      _ = _ := by
          rw [integral_add (hint2.const_mul 2) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, hIav]
          ring
  have ha := mul_le_mul_of_nonneg_left havg' hV.le
  have hb : 0 ≤ volume.real {y : Vec d | y - y₀ ∈ triadicCube d m} *
      (Λ * K ^ 2 + 2 * Λ * K * euclideanNorm p) := by positivity
  have hc : (K + euclideanNorm p) ^ 2 ≤ (K + R) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc' := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 2 * (Λ + 1) * volume.real {y : Vec d | y - y₀ ∈ triadicCube d m})
  rw [hVol] at hb hc' ha hmain
  rw [← hs2] at ha hmain
  nlinarith [hmain, ha, hb, hc']

private theorem boundary_box_integral [NeZero d] {Λ K : ℝ} (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (L : Lagrangian d Λ K) {ε : ℝ} (hε : 0 < ε) (k : ℕ) (z : Fin d → ℤ) {p : Vec d}
    {v : Vec d → ℝ} {G : Vec d → Vec d}
    (hv : L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • z) ∈ triadicCube d (k + 2)} p v G)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : euclideanNorm p ≤ R) :
    IntegrableOn (fun x => euclideanSq (G (ε⁻¹ • x)) + R ^ 2)
        (boundaryBox ((3 : ℝ) ^ k * ε) z) ∧
      ∫ x in boundaryBox ((3 : ℝ) ^ k * ε) z, (euclideanSq (G (ε⁻¹ • x)) + R ^ 2) ≤
        (2 * (Λ + 1) * (9 / 2) ^ d + 1) * (K + R) ^ 2 *
          volume.real (boundaryBox ((3 : ℝ) ^ k * ε) z) := by
  obtain ⟨hG, hen⟩ := boundary_patch_energy hΛ hK L (k + 2) (latticeShift ((3 ^ k : ℤ) • z)) hv hR
  generalize hP : {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • z) ∈ triadicCube d (k + 2)} = P
    at hG hen hv
  have hPo : IsOpen P := by
    rw [← hP]
    exact (isOpen_triadicCube (d := d) (k + 2)).preimage (continuous_id.sub continuous_const)
  have hεP : MeasurableSet (ε • P) := (hPo.smul₀ hε.ne').measurableSet
  have hsub : boundaryBox ((3 : ℝ) ^ k * ε) z ⊆ ε • P := hP ▸ boundaryBox_subset_smul hε k z
  have hGε : MemLp (fun x => G (ε⁻¹ • x)) 2 (volume.restrict (ε • P)) :=
    MemLp.comp_smul_restrict (inv_ne_zero hε.ne') hεP (by rwa [inv_smul_smul₀ hε.ne'])
  have hint : IntegrableOn (fun x => euclideanSq (G (ε⁻¹ • x))) (ε • P) :=
    integrable_euclideanSq_of_memLp hGε
  have hρ : 0 < (3 : ℝ) ^ k * ε := by positivity
  have hbm := measurableSet_boundaryBox (d := d) ((3 : ℝ) ^ k * ε) z
  have hi1 : IntegrableOn (fun x => euclideanSq (G (ε⁻¹ • x)))
      (boundaryBox ((3 : ℝ) ^ k * ε) z) := hint.mono_set hsub
  have hi2 : IntegrableOn (fun _ : Vec d => R ^ 2) (boundaryBox ((3 : ℝ) ^ k * ε) z) :=
    integrableOn_const (volume_boundaryBox_ne_top _ _)
  refine ⟨hi1.add hi2, ?_⟩
  have hscale : ∫ x in ε • P, euclideanSq (G (ε⁻¹ • x)) = ε ^ d * ∫ y in P, euclideanSq (G y) := by
    have h := Measure.setIntegral_comp_smul_of_pos volume
      (fun x => euclideanSq (G (ε⁻¹ • x))) P hε
    beta_reduce at h
    simp only [inv_smul_smul₀ hε.ne'] at h
    rw [Module.finrank_fin_fun, smul_eq_mul] at h
    rw [h]
    field_simp
  have hmono : ∫ x in boundaryBox ((3 : ℝ) ^ k * ε) z, euclideanSq (G (ε⁻¹ • x)) ≤
      ∫ x in ε • P, euclideanSq (G (ε⁻¹ • x)) :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
      hsub.eventuallyLE
  have hpow : ε ^ d * ((3 : ℝ) ^ (k + 2)) ^ d = (9 / 2) ^ d * (2 * ((3 : ℝ) ^ k * ε)) ^ d := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hvol := volumeReal_boundaryBox hρ.le z
  have hε0 : 0 ≤ ε ^ d := by positivity
  have hE := mul_le_mul_of_nonneg_left hen hε0
  rw [integral_add hi1 hi2, setIntegral_const, smul_eq_mul]
  have hQ : 0 ≤ (K + R) ^ 2 := sq_nonneg _
  have hB : 0 ≤ (2 * ((3 : ℝ) ^ k * ε)) ^ d := by positivity
  have hR2 : R ^ 2 ≤ (K + R) ^ 2 := pow_le_pow_left₀ hR0 (by linarith) 2
  have hR3 := mul_le_mul_of_nonneg_left hR2 hB
  rw [hvol]
  have hq : ε ^ d * (2 * (Λ + 1) * ((3 : ℝ) ^ (k + 2)) ^ d * (K + R) ^ 2) =
      2 * (Λ + 1) * (9 / 2) ^ d * (K + R) ^ 2 * (2 * ((3 : ℝ) ^ k * ε)) ^ d := by
    rw [show ε ^ d * (2 * (Λ + 1) * ((3 : ℝ) ^ (k + 2)) ^ d * (K + R) ^ 2) =
      2 * (Λ + 1) * (ε ^ d * ((3 : ℝ) ^ (k + 2)) ^ d) * (K + R) ^ 2 by ring, hpow]
    ring
  nlinarith [hmono, hscale, hE, hq, hR3]

/-- At most `3 ^ d` of the cubes `boundaryBox ρ n` contain a given point, hence for `f ≥ 0` the sum
of the integrals of `f` over the cubes is at most `3 ^ d` times its integral over a set containing
them. -/
private theorem sum_setIntegral_boundaryBox_le {ρ : ℝ} (hρ : 0 < ρ) {W : Set (Vec d)}
    (T : Finset (Fin d → ℤ)) (hT : ∀ n ∈ T, boundaryBox ρ n ⊆ W) {f : Vec d → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : IntegrableOn f W) :
    ∑ n ∈ T, ∫ x in boundaryBox ρ n, f x ≤ 3 ^ d * ∫ x in W, f x := by
  classical
  have hint : ∀ n ∈ T, Integrable ((boundaryBox ρ n).indicator f) (volume.restrict W) :=
    fun n _ => hf.indicator (measurableSet_boundaryBox ρ n)
  have hind : ∀ n ∈ T, ∫ x in boundaryBox ρ n, f x =
      ∫ x in W, (boundaryBox ρ n).indicator f x := fun n hn =>
    (integral_indicator_restrict (measurableSet_boundaryBox ρ n) (hT n hn) f).symm
  rw [Finset.sum_congr rfl hind, ← integral_finsetSum T hint, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum T hint) (hf.const_mul _) fun x => ?_
  have hc : (T.filter (fun n => x ∈ boundaryBox ρ n)).card ≤ 3 ^ d :=
    (Finset.card_le_card fun n hn => by
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, (mem_boundaryBox hρ.le).1 hn.2⟩).trans (card_filter_abs_sub_le_le hρ x T)
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf0 x)

/-- The sum of the volumes of the cubes `boundaryBox ρ n` is at most `3 ^ d` times the volume of a
set containing them. -/
private theorem sum_volumeReal_boundaryBox_le {ρ : ℝ} (hρ : 0 < ρ) {W : Set (Vec d)}
    (hW : volume W ≠ ⊤) (T : Finset (Fin d → ℤ)) (hT : ∀ n ∈ T, boundaryBox ρ n ⊆ W) :
    ∑ n ∈ T, volume.real (boundaryBox ρ n) ≤ 3 ^ d * volume.real W := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hW
  have h := sum_setIntegral_boundaryBox_le hρ T hT (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (integrable_const _)
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using h

/-- Arithmetic of the patch bound: from `|p|² b ≤ 2 J + 2 R² b` and
`I ≤ C (K + |p|)² b` one gets `I ≤ 4 C J + 4 C Y b` whenever `K² + R² ≤ Y`. -/
private theorem boundary_arith {C b K q R J Y I : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hY : K ^ 2 + R ^ 2 ≤ Y)
    (hqb : q ^ 2 * b ≤ 2 * J + 2 * R ^ 2 * b) (hI : I ≤ C * (K + q) ^ 2 * b) :
    I ≤ 4 * C * J + 4 * C * Y * b := by
  have h1 : (K + q) ^ 2 * b ≤ (2 * K ^ 2 + 2 * q ^ 2) * b :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K - q)]) hb
  have h2 : (K + q) ^ 2 * b ≤ 4 * J + 4 * Y * b := by
    nlinarith [mul_le_mul_of_nonneg_right hY hb, mul_nonneg (sq_nonneg K) hb]
  calc I ≤ C * (K + q) ^ 2 * b := hI
    _ = C * ((K + q) ^ 2 * b) := by ring
    _ ≤ C * (4 * J + 4 * Y * b) := mul_le_mul_of_nonneg_left h2 hC
    _ = 4 * C * J + 4 * C * Y * b := by ring

/-- **The boundary layer term** (Steps 5–6 of the proof of Theorem 11.10): where the cutoff
`η = Σ θₙ` is below `1`, that is within distance `3r` of `∂U`, the two-scale expansion is
controlled by the energies of the patch minimizers there and by `∇u` on the layer, the slopes `pₙ`
being bounded on their cubes by `|∇u|` plus `R`. -/
theorem exists_boundary_term_le [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 0 ≤ K → ∀ (L : Lagrangian d Λ K) (U : Set (Vec d)),
      MeasurableSet U → volume U ≠ ⊤ → ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ) (r : ℝ),
      2 * ((3 : ℝ) ^ k * ε) ≤ r →
      ∀ (S : Finset (Fin d → ℤ)) (θ : (Fin d → ℤ) → Vec d → ℝ) (η : Vec d → ℝ),
      (∀ n x, 0 ≤ θ n x) → (∀ x, ∑ n ∈ S, θ n x = η x) →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x, 3 * r < Metric.infDist x Uᶜ → η x = 1) →
      (∀ n x, θ n x ≠ 0 → (∀ i, |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ (3 : ℝ) ^ k * ε) ∧
        2 * r ≤ Metric.infDist x Uᶜ) →
      ∀ (p : (Fin d → ℤ) → Vec d) (v : (Fin d → ℤ) → Vec d → ℝ)
        (G : (Fin d → ℤ) → Vec d → Vec d),
      (∀ n, L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (p n) (v n) (G n)) →
      ∀ (A R : ℝ), 0 ≤ A → 0 ≤ R → ∀ g : Vec d → Vec d, MemLp g 2 (volume.restrict U) →
      (∀ n ∈ S, ∀ᵐ x ∂volume, (∀ i, |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ (3 : ℝ) ^ k * ε) →
        euclideanNorm (p n) ≤ euclideanNorm (g x) + R) →
      ∫ x in U, (1 - ∑ n ∈ S, θ n x) ^ 2 *
          (A + euclideanNorm (g x) +
            ∑ n ∈ S, θ n x * (euclideanNorm (G n (ε⁻¹ • x)) + euclideanNorm (p n))) ^ 2 ≤
        C * ((A + K + R) ^ 2 * volume.real (U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}) +
          ∫ x in U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r}, euclideanSq (g x)) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ, C₂ = 2 * (|Λ| + 1) * (9 / 2) ^ d + 1 := ⟨_, rfl⟩
  have hC₂pos : 0 < C₂ := by rw [hC₂def]; positivity
  refine ⟨3 + 24 * C₂ * 3 ^ d, by positivity, ?_⟩
  intro K hK L U hUm hUt ε hε k r hkr S θ η hθ0 hθsum hη hη1 hθsupp p v G hv A R hA hR0 g hg hpR
  have hΛ : 1 ≤ Λ := L.one_le_of_pos hd
  have hC₂ : 2 * (Λ + 1) * (9 / 2) ^ d + 1 = C₂ := by
    rw [hC₂def, abs_of_nonneg (by linarith)]
  have hρ : 0 < (3 : ℝ) ^ k * ε := by positivity
  have hr : 0 < r := by linarith
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hLay0m : MeasurableSet {x : Vec d | Metric.infDist x Uᶜ ≤ 3 * r} :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hW4m : MeasurableSet {x : Vec d | Metric.infDist x Uᶜ ≤ 4 * r} :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hWt : volume (U ∩ {x : Vec d | Metric.infDist x Uᶜ ≤ 4 * r}) ≠ ⊤ :=
    ne_top_of_le_ne_top hUt (measure_mono Set.inter_subset_left)
  set ρ : ℝ := (3 : ℝ) ^ k * ε with hρdef
  set Lay0 : Set (Vec d) := {x | Metric.infDist x Uᶜ ≤ 3 * r} with hLay0
  set W : Set (Vec d) := U ∩ {x | Metric.infDist x Uᶜ ≤ 4 * r} with hW
  set S' : Finset (Fin d → ℤ) := S.filter (fun n => ∃ y ∈ U ∩ Lay0, θ n y ≠ 0) with hS'
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  have hbox : ∀ n ∈ S', boundaryBox ρ n ⊆ W := by
    intro n hn
    obtain ⟨y, hyL, hyθ⟩ := (Finset.mem_filter.1 hn).2
    obtain ⟨hyb, hy2⟩ := hθsupp n y hyθ
    exact boundaryBox_subset hρ hkr ((mem_boundaryBox hρ.le).2 hyb) hy2 hyL.2
  have hboxU : ∀ n ∈ S', boundaryBox ρ n ⊆ U := fun n hn =>
    (hbox n hn).trans Set.inter_subset_left
  obtain ⟨h, hh⟩ : ∃ h : (Fin d → ℤ) → Vec d → ℝ,
      ∀ n x, h n x = euclideanSq (G n (ε⁻¹ • x)) + euclideanNorm (p n) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hh0 : ∀ n x, 0 ≤ h n x := fun n x => by
    rw [hh]
    have := euclideanSq_nonneg (G n (ε⁻¹ • x))
    positivity
  have hbi : ∀ n ∈ S', IntegrableOn (h n) (boundaryBox ρ n) ∧
      ∫ x in boundaryBox ρ n, h n x ≤
        C₂ * (K + euclideanNorm (p n)) ^ 2 * volume.real (boundaryBox ρ n) := by
    intro n hn
    have hfun : h n = fun x => euclideanSq (G n (ε⁻¹ • x)) + euclideanNorm (p n) ^ 2 :=
      funext (hh n)
    rw [hfun]
    have := boundary_box_integral (by linarith : 0 ≤ Λ) hK L hε k n (hv n)
      (Real.sqrt_nonneg _) le_rfl
    rwa [hC₂] at this
  have hφ0 : ∀ x, 0 ≤ 3 * A ^ 2 + 3 * euclideanSq (g x) := fun x => by
    have := euclideanSq_nonneg (g x)
    positivity
  have hgint := integrable_euclideanSq_of_memLp hg
  have hI1 : Integrable (Lay0.indicator fun x => 3 * A ^ 2 + 3 * euclideanSq (g x))
      (volume.restrict U) :=
    ((integrable_const _).add (hgint.const_mul 3)).indicator hLay0m
  have hI2 : ∀ n ∈ S', Integrable ((boundaryBox ρ n).indicator (h n)) (volume.restrict U) :=
    fun n hn => (integrable_indicator_iff (measurableSet_boundaryBox ρ n)).2
      (integrableOn_restrict_of_subset (measurableSet_boundaryBox ρ n) (hboxU n hn) (hbi n hn).1)
  have hkey : ∀ x ∈ U, (1 - ∑ n ∈ S, θ n x) ^ 2 * (A + euclideanNorm (g x) +
      ∑ n ∈ S, θ n x * (euclideanNorm (G n (ε⁻¹ • x)) + euclideanNorm (p n))) ^ 2 ≤
      Lay0.indicator (fun x => 3 * A ^ 2 + 3 * euclideanSq (g x)) x +
        6 * ∑ n ∈ S', (boundaryBox ρ n).indicator (h n) x := by
    intro x hxU
    have hFnn : 0 ≤ Lay0.indicator (fun x => 3 * A ^ 2 + 3 * euclideanSq (g x)) x +
        6 * ∑ n ∈ S', (boundaryBox ρ n).indicator (h n) x :=
      add_nonneg (Set.indicator_nonneg (fun y _ => hφ0 y) x)
        (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun y _ => hh0 n y) x))
    by_cases hx3 : Metric.infDist x Uᶜ ≤ 3 * r
    · have hxL : x ∈ U ∩ Lay0 := ⟨hxU, hx3⟩
      have hη1' : ∑ n ∈ S, θ n x ≤ 1 := by
        rw [hθsum x]
        exact (hη x).2
      have hc : ∀ n ∈ S, (euclideanNorm (G n (ε⁻¹ • x)) + euclideanNorm (p n)) ^ 2 ≤
          2 * h n x := by
        intro n _
        have hb0 : 0 ≤ euclideanNorm (p n) := Real.sqrt_nonneg _
        have ha2 : euclideanNorm (G n (ε⁻¹ • x)) ^ 2 = euclideanSq (G n (ε⁻¹ • x)) :=
          Real.sq_sqrt (euclideanSq_nonneg _)
        rw [hh]
        nlinarith [sq_nonneg (euclideanNorm (G n (ε⁻¹ • x)) - euclideanNorm (p n))]
      have hb := boundary_pointwise S (fun n => θ n x)
        (fun n => euclideanNorm (G n (ε⁻¹ • x)) + euclideanNorm (p n)) (fun n => h n x) A
        (euclideanNorm (g x)) (fun n => hθ0 n x) hη1' hc
      beta_reduce at hb
      have hsq : euclideanNorm (g x) ^ 2 = euclideanSq (g x) :=
        Real.sq_sqrt (euclideanSq_nonneg _)
      rw [hsq] at hb
      have hsub : ∑ n ∈ S, θ n x * h n x = ∑ n ∈ S', θ n x * h n x := by
        symm
        refine Finset.sum_subset hS'S fun n hn hn' => ?_
        have : θ n x = 0 := by
          by_contra hne
          exact hn' (Finset.mem_filter.2 ⟨hn, x, hxL, hne⟩)
        rw [this, zero_mul]
      have hS'sum : ∑ n ∈ S', θ n x * h n x ≤
          ∑ n ∈ S', (boundaryBox ρ n).indicator (h n) x := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnS := hS'S hn
        by_cases hxb : x ∈ boundaryBox ρ n
        · rw [Set.indicator_of_mem hxb]
          have hθ1 : θ n x ≤ 1 :=
            (Finset.single_le_sum (fun m _ => hθ0 m x) hnS).trans hη1'
          nlinarith [hh0 n x, hθ0 n x]
        · rw [Set.indicator_of_notMem hxb]
          have : θ n x = 0 := by
            by_contra hne
            exact hxb ((mem_boundaryBox hρ.le).2 (hθsupp n x hne).1)
          rw [this, zero_mul]
      rw [Set.indicator_of_mem (show x ∈ Lay0 from hx3)]
      linarith [hb, hsub, hS'sum]
    · have h1 := hη1 x (lt_of_not_ge hx3)
      rw [hθsum x, h1]
      calc (1 - 1 : ℝ) ^ 2 * (A + euclideanNorm (g x) + ∑ n ∈ S, θ n x *
            (euclideanNorm (G n (ε⁻¹ • x)) + euclideanNorm (p n))) ^ 2 = 0 := by ring
        _ ≤ _ := hFnn
  have hFint : Integrable (fun x => Lay0.indicator
      (fun x => 3 * A ^ 2 + 3 * euclideanSq (g x)) x +
      6 * ∑ n ∈ S', (boundaryBox ρ n).indicator (h n) x) (volume.restrict U) :=
    hI1.add ((integrable_finsetSum _ hI2).const_mul 6)
  have hAind : ∫ x in U, Lay0.indicator (fun x => 3 * A ^ 2 + 3 * euclideanSq (g x)) x =
      ∫ x in U ∩ Lay0, (3 * A ^ 2 + 3 * euclideanSq (g x)) := by
    rw [integral_indicator hLay0m, Measure.restrict_restrict hLay0m, Set.inter_comm Lay0 U]
  have hB : ∑ n ∈ S', ∫ x in U, (boundaryBox ρ n).indicator (h n) x =
      ∑ n ∈ S', ∫ x in boundaryBox ρ n, h n x :=
    Finset.sum_congr rfl fun n hn =>
      integral_indicator_restrict (measurableSet_boundaryBox ρ n) (hboxU n hn) (h n)
  have hFeq : ∫ x in U, (Lay0.indicator (fun x => 3 * A ^ 2 + 3 * euclideanSq (g x)) x +
      6 * ∑ n ∈ S', (boundaryBox ρ n).indicator (h n) x) =
      (∫ x in U ∩ Lay0, (3 * A ^ 2 + 3 * euclideanSq (g x))) +
        6 * ∑ n ∈ S', ∫ x in boundaryBox ρ n, h n x := by
    rw [integral_add hI1 ((integrable_finsetSum _ hI2).const_mul 6), integral_const_mul,
      integral_finsetSum _ hI2, hAind, hB]
  have hUL : volume (U ∩ Lay0) ≠ ⊤ := ne_top_of_le_ne_top hUt (measure_mono Set.inter_subset_left)
  have : IsFiniteMeasure (volume.restrict (U ∩ Lay0)) := isFiniteMeasure_restrict.mpr hUL
  have hgint' : IntegrableOn (fun x => euclideanSq (g x)) (U ∩ Lay0) :=
    IntegrableOn.mono_set hgint Set.inter_subset_left
  have hφint : ∫ x in U ∩ Lay0, (3 * A ^ 2 + 3 * euclideanSq (g x)) =
      3 * A ^ 2 * volume.real (U ∩ Lay0) + 3 * ∫ x in U ∩ Lay0, euclideanSq (g x) := by
    rw [integral_add (integrable_const _) (hgint'.const_mul 3), setIntegral_const,
      integral_const_mul, smul_eq_mul]
    ring
  have hLayW : U ∩ Lay0 ⊆ W := fun x hx => by
    have h3 : Metric.infDist x Uᶜ ≤ 3 * r := hx.2
    exact ⟨hx.1, show Metric.infDist x Uᶜ ≤ 4 * r by linarith⟩
  have hgW : IntegrableOn (fun x => euclideanSq (g x)) W :=
    IntegrableOn.mono_set hgint Set.inter_subset_left
  have hJLW : ∫ x in U ∩ Lay0, euclideanSq (g x) ≤ ∫ x in W, euclideanSq (g x) :=
    setIntegral_mono_set hgW (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
      hLayW.eventuallyLE
  have hV1 : volume.real (U ∩ Lay0) ≤ volume.real W := measureReal_mono hLayW hWt
  have hV0 : 0 ≤ volume.real (U ∩ Lay0) := measureReal_nonneg
  have hW0 : 0 ≤ volume.real W := measureReal_nonneg
  have hJW0 : 0 ≤ ∫ x in W, euclideanSq (g x) := integral_nonneg fun x => euclideanSq_nonneg _
  have hKR : K ^ 2 + R ^ 2 ≤ (A + K + R) ^ 2 := by
    nlinarith [mul_nonneg hA hK, mul_nonneg hA hR0, mul_nonneg hK hR0, sq_nonneg A]
  have hqb : ∀ n ∈ S', euclideanNorm (p n) ^ 2 * volume.real (boundaryBox ρ n) ≤
      2 * (∫ x in boundaryBox ρ n, euclideanSq (g x)) +
        2 * R ^ 2 * volume.real (boundaryBox ρ n) := by
    intro n hn
    have hgb : IntegrableOn (fun x => euclideanSq (g x)) (boundaryBox ρ n) :=
      IntegrableOn.mono_set hgint (hboxU n hn)
    have : IsFiniteMeasure (volume.restrict (boundaryBox ρ n)) :=
      isFiniteMeasure_restrict.mpr (volume_boundaryBox_ne_top ρ n)
    have hae : ∀ᵐ x ∂(volume.restrict (boundaryBox ρ n)),
        euclideanNorm (p n) ^ 2 ≤ 2 * euclideanSq (g x) + 2 * R ^ 2 := by
      refine (ae_restrict_iff' (measurableSet_boundaryBox ρ n)).2
        ((hpR n (hS'S hn)).mono fun x hx hxb => ?_)
      have h1 := hx ((mem_boundaryBox hρ.le).1 hxb)
      have h0 : 0 ≤ euclideanNorm (p n) := Real.sqrt_nonneg _
      have hsq : euclideanNorm (g x) ^ 2 = euclideanSq (g x) :=
        Real.sq_sqrt (euclideanSq_nonneg _)
      nlinarith [sq_nonneg (euclideanNorm (g x) - R)]
    have hI : ∫ x in boundaryBox ρ n, euclideanNorm (p n) ^ 2 ≤
        ∫ x in boundaryBox ρ n, (2 * euclideanSq (g x) + 2 * R ^ 2) :=
      integral_mono_ae (integrable_const (euclideanNorm (p n) ^ 2))
        ((hgb.const_mul 2).add (integrable_const _)) hae
    rw [integral_add (hgb.const_mul 2) (integrable_const _), integral_const_mul,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hI
    linarith
  have hbi2 : ∀ n ∈ S', ∫ x in boundaryBox ρ n, h n x ≤
      4 * C₂ * (∫ x in boundaryBox ρ n, euclideanSq (g x)) +
        4 * C₂ * (A + K + R) ^ 2 * volume.real (boundaryBox ρ n) := fun n hn =>
    boundary_arith (J := ∫ x in boundaryBox ρ n, euclideanSq (g x)) (Y := (A + K + R) ^ 2)
      hC₂pos.le measureReal_nonneg hKR (hqb n hn) (hbi n hn).2
  have hcount := sum_volumeReal_boundaryBox_le hρ hWt S' hbox
  have hcountJ := sum_setIntegral_boundaryBox_le hρ S' hbox
    (fun x => euclideanSq_nonneg (g x)) hgW
  have hsumI : ∑ n ∈ S', ∫ x in boundaryBox ρ n, h n x ≤
      4 * C₂ * (3 ^ d * ∫ x in W, euclideanSq (g x)) +
        4 * C₂ * (A + K + R) ^ 2 * (3 ^ d * volume.real W) := by
    calc ∑ n ∈ S', ∫ x in boundaryBox ρ n, h n x
        ≤ ∑ n ∈ S', (4 * C₂ * (∫ x in boundaryBox ρ n, euclideanSq (g x)) +
            4 * C₂ * (A + K + R) ^ 2 * volume.real (boundaryBox ρ n)) :=
          Finset.sum_le_sum hbi2
      _ = 4 * C₂ * (∑ n ∈ S', ∫ x in boundaryBox ρ n, euclideanSq (g x)) +
            4 * C₂ * (A + K + R) ^ 2 * ∑ n ∈ S', volume.real (boundaryBox ρ n) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcountJ (by linarith))
          (mul_le_mul_of_nonneg_left hcount (mul_nonneg (by linarith) (sq_nonneg _)))
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) hFint
    ((ae_restrict_iff' hUm).2 (Filter.Eventually.of_forall hkey))).trans ?_
  rw [hFeq, hφint]
  have hAY : A ^ 2 ≤ (A + K + R) ^ 2 := pow_le_pow_left₀ hA (by linarith) 2
  have h1 : A ^ 2 * volume.real (U ∩ Lay0) ≤ (A + K + R) ^ 2 * volume.real W :=
    mul_le_mul hAY hV1 hV0 (sq_nonneg _)
  generalize (A + K + R) ^ 2 = Y at *
  generalize (3 : ℝ) ^ d = D at *
  nlinarith [h1, hJLW, hsumI]

end QSH
