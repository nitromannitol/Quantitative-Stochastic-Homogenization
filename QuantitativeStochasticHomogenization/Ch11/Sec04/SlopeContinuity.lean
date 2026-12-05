import QuantitativeStochasticHomogenization.Ch11.Sec04.FluxNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec04.MinimizerNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangianConvexity
import QuantitativeStochasticHomogenization.Ch02.Sec03.HatNormAlgebra

/-!
# Continuity in the slope of the negative norms of the minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.11: the random variable
`3^{-m} sup_{p ∈ B_M} (‖∇v(·, □_m, p) - p‖_{Ĥ⁻¹(□_m)}
  + ‖D_pL(∇v(·, □_m, p), ·) - D L̄(p)‖_{Ĥ⁻¹(□_m)})`
is a supremum over the uncountable ball `B_M`. It is measurable because the quantity in the
supremum is continuous in `p`, so that the supremum is attained along a countable dense subset.

* `Lagrangian.IsMinimizer.average_euclideanSq_sub_le_of_slope`: the gradients of the minimizers
  of `μ(U, p)` and `μ(U, p')` satisfy `⨍_U |∇v - ∇v'|² ≤ 2Λ |p - p'|²`. The field `∇v' + (p - p')`
  is a competitor for `μ(U, p)`, so the quadratic response (11.25) bounds `½ ⨍ |∇v' + p - p' - ∇v|²`
  by `⨍ L(∇v' + p - p') - μ(U, p)`; the upper first-order bound for `L` and the expansion (11.28)
  of `μ(U, ·)` at `p'` bound this by `((Λ - 1)/2) |p - p'|²`.
* `vectorHatNegativeSobolevNorm_add_le` and `vectorHatNegativeSobolevNorm_triadicCube_le`: the
  vector `Ĥ⁻¹` norm is subadditive and at most `d 3^m` times the normalized `L²` norm on `□_m`.
* `measurable_iSup_originBall_of_continuousOn`: a supremum over the ball of a continuous family
  of measurable functions with values in `[0, ∞]` is measurable.
* `Lagrangian.IsMinimizer.negativeNormSum_le` and `Lagrangian.continuousOn_negativeNormSum`: the
  sum of the two negative norms of Lemma 11.11 is finite and continuous in `p` on the ball, for
  any family of minimizers and any `G` continuous on the ball (the case of interest is `G = D L̄`).
* `euclideanNorm_gradient_effLagrangian_sub_le` and `continuous_gradient_effLagrangian`: `D L̄` is
  Lipschitz with constant `Λ²`, from the two-sided quadratic bounds for `L̄`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem euclideanNorm_sq_sc (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem euclideanSq_sub_comm_sc (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanSq_sub_le_sc (x y : Vec d) :
    euclideanSq (x - y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i)]

private theorem euclideanSq_zero_sc : euclideanSq (0 : Vec d) = 0 := by
  simp [euclideanSq, dot]

private theorem euclideanNorm_zero_sc : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq_zero_sc]

private theorem abs_apply_le_euclideanNorm_sc (x : Vec d) (i : Fin d) :
    |x i| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  simp only [euclideanSq, dot]
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem continuous_euclideanSq_sc : Continuous (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  fun_prop

private theorem continuous_euclideanNorm_sc : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp continuous_euclideanSq_sc

private theorem continuous_euclideanSq_sub_const_sc (p₀ : Vec d) :
    Continuous fun p : Vec d => euclideanSq (p - p₀) :=
  continuous_euclideanSq_sc.comp (continuous_id.sub continuous_const)

private theorem continuous_euclideanNorm_sub_const_sc (p₀ : Vec d) :
    Continuous fun p : Vec d => euclideanNorm (p - p₀) :=
  continuous_euclideanNorm_sc.comp (continuous_id.sub continuous_const)

private theorem memLp_of_sub_const_sc {U : Set (Vec d)} (hU : volume U ≠ ⊤) {p : Vec d}
    {g : Vec d → Vec d} (h : MemLp (fun x => g x - p) 2 (volume.restrict U)) :
    MemLp g 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  convert h.add (memLp_const p) using 1
  funext x
  simp

private theorem setAverage_add_sc {U : Set (Vec d)} {f h : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hh : Integrable h (volume.restrict U)) :
    ⨍ x in U, (f x + h x) ∂volume = (⨍ x in U, f x ∂volume) + ⨍ x in U, h x ∂volume := by
  simp only [setAverage_eq]
  rw [integral_add hf hh, smul_add]

private theorem setAverage_const_mul_sc {U : Set (Vec d)} (c : ℝ) (f : Vec d → ℝ) :
    ⨍ x in U, c * f x ∂volume = c * ⨍ x in U, f x ∂volume := by
  simp only [setAverage_eq, integral_const_mul, smul_eq_mul]
  ring

private theorem integrable_dot_const_sc {U : Set (Vec d)} (hU : volume U ≠ ⊤) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (e : Vec d) :
    Integrable (fun x => dot (F x) e) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => ((hF.eval i).integrable one_le_two).mul_const _

/-- The average of `F · e` against a constant vector `e` is `e` dotted with the averages of the
components of `F`. -/
private theorem setAverage_dot_const_sc {U : Set (Vec d)} (hU : volume U ≠ ⊤) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (e : Vec d) :
    ⨍ x in U, dot (F x) e ∂volume = dot e (fun i => ⨍ x in U, F x i ∂volume) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  simp only [dot, setAverage_eq, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => ((hF.eval i).integrable one_le_two).mul_const _,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const]; ring

/-! ## Lipschitz dependence of the minimizer gradients on the slope -/

namespace Lagrangian

/-- **The gradients of the minimizers are Lipschitz in the slope** (Lemma 11.11, Step 1): for
minimizers `(v, g)` of `μ(U, p)` and `(v', g')` of `μ(U, p')`, `⨍_U |g - g'|² ≤ 2Λ |p - p'|²`. -/
theorem IsMinimizer.average_euclideanSq_sub_le_of_slope {Λ K : ℝ} {L : Lagrangian d Λ K}
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p p' : Vec d}
    {v v' : Vec d → ℝ} {g g' : Vec d → Vec d} (hv : L.IsMinimizer U p v g)
    (hv' : L.IsMinimizer U p' v' g') :
    ⨍ x in U, euclideanSq (g x - g' x) ∂volume ≤ 2 * Λ * euclideanSq (p - p') := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := memLp_of_sub_const_sc hUt hv.1.2.1
  have hg' : MemLp g' 2 (volume.restrict U) := memLp_of_sub_const_sc hUt hv'.1.2.1
  have hh : MemLp (fun x => g' x + (p - p')) 2 (volume.restrict U) := hg'.add (memLp_const _)
  have hw : H01 U (fun x => (v' x - dot p' x + dot p x) - dot p x)
      (fun x => (g' x + (p - p')) - p) := by
    have e1 : (fun x => (v' x - dot p' x + dot p x) - dot p x) = fun x => v' x - dot p' x := by
      funext x
      ring
    have e2 : (fun x => (g' x + (p - p')) - p) = fun x => g' x - p' := by
      funext x
      abel
    rw [e1, e2]
    exact hv'.1
  have hq := (hv.quadraticResponse hUb hU0 hw).1
  have hflux := L.memLp_flux_comp hUt hg'
  have hup : ⨍ x in U, L.toFun (g' x + (p - p')) x ∂volume ≤
      ⨍ x in U, (L.toFun (g' x) x + dot (L.flux (g' x) x) (p - p') +
        Λ / 2 * euclideanSq (p - p')) ∂volume := by
    refine setAverage_mono_of_integrableOn (L.integrable_toFun_comp hUt hh)
      (((L.integrable_toFun_comp hUt hg').add (integrable_dot_const_sc hUt hflux _)).add
        (integrable_const _)) fun x => ?_
    have h := L.le_add_dot_flux_add (g' x) (g' x + (p - p')) x
    rwa [add_sub_cancel_left] at h
  have iL := L.integrable_toFun_comp hUt hg'
  have iD := integrable_dot_const_sc hUt hflux (p - p')
  have eav : ⨍ x in U, (L.toFun (g' x) x + dot (L.flux (g' x) x) (p - p') +
      Λ / 2 * euclideanSq (p - p')) ∂volume =
      (⨍ x in U, L.toFun (g' x) x ∂volume) + dot (p - p') (fun i => ⨍ x in U, L.flux (g' x) x i
        ∂volume) + Λ / 2 * euclideanSq (p - p') := by
    rw [setAverage_add_sc (f := fun x => L.toFun (g' x) x + dot (L.flux (g' x) x) (p - p'))
      (h := fun _ => Λ / 2 * euclideanSq (p - p')) (iL.add iD) (integrable_const _),
      setAverage_add_sc iL iD, setAverage_dot_const_sc hUt hflux, setAverage_const hU0 hUt]
  rw [eav, hv'.2] at hup
  have hbreg := (hv'.mu_sub_sub_dot_bounds hUb hU0 p).1
  have hA : ⨍ x in U, euclideanSq (g' x + (p - p') - g x) ∂volume ≤
      (Λ - 1) * euclideanSq (p - p') := by
    linarith
  have hpt : ∀ x, euclideanSq (g x - g' x) ≤
      2 * euclideanSq (g' x + (p - p') - g x) + 2 * euclideanSq (p - p') := fun x => by
    have h := euclideanSq_sub_le_sc (p - p') (g' x + (p - p') - g x)
    have e : p - p' - (g' x + (p - p') - g x) = g x - g' x := by abel
    rw [e] at h
    linarith
  have iS : Integrable (fun x => euclideanSq (g' x + (p - p') - g x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (hh.sub hg)
  calc ⨍ x in U, euclideanSq (g x - g' x) ∂volume
      ≤ ⨍ x in U, (2 * euclideanSq (g' x + (p - p') - g x) + 2 * euclideanSq (p - p')) ∂volume :=
        setAverage_mono_of_integrableOn (integrable_euclideanSq_of_memLp (hg.sub hg'))
          ((iS.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * ⨍ x in U, euclideanSq (g' x + (p - p') - g x) ∂volume + 2 * euclideanSq (p - p') := by
        rw [setAverage_add_sc (f := fun x => 2 * euclideanSq (g' x + (p - p') - g x))
          (h := fun _ => 2 * euclideanSq (p - p')) (iS.const_mul 2) (integrable_const _),
          setAverage_const_mul_sc, setAverage_const hU0 hUt]
    _ ≤ 2 * Λ * euclideanSq (p - p') := by nlinarith

end Lagrangian

/-! ## The `Ĥ⁻¹` norm of vector fields -/

/-- Subadditivity of the vector `Ĥ⁻¹(U)` norm for fields in `L²(U)`. -/
theorem vectorHatNegativeSobolevNorm_add_le {U : Set (Vec d)} {F F' : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hF' : MemLp F' 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U (fun x => F x + F' x) ≤
      vectorHatNegativeSobolevNorm U F + vectorHatNegativeSobolevNorm U F' := by
  unfold vectorHatNegativeSobolevNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hatNegativeSobolevNorm_add_le (hF.eval j) (hF'.eval j)

/-- The vector `Ĥ⁻¹(U)` norm is at most `d |U|^{1/d}` times the normalized `L²(U)` norm. -/
theorem vectorHatNegativeSobolevNorm_le_rms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U F ≤
      ENNReal.ofReal (d * (volume U).toReal ^ ((1 : ℝ) / d) * vectorRms volume U F) := by
  have hV : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  unfold vectorHatNegativeSobolevNorm
  calc ∑ j : Fin d, hatNegativeSobolevNorm U (fun x => F x j)
      ≤ ∑ _j : Fin d, ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d) *
          vectorRms volume U F) := Finset.sum_le_sum fun j _ =>
        (hatNegativeSobolevNorm_le_rms hU0 hUt (hF.eval j)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (scalarRms_apply_le_vectorRms hF j) hV))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1
        ring

private theorem rpow_one_div_volume_triadicCube [NeZero d] (m : ℕ) :
    (volume (triadicCube d m)).toReal ^ ((1 : ℝ) / d) = (3 : ℝ) ^ m := by
  rw [← measureReal_def, volumeReal_triadicCube, one_div]
  exact Real.pow_rpow_inv_natCast (by positivity) (NeZero.ne d)

/-- On `□_m`, the vector `Ĥ⁻¹` norm is at most `d 3^m` times the normalized `L²` norm. -/
theorem vectorHatNegativeSobolevNorm_triadicCube_le [NeZero d] (m : ℕ) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (triadicCube d m))) :
    vectorHatNegativeSobolevNorm (triadicCube d m) F ≤
      ENNReal.ofReal (d * (3 : ℝ) ^ m * vectorRms volume (triadicCube d m) F) := by
  have h := vectorHatNegativeSobolevNorm_le_rms (volume_triadicCube_ne_zero d m)
    (volume_triadicCube_ne_top d m) hF
  rwa [rpow_one_div_volume_triadicCube] at h

/-- Perturbation bound for the vector `Ĥ⁻¹` norm on `□_m`: `‖F‖ ≤ ‖F'‖ + d 3^m ‖F - F'‖_{L̲²}`. -/
theorem vectorHatNegativeSobolevNorm_le_add_rms_triadicCube [NeZero d] (m : ℕ)
    {F F' : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (triadicCube d m)))
    (hF' : MemLp F' 2 (volume.restrict (triadicCube d m))) :
    vectorHatNegativeSobolevNorm (triadicCube d m) F ≤
      vectorHatNegativeSobolevNorm (triadicCube d m) F' +
        ENNReal.ofReal (d * (3 : ℝ) ^ m *
          vectorRms volume (triadicCube d m) (fun x => F x - F' x)) := by
  have hD : MemLp (fun x => F x - F' x) 2 (volume.restrict (triadicCube d m)) := hF.sub hF'
  calc vectorHatNegativeSobolevNorm (triadicCube d m) F
      = vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => F' x + (F x - F' x)) := by
        congr 1
        funext x
        simp
    _ ≤ vectorHatNegativeSobolevNorm (triadicCube d m) F' +
          vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => F x - F' x) :=
        vectorHatNegativeSobolevNorm_add_le hF' hD
    _ ≤ _ := add_le_add le_rfl (vectorHatNegativeSobolevNorm_triadicCube_le m hD)

/-! ## A supremum over the ball -/

/-- **A supremum over a ball is measurable.** Let `Φ ω` be a family of functions of the slope
with values in `[0, ∞]`, measurable in `ω` for each slope and continuous on the ball `B_M` for
each `ω`. Then `ω ↦ sup_{p ∈ B_M} Φ ω p` is measurable: the supremum over `B_M` equals the
supremum over a countable dense subset of `B_M`. -/
theorem measurable_iSup_originBall_of_continuousOn {Ω : Type*} [MeasurableSpace Ω] {M : ℝ}
    {Φ : Ω → Vec d → ℝ≥0∞} (hmeas : ∀ p, Measurable fun ω => Φ ω p)
    (hcont : ∀ ω, ContinuousOn (Φ ω) (originBall d M)) :
    Measurable fun ω => ⨆ p : originBall d M, Φ ω p := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (originBall d M)
  have : Countable D := hDc.to_subtype
  have key : ∀ ω, ⨆ p : originBall d M, Φ ω p = ⨆ q : D, Φ ω q.1.1 := fun ω => by
    refine le_antisymm (iSup_le fun p => ?_)
      (iSup_le fun q => le_iSup (fun p : originBall d M => Φ ω p.1) q.1)
    have hf : Continuous fun s : originBall d M => Φ ω s.1 :=
      continuousOn_iff_continuous_domRestrict.1 (hcont ω)
    have hcl : IsClosed {s : originBall d M | Φ ω s.1 ≤ ⨆ q : D, Φ ω q.1.1} :=
      isClosed_le hf continuous_const
    have hsub : D ⊆ {s : originBall d M | Φ ω s.1 ≤ ⨆ q : D, Φ ω q.1.1} := fun s hs =>
      le_iSup (fun q : D => Φ ω q.1.1) ⟨s, hs⟩
    have := closure_minimal hsub hcl
    rw [hDd.closure_eq] at this
    exact this (Set.mem_univ p)
  simp_rw [key]
  exact Measurable.iSup fun q => hmeas _

/-! ## The negative norms of the minimizer along a family of slopes -/

namespace Lagrangian

private theorem zero_le_K_sc {Λ K : ℝ} (L : Lagrangian d Λ K) : 0 ≤ K := by
  obtain ⟨x, hx⟩ := L.ae_euclideanNorm_flux_le.exists
  have h0 := hx 0
  rw [euclideanNorm_zero_sc, mul_zero, add_zero] at h0
  exact (Real.sqrt_nonneg _).trans h0

/-- The normalized `L²` norm of `Δ - e` for a constant `e`, from a bound on `⨍ |Δ|²`. -/
private theorem vectorRms_sub_const_le_sc {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {Δ : Vec d → Vec d} (hΔ : MemLp Δ 2 (volume.restrict U)) (e : Vec d)
    {c : ℝ} (hc : ⨍ x in U, euclideanSq (Δ x) ∂volume ≤ c) :
    vectorRms volume U (fun x => Δ x - e) ≤ √(2 * c + 2 * euclideanSq e) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have iS : Integrable (fun x => euclideanSq (Δ x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hΔ
  refine Real.sqrt_le_sqrt ?_
  calc ⨍ x in U, euclideanSq (Δ x - e) ∂volume
      ≤ ⨍ x in U, (2 * euclideanSq (Δ x) + 2 * euclideanSq e) ∂volume :=
        setAverage_mono_of_integrableOn (integrable_euclideanSq_of_memLp (hΔ.sub (memLp_const e)))
          ((iS.const_mul 2).add (integrable_const _)) fun x => euclideanSq_sub_le_sc _ _
    _ = 2 * ⨍ x in U, euclideanSq (Δ x) ∂volume + 2 * euclideanSq e := by
        rw [setAverage_add_sc (f := fun x => 2 * euclideanSq (Δ x))
          (h := fun _ => 2 * euclideanSq e) (iS.const_mul 2) (integrable_const _),
          setAverage_const_mul_sc, setAverage_const hU0 hUt]
    _ ≤ 2 * c + 2 * euclideanSq e := by linarith

/-- **The negative norms of the minimizer are finite.** There is `C(Λ)` such that for every
minimizer `(v, g)` of `μ(□_m, p)` and every `c`,
`‖g - p‖_{Ĥ⁻¹(□_m)} + ‖D_pL(g, ·) - c‖_{Ĥ⁻¹(□_m)} ≤ C 3^m (K + |p| + |c|)`. -/
theorem IsMinimizer.negativeNormSum_le [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ} (L : Lagrangian d Λ K) (m : ℕ) (p c : Vec d)
      (v : Vec d → ℝ) (g : Vec d → Vec d), L.IsMinimizer (triadicCube d m) p v g →
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g x) x - c) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ m * (K + euclideanNorm p + euclideanNorm c)) := by
  obtain ⟨C₂, hC₂, h2⟩ := IsMinimizer.vectorRms_sub_le (d := d) Λ
  refine ⟨d * (C₂ + 1 + |Λ| * (C₂ + 1)), by positivity, fun {K} L m p c v g hv => ?_⟩
  have hK := zero_le_K_sc L
  have hΛ : 0 ≤ Λ := zero_le_one.trans (L.one_le_of_pos (NeZero.pos d))
  have hU := volume_triadicCube_ne_top d m
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hU
  have hgp : MemLp (fun x => g x - p) 2 (volume.restrict (triadicCube d m)) := hv.1.2.1
  have hgL := memLp_of_sub_const_sc hU hgp
  have hF : MemLp (fun x => L.flux (g x) x - c) 2 (volume.restrict (triadicCube d m)) :=
    (L.memLp_flux_comp hU hgL).sub (memLp_const c)
  have r1 := h2 hK L m p v g hv
  have r2 := IsMinimizer.vectorRms_flux_sub_le hΛ m hv c
  have hp := euclideanNorm_nonneg p
  have hc := euclideanNorm_nonneg c
  have ha : (0 : ℝ) ≤ d * (3 : ℝ) ^ m := by positivity
  set s := K + euclideanNorm p with hs
  have r2' : vectorRms volume (triadicCube d m) (fun x => L.flux (g x) x - c) ≤
      K + Λ * (C₂ * s + euclideanNorm p) + euclideanNorm c := by
    have := mul_le_mul_of_nonneg_left r1 hΛ
    linarith
  have hin : C₂ * s + (K + Λ * (C₂ * s + euclideanNorm p) + euclideanNorm c) ≤
      (C₂ + 1 + Λ * (C₂ + 1)) * (K + euclideanNorm p + euclideanNorm c) := by
    simp only [hs]
    nlinarith [mul_nonneg hC₂ hc, mul_nonneg hΛ (mul_nonneg hC₂ hc), mul_nonneg hΛ hK,
      mul_nonneg hΛ hc]
  calc vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g x) x - c)
      ≤ ENNReal.ofReal (d * (3 : ℝ) ^ m * (C₂ * s)) +
        ENNReal.ofReal (d * (3 : ℝ) ^ m * (K + Λ * (C₂ * s + euclideanNorm p) +
          euclideanNorm c)) :=
        add_le_add ((vectorHatNegativeSobolevNorm_triadicCube_le m hgp).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left r1 ha)))
          ((vectorHatNegativeSobolevNorm_triadicCube_le m hF).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left r2' ha)))
    _ = ENNReal.ofReal (d * (3 : ℝ) ^ m * (C₂ * s + (K + Λ * (C₂ * s + euclideanNorm p) +
          euclideanNorm c))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg hΛ]
        calc d * (3 : ℝ) ^ m * (C₂ * s + (K + Λ * (C₂ * s + euclideanNorm p) + euclideanNorm c))
            ≤ d * (3 : ℝ) ^ m * ((C₂ + 1 + Λ * (C₂ + 1)) * (K + euclideanNorm p +
              euclideanNorm c)) := mul_le_mul_of_nonneg_left hin ha
          _ = _ := by ring

/-- The two-slope estimate: for minimizers `(v, g)` of `μ(□_m, p)` and `(v', g')` of
`μ(□_m, q)` and any `G, G'`, the sum of the two negative norms at `p` is at most that at `q`
plus an explicit error, of order `3^m (|p - q| + |G - G'|)`. -/
private theorem negativeNormSum_le_add {Λ K : ℝ} [NeZero d] (L : Lagrangian d Λ K) (m : ℕ)
    {p q : Vec d} {v v' : Vec d → ℝ} {g g' : Vec d → Vec d} {G G' : Vec d}
    (hp : L.IsMinimizer (triadicCube d m) p v g) (hq : L.IsMinimizer (triadicCube d m) q v' g') :
    vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g x) x - G) ≤
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g' x - q) +
        vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g' x) x - G') +
      (ENNReal.ofReal (d * (3 : ℝ) ^ m *
          √(2 * (2 * Λ * euclideanSq (p - q)) + 2 * euclideanSq (p - q))) +
        ENNReal.ofReal (d * (3 : ℝ) ^ m *
          √(2 * (Λ ^ 2 * (2 * Λ * euclideanSq (p - q))) + 2 * euclideanSq (G - G')))) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans (L.one_le_of_pos (NeZero.pos d))
  have hUb := isBounded_triadicCube (d := d) m
  have hU0 := volume_triadicCube_ne_zero d m
  have hU := volume_triadicCube_ne_top d m
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hU
  have hgp : MemLp (fun x => g x - p) 2 (volume.restrict (triadicCube d m)) := hp.1.2.1
  have hgq : MemLp (fun x => g' x - q) 2 (volume.restrict (triadicCube d m)) := hq.1.2.1
  have hg := memLp_of_sub_const_sc hU hgp
  have hg' := memLp_of_sub_const_sc hU hgq
  have hF : MemLp (fun x => L.flux (g x) x - G) 2 (volume.restrict (triadicCube d m)) :=
    (L.memLp_flux_comp hU hg).sub (memLp_const G)
  have hF' : MemLp (fun x => L.flux (g' x) x - G') 2 (volume.restrict (triadicCube d m)) :=
    (L.memLp_flux_comp hU hg').sub (memLp_const G')
  have ha : (0 : ℝ) ≤ d * (3 : ℝ) ^ m := by positivity
  have hΔ := IsMinimizer.average_euclideanSq_sub_le_of_slope hUb hU0 hp hq
  -- the first term
  have hA : vectorRms volume (triadicCube d m) (fun x => (g x - p) - (g' x - q)) ≤
      √(2 * (2 * Λ * euclideanSq (p - q)) + 2 * euclideanSq (p - q)) := by
    have e : (fun x => (g x - p) - (g' x - q)) = fun x => (g x - g' x) - (p - q) := by
      funext x
      abel
    rw [e]
    exact vectorRms_sub_const_le_sc hU0 hU (hg.sub hg') (p - q) hΔ
  -- the second term
  have hΔ2 : ⨍ x in triadicCube d m, euclideanSq (L.flux (g x) x - L.flux (g' x) x) ∂volume ≤
      Λ ^ 2 * (2 * Λ * euclideanSq (p - q)) := by
    calc ⨍ x in triadicCube d m, euclideanSq (L.flux (g x) x - L.flux (g' x) x) ∂volume
        ≤ ⨍ x in triadicCube d m, (Λ ^ 2 * euclideanSq (g x - g' x)) ∂volume :=
          setAverage_mono_of_integrableOn
            (integrable_euclideanSq_of_memLp ((L.memLp_flux_comp hU hg).sub
              (L.memLp_flux_comp hU hg')))
            ((integrable_euclideanSq_of_memLp (hg.sub hg')).const_mul _) fun x => by
            have h1 := L.euclideanNorm_flux_sub_le (g x) (g' x) x
            have h2 := pow_le_pow_left₀ (euclideanNorm_nonneg _) h1 2
            rw [mul_pow, euclideanNorm_sq_sc, euclideanNorm_sq_sc] at h2
            exact h2
      _ = Λ ^ 2 * ⨍ x in triadicCube d m, euclideanSq (g x - g' x) ∂volume :=
          setAverage_const_mul_sc _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hΔ (sq_nonneg Λ)
  have hB : vectorRms volume (triadicCube d m)
      (fun x => (L.flux (g x) x - G) - (L.flux (g' x) x - G')) ≤
      √(2 * (Λ ^ 2 * (2 * Λ * euclideanSq (p - q))) + 2 * euclideanSq (G - G')) := by
    have e : (fun x => (L.flux (g x) x - G) - (L.flux (g' x) x - G')) =
        fun x => (L.flux (g x) x - L.flux (g' x) x) - (G - G') := by
      funext x
      abel
    rw [e]
    exact vectorRms_sub_const_le_sc hU0 hU ((L.memLp_flux_comp hU hg).sub
      (L.memLp_flux_comp hU hg')) (G - G') hΔ2
  calc vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g x) x - G)
      ≤ (vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g' x - q) +
          ENNReal.ofReal (d * (3 : ℝ) ^ m * √(2 * (2 * Λ * euclideanSq (p - q)) +
            2 * euclideanSq (p - q)))) +
        (vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g' x) x - G') +
          ENNReal.ofReal (d * (3 : ℝ) ^ m * √(2 * (Λ ^ 2 * (2 * Λ * euclideanSq (p - q))) +
            2 * euclideanSq (G - G')))) :=
        add_le_add
          ((vectorHatNegativeSobolevNorm_le_add_rms_triadicCube m hgp hgq).trans
            (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA ha))))
          ((vectorHatNegativeSobolevNorm_le_add_rms_triadicCube m hF hF').trans
            (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB ha))))
    _ = _ := by ring

/-- An `ℝ≥0∞`-valued function squeezed between `a - h` and `a + h` with `h → 0` and `a < ∞`
tends to `a`. -/
private theorem tendsto_of_le_add_sc {α : Type*} {f : Filter α} {Ψ h : α → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (hh : Tendsto h f (𝓝 0)) (h1 : ∀ᶠ x in f, Ψ x ≤ a + h x)
    (h2 : ∀ᶠ x in f, a ≤ Ψ x + h x) : Tendsto Ψ f (𝓝 a) := by
  have hup : Tendsto (fun x => a + h x) f (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add hh
  have hlow : Tendsto (fun x => a - h x) f (𝓝 a) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := a)) hh (Or.inl ha)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ h1
  filter_upwards [h2] with x hx
  exact tsub_le_iff_right.2 hx

/-- **Continuity in the slope of the negative norms of the minimizer** (Lemma 11.11): let
`G` be continuous on `B_M` (in the application `G = D L̄`) and let `(v p, g p)` be a minimizer of
`μ(□_m, p)` for each `p ∈ B_M`. Then
`p ↦ ‖g p - p‖_{Ĥ⁻¹(□_m)} + ‖D_pL(g p, ·) - G p‖_{Ĥ⁻¹(□_m)}`, with values in `[0, ∞]`, is continuous
on `B_M`. -/
theorem continuousOn_negativeNormSum {Λ K : ℝ} [NeZero d] (L : Lagrangian d Λ K) (m : ℕ)
    {M : ℝ} {G : Vec d → Vec d} (hG : ContinuousOn G (originBall d M))
    {v : Vec d → Vec d → ℝ} {g : Vec d → Vec d → Vec d}
    (hv : ∀ p ∈ originBall d M, L.IsMinimizer (triadicCube d m) p (v p) (g p)) :
    ContinuousOn (fun p => vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g p x - p) +
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g p x) x - G p))
      (originBall d M) := by
  intro p0 hp0
  obtain ⟨C, -, hfin⟩ := IsMinimizer.negativeNormSum_le (d := d) Λ
  have ha := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hfin L m p0 (G p0) (v p0) (g p0) (hv p0 hp0))
  have T1 : Tendsto (fun p => euclideanSq (p - p0)) (𝓝[originBall d M] p0) (𝓝 0) := by
    have h := (continuous_euclideanSq_sub_const_sc p0).tendsto p0
    simp only [sub_self, euclideanSq_zero_sc] at h
    exact h.mono_left nhdsWithin_le_nhds
  have T2 : Tendsto (fun p => euclideanSq (G p - G p0)) (𝓝[originBall d M] p0) (𝓝 0) := by
    have hs : Tendsto (fun p => G p - G p0) (𝓝[originBall d M] p0) (𝓝 (G p0 - G p0)) :=
      (hG p0 hp0).sub (tendsto_const_nhds (x := G p0))
    have h := (continuous_euclideanSq_sc.tendsto _).comp hs
    rw [sub_self, euclideanSq_zero_sc] at h
    exact h
  have R1 : Tendsto (fun p => √(2 * (2 * Λ * euclideanSq (p - p0)) + 2 * euclideanSq (p - p0)))
      (𝓝[originBall d M] p0) (𝓝 0) := by
    have h := (((T1.const_mul (2 * Λ)).const_mul 2).add (T1.const_mul 2)).sqrt
    simpa using h
  have R2 : Tendsto (fun p => √(2 * (Λ ^ 2 * (2 * Λ * euclideanSq (p - p0))) +
      2 * euclideanSq (G p - G p0))) (𝓝[originBall d M] p0) (𝓝 0) := by
    have h := ((((T1.const_mul (2 * Λ)).const_mul (Λ ^ 2)).const_mul 2).add
      (T2.const_mul 2)).sqrt
    simpa using h
  have hh : Tendsto (fun p => ENNReal.ofReal (d * (3 : ℝ) ^ m *
      √(2 * (2 * Λ * euclideanSq (p - p0)) + 2 * euclideanSq (p - p0))) +
      ENNReal.ofReal (d * (3 : ℝ) ^ m *
        √(2 * (Λ ^ 2 * (2 * Λ * euclideanSq (p - p0))) + 2 * euclideanSq (G p - G p0))))
      (𝓝[originBall d M] p0) (𝓝 0) := by
    have h := (ENNReal.tendsto_ofReal (R1.const_mul ((d : ℝ) * (3 : ℝ) ^ m))).add
      (ENNReal.tendsto_ofReal (R2.const_mul ((d : ℝ) * (3 : ℝ) ^ m)))
    simpa using h
  refine tendsto_of_le_add_sc ha hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact negativeNormSum_le_add L m (hv p hp) (hv p0 hp0)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have h := negativeNormSum_le_add L m (G := G p0) (G' := G p) (hv p0 hp0) (hv p hp)
    rwa [euclideanSq_sub_comm_sc p0 p, euclideanSq_sub_comm_sc (G p0) (G p)] at h

end Lagrangian

/-! ## Continuity of `D L̄` -/

variable {Λ K : ℝ}

/-- **`D L̄` is Lipschitz**: `|D L̄(p) - D L̄(p')| ≤ Λ² |p - p'|`. The two-sided quadratic bounds
for `L̄` give the midpoint bounds (11.10) with constant `Λ²`, from which the gradient bound
follows. -/
theorem euclideanNorm_gradient_effLagrangian_sub_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p p' : Vec d) :
    euclideanNorm (gradient (effLagrangian P) p - gradient (effLagrangian P) p') ≤
      Λ ^ 2 * euclideanNorm (p - p') := by
  have hdiff := differentiable_effLagrangian hK hP (P := P)
  set f := effLagrangian P with hf
  have hquad := effLagrangian_quadratic_bounds hK hP
  have hmid : ∀ p₁ p₂ : Vec d, euclideanSq (p₁ - (1 / 2 : ℝ) • (p₁ + p₂)) =
      1 / 4 * euclideanSq (p₁ - p₂) ∧ euclideanSq (p₂ - (1 / 2 : ℝ) • (p₁ + p₂)) =
      1 / 4 * euclideanSq (p₁ - p₂) := fun p₁ p₂ => by
    constructor <;>
    · simp only [euclideanSq, dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hdotmid : ∀ (p₁ p₂ G : Vec d), dot (p₁ - (1 / 2 : ℝ) • (p₁ + p₂)) G +
      dot (p₂ - (1 / 2 : ℝ) • (p₁ + p₂)) G = 0 := fun p₁ p₂ G => by
    simp only [dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  have hlow : ∀ p₁ p₂ : Vec d, (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
      f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) := fun p₁ p₂ => by
    have h1 := (hquad ((1 / 2 : ℝ) • (p₁ + p₂)) p₁).1
    have h2 := (hquad ((1 / 2 : ℝ) • (p₁ + p₂)) p₂).1
    have := hdotmid p₁ p₂ (gradient f ((1 / 2 : ℝ) • (p₁ + p₂)))
    have := hmid p₁ p₂
    linarith
  have hup : ∀ p₁ p₂ : Vec d, f p₁ + f p₂ - 2 * f ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
      Λ ^ 2 / 4 * euclideanSq (p₁ - p₂) := fun p₁ p₂ => by
    have h1 := (hquad ((1 / 2 : ℝ) • (p₁ + p₂)) p₁).2
    have h2 := (hquad ((1 / 2 : ℝ) • (p₁ + p₂)) p₂).2
    have := hdotmid p₁ p₂ (gradient f ((1 / 2 : ℝ) • (p₁ + p₂)))
    rw [(hmid p₁ p₂).1] at h1
    rw [(hmid p₁ p₂).2] at h2
    linarith
  have hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → f p ≤ M := fun R => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) (max R 0)).bddAbove_image
      hdiff.continuous.continuousOn
    refine ⟨M, fun p hp => hM ⟨p, ?_, rfl⟩⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_euclideanNorm_sc p i).trans (hp.trans (le_max_left _ _))
  exact euclideanNorm_gradient_sub_le_of_midpoint_bounds hlow hup hbdd p p'

/-- **`D L̄` is continuous.** -/
theorem continuous_gradient_effLagrangian [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) : Continuous (gradient (effLagrangian P)) := by
  have hL := euclideanNorm_gradient_effLagrangian_sub_le hK hP
  refine continuous_pi fun i => continuous_iff_continuousAt.2 fun p0 => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun p : Vec d => Λ ^ 2 * euclideanNorm (p - p0)) (𝓝 p0) (𝓝 0) := by
    have h := ((continuous_euclideanNorm_sub_const_sc p0).tendsto p0).const_mul (Λ ^ 2)
    simpa [euclideanNorm_zero_sc] using h
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hlim
  rw [Real.dist_eq]
  exact (abs_apply_le_euclideanNorm_sc _ i).trans (hL p p0)

end QSH
