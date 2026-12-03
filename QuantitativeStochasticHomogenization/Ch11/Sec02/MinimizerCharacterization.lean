import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerSolution
import QuantitativeStochasticHomogenization.Ch11.Sec02.MaximizerExistence
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientCentering

/-!
# Characterization of the minimizer `v(·, U, p)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2, (11.23).

* `Lagrangian.isSolution_and_forall_iff_exists_isMinimizer`: on a bounded open convex set `U`, a
  function `v ∈ L(U) ∩ H¹(U)` satisfies `⨍_U ∇v · D_pL(∇w, ·) = p · ⨍_U D_pL(∇w, ·)` for every
  `w ∈ L(U) ∩ H¹(U)` if and only if it is the minimizer `v(·, U, p)` up to an additive constant.
  The first variation (11.23) is tested against `H¹₀(U)` by approximation, the two sides of the
  identity are compared through the monotonicity (11.6) of the flux, and the Poincaré inequality
  shows that functions with equal gradients differ by a constant.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-- If a function vanishes a.e. in `U`, then so does its weak gradient. -/
private theorem ae_eq_zero_of_hasWeakGradient {U : Set (Vec d)} (hUo : IsOpen U)
    {f : Vec d → ℝ} {G : Vec d → Vec d} (hG : HasWeakGradient U f G)
    (hf : f =ᵐ[volume.restrict U] 0) : G =ᵐ[volume.restrict U] 0 := by
  have hcomp : ∀ i, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → G x i = 0 := by
    intro i
    refine hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG i).2.1 fun ψ hψ hψc hψU => ?_
    have htest : IsSpatialTest U ψ := ⟨hψ, hψc, hψU⟩
    have e1 : ∫ x in U, f x * coordinateDerivative i ψ x = -∫ x in U, G x i * ψ x :=
      (hG i).2.2 ψ htest
    have e2 : ∫ x in U, f x * coordinateDerivative i ψ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf] with x hx
      simp [hx]
    rw [e2] at e1
    have e0 : ∫ x, ψ x • G x i = ∫ x in U, G x i * ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul]
        ring
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψU h), mul_zero]
    rw [e0]
    linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
  filter_upwards [ae_all_iff.2 hcomp] with x hx hxU
  funext i
  exact hx i hxU

/-- Functions of `H¹(U)` that agree up to an additive constant have a.e. equal weak gradients. -/
private theorem ae_eq_of_ae_eq_add_const {U : Set (Vec d)} (hUo : IsOpen U) {v v' : Vec d → ℝ}
    {g g' : Vec d → Vec d} {c : ℝ} (hv : H1 U v g) (hv' : H1 U v' g')
    (h : ∀ᵐ x ∂(volume.restrict U), v x = v' x + c) : g =ᵐ[volume.restrict U] g' := by
  have hd := hasWeakGradient_sub (hasWeakGradient_sub_const U hv.2.2 c) hv'.2.2
  have h0 : (fun x => (v x - c) - v' x) =ᵐ[volume.restrict U] 0 := by
    filter_upwards [h] with x hx
    simp only [hx, Pi.zero_apply]
    ring
  filter_upwards [ae_eq_zero_of_hasWeakGradient hUo hd h0] with x hx
  exact sub_eq_zero.mp hx

/-- A pairing of two square integrable vector fields is integrable. -/
private theorem integrable_dot_of_memLp {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

/-- The pointwise inequality behind the Cauchy–Schwarz bound of `integral_dot_eq_zero_of_H01`. -/
private theorem two_mul_mul_dot_sub_le (s : ℝ) (x y F : Vec d) :
    2 * s * (dot x F - dot y F) ≤ s ^ 2 * euclideanSq F + euclideanSq (y - x) := by
  have h : s ^ 2 * euclideanSq F + euclideanSq (y - x) - 2 * s * (dot x F - dot y F) =
      ∑ i, (s * F i + (y i - x i)) ^ 2 := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (s * F i + (y i - x i))
  linarith

/-- The first variation, tested against `H¹₀(U)`: a square integrable field with zero weak
divergence in `U` is orthogonal to the weak gradient of every `φ ∈ H¹₀(U)`. -/
private theorem integral_dot_eq_zero_of_H01 {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U))
    (hdiv : HasWeakDivergence U F (fun _ => 0)) {φ : Vec d → ℝ} {ψ : Vec d → Vec d}
    (hφ : H01 U φ ψ) : ∫ x in U, dot (ψ x) (F x) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨-, hψ, -, v, hv, -, hg⟩ := hφ
  have hzero : ∀ n, ∫ x in U, dot (gradient (v n) x) (F x) = 0 := fun n => by
    have h := hdiv.2.2 (v n) (hv n)
    simp only [zero_mul, integral_zero, neg_zero] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_comm' _ _)
  set I := ∫ x in U, dot (ψ x) (F x) with hI
  set A := ∫ x in U, euclideanSq (F x) with hA
  have hbound : ∀ (s : ℝ) (n : ℕ), 2 * s * I ≤
      s ^ 2 * A + ∫ x in U, euclideanSq (gradient (v n) x - ψ x) := by
    intro s n
    have hgn : MemLp (gradient (v n)) 2 (volume.restrict U) := (hv n).memLp_gradient _
    have h1 := integrable_dot_of_memLp hψ hF
    have h2 := integrable_dot_of_memLp hgn hF
    have hF2 := integrable_euclideanSq_of_memLp hF
    have hE : Integrable (fun x => euclideanSq (gradient (v n) x - ψ x)) (volume.restrict U) :=
      integrable_euclideanSq_of_memLp (hgn.sub hψ)
    have hI' : I = ∫ x in U, (dot (ψ x) (F x) - dot (gradient (v n) x) (F x)) := by
      rw [integral_sub h1 h2, hzero n, sub_zero]
    calc 2 * s * I
        = ∫ x in U, 2 * s * (dot (ψ x) (F x) - dot (gradient (v n) x) (F x)) := by
          rw [integral_const_mul, ← hI']
      _ ≤ ∫ x in U, (s ^ 2 * euclideanSq (F x) + euclideanSq (gradient (v n) x - ψ x)) :=
          integral_mono ((h1.sub h2).const_mul _) ((hF2.const_mul _).add hE) fun x =>
            two_mul_mul_dot_sub_le s _ _ _
      _ = s ^ 2 * A + ∫ x in U, euclideanSq (gradient (v n) x - ψ x) := by
          rw [integral_add (hF2.const_mul _) hE, integral_const_mul]
  have hlim : ∀ s : ℝ, 2 * s * I ≤ s ^ 2 * A := fun s => by
    have := le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((tendsto_const_nhds (x := s ^ 2 * A)).add hg) (hbound s)
    simpa using this
  have hq : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * I) * t + 0 := fun t => by
    nlinarith [hlim t]
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  nlinarith [sq_nonneg I]

/-- A function of `H¹(U)` with square integrable weak gradient is in `H¹_loc(U)`. -/
private theorem h1Loc_of_h1 {U : Set (Vec d)} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : H1 U v g) : H1Loc U v g :=
  ⟨hv.2.2, fun _ _ hVU => ⟨hv.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hv.2.1.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩

/-- Replacing the gradient by an a.e. equal one preserves membership in `L(U)`. -/
private theorem isSolution_of_ae_eq {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUt : volume U ≠ ⊤) {v v' : Vec d → ℝ} {g g' : Vec d → Vec d} (hv : H1 U v g)
    (hg : g =ᵐ[volume.restrict U] g') (hsol : L.IsSolution U v' g') : L.IsSolution U v g := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hfl := L.memLp_flux_comp hUt hv.2.1
  refine ⟨h1Loc_of_h1 hv, fun i => ?_, locallyIntegrableOn_const (0 : ℝ), fun φ hφ => ?_⟩
  · exact (show IntegrableOn (fun x => L.flux (g x) x i) U volume from
      (MemLp.eval hfl i).integrable one_le_two).locallyIntegrableOn
  · refine Eq.trans (integral_congr_ae ?_) (hsol.2.2.2 φ hφ)
    filter_upwards [hg] with x hx
    rw [hx]

/-- The identity of (11.23) for the minimizer, in integrated form. -/
private theorem integral_dot_flux_eq_of_isMinimizer {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v' : Vec d → ℝ}
    {g' : Vec d → Vec d} (hmin : L.IsMinimizer U p v' g') {w : Vec d → ℝ} {h : Vec d → Vec d}
    (hw : H1 U w h) (hsol : L.IsSolution U w h) :
    ∫ x in U, dot (g' x) (L.flux (h x) x) = dot p (fun i => ∫ x in U, L.flux (h x) x i) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hfl := L.memLp_flux_comp hUt hw.2.1
  have h0 := integral_dot_eq_zero_of_H01 hUt hfl hsol.2 hmin.1
  have hi1 : Integrable (fun x => dot (g' x - p) (L.flux (h x) x)) (volume.restrict U) :=
    integrable_dot_of_memLp ((hmin.h1 hUb).2.1.sub (memLp_const p)) hfl
  have hi2 := integrable_dot_left_of_memLp hUt hfl p
  have hsplit : ∫ x in U, dot (g' x) (L.flux (h x) x) =
      (∫ x in U, dot (g' x - p) (L.flux (h x) x)) + ∫ x in U, dot p (L.flux (h x) x) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit, h0, zero_add]
  simp only [dot]
  rw [integral_finsetSum _ fun i _ => ((hfl.eval i).integrable one_le_two).const_mul (p i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The averaged form of the identity of (11.23) is equivalent to its integrated form. -/
private theorem setAverage_identity_iff {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hV : 0 < volume.real U) (p : Vec d) (g h : Vec d → Vec d) :
    ⨍ x in U, dot (g x) (L.flux (h x) x) ∂volume =
        dot p (fun i => ⨍ x in U, L.flux (h x) x i ∂volume) ↔
      ∫ x in U, dot (g x) (L.flux (h x) x) =
        dot p (fun i => ∫ x in U, L.flux (h x) x i) := by
  have e : dot p (fun i => (volume.real U)⁻¹ • ∫ x in U, L.flux (h x) x i) =
      (volume.real U)⁻¹ * dot p (fun i => ∫ x in U, L.flux (h x) x i) := by
    simp only [dot, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [setAverage_eq]
  rw [e, smul_eq_mul, mul_right_inj' (inv_ne_zero hV.ne')]

/-- **(11.23)**: the minimizer `v(·, U, p)` is characterized, up to an additive constant, as the
element `v` of `L(U) ∩ H¹(U)` with `⨍_U ∇v · D_pL(∇w, ·) = p · ⨍_U D_pL(∇w, ·)` for every
`w ∈ L(U) ∩ H¹(U)`. -/
theorem isSolution_and_forall_iff_exists_isMinimizer {L : Lagrangian d Λ K}
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hne : U.Nonempty) (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d) (hv : H1 U v g) :
    (L.IsSolution U v g ∧ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d), H1 U w h →
        L.IsSolution U w h →
        ⨍ x in U, dot (g x) (L.flux (h x) x) ∂volume =
          dot p (fun i => ⨍ x in U, L.flux (h x) x i ∂volume)) ↔
      ∃ (v' : Vec d → ℝ) (g' : Vec d → Vec d), L.IsMinimizer U p v' g' ∧
        ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), v x = v' x + c := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  constructor
  · rintro ⟨hsol, hid⟩
    obtain ⟨v', g', hmin⟩ := exists_isMinimizer L hUb hU0 p
    have hv' := hmin.h1 hUb
    have hsol' := hmin.isSolution hUb hU0
    have e1 := (setAverage_identity_iff hV p g g).1 (hid v g hv hsol)
    have e2 := (setAverage_identity_iff hV p g g').1 (hid v' g' hv' hsol')
    have e3 := integral_dot_flux_eq_of_isMinimizer hUb hU0 hmin hv hsol
    have e4 := integral_dot_flux_eq_of_isMinimizer hUb hU0 hmin hv' hsol'
    have hg := hv.2.1
    have hg' := hv'.2.1
    have hf := L.memLp_flux_comp hUt hg
    have hf' := L.memLp_flux_comp hUt hg'
    have hDf : MemLp (fun x => L.flux (g x) x - L.flux (g' x) x) 2 (volume.restrict U) :=
      hf.sub hf'
    have hsum : ∫ x in U, dot (g x - g' x) (L.flux (g x) x - L.flux (g' x) x) = 0 := by
      have hpt : (fun x => dot (g x - g' x) (L.flux (g x) x - L.flux (g' x) x)) = fun x =>
          (dot (g x) (L.flux (g x) x) - dot (g x) (L.flux (g' x) x)) -
            (dot (g' x) (L.flux (g x) x) - dot (g' x) (L.flux (g' x) x)) := funext fun x => by
        simp only [dot, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hpt, integral_sub, integral_sub, integral_sub, e1, e2, e3, e4]
      · ring
      all_goals first
        | exact integrable_dot_of_memLp hg hf
        | exact integrable_dot_of_memLp hg hf'
        | exact integrable_dot_of_memLp hg' hf
        | exact integrable_dot_of_memLp hg' hf'
        | exact (integrable_dot_of_memLp hg hf).sub (integrable_dot_of_memLp hg hf')
        | exact (integrable_dot_of_memLp hg' hf).sub (integrable_dot_of_memLp hg' hf')
    have hD : MemLp (fun x => g x - g' x) 2 (volume.restrict U) := hg.sub hg'
    have hint : ∫ x in U, euclideanSq (g x - g' x) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun x => euclideanSq_nonneg _)
      rw [← hsum]
      refine integral_mono (integrable_euclideanSq_of_memLp hD)
        (integrable_dot_of_memLp hD hDf) fun x => ?_
      rw [dot_comm' (g x - g' x)]
      exact L.euclideanSq_le_dot_flux_sub (g x) (g' x) x
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => euclideanSq_nonneg _)
      (integrable_euclideanSq_of_memLp hD)).mp hint
    have hg0 : ∀ᵐ x ∂(volume.restrict U), (fun x => g x - g' x) x = 0 := by
      filter_upwards [hae] with x hx
      have hx' : euclideanSq (g x - g' x) = 0 := hx
      funext i
      have h2 : (g x - g' x) i = 0 := by
        nlinarith [sq_nonneg ((g x - g' x) i), sq_apply_le_euclideanSq (g x - g' x) i]
      exact h2
    obtain ⟨c, hc⟩ := H1.exists_ae_eq_const_of_ae_eq_zero hUo hUb hUc hne (hv.sub hv') hg0
    exact ⟨v', g', hmin, c, by filter_upwards [hc] with x hx; linarith⟩
  · rintro ⟨v', g', hmin, c, hc⟩
    have hv' := hmin.h1 hUb
    have hsol' := hmin.isSolution hUb hU0
    have hgg := ae_eq_of_ae_eq_add_const hUo hv hv' hc
    refine ⟨isSolution_of_ae_eq hUt hv hgg hsol', fun w h hw hs => ?_⟩
    rw [setAverage_identity_iff hV, ← integral_dot_flux_eq_of_isMinimizer hUb hU0 hmin hw hs]
    refine integral_congr_ae ?_
    filter_upwards [hgg] with x hx
    rw [hx]

end Lagrangian

end QSH
