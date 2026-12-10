import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Remainder
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43

/-!
# Lemma 8.25, Step 1: the inequality (8.88) integrated on a ball

Armstrong–Kuusi–Mourrat, Section 8.6, the proof of Lemma 8.25 (AKM.txt 20958–21032).

* `F = greenExpansionFlux` and `f = greenExpansionSource` are in `L²(B_R × [s, T])` for `s > 0`
  (`memLp_greenExpansionFlux_slab`, `memLp_greenExpansionSource_slab`).
* `w = H - U_Q - U_v` vanishes at the initial time `s` (`greenRemainderParH1_initial`, the second
  line of (8.86)) and its slices are `w(t, ·, s, y)` of (8.85) for `t ∈ (s, T]`
  (`greenRemainderParH1_slice_ae_eq`).
* Step 1 of the proof, (8.88): the two applications of Young's inequality, pointwise
  (`fluxSource_energy_integrand_le`): for `ε ∈ (0, 1/2)`,
  `w²ψ∂ₜψ - (a∇w + F)·(ψ²∇w + 2ψw∇ψ) + ψ²wf`
  `≤ w²[Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/t] + (2/ε)ψ²(|F|² + t|f|²)`
  (the term `(ε/2)ψ²a∇w·∇w ≥ 0` of the left side of (8.88) is dropped).
* (8.88) integrated over `B_R × (s, t]` for a cutoff `ψ` of `B_R × [s, T]`, with `w(s) = 0`
  (`integral_sq_mul_cutoff_le_of_fluxSource`), from the energy identity
  `fluxSourceEnergyIdentity`; for `w = H - Q - v` in `greenRemainder_cutoff_energy_le`.

Filled gap: the print integrates (8.88) over `ℝ^d` directly. Here it is integrated against a cutoff
of a ball, where `w` is in `H¹_par`; the passage to `ℝ^d` is the next step.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem euclideanNorm_unitVector_l825f (k : Fin d) :
    euclideanNorm (unitVector k : Vec d) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-! ## Coefficients on the slab -/

theorem aestronglyMeasurable_coeff_slab (a : CoefficientField d Λ) (i j : Fin d) (R s T : ℝ) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => a z.1 i j)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  rw [PDE.Parabolic.Energy.volume_restrict_prod]
  exact ((a.locally_integrable i j).aestronglyMeasurable.restrict).comp_fst

/-- A coefficient `a_ij(x)` times an `L²(B_R × [s, T])` function is in `L²(B_R × [s, T])`. -/
theorem memLp_coeff_mul_slab (a : CoefficientField d Λ) (i j : Fin d) {R s T : ℝ}
    {g : Vec d × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T))) :
    MemLp (fun z => a z.1 i j * g z) 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) :=
  hg.of_le_mul (c := Λ)
    ((aestronglyMeasurable_coeff_slab a i j R s T).mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_coefficient_entry_le a z.1 i j) (norm_nonneg _))

/-! ## `F` and `f` in `L²` of the slab -/

section Sources

variable {a : CoefficientField d Λ} {aBar : Mat d}

theorem memLp_fluxCorrector_ball (cd : CorrectorData a aBar) (k i j : Fin d) {R : ℝ}
    (hR : 0 < R) :
    MemLp (fun x => cd.S (unitVector k) x i j) 2 (volume.restrict (ball (0 : Vec d) R)) :=
  ((cd.flux_h1 _ (euclideanNorm_unitVector_l825f k) i j).1 R hR).1

/-- **`F ∈ L²(B_R × [s, T])`** for `s > 0`, coordinate by coordinate: `∂_j∂_kP̄` and the heat
averages are continuous for `t > 0`, `t ↦ (S_{e_k})_{B_{√t}(y)}` is continuous, `S_{e_k}` and
`φ_{e_k}` are in `L²(B_R)` and `a` is bounded. -/
theorem memLp_greenExpansionFlux_slab (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar)
    {y : Vec d} (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) (i : Fin d) :
    MemLp (fun z : Vec d × ℝ => greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y i) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  have hterm : ∀ j k : Fin d, MemLp (fun z : Vec d × ℝ =>
      coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar z.2)) (z.1 - y) *
        ((cd.S (unitVector k) z.1 i j -
            ⨍ w in ball y (Real.sqrt z.2), cd.S (unitVector k) w i j) -
          a z.1 i j * (cd.φ (unitVector k) z.1 -
            heatKernelConvolution z.2 (cd.φ (unitVector k)) y))) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
    intro j k
    have hQ := continuousOn_greenSlope_deriv_joint hsymm y j k
    have hS : LocallyIntegrableOn (fun x => cd.S (unitVector k) x i j) univ volume :=
      (cd.flux_divergence _ (euclideanNorm_unitVector_l825f k) i).1 j
    have hm := continuousOn_posTime_of_snd (d := d) fun t ht =>
      continuousAt_ballMean_sqrt ((locallyIntegrableOn_univ).1 hS) y ht
    have h1 := memLp_mul_fst_slab hQ hs (T := T) (memLp_fluxCorrector_ball cd k i j hR)
    have h2 := memLp_slab_of_continuousOn (hm.mul hQ) hs (R := R) (T := T)
    have h3 := memLp_coeff_mul_slab a i j
      (memLp_mul_fst_slab hQ hs (T := T) (memLp_corrector_ball cd k hR))
    have h4 := memLp_coeff_mul_slab a i j (memLp_slab_of_continuousOn
      ((continuousOn_heatAverage_posTime fun t ht => hφ t ht k).mul hQ) hs (R := R) (T := T))
    refine (((h1.sub h2).sub h3).add h4).ae_eq (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have h := memLp_finsetSum Finset.univ fun j _ =>
    memLp_finsetSum Finset.univ fun k _ => hterm j k
  refine h.ae_eq (Eventually.of_forall fun z => ?_)
  simp only [greenExpansionFlux]

/-- **`f ∈ L²(B_R × [s, T])`** for `s > 0`: `f` is `greenSourceExplicit` for `t > 0`, whose
factors are continuous for `t > 0` except `φ_{e_k} ∈ L²(B_R)`. -/
theorem memLp_greenExpansionSource_slab (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) :
    MemLp (fun z : Vec d × ℝ => greenExpansionSource aBar cd.φ z.2 z.1 y) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  have hφ' : ∀ k : Fin d, ∀ t : ℝ, 0 < t → HasHeatAverage (cd.φ (unitVector k)) t y :=
    fun k t ht => hφ t ht k
  have h := memLp_finsetSum Finset.univ fun k _ =>
    (memLp_slab_of_continuousOn (((continuousOn_posTime_of_snd (d := d) fun t ht =>
        continuousAt_heatAverageTimeDeriv (hφ' k) ht).mul
          (continuousOn_greenSlope_joint hsymm y k)).neg) hs (R := R) (T := T)).add
      ((memLp_mul_fst_slab (continuousOn_homogenizedSlopeTimeDeriv_joint aBar y k) hs (T := T)
          (memLp_corrector_ball cd k hR)).sub
        (memLp_slab_of_continuousOn ((continuousOn_heatAverage_posTime fun t ht => hφ t ht k).mul
          (continuousOn_homogenizedSlopeTimeDeriv_joint aBar y k)) hs (R := R) (T := T)))
  refine h.ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_slab_l825h R s T)] with z hz
  have hz0 : 0 < z.2 := lt_of_lt_of_le hs hz.2.1
  rw [greenExpansionSource_eq hsymm hφ' hz0]
  simp only [greenSourceExplicit, greenSlope, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.neg_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

end Sources

/-! ## `w = H - U_Q - U_v`: the initial value and the slices -/

section Remainder

variable {a : CoefficientField d Λ} {aBar : Mat d}

/-- **`w(s, ·, s, y) = 0`** (the second line of (8.86)): `H(s, ·, y)` is the sum of the data of
`U_Q` and `U_v`. -/
theorem greenRemainderParH1_initial (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar)
    (y : Vec d) (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s)
    {UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)}
    (hQ : PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s T
      (fun z => homogenizedHeatKernel aBar s (z - y)) UQ)
    (hv : PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) s T
      (correctorInitialDatum aBar cd.φ s y) Uv) :
    ∀ᵐ x : Vec d, (greenRemainderParH1 hsymm cd y hφ hR hs UQ Uv).toFun (x, s) = 0 := by
  filter_upwards [hQ.2, hv.2] with x h1 h2
  rw [greenRemainderParH1_toFun]
  show greenTwoScaleExpansion aBar cd.φ s x y - UQ.toFun (x, s) - Uv.toFun (x, s) = 0
  rw [h1, h2]
  simp only [greenTwoScaleExpansion, correctorInitialDatum, correctorDatum]
  ring

/-- **The slices of `w = H - U_Q - U_v` are `w(t, ·, s, y)` of (8.85)** for `t ∈ (s, T]`, when
those of `U_Q` and `U_v` are `Q(t, ·, s, y)` and `v(t, ·, s, y)`. -/
theorem greenRemainderParH1_slice_ae_eq (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {P : ℝ → Vec d → Vec d → ℝ} {R s T : ℝ} (hR : 0 < R) (hs : 0 < s)
    {UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)} {t : ℝ}
    (hQt : (fun x => UQ.toFun (x, t)) =ᵐ[volume] fun x => greenInitialValueApprox aBar P t x s y)
    (hvt : (fun x => Uv.toFun (x, t)) =ᵐ[volume]
      fun x => greenCorrectorInitialError aBar cd.φ P t x s y) :
    (fun x => (greenRemainderParH1 hsymm cd y hφ hR hs UQ Uv).toFun (x, t)) =ᵐ[volume]
      fun x => greenExpansionRemainder aBar cd.φ P t x s y := by
  filter_upwards [hQt, hvt] with x h1 h2
  rw [greenRemainderParH1_toFun]
  show greenTwoScaleExpansion aBar cd.φ t x y - UQ.toFun (x, t) - Uv.toFun (x, t) = _
  rw [h1, h2]
  rfl

end Remainder

/-! ## Step 1: the pointwise inequality (8.88) -/

/-- Young's inequality: `0 ≤ c a² + c' b² + 2ab` for `c > 0`, `c c' = 1`. -/
private theorem young_nonneg_l825f (a b : ℝ) {c c' : ℝ} (hc : 0 < c) (hcc : c * c' = 1) :
    0 ≤ c * a ^ 2 + c' * b ^ 2 + 2 * a * b := by
  have h : c * a ^ 2 + c' * b ^ 2 + 2 * a * b = c * (a + c' * b) ^ 2 := by
    linear_combination (-(2 * a * b) - c' * b ^ 2) * hcc
  rw [h]
  exact mul_nonneg hc.le (sq_nonneg _)

/-- Young's inequality, summed over the coordinates. -/
private theorem dot_young_nonneg_l825f (u v : Vec d) (p q : ℝ) {c c' : ℝ} (hc : 0 < c)
    (hcc : c * c' = 1) :
    0 ≤ c * p ^ 2 * euclideanSq u + c' * q ^ 2 * euclideanSq v + 2 * p * q * dot u v := by
  have h := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    young_nonneg_l825f (p * u i) (q * v i) hc hcc
  have e : ∑ i, (c * (p * u i) ^ 2 + c' * (q * v i) ^ 2 + 2 * (p * u i) * (q * v i)) =
      c * p ^ 2 * euclideanSq u + c' * q ^ 2 * euclideanSq v + 2 * p * q * dot u v := by
    simp only [euclideanSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h
  exact h

private theorem dot_mulVec_comm_l825f {A : Mat d} (hA : A.transpose = A) (u v : Vec d) :
    dot u (A.mulVec v) = dot v (A.mulVec u) := by
  change dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

private theorem dot_mulVec_combo_l825f {A : Mat d} (hA : A.transpose = A) (b c : ℝ)
    (g h : Vec d) :
    dot (b • g + c • h) (A.mulVec (b • g + c • h)) =
      b ^ 2 * dot g (A.mulVec g) + 2 * b * c * dot h (A.mulVec g) +
        c ^ 2 * dot h (A.mulVec h) := by
  have hs : dotProduct g (A.mulVec h) = dotProduct h (A.mulVec g) :=
    dot_mulVec_comm_l825f hA g h
  change dotProduct (b • g + c • h) (A.mulVec (b • g + c • h)) =
    b ^ 2 * dotProduct g (A.mulVec g) + 2 * b * c * dotProduct h (A.mulVec g) +
      c ^ 2 * dotProduct h (A.mulVec h)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hs]
  ring

/-- The cross term `2ψw a∇w·∇ψ` against `a∇w·∇w` and `a∇ψ·∇ψ`:
`0 ≤ δp²(a g·g) + q²(a h·h)/δ + 2pq (a g·h)` for `δ > 0`. -/
private theorem cross_nonneg_l825f {A : Mat d} (hA : A.transpose = A)
    (hAe : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) {δ : ℝ} (hδ : 0 < δ) (g h : Vec d)
    (p q : ℝ) :
    0 ≤ δ * p ^ 2 * dot g (A.mulVec g) + q ^ 2 * dot h (A.mulVec h) / δ +
      2 * p * q * dot h (A.mulVec g) := by
  have h0 := le_trans (EnergyE4.euclideanSq_nonneg' ((δ * p) • g + q • h))
    (hAe ((δ * p) • g + q • h))
  rw [dot_mulVec_combo_l825f hA] at h0
  have hδ' : δ ≠ 0 := hδ.ne'
  have key : (δ * p) ^ 2 * dot g (A.mulVec g) + 2 * (δ * p) * q * dot h (A.mulVec g) +
      q ^ 2 * dot h (A.mulVec h) = δ * (δ * p ^ 2 * dot g (A.mulVec g) +
        q ^ 2 * dot h (A.mulVec h) / δ + 2 * p * q * dot h (A.mulVec g)) := by
    field_simp
    ring
  rw [key] at h0
  exact (mul_nonneg_iff_of_pos_left hδ).1 h0

/-- **Step 1 of Lemma 8.25, (8.88), pointwise** (AKM 20983–21032): for `ε ∈ (0, 1/2)`, `t > 0`,
a symmetric `A` with `|ξ|² ≤ Aξ·ξ ≤ Λ|ξ|²`, `g = ∇w`, `h = ∇ψ`, `φt = ∂ₜψ`,
`w²ψ∂ₜψ - (A∇w + F)·(ψ²∇w + 2ψw∇ψ) + ψ²wf`
`≤ w²[Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/t] + (2/ε)ψ²(|F|² + t|f|²)`.
As printed: Young's inequality on `2wψA∇w·∇ψ` (against `(1 - ε)ψ²A∇w·∇w`), on `ψ²F·∇w`,
`2ψwF·∇ψ` and `ψ²wf`; the remaining `(ε/2)ψ²A∇w·∇w ≥ 0` is dropped. -/
theorem fluxSource_energy_integrand_le {A : Mat d} (hA : A.transpose = A)
    (hAe : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧
      dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    {ε τ : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) (hτ : 0 < τ) (g F h : Vec d) (w φ φt f : ℝ) :
    w ^ 2 * φ * φt - ∑ i, (A.mulVec g + F) i * (φ ^ 2 * g i + 2 * φ * w * h i) +
        φ ^ 2 * w * f ≤
      w ^ 2 * (Λ * euclideanSq h / (1 - 2 * ε) + φ * φt + ε * φ ^ 2 / τ) +
        2 / ε * (φ ^ 2 * (euclideanSq F + τ * f ^ 2)) := by
  have hε1 : 0 < 1 - ε := by linarith
  have hε2 : 0 < 1 - 2 * ε := by linarith
  have hε0' : ε ≠ 0 := hε0.ne'
  have hε1' : 1 - ε ≠ 0 := hε1.ne'
  have hε2' : 1 - 2 * ε ≠ 0 := hε2.ne'
  have hτ' : τ ≠ 0 := hτ.ne'
  have hsum : ∑ i, (A.mulVec g + F) i * (φ ^ 2 * g i + 2 * φ * w * h i) =
      φ ^ 2 * dot g (A.mulVec g) + 2 * φ * w * dot h (A.mulVec g) + φ ^ 2 * dot g F +
        2 * φ * w * dot h F := by
    simp only [dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have T1 := cross_nonneg_l825f hA (fun ξ => (hAe ξ).1) hε1 g h φ w
  have T2 := dot_young_nonneg_l825f g F φ φ hε0 (c' := 1 / ε) (by field_simp)
  have hγ : 0 < ε / ((1 - 2 * ε) * (1 - ε)) := div_pos hε0 (mul_pos hε2 hε1)
  have T3 := dot_young_nonneg_l825f h F w φ hγ (c' := (1 - 2 * ε) * (1 - ε) / ε)
    (by rw [div_mul_div_comm, mul_comm ε, div_self (mul_ne_zero (mul_ne_zero hε2' hε1') hε0')])
  have T4 := young_nonneg_l825f (φ * w) (-(φ * f) / 2) (div_pos hε0 hτ) (c' := τ / ε)
    (by field_simp)
  have hX := (hAe g).1
  have hX0 : 0 ≤ dot g (A.mulVec g) := le_trans (EnergyE4.euclideanSq_nonneg' g) hX
  have E0 : 0 ≤ ε / 2 * φ ^ 2 * dot g (A.mulVec g) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hX0
  have E1 : 0 ≤ ε / 2 * φ ^ 2 * (dot g (A.mulVec g) - euclideanSq g) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sub_nonneg.2 hX)
  have E2 : 0 ≤ ε / ((1 - 2 * ε) * (1 - ε)) * w ^ 2 * (dot h (A.mulVec h) - euclideanSq h) :=
    mul_nonneg (mul_nonneg hγ.le (sq_nonneg _)) (sub_nonneg.2 (hAe h).1)
  have E3 : 0 ≤ w ^ 2 * (Λ * euclideanSq h - dot h (A.mulVec h)) / (1 - 2 * ε) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hAe h).2)) hε2.le
  have E4 : 0 ≤ (2 / ε - 1 / (2 * ε) - (1 - 2 * ε) * (1 - ε) / ε) *
      (φ ^ 2 * euclideanSq F) := by
    have e : 2 / ε - 1 / (2 * ε) - (1 - 2 * ε) * (1 - ε) / ε =
        (1 / 2 + 3 * ε - 2 * ε ^ 2) / ε := by
      field_simp
      ring
    rw [e]
    have hn : 0 ≤ 1 / 2 + 3 * ε - 2 * ε ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg hn hε0.le)
      (mul_nonneg (sq_nonneg _) (EnergyE4.euclideanSq_nonneg' F))
  have E5 : 0 ≤ 7 / (4 * ε) * τ * φ ^ 2 * f ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) hτ.le)
      (sq_nonneg _)) (sq_nonneg _)
  have key : (w ^ 2 * (Λ * euclideanSq h / (1 - 2 * ε) + φ * φt + ε * φ ^ 2 / τ) +
        2 / ε * (φ ^ 2 * (euclideanSq F + τ * f ^ 2))) -
      (w ^ 2 * φ * φt - (φ ^ 2 * dot g (A.mulVec g) + 2 * φ * w * dot h (A.mulVec g) +
        φ ^ 2 * dot g F + 2 * φ * w * dot h F) + φ ^ 2 * w * f) =
      ((1 - ε) * φ ^ 2 * dot g (A.mulVec g) + w ^ 2 * dot h (A.mulVec h) / (1 - ε) +
          2 * φ * w * dot h (A.mulVec g)) +
        (ε * φ ^ 2 * euclideanSq g + 1 / ε * φ ^ 2 * euclideanSq F + 2 * φ * φ * dot g F) / 2 +
        (ε / ((1 - 2 * ε) * (1 - ε)) * w ^ 2 * euclideanSq h +
          (1 - 2 * ε) * (1 - ε) / ε * φ ^ 2 * euclideanSq F + 2 * w * φ * dot h F) +
        (ε / τ * (φ * w) ^ 2 + τ / ε * (-(φ * f) / 2) ^ 2 + 2 * (φ * w) * (-(φ * f) / 2)) +
        ε / 2 * φ ^ 2 * dot g (A.mulVec g) +
        ε / 2 * φ ^ 2 * (dot g (A.mulVec g) - euclideanSq g) +
        ε / ((1 - 2 * ε) * (1 - ε)) * w ^ 2 * (dot h (A.mulVec h) - euclideanSq h) +
        w ^ 2 * (Λ * euclideanSq h - dot h (A.mulVec h)) / (1 - 2 * ε) +
        (2 / ε - 1 / (2 * ε) - (1 - 2 * ε) * (1 - ε) / ε) * (φ ^ 2 * euclideanSq F) +
        7 / (4 * ε) * τ * φ ^ 2 * f ^ 2 := by
    field_simp
    ring
  rw [hsum]
  linarith

/-! ## Step 1 integrated on a ball -/

/-- The integrand of (8.88) integrated against a cutoff `ψ`, doubled:
`2w²[Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/t] + (4/ε)ψ²(|F|² + t|f|²)`. -/
def cutoffEnergyRate (Λ ε : ℝ) (u : Vec d × ℝ → ℝ) (F : Vec d × ℝ → Vec d)
    (f : Vec d × ℝ → ℝ) (ψ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  2 * (u z ^ 2 * (Λ * euclideanSq (PDE.parSpaceGrad ψ z) / (1 - 2 * ε) +
      ψ z * PDE.parTimeDeriv ψ z + ε * ψ z ^ 2 / z.2)) +
    4 / ε * (ψ z ^ 2 * (euclideanSq (F z) + z.2 * f z ^ 2))

/-- A continuous bounded factor on `B_R × [s, T]` (`s > 0`) keeps integrability. -/
private theorem integrable_mul_slab_l825f {c g : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d))
    {R s T : ℝ} (hs : 0 < s) (hg : Integrable g (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T))) :
    Integrable (fun z => c z * g z) (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_on_slab hc hs (R := R) (T := T)
  refine hg.bdd_mul ((hc.mono (slab_subset_posTime hs)).aestronglyMeasurable
    (measurableSet_slab_l825h R s T)) (c := M) ?_
  filter_upwards [ae_restrict_mem (measurableSet_slab_l825h R s T)] with z hz
  rw [Real.norm_eq_abs]
  exact hM z (prod_mono (ball_zero_subset_closedBall_l825h R) subset_rfl hz)

/-- **(8.88) integrated over `B_R × (s, t]`** against a cutoff `ψ` of `B_R × [s, T]`, for a weak
solution `u` of `∂ₜu = ∇·(a∇u + F) + f` with `u(s) = 0`, `F`, `f ∈ L²` and `ε ∈ (0, 1/2)`:
`∫_{B_R} (u(t)ψ(t))² ≤ ∫_{B_R × (s,t]} 2u²[Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/τ] + (4/ε)ψ²(|F|² + τ|f|²)`,
from the energy identity `fluxSourceEnergyIdentity` and the pointwise (8.88). -/
theorem integral_sq_mul_cutoff_le_of_fluxSource {ε R s T t : ℝ} (a : CoefficientField d Λ)
    (hε0 : 0 < ε) (hε : ε < 1 / 2) (hs : 0 < s) (hst : s < t) (htT : t ≤ T)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc s T)) {F : Vec d × ℝ → Vec d}
    {f : Vec d × ℝ → ℝ}
    (hF : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)))
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)))
    (hu : IsParabolicFluxSourceSolution (ball (0 : Vec d) R) (Icc s T) u
      (fun z => (a z.1).mulVec (u.grad z) + F z) f)
    (hu0 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.toFun (x, s) = 0)
    (ψ : PDE.ParCutoff (ball (0 : Vec d) R) (Icc s T)) :
    IntegrableOn (cutoffEnergyRate Λ ε u.toFun F f ψ.toFun) (ball (0 : Vec d) R ×ˢ Ioc s t) ∧
      ∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * ψ.toFun (x, t)) ^ 2 ≤
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, cutoffEnergyRate Λ ε u.toFun F f ψ.toFun z := by
  have hU : IsOpen (ball (0 : Vec d) R) := isOpen_ball_zero_l825h R
  have hsI : s ∈ Icc s T := ⟨le_rfl, (hst.trans_le htT).le⟩
  have htI : t ∈ Icc s T := ⟨hst.le, htT⟩
  have hG : ∀ i, MemLp (fun z => ((a z.1).mulVec (u.grad z) + F z) i) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
    intro i
    have h := (memLp_finsetSum Finset.univ fun j _ =>
      memLp_coeff_mul_slab a i j (u.gradMemL2 j)).add (hF i)
    refine h.ae_eq (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  obtain ⟨hA, hB, hC, hid⟩ :=
    fluxSourceEnergyIdentity hU ordConnected_Icc u hG hf hu ψ hsI htI hst
  have h0 : ∫ x in ball (0 : Vec d) R, ψ.toFun (x, s) ^ 2 * u.toFun (x, s) ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu0] with x hx
    simp [hx]
  have hS : MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc s t) :=
    (measurableSet_ball_zero_l825h R).prod measurableSet_Ioc
  have hsub : ball (0 : Vec d) R ×ˢ Ioc s t ⊆ ball (0 : Vec d) R ×ˢ Icc s T :=
    prod_mono subset_rfl fun τ hτ => ⟨hτ.1.le, hτ.2.trans htT⟩
  -- the factors of the cutoff
  have hψc : Continuous ψ.toFun := ψ.contDiff.continuous
  have hfd : Continuous (fderiv ℝ ψ.toFun) := ψ.contDiff.continuous_fderiv one_ne_zero
  have hgr : ∀ i, Continuous fun z => PDE.parSpaceGrad ψ.toFun z i := fun i => by
    show Continuous fun z => fderiv ℝ ψ.toFun z (PDE.basisVec i, 0)
    exact hfd.clm_apply continuous_const
  have htd : Continuous fun z => PDE.parTimeDeriv ψ.toFun z := by
    show Continuous fun z => fderiv ℝ ψ.toFun z (0, 1)
    exact hfd.clm_apply continuous_const
  have hsq : Continuous fun z => euclideanSq (PDE.parSpaceGrad ψ.toFun z) := by
    simp only [euclideanSq, dot]
    exact continuous_finsetSum _ fun i _ => (hgr i).mul (hgr i)
  have hc1 : ContinuousOn (fun z : Vec d × ℝ => Λ * euclideanSq (PDE.parSpaceGrad ψ.toFun z) /
      (1 - 2 * ε) + ψ.toFun z * PDE.parTimeDeriv ψ.toFun z + ε * ψ.toFun z ^ 2 / z.2)
      (posTime d) :=
    (((continuous_const.mul hsq).div_const _).add (hψc.mul htd)).continuousOn.add
      ((continuous_const.mul (hψc.pow 2)).continuousOn.div continuous_snd.continuousOn
        fun z hz => (show (0 : ℝ) < z.2 from hz).ne')
  have hc2 : ContinuousOn (fun z : Vec d × ℝ => ψ.toFun z ^ 2) (posTime d) :=
    (hψc.pow 2).continuousOn
  have hc3 : ContinuousOn (fun z : Vec d × ℝ => ψ.toFun z ^ 2 * z.2) (posTime d) :=
    ((hψc.pow 2).mul continuous_snd).continuousOn
  have I1 := integrable_mul_slab_l825f hc1 hs u.memL2.integrable_sq
  have I2 := integrable_mul_slab_l825f hc2 hs
    (integrable_finsetSum Finset.univ fun i _ => (hF i).integrable_mul (hF i))
  have I3 := integrable_mul_slab_l825f hc3 hs hf.integrable_sq
  have hrate : IntegrableOn (cutoffEnergyRate Λ ε u.toFun F f ψ.toFun)
      (ball (0 : Vec d) R ×ˢ Ioc s t) := by
    have h := ((I1.const_mul 2).add ((I2.add I3).const_mul (4 / ε)))
    refine (IntegrableOn.mono_set h hsub).congr_fun (fun z _ => ?_) hS
    simp only [cutoffEnergyRate, euclideanSq, dot, Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨hrate, ?_⟩
  -- the left side of (8.88) integrated
  set Af : Vec d × ℝ → ℝ := fun z =>
    u.toFun z ^ 2 * ψ.toFun z * PDE.parTimeDeriv ψ.toFun z with hAf
  set Bf : Vec d × ℝ → ℝ := fun z => ∑ i, ((a z.1).mulVec (u.grad z) + F z) i *
    (ψ.toFun z ^ 2 * u.grad z i + 2 * ψ.toFun z * u.toFun z * PDE.parSpaceGrad ψ.toFun z i)
    with hBf
  set Cf : Vec d × ℝ → ℝ := fun z => ψ.toFun z ^ 2 * u.toFun z * f z with hCf
  have hA' : IntegrableOn Af (ball (0 : Vec d) R ×ˢ Ioc s t) := hA
  have hB' : IntegrableOn Bf (ball (0 : Vec d) R ×ˢ Ioc s t) := hB
  have hC' : IntegrableOn Cf (ball (0 : Vec d) R ×ˢ Ioc s t) := hC
  have hid' : (1 / 2 : ℝ) * (∫ x in ball (0 : Vec d) R, ψ.toFun (x, t) ^ 2 * u.toFun (x, t) ^ 2) -
      (1 / 2 : ℝ) * (∫ x in ball (0 : Vec d) R, ψ.toFun (x, s) ^ 2 * u.toFun (x, s) ^ 2) =
      (∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, Af z) - (∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, Bf z) +
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, Cf z := hid
  have hsq_eq : ∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * ψ.toFun (x, t)) ^ 2 =
      ∫ x in ball (0 : Vec d) R, ψ.toFun (x, t) ^ 2 * u.toFun (x, t) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)
  have e1 : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, (Af z - Bf z + Cf z) =
      (∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, (Af z - Bf z)) +
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, Cf z := integral_add (hA'.sub hB') hC'
  have e2 : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, (Af z - Bf z) =
      (∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, Af z) -
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, Bf z := integral_sub hA' hB'
  have e3 : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, 2 * (Af z - Bf z + Cf z) =
      2 * ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, (Af z - Bf z + Cf z) := integral_const_mul _ _
  have hint : IntegrableOn (fun z => 2 * (Af z - Bf z + Cf z)) (ball (0 : Vec d) R ×ˢ Ioc s t) :=
    ((hA'.sub hB').add hC').const_mul 2
  have hmono : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, 2 * (Af z - Bf z + Cf z) ≤
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, cutoffEnergyRate Λ ε u.toFun F f ψ.toFun z := by
    refine setIntegral_mono_on hint hrate hS fun z hz => ?_
    have hz0 : 0 < z.2 := lt_trans hs hz.2.1
    have hp := fluxSource_energy_integrand_le (a.symmetric z.1) (a.elliptic z.1) hε0 hε hz0
      (u.grad z) (F z) (PDE.parSpaceGrad ψ.toFun z) (u.toFun z) (ψ.toFun z)
      (PDE.parTimeDeriv ψ.toFun z) (f z)
    have he : cutoffEnergyRate Λ ε u.toFun F f ψ.toFun z =
        2 * (u.toFun z ^ 2 * (Λ * euclideanSq (PDE.parSpaceGrad ψ.toFun z) / (1 - 2 * ε) +
          ψ.toFun z * PDE.parTimeDeriv ψ.toFun z + ε * ψ.toFun z ^ 2 / z.2) +
          2 / ε * (ψ.toFun z ^ 2 * (euclideanSq (F z) + z.2 * f z ^ 2))) := by
      simp only [cutoffEnergyRate]
      ring
    rw [he]
    simp only [hAf, hBf, hCf]
    linarith
  rw [hsq_eq]
  linarith [hid', h0, e1, e2, e3, hmono]

/-! ## `w = H - Q - v` -/

section Green

variable {a : CoefficientField d Λ} {aBar : Mat d} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **(8.88) for `w = H - Q - v` integrated on `B_R × (s, t]`** (Step 1 of Lemma 8.25 on a
ball). For `1 ≤ s` with `X ≤ √s` (the corrector bound (3.94) above `X`) and `s < T`, there are
energy solutions `U_Q`, `U_v` of the Cauchy problems for `Q` and `v` on `[s, T]`
(`exists_cauchySolution_greenInitialValueApprox`,
`exists_cauchySolution_greenCorrectorInitialError`)
such that `w = H - U_Q - U_v` on `B_R × [s, T]` has the slices `w(t, ·, s, y)` of (8.85) for
`t ∈ (s, T]`, and for every `ε ∈ (0, 1/2)`, every cutoff `ψ` of `B_R × [s, T]` and `t ∈ (s, T]`,
`∫_{B_R} (w(t)ψ(t))² ≤ ∫_{B_R × (s, t]} 2w²[Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/τ] + (4/ε)ψ²(|F|² + τ|f|²)`
with `F`, `f` of Lemma 8.24. -/
theorem greenRemainder_cutoff_energy_le (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ)
    (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {X θ K : ℝ} (hθ0 : 0 ≤ θ) (hosc : CorrectorOscillationAbove cd.φ y X θ K)
    {R s T : ℝ} (hR : 0 < R) (hs1 : 1 ≤ s) (hXs : X ≤ Real.sqrt s) (hsT : s < T) :
    ∃ UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T),
      (∀ t : ℝ, s < t → t ≤ T →
        (fun x => (greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).toFun
            (x, t)) =ᵐ[volume] fun x => greenExpansionRemainder aBar cd.φ P t x s y) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ ψ : PDE.ParCutoff (ball (0 : Vec d) R) (Icc s T),
        ∀ t : ℝ, s < t → t ≤ T →
          IntegrableOn (cutoffEnergyRate Λ ε
              (greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).toFun
              (fun z => greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y)
              (fun z => greenExpansionSource aBar cd.φ z.2 z.1 y) ψ.toFun)
            (ball (0 : Vec d) R ×ˢ Ioc s t) ∧
          ∫ x in ball (0 : Vec d) R,
              ((greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).toFun
                (x, t) * ψ.toFun (x, t)) ^ 2 ≤
            ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, cutoffEnergyRate Λ ε
              (greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).toFun
              (fun z => greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y)
              (fun z => greenExpansionSource aBar cd.φ z.2 z.1 y) ψ.toFun z := by
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hdet : IsUnit aBar.det := BaseExponent.isUnit_det_of_coercive fun ξ => (haBar ξ).1
  obtain ⟨UQ, hQ, hQt⟩ :=
    exists_cauchySolution_greenInitialValueApprox hd hΛ hP hNA hsymm haBar hs hsT y
  obtain ⟨Uv, hv, hvt⟩ :=
    exists_cauchySolution_greenCorrectorInitialError hd hΛ hP hNA hsymm haBar hθ0 hosc hs hXs hsT
  refine ⟨UQ, Uv, fun t hst htT => greenRemainderParH1_slice_ae_eq hsymm cd y hφ hR hs
    (hQt t hst htT) (hvt t hst htT), fun ε hε0 hε ψ t hst htT => ?_⟩
  have hsol := isParabolicFluxSourceSolution_greenRemainder hsymm hdet cd y hφ hR hs1 hQ.1 hv.1
  exact integral_sq_mul_cutoff_le_of_fluxSource a hε0 hε hs hst htT _
    (fun i => memLp_greenExpansionFlux_slab hsymm cd hφ hR hs i)
    (memLp_greenExpansionSource_slab hsymm cd hφ hR hs) hsol
    (ae_restrict_of_ae (greenRemainderParH1_initial hsymm cd y hφ hR hs hQ hv)) ψ

end Green

end QSH
