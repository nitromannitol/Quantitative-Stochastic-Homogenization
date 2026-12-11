import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma535Steps
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma535Limit
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532NonzeroMean

/-!
# Lemma 5.35, and Theorem 5.32 for test fields in `C_c^∞`

Armstrong–Kuusi–Mourrat, Section 5.5, Lemma 5.35 (AKM 14882-14891). The print proves it in one
sentence (AKM 14877-14880): it is "immediate from Theorem 5.26 and the definition of `b_r(z)`, see
Definition 5.23". The steps (plan of qa-149):
1. the definition (5.62) of `b_r(z)` with `p = e_j`, `p' = e` (`Ch05/Sec05/Lemma535Steps.lean`);
2. the centring: the left side of (5.128) is `Σ_j ½ (X_j⁺ - X_j⁻) + m_r` with `X_j^±` the left
   sides of (5.77) at `(F_j, e_j ± e, ā e_j)`, and `m_r → 0` (`Lemma535Steps.lean`);
3. Theorem 5.26 (`theorem_5_26`) for the given observations jointly with the
   `(F_j, e_j ± e, ā e_j)`,
   the continuous linear map `T` taking the vector of (5.77)-(5.78) to the vector of the left sides
   of (5.77), (5.78) and the combinations of step 2, and Slutsky's lemma (Remark 5.4) for `m_r → 0`
   (this file);
4. the limit `Σ_j ½ (W(F_j ⊗ c(e_j + e, ā e_j)) - W(F_j ⊗ c(e_j - e, ā e_j))) = W(L_e F)`
   (`Ch05/Sec05/Lemma535Limit.lean`).

Then `lemma535Statement_holds` and `theorem_5_32_testFunctions` (Theorem 5.32 for `F ∈ C_c^∞`,
from `theorem_5_32_testFunctions_of_lemma_5_35`).

## Main results
* `aemeasurable_coarsenedFluctuation`: the left side of (5.128) is measurable, at every `r`.
* `lemma_5_35`, `lemma535Statement_holds`, `theorem_5_32_testFunctions`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Measurability of the left side of (5.128) -/

/-- `J₁(Φ_{z,ρ})` depends on `ρ` through `ρ²`. -/
theorem J1Heat_abs_scale (a : CoefficientField d Λ) (z : Vec d) (ρ : ℝ) (p q : Vec d) :
    J1Heat a z |ρ| p q = J1Heat a z ρ p q := by
  unfold J1Heat
  congr 1
  funext x
  simp only [heatKernel, sq_abs]

theorem coarsenedCoefficient_abs_scale (a : CoefficientField d Λ) (A : Mat d) (z : Vec d)
    (ρ : ℝ) : coarsenedCoefficient a A z |ρ| = coarsenedCoefficient a A z ρ := by
  funext j k
  unfold coarsenedCoefficient
  rw [J1Heat_abs_scale, J1Heat_abs_scale]

/-- `r^η ≠ 0` for `r ≠ 0` and `η ∈ (1/2, 1)` (for `r < 0`, `r^η = e^{η log r} cos(ηπ)`). -/
private theorem rpow_ne_zero_535 {r η : ℝ} (hr : r ≠ 0) (hη : 1 / 2 < η) (hη1 : η < 1) :
    r ^ η ≠ 0 := by
  rcases hr.lt_or_gt with h | h
  · rw [Real.rpow_def_of_neg h]
    refine mul_ne_zero (Real.exp_pos _).ne' (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_).ne
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  · exact (Real.rpow_pos_of_pos h η).ne'

/-- **The left side of (5.128) is measurable** in the coefficient field, at every `r`: on the event
of (4.12) the coarsened coefficients equal their jointly measurable version. -/
theorem aemeasurable_coarsenedFluctuation {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (S : HomogenizationData P)
    (hcorrP : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a) (hen : HasGaussianCorrectorEnergy S)
    (hd : 0 < d) {η : ℝ} (hη : 1 / 2 < η) (hη1 : η < 1) (r : ℝ) {F : Vec d → Vec d}
    (hF : AEStronglyMeasurable F volume) (e : Vec d) :
    AEMeasurable (coarsenedFluctuation S.homogenized η r F e) P := by
  by_cases hr : r = 0
  · have h0 : coarsenedFluctuation S.homogenized η r F e =
        fun _ : CoefficientField d Λ => (0 : ℝ) := by
      funext a
      have hd2 : (d : ℝ) / 2 ≠ 0 := by positivity
      rw [coarsenedFluctuation, hr, Real.zero_rpow hd2, zero_mul]
    rw [h0]
    exact aemeasurable_const
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = |r ^ η| := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ abs_pos.2 (rpow_ne_zero_535 hr hη hη1)
  have hv : coarsenedFluctuation S.homogenized η r F e =ᵐ[P] fun a => r ^ ((d : ℝ) / 2) *
      ∫ x, ∑ i, F x i * ∑ k,
        coarsenedCoefficientVersion S S.homogenized (r • x) ρ a i k * e k := by
    filter_upwards [hcorrP, hen] with a h1 h2
    rw [coarsenedFluctuation]
    refine congrArg (r ^ ((d : ℝ) / 2) * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only
    rw [← coarsenedCoefficient_abs_scale, ← hρdef,
      coarsenedCoefficient_eq_version S S.homogenized (r • x) hρ (fun i => h2 i _ _ hρ) h1]
    simp only [dot, Matrix.mulVec, dotProduct]
  refine (AEMeasurable.const_mul ?_ _).congr hv.symm
  have hFi : ∀ i, AEStronglyMeasurable (fun w : CoefficientField d Λ × Vec d => F w.2 i)
      (P.prod volume) := fun i => ((continuous_apply i).comp_aestronglyMeasurable hF).comp_snd
  have hMk : ∀ i k, Measurable fun w : CoefficientField d Λ × Vec d =>
      coarsenedCoefficientVersion S S.homogenized (r • w.2) ρ w.1 i k := by
    intro i k
    have hf : Measurable fun w : CoefficientField d Λ × Vec d => (w.1, r • w.2) :=
      measurable_fst.prodMk (measurable_snd.const_smul r)
    have h := (measurable_coarsenedCoefficientVersion_uncurry S S.homogenized ρ i k).comp hf
    exact h
  have hg : AEStronglyMeasurable (fun w : CoefficientField d Λ × Vec d => ∑ i, F w.2 i * ∑ k,
      coarsenedCoefficientVersion S S.homogenized (r • w.2) ρ w.1 i k * e k)
      (P.prod volume) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hFi i).mul
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        ((hMk i k).mul measurable_const).aestronglyMeasurable)
  exact hg.integral_prod_right'.aemeasurable

/-! ## Convergence in probability to a deterministic limit -/

/-- A family almost surely equal (for large `r`) to deterministic numbers tending to `0` tends to
`0` in probability. -/
private theorem tendstoInMeasure_of_ae_eq_535 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {c : ℝ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ r in atTop, D r =ᵐ[P] fun _ => c r) : TendstoInMeasure P D atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h, Metric.tendsto_nhds.1 hc ε hε] with r hr hcr
  refine (measure_mono_null (fun a ha => ?_) (ae_iff.1 hr)).symm
  intro hEq
  rw [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, hEq, Real.norm_eq_abs] at ha
  rw [Real.dist_eq, sub_zero] at hcr
  linarith

/-! ## The observations of Theorem 5.26 used for Lemma 5.35 -/

/-- The index set: the given weights `f_i`, and the triples `(j, l, ±)` for
`(F_{j,l}, e_l ± e_j)`. -/
abbrev ObsIndex535 (m k d : ℕ) := Fin m ⊕ (Fin k × Fin d × Bool)

/-- The weights: `f_i`, and the components `F_{j,l}`. -/
def obsWeight535 {m k : ℕ} (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d)))
    (F : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    ObsIndex535 m k d → Lp ℝ 2 (volume : Measure (Vec d))
  | .inl i => f i
  | .inr (j, l, _) => lpComponent (F j) l

/-- The slopes `p`: `p_i`, and `e_l ± e_j`. -/
def obsP535 {m k : ℕ} (pf : Fin m → Vec d) (e : Fin k → Vec d) : ObsIndex535 m k d → Vec d
  | .inl i => pf i
  | .inr (j, l, b) => cond b (unitVector l + e j) (unitVector l - e j)

/-- The slopes `q`: `q_i`, and `ā e_l`. -/
def obsQ535 {m k : ℕ} (A : Mat d) (qf : Fin m → Vec d) : ObsIndex535 m k d → Vec d
  | .inl i => qf i
  | .inr (_, l, _) => A.mulVec (unitVector l)

/-- The continuous linear map of step 3: the first coordinates are kept, and the `j`-th new
coordinate is `Σ_l ½ (v(j, l, +) - v(j, l, -))`. -/
def obsMap535 {m n k M : ℕ} (σ : ObsIndex535 m k d ≃ Fin M) (v : Fin M ⊕ Fin n → ℝ) :
    (Fin m ⊕ Fin n) ⊕ Fin k → ℝ :=
  Sum.elim (Sum.elim (fun i => v (.inl (σ (.inl i)))) (fun l => v (.inr l)))
    (fun j => ∑ l : Fin d, (1 / 2 : ℝ) *
      (v (.inl (σ (.inr (j, l, true)))) - v (.inl (σ (.inr (j, l, false))))))

theorem continuous_obsMap535 {m n k M : ℕ} (σ : ObsIndex535 m k d ≃ Fin M) :
    Continuous (obsMap535 (d := d) (n := n) σ) := by
  refine continuous_pi fun c => ?_
  rcases c with (i | l) | j
  · exact continuous_apply _
  · exact continuous_apply _
  · show Continuous fun v : Fin M ⊕ Fin n → ℝ => ∑ l : Fin d, (1 / 2 : ℝ) *
      (v (.inl (σ (.inr (j, l, true)))) - v (.inl (σ (.inr (j, l, false)))))
    exact continuous_finsetSum _ fun l _ =>
      continuous_const.mul ((continuous_apply _).sub (continuous_apply _))

universe u

/-- **Lemma 5.35, (5.128), jointly with (5.77)-(5.78).** There is `η'(d) ∈ (1/2, 1)` such that,
with `Λ`, `P`, `S` (its `ā`), `Q` (law `μ`), `W` and `η ∈ (η', 1)` as in `theorem_5_26`, for
finitely many observations of (5.77), (5.78) and finitely many `(F_j, e_j)` with
`F_j ∈ L¹ ∩ L^∞(ℝ^d; ℝ^d)`, the vector of the left sides converges in law to the limits of
(5.77)-(5.78) and `∫ F_j·V(·, e_j) = W(L_{e_j} F_j)` (`correctorNoiseMap`), where
`p·V(·, e) = ½(W(·, p + e, āp) - W(·, p - e, āp))` (Section 5.5, before (5.126)).

This is the form used in the proof of Theorem 5.32 (`theorem_5_32_testFunctions`): there, after the
rescaling `ψ = h(·/r)` of Lemma 5.36 (qa-081 §6 (c)), `F_j = ∇h_j = P_ā F'_j`
(`IsHelmholtzProjection`) for a zero-mean test `F'_j`, which is in `L¹ ∩ L^∞` by (5.140); its limit
`+W(L_e ∇h)` turns into the `-W(L_e G)` of (5.137) through the corrected sign of (5.143) (ruling
R3, item 3).

Dependence: `η'` is that of `theorem_5_26` (depends on `d` only, chosen before `Λ` and the law);
the limit depends on `P` through `μ` and on `ā = S.homogenized`. Proof route ("immediate" in the
book): `F·b_ρ e = Σ_j F_j · ½(J₁(Φ, e_j + e, āe_j) - J₁(Φ, e_j - e, āe_j))` (5.62), so the left side
is a finite combination of the left sides of (5.77) with `f = F_j`, plus the deterministic
`r^{d/2} ∫ F·E[b_{r^η}] e`. Since `ā` is symmetric, `h(p + e, āp) - h(p - e, āp) = 0`, so by
Theorem 4.6 (ii) (`uniformExpectationJ1_holds`) `|E[b_{r^η}]| ≤ C r^{-ηd}` and that term is
`O(r^{d/2 - ηd}‖F‖₁) → 0` as `η > 1/2`; then `theorem_5_26` and Remark 5.4.
In Lean: steps 1-2 are `coarsenedFluctuation_eq` and `tendsto_coarsenedMean`, step 4 is
`whiteNoise_correctorNoiseMap_ae`; step 3 is `theorem_5_26` for the observations `ObsIndex535`, the
continuous map `obsMap535` (`TendstoInDistribution.continuous_comp`) and Slutsky's lemma
(`tendstoInDistribution_of_tendstoInMeasure_sub`). Filled gap (AKM 14877-14880, "immediate"): the
centring and `m_r → 0` (step 2). -/
theorem lemma_5_35 (hd : 2 ≤ d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        ∀ (F : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
          (e : Fin k → Vec d),
          (∀ j, Integrable (F j : Vec d → EuclideanSpace ℝ (Fin d)) ∧
            MemLp (F j : Vec d → EuclideanSpace ℝ (Fin d)) ⊤ volume) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
                (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
              (fun j => coarsenedFluctuation S.homogenized η r (fun x => (F j x).ofLp) (e j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => W ((correctorNoiseMap S.homogenized (e j)).compLp (F j)) o))
          (fun _ => P) Pw := by
  obtain ⟨η', h12, h1, H⟩ := theorem_5_26.{u} hd
  refine ⟨η', h12, h1, ?_⟩
  intro Λ hΛ P hP S
  have := hP.1
  intro η₁ hη₁ μ hμG hμ Ω _ Pw _ W hW η hη' hη1 m n k f hf pf qf z pz qz φ hφ F e hF
  have hη : 1 / 2 < η := h12.trans hη'
  have hd0 : 0 < d := by omega
  have hcorrP := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville hd hΛ hP S
  have hen := hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S
  -- the observations of Theorem 5.26
  let σ := Fintype.equivFin (ObsIndex535 m k d)
  have hf' : ∀ i, Integrable (obsWeight535 f F (σ.symm i) : Vec d → ℝ) ∧
      MemLp (obsWeight535 f F (σ.symm i) : Vec d → ℝ) ⊤ volume := by
    intro i
    rcases σ.symm i with i | ⟨j, l, b⟩
    · exact hf i
    · exact lpComponent_integrable_memLp (hF j) l
  have hX := H Λ hΛ P hP η₁ hη₁ μ hμG hμ Ω Pw W hW η hη' hη1 _ n
    (fun i => obsWeight535 f F (σ.symm i)) hf' (fun i => obsP535 pf e (σ.symm i))
    (fun i => obsQ535 S.homogenized qf (σ.symm i)) z pz qz φ hφ
  have hTX := hX.continuous_comp (continuous_obsMap535 (d := d) (n := n) σ)
  -- step 4: the limit
  have hlim : (obsMap535 (d := d) (n := n) σ ∘ fun o => Sum.elim
        (fun i => W (quadNoiseTest (obsWeight535 f F (σ.symm i)) (obsP535 pf e (σ.symm i))
          (obsQ535 S.homogenized qf (σ.symm i))) o)
        (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o)) =ᵐ[Pw]
      fun o => Sum.elim
        (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
          (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
        (fun j => W ((correctorNoiseMap S.homogenized (e j)).compLp (F j)) o) := by
    filter_upwards [ae_all_iff.2 fun j =>
      whiteNoise_correctorNoiseMap_ae hW S.homogenized (e j) (F j)] with o ho
    funext c
    rcases c with (i | l) | j
    · simp [obsMap535, obsWeight535, obsP535, obsQ535]
    · simp [obsMap535]
    · simp [obsMap535, obsWeight535, obsP535, obsQ535, ho j]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (TendstoInDistribution.congr (fun _ => EventuallyEq.rfl) hlim hTX) ?_ fun r => ?_
  · -- steps 1-2: the difference is `(0, 0, m_r)` almost surely, and `m_r → 0`
    refine tendstoInMeasure_pi_526 fun c => ?_
    rcases c with (i | l) | j
    · refine tendstoInMeasure_of_ae_eq_535 (c := fun _ => 0) tendsto_const_nhds
        (Eventually.of_forall fun r => ae_of_all _ fun a => ?_)
      simp [obsMap535, obsWeight535, obsP535, obsQ535]
    · refine tendstoInMeasure_of_ae_eq_535 (c := fun _ => 0) tendsto_const_nhds
        (Eventually.of_forall fun r => ae_of_all _ fun a => ?_)
      simp [obsMap535]
    · have hFj : ∀ l, Integrable fun x => (F j x).ofLp l := fun l =>
        (lpComponent_integrable_memLp (hF j) l).1.congr (lpComponent_ae_eq (F j) l)
      refine tendstoInMeasure_of_ae_eq_535
        (tendsto_coarsenedMean hP S hd hΛ hη (fun x => (F j x).ofLp) hFj (e j)) ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      filter_upwards [hcorrP, hen] with a ha1 ha2
      have hW' : ∀ (l : Fin d) (p : Vec d), j1WeightedFluctuation P η r (lpComponent (F j) l) p
          (S.homogenized.mulVec (unitVector l)) a =
          r ^ ((d : ℝ) / 2) * ∫ x, (F j x).ofLp l *
            (J1Heat a (r • x) (r ^ η) p (S.homogenized.mulVec (unitVector l)) -
              ∫ a', J1Heat a' (r • x) (r ^ η) p (S.homogenized.mulVec (unitVector l)) ∂P) := by
        intro l p
        rw [j1WeightedFluctuation]
        congr 1
        exact integral_congr_ae ((lpComponent_ae_eq (F j) l).mono fun x hx => by
          simp only [hx])
      simp only [Pi.sub_apply, Sum.elim_inr]
      rw [coarsenedFluctuation_eq S hcorrP hen ha1 ha2 η hr _ hFj (e j)]
      simp only [Function.comp_apply, obsMap535, Sum.elim_inr, Sum.elim_inl,
        Equiv.symm_apply_apply, obsWeight535, obsP535, obsQ535, Bool.cond_true, Bool.cond_false,
        hW']
      ring
  · refine aemeasurable_pi_iff.2 fun c => ?_
    rcases c with (i | l) | j
    · refine ((hX.forall_aemeasurable r).eval (Sum.inl (σ (Sum.inl i)))).congr
        (ae_of_all _ fun a => ?_)
      simp [obsWeight535, obsP535, obsQ535]
    · exact ((hX.forall_aemeasurable r).eval (Sum.inr l))
    · exact aemeasurable_coarsenedFluctuation S hcorrP hen hd0 hη hη1 r
        ((show Continuous fun u : EuclideanSpace ℝ (Fin d) => u.ofLp by
          fun_prop).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (F j))) (e j)

/-- **The hypothesis `Lemma535Statement` of the Theorem 5.32 chain holds**: it is `lemma_5_35` with
the fluctuations written out. -/
theorem lemma535Statement_holds (hd : 2 ≤ d) : Lemma535Statement.{u} d :=
  lemma_5_35 hd

/-- **Theorem 5.32, (5.137), jointly with (5.77)-(5.78)** (ruling R3, item 8: the proved part).
With `η'`, `P`, `Q` (law `μ`), `W` and `η` as in `theorem_5_26`, for finitely many observations of
(5.77), (5.78) and finitely many `(F_j, e_j)` with `F_j ∈ C_c^∞(ℝ^d; ℝ^d)`, the vector of the left
sides converges in law to the limits of (5.77)-(5.78) and `∫ F_j·∇Ψ_{e_j} = -V(P_ā F_j, e_j)`
((5.126), (5.12), (5.49)); `G_j` is the `L²` class of `P_ā F_j`
(`WhiteNoise.IsHelmholtzProjection`) and `V(G, e) = W(L_e G)` (`correctorNoiseMap`).

Sign: (5.141) and (5.143) both carry a sign error, which cancel (ruling R3, item 3); the limit is
`-∫ ∇h·V` and (5.127) stands as printed. The convergence of `r^{d/2}(∇φ_e)(r·)` in `H^{-γ}_loc`
(tightness, (5.136) by Theorem 4.24, Prokhorov) is not part of this statement.

Dependence: as in `theorem_5_26`; `ā` is `S.homogenized`. Proof route: (5.138)-(5.145): the
Helmholtz decomposition `F = ā∇h + g` (decay (5.140) from the Green-function expansion with
`∫ F = 0`),
Lemma 5.35, Lemma 5.36 in its corrected, `L¹`-weighted form at `ψ = h(·/r)` (`lemma536Pairing`,
`lemma_5_36_rescaled` in `drafts/ch5-524-536-statements.lean`), (5.142), and the approximation
(5.144)-(5.145) by [26, Thm 3.2]. In Lean: `theorem_5_32_testFunctions_of_lemma_5_35` with
`lemma535Statement_holds`. -/
theorem theorem_5_32_testFunctions (hd : 2 ≤ d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        ∀ (F : Fin k → Vec d → Vec d) (e : Fin k → Vec d)
          (G : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
          (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j)) →
          (∀ j, WhiteNoise.IsHelmholtzProjection S.homogenized (F j) (fun x => (G j x).ofLp)) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
                (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
              (fun j => correctorFluctuation S (e j) r (F j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o))
          (fun _ => P) Pw :=
  theorem_5_32_testFunctions_of_lemma_5_35 hd (lemma535Statement_holds hd)

end QSH
