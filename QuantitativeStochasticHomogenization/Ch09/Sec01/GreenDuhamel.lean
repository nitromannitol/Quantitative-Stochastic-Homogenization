import QuantitativeStochasticHomogenization.AppE.TwoFieldDuality
import QuantitativeStochasticHomogenization.AppE.GreenBoundsOfE1
import QuantitativeStochasticHomogenization.Ch09.Sec01.GreenDuhamelStatement

/-!
# The Duhamel identity (9.16) for the Green functions of two coefficient fields

Proof of `greenDuhamel_statement` (batch b17, limit form; library FILL behind (9.16), AKM.txt
21739-21748): `greenDuhamel`. For the parabolic Green functions `P` of `a` and `Q` of `b`, `t > 0`
and `x, y ∈ ℝ^d`, with the integrand `I(s, z) = ∇_z P(t − s, y, z) · (b(z) − a(z)) ∇_z Q(s, x, z)`
(`greenDuhamelIntegrand`):

* `duhamel_truncated` (`d > 0`): for `0 < ε < t − ε`, `I` is integrable on `(ε, t − ε) × ℝ^d` and
  `∫_{(ε, t−ε) × ℝ^d} I = ∫ Q(ε, z, x) P(t − ε, z, y) dz − ∫ P(ε, z, y) Q(t − ε, z, x) dz`.
  This is `TwoFieldDuality.duality` on `[ε, t − ε]` for the columns `Q(·, ·, x)` of `b` and
  `P(·, ·, y)` of `a` (`greenColumnParH1`; `a` is symmetric and does not depend on time, so it is
  its own reflected transpose). The gradients of the columns are those of (E.1); by (E.3) and the
  uniqueness of weak gradients they agree almost everywhere with the gradients `DyQ`, `DyP` of
  (E.2) used by `I` (`ae_eq_grad_univ`).
* `tendsto_duhamel_pos` (`d > 0`) and `duhamel_limit` (every `d`):
  `∫_{(ε, t−ε) × ℝ^d} I → P(t, x, y) − Q(t, x, y)` as `ε ↓ 0`. For
  `d > 0` the two terms above tend to `P(t, x, y)` and `Q(t, y, x) = Q(t, x, y)` by the initial
  traces (E.1) tested with the moving functions `P(t − ε, ·, y)`, `Q(t − ε, ·, x)`
  (`tendsto_integral_mul_of_hasInitialDirac_moving`, uniform convergence on balls by continuity,
  `tendsto_green_uniformly_on_closedBall`). For `d = 0`, `I = 0` and `P = Q = 1`.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The gradients of two solutions in `(0, ∞) × ℝ^d` with the same values agree almost everywhere
on `ℝ^d × [ε, T]` (`ae_eq_grad_of_isHalfSpaceParabolicSolution` on the balls `B_{n+1}`). -/
theorem ae_eq_grad_univ {Λ : ℝ} {a : CoefficientField d Λ}
    {v v' : Vec d × ℝ → ℝ} {Dv Dv' : Vec d × ℝ → Vec d}
    (hv : IsHalfSpaceParabolicSolution a v Dv) (hv' : IsHalfSpaceParabolicSolution a v' Dv')
    (heq : ∀ z : Vec d × ℝ, 0 < z.2 → v z = v' z) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) :
    Dv =ᵐ[volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)] Dv' := by
  have hU : (univ : Set (Vec d)) ×ˢ Icc ε T =
      ⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1) ×ˢ Icc ε T := by
    ext ⟨z, τ⟩
    constructor
    · rintro ⟨-, hτ⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm z)
      exact mem_iUnion.2 ⟨n, show euclideanNorm (z - 0) < (n : ℝ) + 1 by rw [sub_zero]; linarith,
        hτ⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact ⟨mem_univ _, hn.2⟩
  rw [hU]
  exact (ae_restrict_iUnion_iff _ _).2 fun n =>
    ae_eq_grad_of_isHalfSpaceParabolicSolution hv hv' heq (by positivity) hε hεT

/-- The remainder of the two-field duality for time-independent fields, written with
coordinates: `∑ᵢ ∑ⱼ (b_{ij} − a_{ij}) p_i q_j` where `q = ∇u(z)` and `p = ∇w(R z)`. -/
theorem remainder_coefficientField_eq {Λ : ℝ} (a b : CoefficientField d Λ) {s T : ℝ}
    (u w : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)) (z : Vec d × ℝ) :
    TwoFieldDuality.remainder (fun z : Vec d × ℝ => b z.1) (fun z : Vec d × ℝ => a z.1) u w z =
      dot (w.grad (z.1, s + T - z.2)) ((b.field z.1 - a.field z.1).mulVec (u.grad z)) := by
  simp only [TwoFieldDuality.remainder, PDE.Parabolic.Energy.flux_apply, PDE.parAdjCoeff,
    Matrix.transpose_apply, dot, Matrix.mulVec, dotProduct, Matrix.sub_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => a.field z.1 j i * w.grad (z.1, s + T - z.2) j *
    u.grad z i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `(ε, T) × ℝ^d` and `(ε, T] × ℝ^d` differ by a null set. -/
theorem Ioo_prod_ae_eq_Ioc_prod (ε T : ℝ) :
    (Ioo ε T ×ˢ (univ : Set (Vec d)) : Set (ℝ × Vec d)) =ᵐ[volume] Ioc ε T ×ˢ univ := by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc (EventuallyEq.refl _ _)

section Truncated

variable {Λ : ℝ} {a b : CoefficientField d Λ} {P Q : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP DxQ DyQ : ℝ → Vec d → Vec d → Vec d}

/-- **The truncated Duhamel identity** (`d > 0`, `0 < ε < t − ε`). -/
theorem duhamel_truncated (hd : 0 < d) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hQ : IsParabolicGreenFunction b Q DxQ DyQ) {t ε : ℝ} (hε : 0 < ε) (hεt : ε < t - ε)
    (x y : Vec d) :
    IntegrableOn (greenDuhamelIntegrand a b DyP DyQ t x y) (Ioo ε (t - ε) ×ˢ univ) ∧
      ∫ p in Ioo ε (t - ε) ×ˢ univ, greenDuhamelIntegrand a b DyP DyQ t x y p =
        (∫ z, Q ε z x * P (t - ε) z y) - ∫ z, P ε z y * Q (t - ε) z x := by
  set T := t - ε with hT
  have hsT : ∀ τ : ℝ, ε + T - τ = t - τ := fun τ => by rw [hT]; ring
  have ha := isParabolicCoeff_coefficientField a univ (Icc ε T)
  have hb := isParabolicCoeff_coefficientField b univ (Icc ε T)
  have hadj : ∀ c, PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) c = fun z => a z.1 := by
    intro c; funext z; exact a.symmetric z.1
  have hu := isCauchySolution_greenColumn hd b hQ hε hεt x
  have hw : PDE.IsCauchySolution (PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) (ε + T)) ε T
      (fun z => P ε z y) (greenColumnParH1 hd a hP hε hεt y) := by
    rw [hadj]; exact isCauchySolution_greenColumn hd a hP hε hεt y
  obtain ⟨-, -, hrem, hid⟩ := TwoFieldDuality.duality hεt hb ha (fun z => Q ε z x)
    (fun z => P ε z y) (memLp_green_slice hd hQ hε x) (memLp_green_slice hd hP hε y) _ hu _ hw
  -- the remainder is the integrand, read in the order (space, time)
  let J : Vec d × ℝ → ℝ := fun z => greenDuhamelIntegrand a b DyP DyQ t x y (z.2, z.1)
  have hQg : (fun z : Vec d × ℝ => DxQ z.2 z.1 x) =ᵐ[volume.restrict (univ ×ˢ Icc ε T)]
      fun z => DyQ z.2 x z.1 :=
    ae_eq_grad_univ (hQ.solves_fst x) (hQ.solves_snd x) (fun z hz => hQ.symm z.2 hz z.1 x) hε hεt
  have hPg : (fun z : Vec d × ℝ => DxP z.2 z.1 y) =ᵐ[volume.restrict (univ ×ˢ Icc ε T)]
      fun z => DyP z.2 y z.1 :=
    ae_eq_grad_univ (hP.solves_fst y) (hP.solves_snd y) (fun z hz => hP.symm z.2 hz z.1 y) hε hεt
  have hPg' : (fun z : Vec d × ℝ => DxP (ε + T - z.2) z.1 y) =ᵐ[volume.restrict (univ ×ˢ Icc ε T)]
      fun z => DyP (ε + T - z.2) y z.1 :=
    (TwoFieldDuality.timeReflection_measurePreserving (d := d) ε T
      ).quasiMeasurePreserving.ae_eq_comp hPg
  have hJ : TwoFieldDuality.remainder (fun z : Vec d × ℝ => b z.1) (fun z : Vec d × ℝ => a z.1)
      (greenColumnParH1 hd b hQ hε hεt x) (greenColumnParH1 hd a hP hε hεt y)
      =ᵐ[volume.restrict (univ ×ˢ Ioc ε T)] J := by
    have hsub : (univ : Set (Vec d)) ×ˢ Ioc ε T ⊆ univ ×ˢ Icc ε T :=
      prod_mono subset_rfl Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hQg,
      ae_restrict_of_ae_restrict_of_subset hsub hPg'] with z h1 h2
    rw [remainder_coefficientField_eq]
    simp only [J, greenDuhamelIntegrand, greenColumnParH1]
    rw [h1, h2, hsT]
  have hJint : IntegrableOn J (univ ×ˢ Ioc ε T) := hrem.congr_fun_ae hJ
  -- from (space, time) to (time, space)
  have hswap : MeasurePreserving (Prod.swap : Vec d × ℝ → ℝ × Vec d) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure (Vec d))) (ν := (volume : Measure ℝ)))
  have hemb : MeasurableEmbedding (Prod.swap : Vec d × ℝ → ℝ × Vec d) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hpre : (Prod.swap : Vec d × ℝ → ℝ × Vec d) ⁻¹' (Ioc ε T ×ˢ univ) = univ ×ˢ Ioc ε T :=
    preimage_swap_prod _ _
  have hIoc : IntegrableOn (greenDuhamelIntegrand a b DyP DyQ t x y) (Ioc ε T ×ˢ univ) := by
    rw [← hswap.integrableOn_comp_preimage hemb, hpre]
    exact hJint
  have hsets := Ioo_prod_ae_eq_Ioc_prod (d := d) ε T
  refine ⟨hIoc.congr_set_ae hsets, ?_⟩
  rw [setIntegral_congr_set hsets, ← hswap.setIntegral_preimage_emb hemb, hpre]
  refine Eq.trans (integral_congr_ae hJ).symm ?_
  have hid' : (∫ z, P ε z y * Q T z x) - ∫ z, Q ε z x * P T z y =
      -∫ z in univ ×ˢ Ioc ε T, TwoFieldDuality.remainder (fun z : Vec d × ℝ => b z.1)
        (fun z : Vec d × ℝ => a z.1) (greenColumnParH1 hd b hQ hε hεt x)
        (greenColumnParH1 hd a hP hε hεt y) z := hid
  linarith

end Truncated

/-- **An initial trace `δ_y` tested with moving functions.** As
`tendsto_integral_mul_of_hasInitialDirac`, with tests `h τ` bounded by `K` which converge to `h₀`
uniformly on `B̄₂(y)` as `τ ↓ 0`. -/
theorem tendsto_integral_mul_of_hasInitialDirac_moving {v : Vec d × ℝ → ℝ} {y : Vec d}
    (hD : HasInitialDirac v y) (hnn : ∀ t : ℝ, 0 < t → ∀ x, 0 ≤ v (x, t))
    (hcont : ∀ t : ℝ, 0 < t → Continuous (fun x => v (x, t)))
    (hmass : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (v (x, t)) = 1)
    {h : ℝ → Vec d → ℝ} {h₀ : Vec d → ℝ} (hc₀ : Continuous h₀) {K : ℝ}
    (hb₀ : ∀ x, |h₀ x| ≤ K)
    (hc : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Continuous (h τ))
    (hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x, |h τ x| ≤ K)
    (hunif : ∀ δ > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall y 2, |h τ x - h₀ x| ≤ δ) :
    Tendsto (fun τ => ∫ x, v (x, τ) * h τ x) (𝓝[>] 0) (𝓝 (h₀ y)) := by
  have hbase := tendsto_integral_mul_of_hasInitialDirac hD hnn hcont hmass hc₀ hb₀
  let φ : ContDiffBump y := ⟨1, 2, one_pos, one_lt_two⟩
  have hφy : φ y = 1 := φ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hφ0 : ∀ x, x ∉ closedBall y 2 → φ x = 0 := fun x hx => by
    by_contra hne
    have hs : x ∈ Function.support φ := hne
    rw [φ.support_eq] at hs
    exact hx (Metric.ball_subset_closedBall hs)
  have hint : ∀ t : ℝ, 0 < t → Integrable (fun x => v (x, t)) := by
    intro t ht
    refine ⟨(hcont t ht).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => hnn t ht x), hmass t ht]
    exact ENNReal.one_lt_top
  have hone : ∀ t : ℝ, 0 < t → ∫ x, v (x, t) = 1 := by
    intro t ht
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hnn t ht x)
      (hcont t ht).aestronglyMeasurable, hmass t ht, ENNReal.toReal_one]
  have h1 := hD (fun x => φ x) φ.continuous φ.hasCompactSupport
  rw [hφy] at h1
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb₀ y)
  -- the difference `∫ v (h τ - h₀)` tends to `0`
  have hdiff : Tendsto (fun τ => ∫ x, v (x, τ) * (h τ x - h₀ x)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by positivity
    have hφlim : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 2 * K * (1 - ∫ x, v (x, τ) * φ x) < δ / 3 := by
      have hT : Tendsto (fun τ => 2 * K * (1 - ∫ x, v (x, τ) * φ x)) (𝓝[>] 0) (𝓝 0) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        simpa using this.const_mul (2 * K)
      exact (hT.eventually (gt_mem_nhds hδ3))
    filter_upwards [hφlim, hunif (δ / 3) hδ3, hc, hb, self_mem_nhdsWithin] with τ hτφ hτu hτc hτb hτ
    have hτ : 0 < τ := hτ
    rw [dist_zero_right]
    have hvφ : Integrable (fun x => v (x, τ) * φ x) :=
      (hint τ hτ).mul_bdd φ.continuous.aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one)
    have hA : Integrable (fun x => δ / 3 * v (x, τ)) := (hint τ hτ).const_mul _
    have hB : Integrable (fun x => 2 * K * (v (x, τ) - v (x, τ) * φ x)) :=
      ((hint τ hτ).sub hvφ).const_mul _
    have hmajor : Integrable (fun x => δ / 3 * v (x, τ) + 2 * K * (v (x, τ) - v (x, τ) * φ x)) :=
      hA.add hB
    have hpt : ∀ x, |h τ x - h₀ x| ≤ δ / 3 + 2 * K * (1 - φ x) := by
      intro x
      have h1φ : 0 ≤ 1 - φ x := sub_nonneg.2 φ.le_one
      by_cases hx : x ∈ closedBall y 2
      · have := hτu x hx
        nlinarith
      · rw [hφ0 x hx, sub_zero, mul_one]
        calc |h τ x - h₀ x| ≤ |h τ x| + |h₀ x| := abs_sub _ _
          _ ≤ K + K := add_le_add (hτb x) (hb₀ x)
          _ ≤ δ / 3 + 2 * K := by linarith
    calc ‖∫ x, v (x, τ) * (h τ x - h₀ x)‖
        ≤ ∫ x, ‖v (x, τ) * (h τ x - h₀ x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (δ / 3 * v (x, τ) + 2 * K * (v (x, τ) - v (x, τ) * φ x)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hmajor
            (Eventually.of_forall fun x => ?_)
          beta_reduce
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn τ hτ x)]
          calc v (x, τ) * |h τ x - h₀ x| ≤ v (x, τ) * (δ / 3 + 2 * K * (1 - φ x)) :=
                mul_le_mul_of_nonneg_left (hpt x) (hnn τ hτ x)
            _ = _ := by ring
      _ = δ / 3 + 2 * K * (1 - ∫ x, v (x, τ) * φ x) := by
          rw [integral_add hA hB, integral_const_mul, integral_const_mul,
            integral_sub (hint τ hτ) hvφ, hone τ hτ,
            mul_one]
      _ < δ := by linarith
  have hsum := hbase.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hc, hb, self_mem_nhdsWithin] with τ hτc hτb hτ
  have hτ : 0 < τ := hτ
  have hv0 : Integrable (fun x => v (x, τ) * h₀ x) :=
    (hint τ hτ).mul_bdd hc₀.aestronglyMeasurable (c := K)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb₀ x)
  have hvd : Integrable (fun x => v (x, τ) * (h τ x - h₀ x)) :=
    (hint τ hτ).mul_bdd (hτc.sub hc₀).aestronglyMeasurable (c := 2 * K)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |h τ x - h₀ x| ≤ |h τ x| + |h₀ x| := abs_sub _ _
          _ ≤ 2 * K := by linarith [hτb x, hb₀ x])
  rw [← integral_add hv0 hvd]
  congr 1
  funext x
  ring

/-- `P(t − τ, ·, y) → P(t, ·, y)` uniformly on `B̄₂(x)` as `τ ↓ 0` (continuity of `P` on the
compact `[t/2, t] × B̄₂(x) × {y}`). -/
theorem tendsto_green_uniformly_on_closedBall {Λ : ℝ} {a : CoefficientField d Λ}
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    ∀ δ > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall x 2, |P (t - τ) z y - P t z y| ≤ δ := by
  intro δ hδ
  let S : Set (ℝ × Vec d × Vec d) := Icc (t / 2) t ×ˢ (closedBall x 2 ×ˢ {y})
  have hS : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall x 2).prod isCompact_singleton)
  have hSsub : S ⊆ Ioi 0 ×ˢ univ := fun p hp =>
    ⟨show (0 : ℝ) < p.1 by linarith [hp.1.1], mem_univ _⟩
  have huc := hS.uniformContinuousOn_of_continuous (hP.continuousOn.mono hSsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη'⟩ := huc δ hδ
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < min η (t / 2) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min hη (by positivity)))
  filter_upwards [hev, self_mem_nhdsWithin] with τ hτ hτ0
  have hτ0 : 0 < τ := hτ0
  intro z hz
  have h1 : ((t - τ, z, y) : ℝ × Vec d × Vec d) ∈ S :=
    ⟨⟨by linarith [min_le_right η (t / 2)], by linarith⟩, hz, rfl⟩
  have h2 : ((t, z, y) : ℝ × Vec d × Vec d) ∈ S := ⟨⟨by linarith, le_rfl⟩, hz, rfl⟩
  have hdist : dist ((t - τ, z, y) : ℝ × Vec d × Vec d) (t, z, y) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self, Real.dist_eq,
      show t - τ - t = -τ by ring, abs_neg, abs_of_pos hτ0, max_eq_left hτ0.le]
    linarith [min_le_left η (t / 2)]
  have := hη' _ h1 _ h2 hdist
  rw [Real.dist_eq] at this
  exact this.le

section Limit

variable {Λ : ℝ} {a b : CoefficientField d Λ} {P Q : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP DxQ DyQ : ℝ → Vec d → Vec d → Vec d}

/-- `∫ Q(ε, z, x) P(t − ε, z, y) dz → P(t, x, y)` as `ε ↓ 0` (`d > 0`). -/
theorem tendsto_green_pairing (hd : 0 < d) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hQ : IsParabolicGreenFunction b Q DxQ DyQ) {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    Tendsto (fun ε => ∫ z, Q ε z x * P (t - ε) z y) (𝓝[>] 0) (𝓝 (P t x y)) := by
  obtain ⟨M, hM⟩ := exists_green_le hd a hP (half_pos ht)
  have hM0 : 0 ≤ M := (hP.nonneg t ht x y).trans (hM t (by linarith) x y)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < t / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos ht))
  refine tendsto_integral_mul_of_hasInitialDirac_moving (v := fun z => Q z.2 z.1 x)
    (hQ.initial_fst x) (fun s hs z => hQ.nonneg s hs z x)
    (fun s hs => continuous_green_slice hQ hs x)
    (fun s hs => lintegral_green_slice hQ hs x) (continuous_green_slice hP ht y) (K := M)
    (fun z => by rw [abs_of_nonneg (hP.nonneg t ht z y)]; exact hM t (by linarith) z y)
    ?_ ?_ (tendsto_green_uniformly_on_closedBall hP ht x y)
  · filter_upwards [hsmall] with ε hε
    exact continuous_green_slice hP (by linarith) y
  · filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hε0
    have hε0 : 0 < ε := hε0
    intro z
    rw [abs_of_nonneg (hP.nonneg _ (by linarith) z y)]
    exact hM _ (by linarith) z y

/-- **(9.16) in limit form, `d > 0`.** -/
theorem tendsto_duhamel_pos (hd : 0 < d) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hQ : IsParabolicGreenFunction b Q DxQ DyQ) {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    Tendsto (fun ε => ∫ p in Ioo ε (t - ε) ×ˢ univ, greenDuhamelIntegrand a b DyP DyQ t x y p)
      (𝓝[>] 0) (𝓝 (P t x y - Q t x y)) := by
  have h1 := tendsto_green_pairing hd hP hQ ht x y
  have h2 := tendsto_green_pairing hd hQ hP ht y x
  rw [hQ.symm t ht y x] at h2
  refine (h1.sub h2).congr' ?_
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < t / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos ht))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hε0
  exact ((duhamel_truncated hd hP hQ hε0 (by linarith) x y).2).symm

/-- In dimension `0` the integrand vanishes. -/
theorem greenDuhamelIntegrand_dim_zero {a b : CoefficientField 0 Λ}
    {DyP DyQ : ℝ → Vec 0 → Vec 0 → Vec 0} (t : ℝ) (x y : Vec 0) (p : ℝ × Vec 0) :
    greenDuhamelIntegrand a b DyP DyQ t x y p = 0 := by
  simp [greenDuhamelIntegrand, dot]

/-- **(9.16) in limit form, every `d`**: the truncated integrals are integrable and converge to
`P(t, x, y) − Q(t, x, y)`. -/
theorem duhamel_limit (hP : IsParabolicGreenFunction a P DxP DyP)
    (hQ : IsParabolicGreenFunction b Q DxQ DyQ) {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    (∀ ε ∈ Ioo 0 (t / 2),
        IntegrableOn (greenDuhamelIntegrand a b DyP DyQ t x y) (Ioo ε (t - ε) ×ˢ univ)) ∧
      Tendsto (fun ε => ∫ p in Ioo ε (t - ε) ×ˢ univ, greenDuhamelIntegrand a b DyP DyQ t x y p)
        (𝓝[>] 0) (𝓝 (P t x y - Q t x y)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz : greenDuhamelIntegrand a b DyP DyQ t x y = fun _ => 0 :=
      funext (greenDuhamelIntegrand_dim_zero t x y)
    rw [hz, green_eq_one_of_dim_zero hP ht x y, green_eq_one_of_dim_zero hQ ht x y, sub_self]
    exact ⟨fun ε _ => integrableOn_zero, by simp⟩
  · exact ⟨fun ε hε => (duhamel_truncated hd hP hQ hε.1 (by linarith [hε.2]) x y).1,
      tendsto_duhamel_pos hd hP hQ ht x y⟩

end Limit

/-- **The Duhamel identity (9.16) for two coefficient fields**, batch b17 in limit form (library
FILL behind AKM.txt 21739-21748): `duhamel_limit`. -/
theorem greenDuhamel (d : ℕ) (Λ : ℝ) : greenDuhamel_statement d Λ :=
  fun _ _ _ _ _ _ _ _ hP hQ _ ht x y => duhamel_limit hP hQ ht x y

end QSH
