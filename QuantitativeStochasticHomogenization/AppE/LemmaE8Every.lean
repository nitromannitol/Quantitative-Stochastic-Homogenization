import QuantitativeStochasticHomogenization.AppE.LemmaE8Grad
import QuantitativeStochasticHomogenization.AppE.WeakGradientLimit

/-!
# Appendix E: Lemma E.8 — the weak gradient of `u(t, ·)` at every time `t > 0`

Filled gap of the proof of Lemma E.8 (AKM.txt 30671-30676 and Step 3, 30691-30715): the limit of
Step 1 has a weak gradient `Du(t, ·)` for almost every `t > 0` (`weakL2Compactness_statement`),
while (E.31) is a statement at every `t > 0`. At every `t > 0` the slice `u(t, ·)` has a weak
gradient (`exists_slice_grad`): take good times `τₙ ↓ t`; by the a.e. form of (E.31)
(`cover_ae_E31`, with a finite covering of `B_R` by balls `B_{√t}(x)`) the gradients `Du(τₙ, ·)` are
bounded in `L²(B_R)` uniformly in `n`; `u(τₙ, ·) → u(t, ·)` in `L¹(B_R)` (continuity of `u` and the
bound (E.30), dominated convergence); and weak gradients bounded in `L²` pass to the limit
(`weakGradient_limit`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- `∫_U |G|² ⩽ m² |U|` from `‖G‖_{L̲²(U)} ⩽ m`. -/
theorem lintegral_euclideanSq_le_of_vectorRms_le {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {G : Vec d → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : vectorRms volume U G ≤ m) :
    ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G x)) ≤ ENNReal.ofReal (m ^ 2 * volume.real U) := by
  have hint : Integrable (fun x => euclideanSq (G x)) (volume.restrict U) := by
    have : (fun x => euclideanSq (G x)) = fun x => ∑ i, G x i ^ 2 := by
      funext x; unfold euclideanSq dot; simp only [sq]
    rw [this]
    exact integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq (hG i).aestronglyMeasurable).1 (hG i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => euclideanSq_nonneg' _)]
  apply ENNReal.ofReal_le_ofReal
  unfold vectorRms at hm
  rw [Real.sqrt_le_left hm0, setAverage_eq, smul_eq_mul] at hm
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := U)) with h0 | hpos
  · have h0' : volume U = 0 := by
      rw [measureReal_def] at h0
      exact ((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right hUt
    rw [Measure.restrict_eq_zero.2 h0', integral_zero_measure]
    positivity
  · have := (inv_mul_le_iff₀ hpos).1 hm
    linarith

/-- A finite covering of `B_R` by balls of radius `ρ > 0`. -/
theorem exists_finset_cover (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s : Finset (Vec d), ball (0 : Vec d) R ⊆ ⋃ x ∈ s, ball x ρ := by
  have hK : IsCompact (Metric.closedBall (0 : Vec d) R) := isCompact_closedBall 0 R
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : Vec d => ball x ρ)
    (fun x => isOpen_ball' x ρ)
    (fun x _ => mem_iUnion.2 ⟨x, by
      show euclideanNorm (x - x) < ρ
      simp [euclideanNorm, euclideanSq, dot, hρ]⟩)
  refine ⟨s, fun x hx => hs ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  exact (norm_le_euclideanNorm x).trans hx'.le

/-- The integral over a union of finitely many balls is at most the sum. -/
theorem lintegral_le_of_finset_cover {f : Vec d → ℝ≥0∞} {R ρ B : ℝ} (s : Finset (Vec d))
    (hs : ball (0 : Vec d) R ⊆ ⋃ x ∈ s, ball x ρ)
    (hB : ∀ x ∈ s, ∫⁻ y in ball x ρ, f y ≤ ENNReal.ofReal B) :
    ∫⁻ y in ball (0 : Vec d) R, f y ≤ ENNReal.ofReal (s.card * B) := by
  have hU : (⋃ x ∈ s, ball x ρ) = ⋃ x : (s : Set (Vec d)), ball (x : Vec d) ρ := by
    ext y; simp
  refine (lintegral_mono_set hs).trans ?_
  rw [hU]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  calc ∑ x : (s : Set (Vec d)), ∫⁻ y in ball (x : Vec d) ρ, f y
      ≤ ∑ _x : (s : Set (Vec d)), ENNReal.ofReal B :=
        Finset.sum_le_sum fun x _ => hB x x.2
    _ = ENNReal.ofReal (s.card * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        simp

/-- (E.30) without the Gaussian factor after a time `t`: `|u(x, s)| ⩽ K t^{-d/2}` for `s ⩾ t`. -/
theorem abs_le_of_le_time {α₁ K : ℝ} (hα₁ : 0 ≤ α₁) (hK : 0 ≤ K) {u : Vec d × ℝ → ℝ}
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * t)))
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (x : Vec d) :
    |u (x, s)| ≤ K * t ^ (-(d : ℝ) / 2) := by
  have hs : 0 < s := ht.trans_le hts
  have h1 : 0 ≤ α₁ * euclideanSq (x - 0) / (4 * s) := by
    have := euclideanSq_nonneg' (x - 0)
    positivity
  have he : Real.exp (-α₁ * euclideanSq (x - 0) / (4 * s)) ≤ 1 := by
    rw [neg_mul, neg_div]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hz : -(d : ℝ) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  calc |u (x, s)| ≤ K * s ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * s)) :=
        hbd s hs x
    _ ≤ K * s ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hK (Real.rpow_nonneg hs.le _))
    _ ≤ K * t ^ (-(d : ℝ) / 2) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht hts hz) hK

/-- **The slice `u(t, ·)` has a weak gradient at every `t > 0`** (filled gap, see the module
docstring). -/
theorem exists_slice_grad (hd : 0 < d) {Λ K α₁ : ℝ} (hΛ : 1 ≤ Λ) (hK : 0 ≤ K) (hα₁ : 0 ≤ α₁)
    {a : CoefficientField d Λ} {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (hsol : IsHalfSpaceParabolicSolution a u Du) (hcont : ContinuousOn u (univ ×ˢ Ioi 0))
    (hgr : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t))
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * t)))
    {t : ℝ} (ht : 0 < t) :
    ∃ G : Vec d → Vec d, HasWeakGradient univ (PDE.parSlice u t) G := by
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ hd
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set δ : ℝ := min (1 * t) ((Real.sqrt t / 8) ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  set m : ℝ := Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d 0 1 *
    (t ^ (-(d : ℝ) / 2) * 1)) / Real.sqrt t) with hmdef
  have hm0 : 0 ≤ m := by rw [hmdef]; unfold envelopeConst; positivity
  set V : ℝ := volume.real (ball (0 : Vec d) (Real.sqrt t)) with hVdef
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the bound on every ball `B_{√t}(x)`, for almost every time of `(t, t + δ)`
  have hball : ∀ x : Vec d, ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      ∫⁻ y in ball x (Real.sqrt t), ENNReal.ofReal (euclideanSq (Du (y, τ))) ≤
        ENNReal.ofReal (m ^ 2 * V) := by
    intro x
    have h := cover_ae_E31 (α := 0) (ε := 1) (x := x) hd h81 h82 hC₁.le hC₂.le hK le_rfl one_pos
      (by simpa using hα₁) hsol hbd ht (by linarith) le_rfl
    filter_upwards [h] with τ hτ
    obtain ⟨hmem, hrms⟩ := hτ
    simp only [zero_mul, neg_zero, zero_div, Real.exp_zero] at hrms
    have hvol : volume.real (ball x (Real.sqrt t)) = V := by
      rw [hVdef, measureReal_def, measureReal_def, volume_ball_center x hst]
    rw [← hvol]
    exact lintegral_euclideanSq_le_of_vectorRms_le (volume_ball_ne_top' x _) hmem hm0 hrms
  -- the coverings of the `B_{k+1}`
  choose s hs using fun k : ℕ => exists_finset_cover (d := d) ((k : ℝ) + 1) hst
  set M : ℕ → ℝ := fun k => (s k).card * (m ^ 2 * V) with hMdef
  have hM0 : ∀ k, 0 ≤ M k := fun k => by rw [hMdef]; positivity
  -- the good times
  have hgood : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      τ ∈ Ioo t (t + δ) ∧ HasWeakGradient univ (PDE.parSlice u τ) (PDE.parSlice Du τ) ∧
      ∀ k : ℕ, ∫⁻ y in ball (0 : Vec d) ((k : ℝ) + 1),
        ENNReal.ofReal (euclideanSq (Du (y, τ))) ≤ ENNReal.ofReal (M k) := by
    have hk : ∀ k : ℕ, ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
        ∀ x ∈ s k, ∫⁻ y in ball x (Real.sqrt t), ENNReal.ofReal (euclideanSq (Du (y, τ))) ≤
          ENNReal.ofReal (m ^ 2 * V) := fun k =>
      (Filter.eventually_all_finset (s k)).2 fun x _ => hball x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (fun τ hτ => ht.trans hτ.1 : Ioo t (t + δ) ⊆ Ioi 0)
        hgr, ae_all_iff.2 hk] with τ h1 h2 h3
    exact ⟨h1, h2, fun k => lintegral_le_of_finset_cover (s k) (hs k) (h3 k)⟩
  have hex : ∀ n : ℕ, ∃ τ : ℝ, τ ∈ Ioo t (t + min δ (1 / ((n : ℝ) + 1))) ∧
      (τ ∈ Ioo t (t + δ) ∧ HasWeakGradient univ (PDE.parSlice u τ) (PDE.parSlice Du τ) ∧
      ∀ k : ℕ, ∫⁻ y in ball (0 : Vec d) ((k : ℝ) + 1),
        ENNReal.ofReal (euclideanSq (Du (y, τ))) ≤ ENNReal.ofReal (M k)) := by
    intro n
    have hpos : 0 < min δ (1 / ((n : ℝ) + 1)) := lt_min hδ (by positivity)
    have hsub : Ioo t (t + min δ (1 / ((n : ℝ) + 1))) ⊆ Ioo t (t + δ) :=
      Ioo_subset_Ioo_right (by linarith [min_le_left δ (1 / ((n : ℝ) + 1))])
    have hne : (ae (volume.restrict (Ioo t (t + min δ (1 / ((n : ℝ) + 1)))))).NeBot := by
      refine ae_neBot.2 ?_
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      linarith
    exact ((ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae_restrict_of_subset hsub hgood)).exists
  choose τ hτ1 hτ2 using hex
  have hτt : ∀ n, t < τ n := fun n => (hτ1 n).1
  have hτlim : Tendsto τ atTop (𝓝 t) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (hτt n).le) (fun n => ((hτ1 n).2).le.trans ?_)
    linarith [min_le_right δ (1 / ((n : ℝ) + 1))]
  -- the inputs of `weakGradient_limit`
  set Mf : ℝ → ℝ := fun R => M ⌈R⌉₊ with hMf
  have hB : ∀ R : ℝ, 0 < R → ∀ n, ∫⁻ x in ball (0 : Vec d) R,
      ENNReal.ofReal (euclideanSq (PDE.parSlice Du (τ n) x)) ≤ ENNReal.ofReal (Mf R) := by
    intro R hR n
    have hsub : ball (0 : Vec d) R ⊆ ball 0 ((⌈R⌉₊ : ℝ) + 1) :=
      ball_subset_ball_t815 (by linarith [Nat.le_ceil R])
    exact (lintegral_mono_set hsub).trans ((hτ2 n).2.2 ⌈R⌉₊)
  have hcs : ∀ s', 0 < s' → Continuous fun x : Vec d => u (x, s') := fun s' hs' =>
    hcont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hs'⟩
  have hloc : LocallyIntegrable (PDE.parSlice u t) volume := (hcs t ht).locallyIntegrable
  have hL : ∀ R : ℝ, 0 < R → Tendsto (fun n => ∫⁻ x in ball (0 : Vec d) R,
      ENNReal.ofReal |PDE.parSlice u (τ n) x - PDE.parSlice u t x|) atTop (𝓝 0) := by
    intro R _
    have h := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (ball (0 : Vec d) R))
      (F := fun n x => ENNReal.ofReal |u (x, τ n) - u (x, t)|) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2 * (K * t ^ (-(d : ℝ) / 2))))
      (fun n => (ENNReal.continuous_ofReal.comp (continuous_abs.comp
        ((hcs _ (ht.trans (hτt n))).sub (hcs t ht)))).measurable.aemeasurable)
      (fun n => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (by
        have h1 := abs_le_of_le_time hα₁ hK hbd ht (hτt n).le x
        have h2 := abs_le_of_le_time hα₁ hK hbd ht le_rfl x
        calc |u (x, τ n) - u (x, t)| ≤ |u (x, τ n)| + |u (x, t)| := abs_sub _ _
          _ ≤ 2 * (K * t ^ (-(d : ℝ) / 2)) := by linarith))
      (by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_ball_ne_top' 0 R))
      (ae_of_all _ fun x => by
        have hmem : (x, t) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, ht⟩
        have hc := (hcont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hmem)).tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hτlim)
        have h1 : Tendsto (fun n => u (x, τ n) - u (x, t)) atTop (𝓝 0) := by
          simpa using hc.sub_const (u (x, t))
        have h2 := ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto 0).comp h1
        simpa [Function.comp_def] using h2)
    simpa [PDE.parSlice] using h
  obtain ⟨Dg, hDg, -⟩ := weakGradient_limit d (fun n => PDE.parSlice u (τ n))
    (fun n => PDE.parSlice Du (τ n)) (PDE.parSlice u t) Mf (fun n => (hτ2 n).2.1) hB hloc hL
  exact ⟨Dg, hDg⟩

end E8

end QSH
