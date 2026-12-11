import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleSlices

/-!
# Proposition E.1, (E.9): the limit `h → 0` of the pole difference quotients

Filled gap for AKM.txt 30801-30803 (coord-check-c60fix-F1, condition 1). The print differentiates
the equation in the pole without argument; here the difference quotients `∇_z wᵢʰ` are bounded
in `L²` of the cylinder `S = (B_ρ(x₀) × B_{ρ_z}(c)) × (t₀, T)` (by Lemma E.4 integrated over the
pole, `lintegral_poleQuotGrad_le`), a subsequence converges weakly to some `G` with the same
bound (weak compactness and lower semicontinuity, `exists_subseq_weakly_tendsto_L2`), and `G` is
identified by testing with `φ(z) ψ(x, s)`:

`∫ ∇_z wᵢʰ φ ψ = -∫ D_h^{x_i}P ∂φ ψ = ∫ P ∂φ D_{-h}^{x_i}ψ → ∫ P ∂φ ∂_{x_i}ψ = -∫ ∂_{x_i}P ∂φ ψ`

(`exists_weakLimit_poleQuotGrad`). No strong convergence of the quotients is used.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

open WeakL2Interface WeakGradientLimit WeakL2Slices

variable {d : ℕ} {Λ : ℝ} {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}
  {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- Balls with the same centre are nested. -/
theorem ball_mono' (x₀ : Vec d) {r r' : ℝ} (h : r ≤ r') : ball x₀ r ⊆ ball x₀ r' :=
  fun y (hy : euclideanNorm (y - x₀) < r) => show euclideanNorm (y - x₀) < r' by linarith

/-- `‖(eᵢ, 0)‖ ≤ 1` in `ℝ^d × ℝ`. -/
theorem norm_unitVector_prod_le (i : Fin d) : ‖((unitVector i, 0) : Vec d × ℝ)‖ ≤ 1 := by
  rw [Prod.norm_def, norm_zero]
  refine max_le ?_ zero_le_one
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  simp only [unitVector, Pi.single_apply]
  split_ifs <;> simp

/-- `|t eᵢ| = |t|`. -/
theorem euclideanNorm_smul_unitVector (t : ℝ) (i : Fin d) :
    euclideanNorm (t • unitVector i) = |t| := by
  rw [euclideanNorm_eq_euclideanSpace_norm]
  simp [unitVector, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- `x + t eᵢ ∈ B_ρ(x₀)` implies `x ∈ B_{ρ+|t|}(x₀)`. -/
theorem mem_ball_of_add_smul {x x₀ : Vec d} {ρ t : ℝ} (i : Fin d)
    (h : x + t • unitVector i ∈ ball x₀ ρ) : x ∈ ball x₀ (ρ + |t|) := by
  have h' : euclideanNorm (x + t • unitVector i - x₀) < ρ := h
  show euclideanNorm (x - x₀) < ρ + |t|
  have e : x - x₀ = (x + t • unitVector i - x₀) + (-t) • unitVector i := by
    rw [neg_smul]; abel
  rw [e]
  refine (euclideanNorm_add_le_add _ _).trans_lt ?_
  rw [euclideanNorm_smul_unitVector, abs_neg]
  linarith

/-- The cylinder `(B_ρ(x₀) × B_{ρ_z}(c)) × (t₀, T)` is measurable. -/
theorem measurableSet_xzs (x₀ c : Vec d) (ρ ρz t₀ T : ℝ) :
    MeasurableSet ((ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T) :=
  ((measurableSet_ball _ _).prod (measurableSet_ball _ _)).prod measurableSet_Ioo

/-- The cylinder `(B_ρ(x₀) × B_{ρ_z}(c)) × (t₀, T)` has finite measure. -/
theorem volume_xzs_ne_top (x₀ c : Vec d) (ρ ρz t₀ T : ℝ) :
    volume ((ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T) ≠ ⊤ := by
  rw [volume_xzs, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' _ _)
    (volume_ball_ne_top' _ _)) (by simp)

/-- A measurable field with finite `∫ |F|²` is in `L²`. -/
theorem memLp_of_lintegral_euclideanSq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → Vec d} (hF : Measurable F)
    (hB : ∫⁻ x, ENNReal.ofReal (euclideanSq (F x)) ∂μ ≠ ⊤) : MemLp F 2 μ := by
  refine MemLp.of_eval fun k => ?_
  have hk : AEStronglyMeasurable (fun x => F x k) μ :=
    ((measurable_pi_apply k).comp hF).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hk).2 ⟨hk.pow 2, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (lt_top_iff_ne_top.2 hB)
  rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sq_le_euclideanSq _ k)

/-- `∇_z wᵢʰ` is measurable on `(ℝ^d × ℝ^d) × ℝ`. -/
theorem measurable_poleQuotGrad_xzs (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d)
    (h : ℝ) :
    Measurable (fun p : (Vec d × Vec d) × ℝ => poleQuotGrad u i h p.1.1 (p.1.2, p.2)) := by
  have h1 := measurable_gradY_comp hE
    (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.1 + h • unitVector i, p.1.2)) (by fun_prop)
  have h2 := measurable_gradY_comp hE
    (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.1, p.1.2)) (by fun_prop)
  exact (h1.sub h2).const_smul (h⁻¹ : ℝ)

/-- `∇ₓP` is measurable on `(ℝ^d × ℝ^d) × ℝ`. -/
theorem measurable_gradX_xzs (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    Measurable (fun p : (Vec d × Vec d) × ℝ => gradX u p.2 p.1.1 p.1.2) :=
  measurable_gradY_comp hE (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.2, p.1.1))
    (by fun_prop)

/-- `P` is measurable on `(ℝ^d × ℝ^d) × ℝ`. -/
theorem measurable_green_xzs (hE : ∀ y, E8Column β C a y (u y) (Du y)) :
    Measurable (fun p : (Vec d × Vec d) × ℝ => green u p.2 p.1.1 p.1.2) :=
  (measurable_green' hE).comp (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.1, p.1.2))
    (by fun_prop)

/-- `|P(s, ·, ·)| ≤ C' t₀^{-d/2}` for `s ≥ t₀ > 0`. -/
theorem exists_green_le_of_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, t₀ ≤ s → ∀ x z : Vec d, |green u s x z| ≤ B := by
  obtain ⟨C', hC'0, hC'⟩ := exists_green_le hE
  refine ⟨C' * t₀ ^ (-(d : ℝ) / 2), by positivity, fun s hs x z => ?_⟩
  refine (hC' s (ht₀.trans_le hs) x z).trans (mul_le_mul_of_nonneg_left ?_ hC'0)
  exact Real.rpow_le_rpow_of_nonpos ht₀ hs (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)

/-- **The weak limit of the pole difference quotients and its identification** (Filled gap for
AKM.txt 30801-30803; coord-check-c60fix-F1, condition 1). If `∇_z wᵢʰ` is bounded by `M` in
`L²(S)`, `S = (B_ρ(x₀) × B_{ρ_z}(c)) × (t₀, T)`, for `0 < |h| ≤ δ`, then there is a measurable `G`
with `∫_S |G|² ≤ M` and, for tests `φ` in `B_{ρ_z}(c)` and `ψ` in `B_ρ(x₀) × (t₀, T)`,
`∫ Gⱼ φ(z) ψ(x, s) = -∫ ∂_{x_i}P(s, x, z) ∂ⱼφ(z) ψ(x, s)`. -/
theorem exists_weakLimit_poleQuotGrad (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i : Fin d)
    {x₀ c : Vec d} {ρ ρz δ t₀ T : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hB : ∀ h : ℝ, h ≠ 0 → |h| ≤ δ →
      ∫⁻ p in (ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T,
        ENNReal.ofReal (euclideanSq (poleQuotGrad u i h p.1.1 (p.1.2, p.2))) ≤ M) :
    ∃ G : (Vec d × Vec d) × ℝ → Vec d, Measurable G ∧
      ∫⁻ p in (ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T, ENNReal.ofReal (euclideanSq (G p)) ≤ M ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball c ρz →
      ∀ ψ : Vec d × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball x₀ ρ ×ˢ Ioo t₀ T → ∀ j : Fin d,
        ∫ p, G p j * (φ p.1.2 * ψ (p.1.1, p.2)) =
          -∫ p : (Vec d × Vec d) × ℝ, gradX u p.2 p.1.1 p.1.2 i *
            (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2)) := by
  set S : Set ((Vec d × Vec d) × ℝ) := (ball x₀ ρ ×ˢ ball c ρz) ×ˢ Ioo t₀ T with hS
  have hSm : MeasurableSet S := measurableSet_xzs x₀ c ρ ρz t₀ T
  have hSf : volume S ≠ ⊤ := volume_xzs_ne_top x₀ c ρ ρz t₀ T
  set μ : Measure ((Vec d × Vec d) × ℝ) := volume.restrict S with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hSf
  -- the sequence of steps
  set hs : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1) with hhs
  have hs0 : ∀ n, hs n ≠ 0 := fun n => (div_pos hδ (by positivity)).ne'
  have hsδ : ∀ n, |hs n| ≤ δ := fun n => by
    rw [abs_of_pos (div_pos hδ (by positivity))]
    exact div_le_self hδ.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hslim : Tendsto hs atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [hhs]
    ring
  set F : ℕ → (Vec d × Vec d) × ℝ → Vec d :=
    fun n p => poleQuotGrad u i (hs n) p.1.1 (p.1.2, p.2) with hF
  have hFm : ∀ n, Measurable (F n) := fun n => measurable_poleQuotGrad_xzs hE i (hs n)
  have hFB : ∀ n, ∫⁻ p, ENNReal.ofReal (euclideanSq (F n p)) ∂μ ≤ M := fun n =>
    hB (hs n) (hs0 n) (hsδ n)
  have hFL : ∀ n, MemLp (F n) 2 μ := fun n =>
    memLp_of_lintegral_euclideanSq (hFm n) (ne_top_of_le_ne_top hM (hFB n))
  have hFb : ∀ n, ∫ x, ‖(WithLp.toLp 2 (F n x) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂μ ≤
      max M.toReal 0 := by
    intro n
    simp only [← euclideanSq_eq_norm_sq]
    refine integral_le_of_lintegral_le (fun x => zero_le_euclideanSq _)
      (integrable_euclideanSq (hFL n)).aestronglyMeasurable ?_
    rw [ENNReal.ofReal_toReal hM]
    exact hFB n
  obtain ⟨φs, g, hφs, hgmem, hgint, hlim, -⟩ := exists_subseq_weakly_tendsto_L2
    (fun n x => (WithLp.toLp 2 (F n x) : EuclideanSpace ℝ (Fin d)))
    (fun n => memLp_toLp (hFL n)) hFb
  set G0 : (Vec d × Vec d) × ℝ → Vec d := fun x => (g x).ofLp with hG0
  have hG0mem : MemLp G0 2 μ := memLp_ofLp hgmem
  have hG0m := hG0mem.aestronglyMeasurable
  set G := hG0m.mk G0 with hGdef
  have hGG0 : G0 =ᵐ[μ] G := hG0m.ae_eq_mk
  have hGm : Measurable G := hG0m.stronglyMeasurable_mk.measurable
  refine ⟨G, hGm, ?_, ?_⟩
  · -- the bound
    have e1 : ∫⁻ p, ENNReal.ofReal (euclideanSq (G p)) ∂μ =
        ∫⁻ p, ENNReal.ofReal (euclideanSq (G0 p)) ∂μ :=
      lintegral_congr_ae (hGG0.mono fun p hp => by dsimp only; rw [hp])
    show ∫⁻ p, ENNReal.ofReal (euclideanSq (G p)) ∂μ ≤ M
    rw [e1, ← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanSq hG0mem)
      (Eventually.of_forall fun p => zero_le_euclideanSq _)]
    have e2 : ∀ x, euclideanSq (G0 x) = ‖g x‖ ^ 2 := fun x => by
      rw [hG0, euclideanSq_eq_norm_sq, WithLp.toLp_ofLp]
    simp only [e2]
    calc ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ ENNReal.ofReal (max M.toReal 0) :=
          ENNReal.ofReal_le_ofReal hgint
      _ = M := by rw [max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]
  -- the identity
  intro φ hφ hφc hφU ψ hψ hψc hψU j
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Mφ', hMφ'⟩ :=
    (WeakGradientLimit.continuous_coordinateDerivative hφ j).bounded_above_of_compact_support
    (hasCompactSupport_coordinateDerivative hφc j)
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨L, hL⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜 := ℝ))
  obtain ⟨Bt, hBt0, hBt⟩ := exists_green_le_of_le hE ht₀
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hMφ'0 : 0 ≤ Mφ' := (norm_nonneg _).trans (hMφ' 0)
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- supports
  have hφ0 : ∀ z, z ∉ ball c ρz → φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hφU h)
  have hdφ0 : ∀ z, z ∉ ball c ρz → coordinateDerivative j φ z = 0 := fun z hz =>
    coordinateDerivative_eq_zero (fun h => hz (hφU h)) j
  have hψ0 : ∀ q, q ∉ ball x₀ ρ ×ˢ Ioo t₀ T → ψ q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h => hq (hψU h)
  have hdψ0 : ∀ q, q ∉ ball x₀ ρ ×ˢ Ioo t₀ T → fderiv ℝ ψ q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h => hq (hψU (tsupport_fderiv_subset ℝ h))
  have hψs0 : ∀ x s, s ∉ Ioo t₀ T → ψ (x, s) = 0 := fun x s hs =>
    hψ0 _ fun h => hs h.2
  -- the test on `(ℝ^d × ℝ^d) × ℝ`
  set b : (Vec d × Vec d) × ℝ → ℝ := fun p => φ p.1.2 * ψ (p.1.1, p.2) with hb
  have hbc : Continuous b :=
    (hφ.continuous.comp (by fun_prop)).mul (hψ.continuous.comp (by fun_prop))
  have hbM : ∀ p, |b p| ≤ Mφ * Mψ := fun p => by
    rw [hb, abs_mul]
    exact mul_le_mul (by simpa using hMφ p.1.2) (by simpa using hMψ (p.1.1, p.2))
      (abs_nonneg _) hMφ0
  have hb0 : ∀ p ∉ S, b p = 0 := by
    intro p hp
    simp only [hS, mem_prod, not_and_or] at hp
    rcases hp with (hp | hp) | hp
    · rw [hb]; simp [hψ0 (p.1.1, p.2) fun h => hp h.1]
    · rw [hb]; simp [hφ0 p.1.2 hp]
    · rw [hb]; simp [hψs0 p.1.1 p.2 hp]
  -- (i) the weak convergence tested with `b eⱼ`
  have hΦ : MemLp (fun p => (Pi.single j (b p) : Vec d)) 2 μ := by
    refine MemLp.of_eval fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Pi.single_eq_same]
      exact MemLp.of_bound hbc.aestronglyMeasurable (Mφ * Mψ)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hbM p)
    · simp only [Pi.single_eq_of_ne hk]
      exact MemLp.zero
  have hW := hlim _ (memLp_toLp hΦ)
  simp only [inner_toLp_eq_dot, dot_single] at hW
  -- `∫ G0ⱼ b dμ = ∫ Gⱼ b`
  have hGint : ∫ p, (g p).ofLp j * b p ∂μ = ∫ p, G p j * b p := by
    calc ∫ p, (g p).ofLp j * b p ∂μ = ∫ p, G p j * b p ∂μ :=
          integral_congr_ae (hGG0.mono fun p hp => by
            show G0 p j * b p = G p j * b p
            rw [hp])
      _ = ∫ p, G p j * b p :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hb0 p hp, mul_zero]
  -- integrability of the pieces
  have hgX2 : ∫⁻ p in S, ENNReal.ofReal (gradX u p.2 p.1.1 p.1.2 i ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lt_top_iff_ne_top.1 ?_) (lintegral_mono fun p =>
      ENNReal.ofReal_le_ofReal (sq_le_euclideanSq (gradX u p.2 p.1.1 p.1.2) i))
    rw [hS, lintegral_xzs_eq_point
      (f := fun p : (Vec d × Vec d) × ℝ => ENNReal.ofReal (euclideanSq (gradX u p.2 p.1.1 p.1.2)))
      (ENNReal.measurable_ofReal.comp
        (continuous_euclideanSq.measurable.comp (measurable_gradX_xzs hE)))]
    exact lintegral_gradX_lt_top hE x₀ c ρz hρ ht₀ ht₀T
  -- the difference quotients in the pole against `∂ⱼφ ψ`
  have hdq_b : ∀ h : ℝ, h ≠ 0 → Integrable (fun p : (Vec d × Vec d) × ℝ =>
      differenceQuotient i h (fun w => green u p.2 w p.1.2) p.1.1 *
        (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2))) := by
    intro h hh
    have hP := measurable_green' hE
    have h1 : Measurable (fun p : (Vec d × Vec d) × ℝ =>
        green u p.2 (p.1.1 + h • unitVector i) p.1.2) :=
      hP.comp (f := fun p : (Vec d × Vec d) × ℝ => (p.2, p.1.1 + h • unitVector i, p.1.2))
        (by fun_prop)
    have hm : Measurable (fun p : (Vec d × Vec d) × ℝ =>
        differenceQuotient i h (fun w => green u p.2 w p.1.2) p.1.1 *
          (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2))) := by
      refine ((h1.sub (measurable_green_xzs hE)).div_const h).mul ?_
      exact ((WeakGradientLimit.continuous_coordinateDerivative hφ j).measurable.comp
        (by fun_prop)).mul
        (hψ.continuous.measurable.comp (by fun_prop))
    refine integrable_of_abs_le_on hm.aestronglyMeasurable hSm hSf
      (M := 2 * Bt / |h| * (Mφ' * Mψ)) (fun p hp => ?_) (fun p hp => ?_)
    · have hts : t₀ ≤ p.2 := hp.2.1.le
      rw [abs_mul, abs_mul, differenceQuotient, abs_div]
      have e1 := hBt p.2 hts (p.1.1 + h • unitVector i) p.1.2
      have e2 := hBt p.2 hts p.1.1 p.1.2
      have hnum : |green u p.2 (p.1.1 + h • unitVector i) p.1.2 - green u p.2 p.1.1 p.1.2| ≤
          2 * Bt := (abs_sub _ _).trans (by linarith)
      have hq := div_le_div_of_nonneg_right hnum (abs_nonneg h)
      have h3 : |coordinateDerivative j φ p.1.2| ≤ Mφ' := by simpa using hMφ' p.1.2
      have h4 : |ψ (p.1.1, p.2)| ≤ Mψ := by simpa using hMψ (p.1.1, p.2)
      exact mul_le_mul hq (mul_le_mul h3 h4 (abs_nonneg _) hMφ'0) (by positivity)
        (by positivity)
    · simp only [hS, mem_prod, not_and_or] at hp
      rcases hp with (hp | hp) | hp
      · simp [hψ0 (p.1.1, p.2) fun h' => hp h'.1]
      · simp [hdφ0 p.1.2 hp]
      · simp [hψs0 p.1.1 p.2 hp]
  -- the products `P ∂ⱼφ D_hψ`
  set K : Set ((Vec d × Vec d) × ℝ) := (ball x₀ (ρ + δ) ×ˢ ball c ρz) ×ˢ Ioo t₀ T with hK
  have hKm := measurableSet_xzs x₀ c (ρ + δ) ρz t₀ T
  have hKf := volume_xzs_ne_top x₀ c (ρ + δ) ρz t₀ T
  have hdqψ0 : ∀ h : ℝ, |h| ≤ δ → ∀ p ∉ K, green u p.2 p.1.1 p.1.2 *
      (coordinateDerivative j φ p.1.2 * differenceQuotient i h (fun w => ψ (w, p.2)) p.1.1) =
        0 := by
    intro h hh p hp
    simp only [hK, mem_prod, not_and_or] at hp
    rcases hp with (hp | hp) | hp
    · have h1 : ψ (p.1.1, p.2) = 0 :=
        hψ0 _ fun h' => hp (ball_mono' x₀ (by linarith) h'.1)
      have h2 : ψ (p.1.1 + h • unitVector i, p.2) = 0 :=
        hψ0 _ fun h' => hp (ball_mono' x₀ (by linarith) (mem_ball_of_add_smul i h'.1))
      simp [differenceQuotient, h1, h2]
    · simp [hdφ0 p.1.2 hp]
    · simp [differenceQuotient, hψs0 _ _ hp]
  have hdqψ_le : ∀ h : ℝ, ∀ p ∈ K, |green u p.2 p.1.1 p.1.2 *
      (coordinateDerivative j φ p.1.2 * differenceQuotient i h (fun w => ψ (w, p.2)) p.1.1)| ≤
        Bt * (Mφ' * L) := by
    intro h p hp
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hBt p.2 hp.2.1.le _ _)
      (mul_le_mul (by simpa using hMφ' p.1.2) (abs_differenceQuotient_le hψ hL i h p.1.1 p.2)
        (abs_nonneg _) hMφ'0) (by positivity) hBt0
  have hdqψ_m : ∀ h : ℝ, Measurable (fun p : (Vec d × Vec d) × ℝ =>
      green u p.2 p.1.1 p.1.2 *
        (coordinateDerivative j φ p.1.2 * differenceQuotient i h (fun w => ψ (w, p.2)) p.1.1)) := by
    intro h
    refine (measurable_green_xzs hE).mul
      (((WeakGradientLimit.continuous_coordinateDerivative hφ j).measurable.comp
        (by fun_prop)).mul ?_)
    unfold differenceQuotient
    exact ((hψ.continuous.measurable.comp (by fun_prop)).sub
      (hψ.continuous.measurable.comp (by fun_prop))).div_const h
  have Ic : ∀ h : ℝ, |h| ≤ δ → Integrable (fun p : (Vec d × Vec d) × ℝ =>
      green u p.2 p.1.1 p.1.2 *
        (coordinateDerivative j φ p.1.2 * differenceQuotient i h (fun w => ψ (w, p.2)) p.1.1)) :=
    fun h hh => integrable_of_abs_le_on (hdqψ_m h).aestronglyMeasurable hKm hKf (hdqψ_le h)
      (hdqψ0 h hh)
  -- (ii) the chain of identities for one step `h`
  have hchain : ∀ h : ℝ, h ≠ 0 → |h| ≤ δ →
      ∫ p, poleQuotGrad u i h p.1.1 (p.1.2, p.2) j * b p ∂μ =
        ∫ p : (Vec d × Vec d) × ℝ, green u p.2 p.1.1 p.1.2 * (coordinateDerivative j φ p.1.2 *
          differenceQuotient i (-h) (fun w => ψ (w, p.2)) p.1.1) := by
    intro h hh hhδ
    have hFm' := measurable_poleQuotGrad_xzs hE i h
    have Ia : Integrable (fun p : (Vec d × Vec d) × ℝ =>
        poleQuotGrad u i h p.1.1 (p.1.2, p.2) j * b p) := by
      refine integrable_mul_of_lintegral_sq hSf
        ((measurable_pi_apply j).comp hFm').aestronglyMeasurable ?_ hbc.aestronglyMeasurable
        hbM hb0
      exact ne_top_of_le_ne_top (ne_top_of_le_ne_top hM (hB h hh hhδ))
        (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (sq_le_euclideanSq _ j))
    have step1 : ∀ x s, ∫ z, poleQuotGrad u i h x (z, s) j * (φ z * ψ (x, s)) =
        -∫ z, differenceQuotient i h (fun w => green u s w z) x *
          (coordinateDerivative j φ z * ψ (x, s)) := by
      intro x s
      by_cases hs' : 0 < s
      · exact integral_poleQuotGrad_mul hE i h x hs' j hφ hφc _
      · have h0 : ψ (x, s) = 0 := hψs0 x s fun h' => hs' (ht₀.trans h'.1)
        simp [h0]
    have step2 : ∀ z s, ∫ x, differenceQuotient i h (fun w => green u s w z) x *
        (coordinateDerivative j φ z * ψ (x, s)) =
          -∫ x, green u s x z * (coordinateDerivative j φ z *
            differenceQuotient i (-h) (fun w => ψ (w, s)) x) := fun z s =>
      integral_differenceQuotient_green_mul hE i h z s hψ.continuous hψc _
    calc ∫ p, poleQuotGrad u i h p.1.1 (p.1.2, p.2) j * b p ∂μ
        = ∫ p, poleQuotGrad u i h p.1.1 (p.1.2, p.2) j * b p :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hb0 p hp, mul_zero]
      _ = ∫ x, ∫ s, ∫ z, poleQuotGrad u i h x (z, s) j * (φ z * ψ (x, s)) :=
          integral_xzs_eq_pole Ia
      _ = -∫ x, ∫ s, ∫ z, differenceQuotient i h (fun w => green u s w z) x *
            (coordinateDerivative j φ z * ψ (x, s)) := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← integral_neg]
          exact integral_congr_ae (Eventually.of_forall fun s => step1 x s)
      _ = -∫ p : (Vec d × Vec d) × ℝ, differenceQuotient i h (fun w => green u p.2 w p.1.2)
            p.1.1 * (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2)) :=
          congrArg (fun r => -r) (integral_xzs_eq_pole (hdq_b h hh)).symm
      _ = -∫ z, ∫ s, ∫ x, differenceQuotient i h (fun w => green u s w z) x *
            (coordinateDerivative j φ z * ψ (x, s)) :=
          congrArg (fun r => -r) (integral_xzs_eq_point (hdq_b h hh))
      _ = ∫ z, ∫ s, ∫ x, green u s x z * (coordinateDerivative j φ z *
            differenceQuotient i (-h) (fun w => ψ (w, s)) x) := by
          rw [neg_eq_iff_eq_neg, ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [← integral_neg]
          exact integral_congr_ae (Eventually.of_forall fun s => step2 z s)
      _ = _ := (integral_xzs_eq_point (Ic (-h) (by rw [abs_neg]; exact hhδ))).symm
  -- (iii) the limit `h → 0`
  have hlimD : Tendsto (fun n => ∫ p : (Vec d × Vec d) × ℝ, green u p.2 p.1.1 p.1.2 *
      (coordinateDerivative j φ p.1.2 *
      differenceQuotient i (-hs (φs n)) (fun w => ψ (w, p.2)) p.1.1)) atTop
      (𝓝 (∫ p : (Vec d × Vec d) × ℝ, green u p.2 p.1.1 p.1.2 * (coordinateDerivative j φ p.1.2 *
        fderiv ℝ ψ (p.1.1, p.2) (unitVector i, 0)))) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => Bt * (Mφ' * L))
      (fun n => (hdqψ_m _).aestronglyMeasurable)
      ((integrableOn_const hKf).integrable_indicator hKm)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · by_cases hp : p ∈ K
      · rw [indicator_of_mem hp, Real.norm_eq_abs]
        exact hdqψ_le _ p hp
      · rw [indicator_of_notMem hp, hdqψ0 _ (by rw [abs_neg]; exact hsδ _) p hp, norm_zero]
    · have hn : Tendsto (fun n => -hs (φs n)) atTop (𝓝 0) := by
        have h := (hslim.comp hφs.tendsto_atTop).neg
        simpa using h
      have ht := tendsto_differenceQuotient hψ i (h := fun n => -hs (φs n))
        (fun n => neg_ne_zero.2 (hs0 _)) hn p.1.1 p.2
      exact (ht.const_mul _).const_mul _
  -- (iv) the weak derivative of `P(s, ·, z)` in the pole
  have Id : Integrable (fun p : (Vec d × Vec d) × ℝ => green u p.2 p.1.1 p.1.2 *
      (coordinateDerivative j φ p.1.2 * fderiv ℝ ψ (p.1.1, p.2) (unitVector i, 0))) := by
    have hcont : Continuous (fun q : Vec d × ℝ => fderiv ℝ ψ q (unitVector i, 0)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine integrable_of_abs_le_on ?_ hSm hSf (M := Bt * (Mφ' * L)) (fun p hp => ?_)
      (fun p hp => ?_)
    · exact ((measurable_green_xzs hE).mul
        (((WeakGradientLimit.continuous_coordinateDerivative hφ j).measurable.comp
          (by fun_prop)).mul
          (hcont.measurable.comp (by fun_prop)))).aestronglyMeasurable
    · rw [abs_mul, abs_mul]
      have hD : |fderiv ℝ ψ (p.1.1, p.2) (unitVector i, 0)| ≤ L := by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ ψ (p.1.1, p.2)).le_opNorm _).trans ?_
        calc _ ≤ L * 1 := mul_le_mul (hL _) (norm_unitVector_prod_le i) (norm_nonneg _) hL0
          _ = L := mul_one L
      exact mul_le_mul (hBt p.2 hp.2.1.le _ _)
        (mul_le_mul (by simpa using hMφ' p.1.2) hD (abs_nonneg _) hMφ'0) (by positivity) hBt0
    · simp only [hS, mem_prod, not_and_or] at hp
      rcases hp with (hp | hp) | hp
      · simp [hdψ0 (p.1.1, p.2) fun h' => hp h'.1]
      · simp [hdφ0 p.1.2 hp]
      · simp [hdψ0 (p.1.1, p.2) fun h' => hp h'.2]
  have Ie : Integrable (fun p : (Vec d × Vec d) × ℝ => gradX u p.2 p.1.1 p.1.2 i *
      (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2))) := by
    refine integrable_mul_of_lintegral_sq hSf
      ((measurable_pi_apply i).comp (measurable_gradX_xzs hE)).aestronglyMeasurable hgX2
      (((WeakGradientLimit.continuous_coordinateDerivative hφ j).comp (by fun_prop : Continuous
        (fun p : (Vec d × Vec d) × ℝ => p.1.2))).mul
        (hψ.continuous.comp (by fun_prop))).aestronglyMeasurable (M := Mφ' * Mψ)
      (fun p => ?_) (fun p hp => ?_)
    · rw [abs_mul]
      exact mul_le_mul (by simpa using hMφ' p.1.2) (by simpa using hMψ (p.1.1, p.2))
        (abs_nonneg _) hMφ'0
    · simp only [hS, mem_prod, not_and_or] at hp
      rcases hp with (hp | hp) | hp
      · simp [hψ0 (p.1.1, p.2) fun h' => hp h'.1]
      · simp [hdφ0 p.1.2 hp]
      · simp [hψs0 p.1.1 p.2 hp]
  have hiv : ∫ p : (Vec d × Vec d) × ℝ, green u p.2 p.1.1 p.1.2 * (coordinateDerivative j φ p.1.2 *
      fderiv ℝ ψ (p.1.1, p.2) (unitVector i, 0)) =
        -∫ p : (Vec d × Vec d) × ℝ, gradX u p.2 p.1.1 p.1.2 i *
          (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2)) := by
    calc _ = ∫ z, ∫ s, ∫ x, green u s x z * (coordinateDerivative j φ z *
          fderiv ℝ ψ (x, s) (unitVector i, 0)) := integral_xzs_eq_point Id
      _ = -∫ z, ∫ s, ∫ x, gradX u s x z i * (coordinateDerivative j φ z * ψ (x, s)) := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs' : 0 < s
          · exact integral_green_mul_deriv hE i z hs' hψ hψc _
          · have h1 : ∀ x, fderiv ℝ ψ (x, s) = 0 := fun x =>
              hdψ0 _ fun h' => hs' (ht₀.trans h'.2.1)
            have h2 : ∀ x, ψ (x, s) = 0 := fun x => hψs0 x s fun h' => hs' (ht₀.trans h'.1)
            simp [h1, h2]
      _ = _ := congrArg (fun r => -r) (integral_xzs_eq_point Ie).symm
  -- conclusion
  have hA : Tendsto (fun n => ∫ p, F (φs n) p j * b p ∂μ) atTop
      (𝓝 (-∫ p : (Vec d × Vec d) × ℝ, gradX u p.2 p.1.1 p.1.2 i *
        (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2)))) := by
    rw [← hiv]
    exact hlimD.congr fun n => (hchain _ (hs0 _) (hsδ _)).symm
  have key : ∫ p, G p j * b p = -∫ p : (Vec d × Vec d) × ℝ, gradX u p.2 p.1.1 p.1.2 i *
      (coordinateDerivative j φ p.1.2 * ψ (p.1.1, p.2)) := by
    rw [← hGint]
    exact tendsto_nhds_unique hW hA
  exact key

end PropositionE1

end QSH
