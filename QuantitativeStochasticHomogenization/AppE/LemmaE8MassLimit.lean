import QuantitativeStochasticHomogenization.AppE.LemmaE8Mass

/-!
# Appendix E: Lemma E.8, Step 4 — the mass (E.29) of the limit

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, AKM.txt 30716-30729 (see AppE/LemmaE8Mass.lean).

* `limit_mass_cutoff`: the bound `|1 − ∫ ζ_R² u(t)| ⩽ massBound(t)/R` of `uDelta_mass_le` passes to
  the locally uniform limit `u` of the representatives of `u_δ`: for almost every `t` (the slices
  of `u_δ` and of its representative agree), by dominated convergence on `supp ζ_R`, then for every
  `t > 0` by continuity in `t`.
* `limit_mass`: (E.29) `∫ u(t, ·) = 1` for every `t > 0` (`R → ∞`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- An almost-everywhere equality on `B × S` holds on almost every time slice. -/
theorem ae_slices_of_ae {f g : Vec d × ℝ → ℝ} {B : Set (Vec d)} {S : Set ℝ}
    (h : f =ᵐ[volume.restrict (B ×ˢ S)] g) :
    ∀ᵐ t ∂(volume.restrict S), ∀ᵐ x ∂(volume.restrict B), f (x, t) = g (x, t) := by
  have hμ : volume.restrict (B ×ˢ S) = (volume.restrict B).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hμ] at h
  have h' := (Measure.measurePreserving_swap (μ := volume.restrict S)
    (ν := volume.restrict B)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- A function continuous on `ℝ^d × (0, ∞)` gives, against a continuous compactly supported `φ`,
a slice integral `t ↦ ∫ φ u(·, t)` continuous on `(0, ∞)`. -/
theorem continuousOn_slice_integral {u : Vec d × ℝ → ℝ} (hcont : ContinuousOn u (univ ×ˢ Ioi 0))
    {φ : Vec d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, φ x * u (x, t)) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀' : (0 : ℝ) < t₀ := ht₀
  set c : ℝ → ℝ := fun s => max s (t₀ / 2)
  have hc : Continuous c := continuous_id.max continuous_const
  have hcpos : ∀ s, 0 < c s := fun s => lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hũ : Continuous fun p : ℝ × Vec d => φ p.2 * u (p.2, c p.1) := by
    refine (hφ.comp continuous_snd).mul ?_
    refine hcont.comp_continuous (continuous_snd.prodMk (hc.comp continuous_fst)) fun p => ?_
    exact ⟨mem_univ _, hcpos p.1⟩
  have hK : IsCompact (tsupport φ) := hφc
  have hI := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Vec d)))
    (f := fun s x => φ x * u (x, c s)) hũ hK
  have heq : ∀ s, ∫ x, φ x * u (x, c s) = ∫ x in tsupport φ, φ x * u (x, c s) := fun s =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]).symm
  have hev : (fun s => ∫ x in tsupport φ, φ x * u (x, c s)) =ᶠ[𝓝 t₀]
      fun t => ∫ x, φ x * u (x, t) := by
    filter_upwards [lt_mem_nhds (show t₀ / 2 < t₀ by linarith)] with s hs
    rw [← heq]
    simp only [c, max_eq_left hs.le]
  refine (ContinuousAt.congr ?_ hev).continuousWithinAt
  exact hI.continuousAt

/-- **A continuous inequality holding almost everywhere on `(0, ∞)` holds everywhere there.** -/
theorem forall_of_ae_Ioi {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    (h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), φ t ≤ 0) {t₀ : ℝ} (ht₀ : 0 < t₀) : φ t₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < t ∧ 0 < φ t :=
    (lt_mem_nhds ht₀).and ((hφ.continuousAt (Ioi_mem_nhds ht₀)).eventually (lt_mem_nhds hpos))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h' := (ae_restrict_iff' measurableSet_Ioi).1 h
  have hnull : volume (Ioo (t₀ - ε) (t₀ + ε)) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.1 h')
    have hd : dist t t₀ < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    obtain ⟨h1, h2⟩ := hball hd
    simp only [mem_ofPred_eq, not_imp, not_le]
    exact ⟨h1, h2⟩
  rw [Real.volume_Ioo] at hnull
  have : 0 < (t₀ + ε) - (t₀ - ε) := by linarith
  exact absurd hnull (ENNReal.ofReal_pos.2 this).ne'

open MaximumPrinciple in
/-- **The mass bound passes to the limit** `δ → 0`: for the locally uniform limit `u` of the
representatives of `u_δ`, `|1 − ∫ ζ_R² u(t)| ⩽ massBound(t)/R` for every `t > 0` and `R ⩾ 1`. -/
theorem limit_mass_cutoff {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C : ℝ} (hα : 0 < α) (hC0 : 0 ≤ C)
    (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k) (hlim : Tendsto δs atTop (𝓝 0))
    (hδ2 : ∀ k, δs k ≤ 1 / 2) (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (u : Vec d × ℝ → ℝ)
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    (hcont : ContinuousOn u (univ ×ˢ Ioi 0)) {R : ℝ} (hR1 : 1 ≤ R) {t : ℝ} (ht : 0 < t) :
    |1 - ∫ x, layerCutoff R (R / 4) x ^ 2 * u (x, t)| ≤ massBound d Λ α C t / R := by
  have hR0 : 0 < R := by linarith
  have hh : 0 < R / 4 := by positivity
  have h4 : 4 * (R / 4) ≤ R := by linarith
  set ζ : Vec d → ℝ := layerCutoff R (R / 4) with hζdef
  have hζc : Continuous ζ := (layerCutoff_contDiff hh h4).continuous
  have hζ2c : Continuous fun x => ζ x ^ 2 := hζc.pow 2
  have hζcs : HasCompactSupport ζ := layerCutoff_hasCompactSupport hh h4
  have hζ2cs : HasCompactSupport fun x => ζ x ^ 2 :=
    hζcs.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  set K := tsupport ζ with hKdef
  have hK : IsCompact K := hζcs
  have hKR : K ⊆ ball (0 : Vec d) R := tsupport_layerCutoff_subset hh h4
  have hE3 : propositionE3_balls_statement d Λ := ⟨γ₃, hγ₃, CE, hC⟩
  -- the bound at almost every time
  have hslices : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k, ∀ᵐ x ∂(volume.restrict
      (ball (0 : Vec d) (1 / δs k))), HolderRep.holderRep (us k).toFun (x, s) = (us k).toFun (x, s) := by
    refine ae_all_iff.2 fun k => ?_
    obtain ⟨hsol, hH01, hinit, -⟩ := hU k
    exact ae_slices_of_ae (uDelta_continuous (hδs k) hE3 (by linarith [hδ2 k]) a hsol hH01 hinit).2
  have hmain : ∀ s, 0 < s → (∀ k, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δs k))),
      HolderRep.holderRep (us k).toFun (x, s) = (us k).toFun (x, s)) →
      |1 - ∫ x, ζ x ^ 2 * u (x, s)| ≤ massBound d Λ α C s / R := by
    intro s hs hsl
    have hev : ∀ᶠ k in atTop, R < 1 / δs k := by
      filter_upwards [hlim.eventually (Iio_mem_nhds (one_div_pos.2 hR0))] with k hk
      exact (lt_one_div hR0 (hδs k)).2 hk
    have hKk : ∀ k, R < 1 / δs k → K ⊆ ball (0 : Vec d) (1 / δs k) := fun k hk =>
      hKR.trans fun x hx => by
        have hx' : euclideanNorm (x - 0) < R := hx
        show euclideanNorm (x - 0) < 1 / δs k
        linarith
    -- the integral of the representative
    have hrep : ∀ k, R < 1 / δs k →
        |1 - ∫ x in K, ζ x ^ 2 * HolderRep.holderRep (us k).toFun (x, s)| ≤
          massBound d Λ α C s / R := by
      intro k hk
      have hb := uDelta_mass_le hΛ hα hC0 (hδs k) (hδ2 k) a (hU k) hR1 hk.le hs
      have hζ2U : tsupport (fun x => ζ x ^ 2) ⊆ ball (0 : Vec d) (1 / δs k) :=
        (tsupport_comp_subset (g := fun y : ℝ => y ^ 2) (by simp) ζ).trans (hKk k hk)
      rw [setIntegral_tsupport_eq (isOpen_ball_zero _) (hKk k hk), ← hKdef] at hb
      have hcongr : ∫ x in K, ζ x ^ 2 * (us k).toFun (x, s) =
          ∫ x in K, ζ x ^ 2 * HolderRep.holderRep (us k).toFun (x, s) := by
        refine setIntegral_congr_ae hK.measurableSet ?_
        have h1 := (ae_restrict_iff' hK.measurableSet).1
          (ae_restrict_of_ae_restrict_of_subset (hKk k hk) (hsl k))
        filter_upwards [h1] with x hx hxK
        rw [hx hxK]
      rwa [hcongr] at hb
    have hKs : K ×ˢ {s} ⊆ univ ×ˢ Ioi (0 : ℝ) := prod_mono (subset_univ _)
      (singleton_subset_iff.2 hs)
    have hKsc : IsCompact (K ×ˢ {s}) := hK.prod isCompact_singleton
    have hus : ContinuousOn (fun x => u (x, s)) K :=
      (hcont.comp_continuous (continuous_id.prodMk continuous_const)
        fun x => ⟨mem_univ _, hs⟩).continuousOn
    have hlimK : Tendsto (fun k => ∫ x in K, ζ x ^ 2 * HolderRep.holderRep (us k).toFun (x, s))
        atTop (𝓝 (∫ x in K, ζ x ^ 2 * u (x, s))) := by
      have hunif := hconv _ hKs hKsc
      have hζ1 : ∀ x, ζ x ^ 2 ≤ 1 := fun x => by
        have h0 : 0 ≤ ζ x := PDE.canonicalBallCutoff_nonneg _ _ _ _
        have h1 : ζ x ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
        nlinarith
      refine tendsto_integral_filter_of_dominated_convergence (fun x => |u (x, s)| + 1) ?_ ?_
        ?_ ?_
      · filter_upwards [hev] with k hk
        obtain ⟨hsol, hH01, hinit, -⟩ := hU k
        have hcr := (uDelta_continuous (hδs k) hE3 (by linarith [hδ2 k]) a hsol hH01 hinit).1
        have : ContinuousOn (fun x => HolderRep.holderRep (us k).toFun (x, s)) K :=
          hcr.comp (continuous_id.prodMk continuous_const).continuousOn
            fun x hx => ⟨hKk k hk hx, hs⟩
        exact (hζ2c.continuousOn.mul this).aestronglyMeasurable hK.measurableSet
      · have hu1 := Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos
        filter_upwards [hu1] with k hk
        refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
        have hd := hk (x, s) ⟨hx, rfl⟩
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have : |HolderRep.holderRep (us k).toFun (x, s)| ≤ |u (x, s)| + 1 := by
          have := abs_sub_abs_le_abs_sub (HolderRep.holderRep (us k).toFun (x, s)) (u (x, s))
          rw [abs_sub_comm] at hd
          linarith
        calc ζ x ^ 2 * |HolderRep.holderRep (us k).toFun (x, s)| ≤ 1 * (|u (x, s)| + 1) :=
              mul_le_mul (hζ1 x) this (abs_nonneg _) zero_le_one
          _ = |u (x, s)| + 1 := one_mul _
      · exact ((continuous_abs.comp_continuousOn hus).add continuousOn_const).integrableOn_compact hK
      · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
        exact (hunif.tendsto_at (show (x, s) ∈ K ×ˢ {s} from ⟨hx, rfl⟩)).const_mul (ζ x ^ 2)
    have hwhole : ∫ x, ζ x ^ 2 * u (x, s) = ∫ x in K, ζ x ^ 2 * u (x, s) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx]; ring).symm
    rw [hwhole]
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hlimK)) ?_
    filter_upwards [hev] with k hk
    exact hrep k hk
  -- every time, by continuity
  have hφ : ContinuousOn (fun s => |1 - ∫ x, ζ x ^ 2 * u (x, s)| - massBound d Λ α C s / R)
      (Ioi 0) :=
    ((continuousOn_const.sub (continuousOn_slice_integral hcont hζ2c hζ2cs)).abs).sub
      ((continuous_massBound Λ α C).continuousOn.div_const R)
  have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      |1 - ∫ x, ζ x ^ 2 * u (x, s)| - massBound d Λ α C s / R ≤ 0 := by
    filter_upwards [hslices, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    linarith [hmain s hs0 hs]
  linarith [forall_of_ae_Ioi hφ hae ht]

open MaximumPrinciple in
/-- **(E.29) for the limit** (AKM.txt 30716-30729): `∫ u(t, x) dx = 1` for every `t > 0`.
Filled gap: the book's interchange of the limit `δ → 0` with the test at `R = 1/δ`; here `R` is
fixed while `δ → 0` (`limit_mass_cutoff`), then `R → ∞`, and the flux is bounded by (E.35). -/
theorem limit_mass {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C : ℝ} (hα : 0 < α) (hC0 : 0 ≤ C)
    (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k) (hlim : Tendsto δs atTop (𝓝 0))
    (hδ2 : ∀ k, δs k ≤ 1 / 2) (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (u : Vec d × ℝ → ℝ)
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    (hcont : ContinuousOn u (univ ×ˢ Ioi 0)) (hnn : ∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z)
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 := by
  set ζ : ℕ → Vec d → ℝ := fun n => layerCutoff ((n : ℝ) + 1) (((n : ℝ) + 1) / 4) with hζdef
  have hn0 : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1) / 4 := fun n => by positivity
  have hn4 : ∀ n : ℕ, 4 * (((n : ℝ) + 1) / 4) ≤ (n : ℝ) + 1 := fun n => by linarith
  have hus : Continuous fun x => u (x, t) :=
    hcont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, ht⟩
  have hut : ∀ x, 0 ≤ u (x, t) := fun x => hnn (x, t) ht
  have hζ1 : ∀ n x, ζ n x ^ 2 ≤ 1 := fun n x => by
    have h0 : 0 ≤ ζ n x := PDE.canonicalBallCutoff_nonneg _ _ _ _
    have h1 : ζ n x ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
    nlinarith
  set I : ℕ → ℝ := fun n => ∫ x, ζ n x ^ 2 * u (x, t) with hIdef
  have hint : ∀ n, ∫⁻ x, ENNReal.ofReal (ζ n x ^ 2 * u (x, t)) = ENNReal.ofReal (I n) := by
    intro n
    have hc : Continuous fun x => ζ n x ^ 2 * u (x, t) :=
      ((layerCutoff_contDiff (hn0 n) (hn4 n)).continuous.pow 2).mul hus
    have hcs : HasCompactSupport fun x => ζ n x ^ 2 * u (x, t) :=
      ((layerCutoff_hasCompactSupport (hn0 n) (hn4 n)).comp_left
        (g := fun y : ℝ => y ^ 2) (by simp)).mul_right
    exact (ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hut x))).symm
  have hb : ∀ n : ℕ, |I n - 1| ≤ massBound d Λ α C t / ((n : ℝ) + 1) := fun n => by
    rw [abs_sub_comm]
    exact limit_mass_cutoff hΛ hγ₃ hC hα hC0 δs hδs hlim hδ2 a us hU u hconv hcont
      (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) ht
  have hI : Tendsto I atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => massBound d Λ α C t / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hb n) h0
  have hIe : Tendsto (fun n => ENNReal.ofReal (I n)) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal hI
  apply le_antisymm
  · -- Fatou
    have hpt : ∀ x, liminf (fun n => ENNReal.ofReal (ζ n x ^ 2 * u (x, t))) atTop =
        ENNReal.ofReal |u (x, t)| := by
      intro x
      refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * euclideanNorm x)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : euclideanSq x < ((n : ℝ) + 1 - 2 * (((n : ℝ) + 1) / 4)) ^ 2 := by
        have hsq : euclideanSq x = euclideanNorm x ^ 2 :=
          (Real.sq_sqrt (euclideanSq_nonneg_mp x)).symm
        have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
        rw [hsq]
        have : euclideanNorm x < (n : ℝ) + 1 - 2 * (((n : ℝ) + 1) / 4) := by linarith
        exact pow_lt_pow_left₀ this hx0 two_ne_zero
      rw [abs_of_nonneg (hut x)]
      simp only [hζdef, layerCutoff_eq_one (hn0 n) (hn4 n) hx, one_pow, one_mul]
    calc ∫⁻ x, ENNReal.ofReal |u (x, t)|
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (ζ n x ^ 2 * u (x, t))) atTop := by
          simp_rw [hpt]
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (ζ n x ^ 2 * u (x, t))) atTop :=
          lintegral_liminf_le' fun n => by
            have hc : Continuous fun x => ζ n x ^ 2 * u (x, t) :=
              ((layerCutoff_contDiff (hn0 n) (hn4 n)).continuous.pow 2).mul hus
            exact hc.measurable.ennreal_ofReal.aemeasurable
      _ = 1 := by simp_rw [hint]; exact hIe.liminf_eq
  · refine le_of_tendsto hIe (Eventually.of_forall fun n => ?_)
    rw [← hint n]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (hut x)]
    calc ζ n x ^ 2 * u (x, t) ≤ 1 * u (x, t) := mul_le_mul_of_nonneg_right (hζ1 n x) (hut x)
      _ = u (x, t) := one_mul _

end E8

end QSH
