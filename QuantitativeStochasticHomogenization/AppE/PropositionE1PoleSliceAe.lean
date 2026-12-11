import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleLimit

/-!
# Proposition E.1, (E.9): from the identity on `(ℝ^d × ℝ) × ℝ^d` to the slices

Filled gap for AKM.txt 30801-30803 (coord-check-c60fix-F1, condition 1, "a countable family of
test functions in `z`, multiplied by test functions in `(x, s)`"). If
`∫ f ∂ⱼφ(z) ψ(q) = -∫ Gⱼ φ(z) ψ(q)` on `(ℝ^d × ℝ) × ℝ^d` for all tests `φ` in `z` (support in
a closed ball `K`) and `ψ` in `q = (x, s) ∈ U`, then for almost every `q ∈ U`, `G(q, ·)` is the
weak gradient of `f(q, ·)` in the open ball (`ae_hasWeakGradient_of_forall_test`):

* for one `φ`, the identity holds for a.e. `q` (the fundamental lemma in `q`,
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`);
* a countable family `D` of tests, dense in the `C¹` topology on `K` (`jetsIn`), gives one null
  set; the identity extends from `D` to every test by dominated convergence
  (`setIntegral_identity_of_dense`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace PropositionE1

open WeakL2Interface WeakGradientLimit WeakL2Slices

variable {d : ℕ}

/-- The `C¹` jet `(φ, ∇φ)` of a smooth function. -/
def jet (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : C(Vec d, ℝ × Vec d) :=
  ⟨fun x => (φ x, fun i => coordinateDerivative i φ x),
    hφ.continuous.prodMk (continuous_pi fun i =>
      WeakGradientLimit.continuous_coordinateDerivative hφ i)⟩

/-- The jets of the smooth functions with support in `K`. -/
def jetsIn (K : Set (Vec d)) : Set C(Vec d, ℝ × Vec d) :=
  {J | ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ K ∧
    ∀ x, J x = (φ x, fun i => coordinateDerivative i φ x)}

/-- **The identity extends from a dense family of jets** (deterministic): on a compact `K`, if
`∫_K f ∂ⱼφ = -∫_K g φ` for the jets of a family dense in `jetsIn K`, it holds for every smooth `φ`
with support in `K`. -/
theorem setIntegral_identity_of_dense {K : Set (Vec d)} (hK : IsCompact K)
    {D : Set (jetsIn K)} (hDd : Dense D) {f g : Vec d → ℝ} (hf : IntegrableOn f K)
    (hg : IntegrableOn g K) (j : Fin d)
    (h : ∀ J ∈ D, ∫ x in K, f x * ((J : C(Vec d, ℝ × Vec d)) x).2 j =
      -∫ x in K, g x * ((J : C(Vec d, ℝ × Vec d)) x).1)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφK : tsupport φ ⊆ K) :
    ∫ x in K, f x * coordinateDerivative j φ x = -∫ x in K, g x * φ x := by
  let J₀ : jetsIn K := ⟨jet φ hφ, φ, hφ, hφK, fun x => rfl⟩
  have hcl : J₀ ∈ closure D := hDd.closure_eq ▸ mem_univ _
  obtain ⟨Js, hJsD, hJs⟩ := mem_closure_iff_seq_limit.1 hcl
  have hJsC : Tendsto (fun n => ((Js n : jetsIn K) : C(Vec d, ℝ × Vec d))) atTop
      (𝓝 (jet φ hφ)) := (continuous_subtype_val.tendsto J₀).comp hJs
  have hpt : ∀ x, Tendsto (fun n => ((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x) atTop
      (𝓝 (jet φ hφ x)) := fun x => ((continuous_eval_const x).tendsto _).comp hJsC
  have hpt0 : ∀ x, Tendsto (fun n => (((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x).1) atTop
      (𝓝 (φ x)) := fun x => ((continuous_fst.tendsto _).comp (hpt x))
  have hpt1 : ∀ x, Tendsto (fun n => (((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x).2 j) atTop
      (𝓝 (coordinateDerivative j φ x)) := fun x =>
    ((continuous_apply j).tendsto _).comp ((continuous_snd.tendsto _).comp (hpt x))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (jet φ hφ).continuous.continuousOn
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hJsC) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hbd : ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x‖ ≤ M + 1 := by
    filter_upwards [hunif 1 one_pos] with n hn x hx
    have hn' := hn x hx
    rw [dist_comm, dist_eq_norm] at hn'
    calc _ = ‖(((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x - jet φ hφ x) + jet φ hφ x‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add hn'.le (hM x hx)
      _ = M + 1 := add_comm _ _
  have hlim1 : Tendsto (fun n => ∫ x in K, f x *
      (((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x).2 j) atTop
      (𝓝 (∫ x in K, f x * coordinateDerivative j φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (M + 1) * ‖f x‖) ?_ ?_
      (hf.norm.const_mul _) (Eventually.of_forall fun x => (hpt1 x).const_mul _)
    · refine Eventually.of_forall fun n => hf.aestronglyMeasurable.mul ?_
      exact (((continuous_apply j).comp (continuous_snd.comp
        ((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)).continuous))).aestronglyMeasurable
    · filter_upwards [hbd] with n hn
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans (hn x hx)
  have hlim2 : Tendsto (fun n => ∫ x in K, g x *
      (((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x).1) atTop (𝓝 (∫ x in K, g x * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (M + 1) * ‖g x‖) ?_ ?_
      (hg.norm.const_mul _) (Eventually.of_forall fun x => (hpt0 x).const_mul _)
    · refine Eventually.of_forall fun n => hg.aestronglyMeasurable.mul ?_
      exact (continuous_fst.comp
        ((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)).continuous).aestronglyMeasurable
    · filter_upwards [hbd] with n hn
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans (hn x hx)) (norm_nonneg _)
  have hseq : ∀ n, ∫ x in K, f x * (((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x).2 j =
      -∫ x in K, g x * (((Js n : jetsIn K) : C(Vec d, ℝ × Vec d)) x).1 := fun n =>
    h (Js n) (hJsD n)
  exact tendsto_nhds_unique (hlim1.congr hseq) hlim2.neg

/-- The jet set of a compact set is separable: a countable dense family exists. -/
theorem exists_countable_dense_jetsIn (K : Set (Vec d)) :
    ∃ D : Set (jetsIn K), D.Countable ∧ Dense D :=
  TopologicalSpace.exists_countable_dense (jetsIn K)

/-- The closed Euclidean ball `{z : |z - c| ≤ r}`. -/
def cball (c : Vec d) (r : ℝ) : Set (Vec d) := {z | euclideanNorm (z - c) ≤ r}

/-- The closed Euclidean ball is compact. -/
theorem isCompact_cball (c : Vec d) (r : ℝ) : IsCompact (cball c r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le (euclideanNorm_continuous.comp (continuous_id.sub continuous_const))
      continuous_const
  · refine (Metric.isBounded_closedBall (x := c) (r := max r 0)).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (le_max_right r 0)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact ((abs_coord_le_euclideanNorm (z - c) i).trans hz).trans (le_max_left r 0)

/-- `B_{r}(c) ⊆ cball c r ⊆ B_{r'}(c)` for `r < r'`. -/
theorem ball_subset_cball (c : Vec d) (r : ℝ) : ball c r ⊆ cball c r :=
  fun _ (hz : euclideanNorm _ < r) => show euclideanNorm _ ≤ r from hz.le

theorem cball_subset_ball (c : Vec d) {r r' : ℝ} (h : r < r') : cball c r ⊆ ball c r' :=
  fun _ (hz : euclideanNorm _ ≤ r) => show euclideanNorm _ < r' from hz.trans_lt h

/-- **The identity for one test `φ` holds on almost every slice** (the fundamental lemma in
`q = (x, s)`). -/
theorem ae_identity_of_forall_test {f : (Vec d × ℝ) × Vec d → ℝ}
    {G : (Vec d × ℝ) × Vec d → Vec d} {U : Set (Vec d × ℝ)} (hU : IsOpen U) {B : Set (Vec d)}
    (hf : IntegrableOn f (U ×ˢ B))
    (hG : ∀ j, IntegrableOn (fun w => G w j) (U ×ˢ B)) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) (j : Fin d)
    (hid : ∀ ψ : Vec d × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ w, f w * (coordinateDerivative j φ w.2 * ψ w.1) = -∫ w, G w j * (φ w.2 * ψ w.1)) :
    ∀ᵐ q, q ∈ U → ∫ z, f (q, z) * coordinateDerivative j φ z = -∫ z, G (q, z) j * φ z := by
  have hμ : volume.restrict (U ×ˢ B) = (volume.restrict U).prod (volume.restrict B) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Md, hMd⟩ := (WeakGradientLimit.continuous_coordinateDerivative hφ j)
    |>.bounded_above_of_compact_support (hasCompactSupport_coordinateDerivative hφc j)
  have hφ0 : ∀ z ∉ B, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφB h)
  have hd0 : ∀ z ∉ B, coordinateDerivative j φ z = 0 := fun z hz =>
    coordinateDerivative_eq_zero (fun h => hz (hφB h)) j
  have hdm : Measurable (coordinateDerivative j φ) :=
    (WeakGradientLimit.continuous_coordinateDerivative hφ j).measurable
  -- the partial integrals
  have hI1 : Integrable (fun w : (Vec d × ℝ) × Vec d => f w * coordinateDerivative j φ w.2)
      ((volume.restrict U).prod (volume.restrict B)) := by
    rw [← hμ]
    exact hf.mul_bdd (hdm.comp measurable_snd).aestronglyMeasurable (c := Md)
      (Eventually.of_forall fun w => hMd w.2)
  have hI2 : Integrable (fun w : (Vec d × ℝ) × Vec d => G w j * φ w.2)
      ((volume.restrict U).prod (volume.restrict B)) := by
    rw [← hμ]
    exact (hG j).mul_bdd (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (c := Mφ) (Eventually.of_forall fun w => hMφ w.2)
  have e1 : ∀ q, ∫ z in B, f (q, z) * coordinateDerivative j φ z =
      ∫ z, f (q, z) * coordinateDerivative j φ z := fun q =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hd0 z hz, mul_zero]
  have e2 : ∀ q, ∫ z in B, G (q, z) j * φ z = ∫ z, G (q, z) j * φ z := fun q =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hφ0 z hz, mul_zero]
  have hA1 : IntegrableOn (fun q => ∫ z, f (q, z) * coordinateDerivative j φ z) U := by
    have h := hI1.integral_prod_left
    simp only [e1] at h
    exact h
  have hA2 : IntegrableOn (fun q => ∫ z, G (q, z) j * φ z) U := by
    have h := hI2.integral_prod_left
    simp only [e2] at h
    exact h
  have hΘ := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun q => (∫ z, f (q, z) * coordinateDerivative j φ z) + ∫ z, G (q, z) j * φ z)
    ((hA1.add hA2).locallyIntegrableOn) (fun ψ hψ hψc hψU => ?_)
  · filter_upwards [hΘ] with q hq hqU
    exact eq_neg_of_add_eq_zero_left (hq hqU)
  -- the test `ψ` in `q`
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hψ0 : ∀ q ∉ U, ψ q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport fun h => hq (hψU h)
  have hW1 : Integrable (fun w : (Vec d × ℝ) × Vec d =>
      f w * (coordinateDerivative j φ w.2 * ψ w.1)) := by
    have hon : IntegrableOn (fun w : (Vec d × ℝ) × Vec d =>
        f w * (coordinateDerivative j φ w.2 * ψ w.1)) (U ×ˢ B) :=
      hf.mul_bdd ((hdm.comp measurable_snd).mul (hψ.continuous.measurable.comp
        measurable_fst)).aestronglyMeasurable (c := Md * Mψ) (Eventually.of_forall fun w => by
          rw [norm_mul]
          exact mul_le_mul (hMd w.2) (hMψ w.1) (norm_nonneg _)
            ((norm_nonneg _).trans (hMd w.2)))
    refine hon.integrable_of_forall_notMem_eq_zero fun w hw => ?_
    rcases not_and_or.1 hw with h | h
    · rw [hψ0 w.1 h]; ring
    · rw [hd0 w.2 h]; ring
  have hW2 : Integrable (fun w : (Vec d × ℝ) × Vec d => G w j * (φ w.2 * ψ w.1)) := by
    have hon : IntegrableOn (fun w : (Vec d × ℝ) × Vec d => G w j * (φ w.2 * ψ w.1)) (U ×ˢ B) :=
      (hG j).mul_bdd ((hφ.continuous.measurable.comp measurable_snd).mul
        (hψ.continuous.measurable.comp measurable_fst)).aestronglyMeasurable (c := Mφ * Mψ)
        (Eventually.of_forall fun w => by
          rw [norm_mul]
          exact mul_le_mul (hMφ w.2) (hMψ w.1) (norm_nonneg _)
            ((norm_nonneg _).trans (hMφ w.2)))
    refine hon.integrable_of_forall_notMem_eq_zero fun w hw => ?_
    rcases not_and_or.1 hw with h | h
    · rw [hψ0 w.1 h]; ring
    · rw [hφ0 w.2 h]; ring
  have k1 : ∫ q, ψ q * ∫ z, f (q, z) * coordinateDerivative j φ z =
      ∫ w, f w * (coordinateDerivative j φ w.2 * ψ w.1) := by
    have hW1' : Integrable (fun w : (Vec d × ℝ) × Vec d =>
        f w * (coordinateDerivative j φ w.2 * ψ w.1))
        ((volume : Measure (Vec d × ℝ)).prod (volume : Measure (Vec d))) := by
      rw [← Measure.volume_eq_prod]; exact hW1
    rw [Measure.volume_eq_prod (Vec d × ℝ) (Vec d), integral_prod _ hW1']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  have k2 : ∫ q, ψ q * ∫ z, G (q, z) j * φ z = ∫ w, G w j * (φ w.2 * ψ w.1) := by
    have hW2' : Integrable (fun w : (Vec d × ℝ) × Vec d => G w j * (φ w.2 * ψ w.1))
        ((volume : Measure (Vec d × ℝ)).prod (volume : Measure (Vec d))) := by
      rw [← Measure.volume_eq_prod]; exact hW2
    rw [Measure.volume_eq_prod (Vec d × ℝ) (Vec d), integral_prod _ hW2']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  have hψA1 : Integrable (fun q => ψ q * ∫ z, f (q, z) * coordinateDerivative j φ z) := by
    have hon := hA1.bdd_mul hψ.continuous.aestronglyMeasurable.restrict (c := Mψ)
      (Eventually.of_forall fun q => hMψ q)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hon fun q hq => by
      rw [hψ0 q hq, zero_mul]
  have hψA2 : Integrable (fun q => ψ q * ∫ z, G (q, z) j * φ z) := by
    have hon := hA2.bdd_mul hψ.continuous.aestronglyMeasurable.restrict (c := Mψ)
      (Eventually.of_forall fun q => hMψ q)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hon fun q hq => by
      rw [hψ0 q hq, zero_mul]
  simp only [smul_eq_mul, mul_add]
  rw [integral_add hψA1 hψA2, k1, k2, hid ψ hψ hψc hψU]
  ring

/-- **The slice weak gradients** (Filled gap for AKM.txt 30801-30803; coord-check-c60fix-F1,
condition 1): if `∫ f ∂ⱼφ(z) ψ(q) = -∫ Gⱼ φ(z) ψ(q)` for all tests `φ` with support in
`B_ρ(c)` and `ψ` with support in `U`, then for almost every `q ∈ U`, `G(q, ·)` is the weak
gradient of `f(q, ·)` in `B_{ρ'}(c)`, `ρ' < ρ`. -/
theorem ae_hasWeakGradient_of_forall_test {f : (Vec d × ℝ) × Vec d → ℝ}
    {G : (Vec d × ℝ) × Vec d → Vec d} {U : Set (Vec d × ℝ)} (hU : IsOpen U) {c : Vec d}
    {ρ ρ' : ℝ} (hρ' : ρ' < ρ) (hf : IntegrableOn f (U ×ˢ ball c ρ))
    (hG : ∀ j, IntegrableOn (fun w => G w j) (U ×ˢ ball c ρ))
    (hid : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ ball c ρ → ∀ ψ : Vec d × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ j,
        ∫ w, f w * (coordinateDerivative j φ w.2 * ψ w.1) = -∫ w, G w j * (φ w.2 * ψ w.1)) :
    ∀ᵐ q, q ∈ U → HasWeakGradient (ball c ρ') (fun z => f (q, z)) (fun z => G (q, z)) := by
  set K := cball c ρ'
  have hKc : IsCompact K := isCompact_cball c ρ'
  have hKB : K ⊆ ball c ρ := cball_subset_ball c hρ'
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense_jetsIn K
  have : Countable D := hDc.to_subtype
  let φof : jetsIn K → Vec d → ℝ := fun J => Classical.choose J.2
  have hφof : ∀ J : jetsIn K, ContDiff ℝ (⊤ : ℕ∞) (φof J) ∧ tsupport (φof J) ⊆ K ∧
      ∀ x, (J : C(Vec d, ℝ × Vec d)) x =
        (φof J x, fun i => coordinateDerivative i (φof J) x) :=
    fun J => Classical.choose_spec J.2
  have hφofc : ∀ J : jetsIn K, HasCompactSupport (φof J) := fun J =>
    HasCompactSupport.of_support_subset_isCompact hKc ((subset_tsupport _).trans (hφof J).2.1)
  -- the identities for the countable family, on one null set
  have hgood : ∀ᵐ q, ∀ J : D, ∀ j : Fin d, q ∈ U →
      ∫ z, f (q, z) * coordinateDerivative j (φof J) z = -∫ z, G (q, z) j * φof J z := by
    rw [ae_all_iff]
    intro J
    rw [ae_all_iff]
    intro j
    exact ae_identity_of_forall_test hU hf hG (hφof J).1 (hφofc J)
      ((hφof J).2.1.trans hKB) j
      (hid _ (hφof J).1 (hφofc J) ((hφof J).2.1.trans hKB) · · · · j)
  -- integrability of almost every slice
  have hμ : volume.restrict (U ×ˢ ball c ρ) =
      (volume.restrict U).prod (volume.restrict (ball c ρ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hfs : ∀ᵐ q, q ∈ U → IntegrableOn (fun z => f (q, z)) (ball c ρ) := by
    have h := (show Integrable f ((volume.restrict U).prod (volume.restrict (ball c ρ))) by
      rw [← hμ]; exact hf).prod_right_ae
    exact (ae_restrict_iff' hU.measurableSet).1 h
  have hGs : ∀ᵐ q, ∀ j : Fin d, q ∈ U → IntegrableOn (fun z => G (q, z) j) (ball c ρ) := by
    rw [ae_all_iff]
    intro j
    have h := (show Integrable (fun w => G w j)
        ((volume.restrict U).prod (volume.restrict (ball c ρ))) by
      rw [← hμ]; exact hG j).prod_right_ae
    exact (ae_restrict_iff' hU.measurableSet).1 h
  filter_upwards [hgood, hfs, hGs] with q hq hqf hqG hqU
  have hfK : IntegrableOn (fun z => f (q, z)) K := (hqf hqU).mono_set hKB
  have hGK : ∀ j, IntegrableOn (fun z => G (q, z) j) K := fun j => (hqG j hqU).mono_set hKB
  intro i
  have hsub : ball c ρ' ⊆ ball c ρ := ball_mono' c hρ'.le
  refine ⟨((hqf hqU).mono_set hsub).locallyIntegrableOn,
    ((hqG i hqU).mono_set hsub).locallyIntegrableOn, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  have hφK : tsupport φ ⊆ K := hφU.trans (ball_subset_cball c ρ')
  have hφ0 : ∀ z ∉ ball c ρ', φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hφU h)
  have hd0 : ∀ z ∉ ball c ρ', coordinateDerivative i φ z = 0 := fun z hz =>
    coordinateDerivative_eq_zero (fun h => hz (hφU h)) i
  have hK0 : ∀ z ∉ K, φ z = 0 := fun z hz => hφ0 z fun h => hz (ball_subset_cball c ρ' h)
  have hKd0 : ∀ z ∉ K, coordinateDerivative i φ z = 0 := fun z hz =>
    hd0 z fun h => hz (ball_subset_cball c ρ' h)
  have hden := setIntegral_identity_of_dense hKc hDd hfK (hGK i) i (fun J hJ => by
    have hJ' := hq ⟨J, hJ⟩ i hqU
    have hs := hφof J
    have e : ∀ x, ((J : C(Vec d, ℝ × Vec d)) x).1 = φof J x ∧
        ((J : C(Vec d, ℝ × Vec d)) x).2 i = coordinateDerivative i (φof J) x := fun x => by
      rw [hs.2.2 x]; exact ⟨rfl, rfl⟩
    have z1 : ∀ z ∉ K, φof J z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hs.2.1 h)
    have z2 : ∀ z ∉ K, coordinateDerivative i (φof J) z = 0 := fun z hz =>
      coordinateDerivative_eq_zero (fun h => hz (hs.2.1 h)) i
    simp only [fun x => (e x).1, fun x => (e x).2]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [z2 z hz, mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [z1 z hz, mul_zero]]
    exact hJ') hφs hφK
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hKd0 z hz, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hK0 z hz, mul_zero]] at hden
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hd0 z hz, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hφ0 z hz, mul_zero]]
  exact hden

end PropositionE1

end QSH
