import PDEFoundation.Measure.NormalizedLp
import PDEFoundation.Sobolev.Inequalities.ConvexSobolevPoincareNormalizedMean
import PDEFoundation.Sobolev.Mean
import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Gluing local Poincaré bounds along a chain of overlapping open pieces

A step of Proposition B.11 (Sobolev–Poincaré–Wirtinger inequality) on bounded Lipschitz domains.
Let a bounded set `U` be the union of finitely many open pieces `V j ⊆ U`, any two of which are
joined by a chain of pieces with consecutive pieces overlapping. Suppose that on every piece
`‖u - c j‖_{L^p(V j)} ≤ M` for some constants `c j`. Then
`‖u - (u)_U‖_{L^p(U)} ≤ C M`, where `C` depends only on the family of pieces and on `p`.

The argument has three parts. A nonempty open overlap has positive measure, so two constants
attached to overlapping pieces differ by at most `2 M / |V j ∩ V k|^{1/p}`. Along a chain these
differences add up, so every `c k` is within a constant multiple of `M` of `c j₀`. Finally
`‖u - c j₀‖_{L^p(U)}` is at most the sum of the norms over the pieces, and the mean of `u` over
`U` is within a factor `2` of the best constant.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem exists_chain_bound {ι : Type*} (R : ι → ι → Prop) (L : ι → ι → ℝ≥0∞)
    (hL : ∀ a b, R a b → L a b ≠ ⊤) {j₀ k : ι} (h : Relation.ReflTransGen R j₀ k) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (c : ι → ℝ) (M : ℝ≥0∞),
      (∀ a b, R a b → ‖c a - c b‖ₑ ≤ L a b * M) → ‖c k - c j₀‖ₑ ≤ K * M := by
  induction h with
  | refl => exact ⟨0, ENNReal.zero_ne_top, fun c M _ => by simp⟩
  | @tail b e _ hbe ih =>
    obtain ⟨K, hK, hKb⟩ := ih
    refine ⟨K + L b e, ENNReal.add_ne_top.2 ⟨hK, hL b e hbe⟩, fun c M hc => ?_⟩
    calc ‖c e - c j₀‖ₑ = ‖(c e - c b) + (c b - c j₀)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ ‖c e - c b‖ₑ + ‖c b - c j₀‖ₑ := enorm_add_le _ _
      _ ≤ L b e * M + K * M := by
          refine add_le_add ?_ (hKb c M hc)
          rw [enorm_sub_rev]
          exact hc b e hbe
      _ = (K + L b e) * M := by rw [add_mul, add_comm]

private theorem enorm_sub_mul_le {W : Set (Vec d)} {u : Vec d → ℝ} {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hW : volume W ≠ 0) {M : ℝ≥0∞}
    (ha : eLpNorm (fun x => u x - a) p (volume.restrict W) ≤ M)
    (hb : eLpNorm (fun x => u x - b) p (volume.restrict W) ≤ M) :
    ‖a - b‖ₑ * volume W ^ (1 / p.toReal) ≤ M + M := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hμ : volume.restrict W ≠ 0 := fun h => hW (Measure.restrict_eq_zero.1 h)
  have h1 := eLpNorm_const (μ := volume.restrict W) (a - b) hp0 hμ
  rw [Measure.restrict_apply_univ] at h1
  rw [← h1]
  have h2 : (fun _ : Vec d => a - b) = (fun x => u x - b) - (fun x => u x - a) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [h2]
  exact (eLpNorm_sub_le hp).trans (add_le_add hb ha)

private theorem eLpNorm_le_sum_of_cover {ι : Type*} [Fintype ι] {U : Set (Vec d)}
    {V : ι → Set (Vec d)} (hVo : ∀ j, IsOpen (V j)) (hVU : ∀ j, V j ⊆ U)
    (hcov : ⋃ j, V j = U) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    eLpNorm f p (volume.restrict U) ≤ ∑ j, eLpNorm f p (volume.restrict (V j)) := by
  have hUm : MeasurableSet U := hcov ▸ (isOpen_iUnion hVo).measurableSet
  have hle : eLpNorm f p (volume.restrict U) ≤
      eLpNorm (∑ j, (V j).indicator (fun x => ‖f x‖)) p (volume.restrict U) := by
    refine eLpNorm_mono_ae_real hf ?_
    refine (ae_restrict_mem hUm).mono fun x hx => ?_
    rw [← hcov, mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    rw [Finset.sum_apply]
    calc ‖f x‖ = (V j).indicator (fun x => ‖f x‖) x := (indicator_of_mem hj (fun x => ‖f x‖)).symm
      _ ≤ ∑ k, (V k).indicator (fun x => ‖f x‖) x :=
          Finset.single_le_sum (f := fun k => (V k).indicator (fun x => ‖f x‖) x)
            (fun k _ => indicator_nonneg (fun _ _ => norm_nonneg _) x) (Finset.mem_univ j)
  refine hle.trans ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hVo j).measurableSet,
    Measure.restrict_restrict (hVo j).measurableSet, inter_eq_left.2 (hVU j)]
  exact (eLpNorm_norm f (hf.mono_measure (Measure.restrict_mono (hVU j) le_rfl))).le

/-- **Gluing local Poincaré bounds along a chain of overlapping open pieces.** Let `U` be a
bounded set which is the union of finitely many open pieces `V j ⊆ U`, any two of them being
joined by a chain of pieces with nonempty consecutive intersections. For `1 ≤ p` there is a
constant `C`, depending only on the pieces and `p`, such that for every measurable `u`, constants
`c j` and `M` with `‖u - c j‖_{L^p(V j)} ≤ M` for all `j`, one has
`‖u - (u)_U‖_{L^p(U)} ≤ C M`. -/
theorem exists_eLpNorm_sub_integralAverage_le_of_chain {ι : Type*} [Fintype ι]
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) {V : ι → Set (Vec d)}
    (hVo : ∀ j, IsOpen (V j)) (hVU : ∀ j, V j ⊆ U) (hcov : ⋃ j, V j = U)
    (hchain : ∀ j k, Relation.ReflTransGen (fun a b => (V a ∩ V b).Nonempty) j k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (u : Vec d → ℝ) (c : ι → ℝ) (M : ℝ≥0∞),
      AEStronglyMeasurable u (volume.restrict U) →
      (∀ j, eLpNorm (fun x => u x - c j) p (volume.restrict (V j)) ≤ M) →
      eLpNorm (fun x => u x - PDE.integralAverage U u) p (volume.restrict U) ≤ C * M := by
  have hUfin : volume U < ⊤ := hUb.measure_lt_top
  suffices h : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : Vec d → ℝ) (c : ι → ℝ) (M : ℝ≥0∞),
      AEStronglyMeasurable u (volume.restrict U) →
      (∀ j, eLpNorm (fun x => u x - c j) p (volume.restrict (V j)) ≤ M) →
      eLpNorm (fun x => u x - PDE.integralAverage U u) p (volume.restrict U) ≤ C * M by
    obtain ⟨C, hC, hC'⟩ := h
    refine ⟨C.toNNReal, fun u c M hu hM => ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    exact hC' u c M hu hM
  by_cases hU0 : volume U = 0
  · refine ⟨0, ENNReal.zero_ne_top, fun u c M _ _ => ?_⟩
    rw [Measure.restrict_eq_zero.2 hU0, eLpNorm_measure_zero]
    exact zero_le
  have hUpos : 0 < volume U := pos_iff_ne_zero.2 hU0
  obtain ⟨j₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hU0 (by rw [← hcov]; simp)
  obtain ⟨L, hLdef⟩ : ∃ L : ι → ι → ℝ≥0∞,
      ∀ a b, L a b = (volume (V a ∩ V b) ^ (1 / p.toReal))⁻¹ * 2 := ⟨_, fun _ _ => rfl⟩
  have hWfin : ∀ a b, volume (V a ∩ V b) ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top hUfin.ne (measure_mono (inter_subset_left.trans (hVU a)))
  have hWpos : ∀ a b, (V a ∩ V b).Nonempty → 0 < volume (V a ∩ V b) := fun a b h =>
    ((hVo a).inter (hVo b)).measure_pos volume h
  have hapos : ∀ a b, (V a ∩ V b).Nonempty → 0 < volume (V a ∩ V b) ^ (1 / p.toReal) :=
    fun a b h => ENNReal.rpow_pos (hWpos a b h) (hWfin a b)
  have hL : ∀ a b, (V a ∩ V b).Nonempty → L a b ≠ ⊤ := fun a b h => by
    rw [hLdef]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hapos a b h).ne') (by simp)
  choose K hKtop hK using fun k =>
    exists_chain_bound (fun a b => (V a ∩ V b).Nonempty) L hL (hchain j₀ k)
  have hexp : (0 : ℝ) ≤ 1 / p.toReal := by positivity
  have hBtop : ∀ k, volume (V k) ^ (1 / p.toReal) ≠ ⊤ := fun k =>
    ENNReal.rpow_ne_top_of_nonneg hexp (ne_top_of_le_ne_top hUfin.ne (measure_mono (hVU k)))
  have hC₁top : (∑ k, (1 + K k * volume (V k) ^ (1 / p.toReal))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ =>
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (hKtop k) (hBtop k)⟩
  set C₁ : ℝ≥0∞ := ∑ k, (1 + K k * volume (V k) ^ (1 / p.toReal)) with hC₁
  have hA0 : (volume U)⁻¹ ^ (1 / p).toReal ≠ 0 := by
    refine (ENNReal.rpow_pos (ENNReal.inv_pos.2 hUfin.ne) (ENNReal.inv_ne_top.2 hU0)).ne'
  have hAtop : (volume U)⁻¹ ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hU0)
  refine ⟨2 * C₁ + 1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hC₁top,
    ENNReal.one_ne_top⟩, fun u c M hu hM => ?_⟩
  by_cases hMtop : M = ⊤
  · rw [hMtop, ENNReal.mul_top (by simp)]
    exact le_top
  have hovl : ∀ a b, (V a ∩ V b).Nonempty → ‖c a - c b‖ₑ ≤ L a b * M := by
    intro a b hab
    have ha : eLpNorm (fun x => u x - c a) p (volume.restrict (V a ∩ V b)) ≤ M :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans (hM a)
    have hb : eLpNorm (fun x => u x - c b) p (volume.restrict (V a ∩ V b)) ≤ M :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans (hM b)
    have h1 := enorm_sub_mul_le (u := u) hp (hWpos a b hab).ne' ha hb
    have hA := (hapos a b hab).ne'
    have hAt := ENNReal.rpow_ne_top_of_nonneg hexp (hWfin a b)
    calc ‖c a - c b‖ₑ
        = ‖c a - c b‖ₑ * volume (V a ∩ V b) ^ (1 / p.toReal) *
            (volume (V a ∩ V b) ^ (1 / p.toReal))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hA hAt, mul_one]
      _ ≤ (M + M) * (volume (V a ∩ V b) ^ (1 / p.toReal))⁻¹ := by gcongr
      _ = L a b * M := by rw [hLdef]; ring
  have hpiece : ∀ k, eLpNorm (fun x => u x - c j₀) p (volume.restrict (V k)) ≤
      (1 + K k * volume (V k) ^ (1 / p.toReal)) * M := by
    intro k
    by_cases hk0 : volume (V k) = 0
    · rw [Measure.restrict_eq_zero.2 hk0, eLpNorm_measure_zero]
      exact zero_le
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hμ : volume.restrict (V k) ≠ 0 := fun h => hk0 (Measure.restrict_eq_zero.1 h)
    have h1 := eLpNorm_const (μ := volume.restrict (V k)) (c k - c j₀) hp0 hμ
    rw [Measure.restrict_apply_univ] at h1
    have h2 : (fun x => u x - c j₀) = (fun x => u x - c k) + (fun _ => c k - c j₀) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [h2]
    calc _ ≤ eLpNorm (fun x => u x - c k) p (volume.restrict (V k)) +
          eLpNorm (fun _ : Vec d => c k - c j₀) p (volume.restrict (V k)) := eLpNorm_add_le hp
      _ ≤ M + K k * M * volume (V k) ^ (1 / p.toReal) := by
          rw [h1]
          exact add_le_add (hM k) (by gcongr; exact hK k c M hovl)
      _ = (1 + K k * volume (V k) ^ (1 / p.toReal)) * M := by ring
  have hmeas : AEStronglyMeasurable (fun x => u x - c j₀) (volume.restrict U) :=
    hu.sub aestronglyMeasurable_const
  have hnorm : eLpNorm (fun x => u x - c j₀) p (volume.restrict U) ≤ C₁ * M := by
    refine (eLpNorm_le_sum_of_cover hVo hVU hcov hp hmeas).trans ?_
    rw [hC₁, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => hpiece k
  have hlt : eLpNorm (fun x => u x - c j₀) p (volume.restrict U) < ⊤ :=
    lt_of_le_of_lt hnorm (ENNReal.mul_lt_top hC₁top.lt_top (lt_top_iff_ne_top.2 hMtop))
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUfin.ne
  have hmemu : MemLp u p (volume.restrict U) := by
    have h := (show MemLp (fun x => u x - c j₀) p (volume.restrict U) from hlt).add
      (memLp_const (c j₀))
    have h2 : ((fun x => u x - c j₀) + fun _ => c j₀) = u := by
      funext x
      simp
    rwa [h2] at h
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hUpos hUfin
  have hν := PDE.eLpNorm_sub_integral_le (PDE.normalizedVolumeOn U) hp
    (PDE.memLp_normalizedVolumeOn_of_memLpOn hmemu hUpos) (c j₀)
  have hmean : ∫ y, u y ∂(PDE.normalizedVolumeOn U) = PDE.integralAverage U u := by
    rw [PDE.normalizedVolumeOn, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hmean] at hν
  have hscale : ∀ f : Vec d → ℝ, eLpNorm f p (PDE.normalizedVolumeOn U) =
      (volume U)⁻¹ ^ (1 / p).toReal * eLpNorm f p (volume.restrict U) := fun f =>
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUfin p f
  rw [hscale, hscale, mul_left_comm] at hν
  have hcancel : ∀ x y : ℝ≥0∞, (volume U)⁻¹ ^ (1 / p).toReal * x ≤
      (volume U)⁻¹ ^ (1 / p).toReal * y → x ≤ y := fun x y h =>
    calc x = ((volume U)⁻¹ ^ (1 / p).toReal)⁻¹ * ((volume U)⁻¹ ^ (1 / p).toReal * x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul]
      _ ≤ ((volume U)⁻¹ ^ (1 / p).toReal)⁻¹ * ((volume U)⁻¹ ^ (1 / p).toReal * y) := by
          gcongr
      _ = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul]
  replace hν := hcancel _ _ hν
  calc eLpNorm (fun x => u x - PDE.integralAverage U u) p (volume.restrict U)
      ≤ 2 * eLpNorm (fun x => u x - c j₀) p (volume.restrict U) := hν
    _ ≤ 2 * (C₁ * M) := by gcongr
    _ ≤ (2 * C₁ + 1) * M := by
        rw [add_mul, one_mul, ← mul_assoc]
        exact le_self_add

end QSH
