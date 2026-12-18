import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322Sobolev
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet

/-!
# Sobolev families for localization in a Lipschitz extension

Restriction, finite sums, compactly supported smooth multipliers, and the
transport of a supported Sobolev family to an open set that agrees near its
support. These operations apply at every integer order.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace QSH.SteinLipschitz

open Wkp

variable {d k : ℕ} {p : ℝ≥0∞} {U V : Set (Vec d)}

theorem restrict_family {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u g) (hVU : V ⊆ U) : IsWkp V p k u g :=
  ⟨hu.nil, fun l hl => (hu.memLp l hl).mono_measure (Measure.restrict_mono hVU le_rfl),
    fun l i hl => hasWeakPartialDerivative_mono hVU (hu.weak l i hl)⟩

theorem norm_restrict (hVU : V ⊆ U) (g : List (Fin d) → Vec d → ℝ) :
    wkpNorm V p k g ≤ wkpNorm U p k g := by
  unfold wkpNorm
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)

theorem component_le_norm (g : List (Fin d) → Vec d → ℝ) (l : List (Fin d))
    (hl : l.length ≤ k) :
    eLpNorm (g l) p (volume.restrict U) ≤ wkpNorm U p k g := by
  have hj : l.length ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  unfold wkpNorm
  calc eLpNorm (g l) p (volume.restrict U) =
      eLpNorm (g (List.ofFn l.get)) p (volume.restrict U) := by rw [List.ofFn_get]
    _ ≤ ∑ w : Fin l.length → Fin d,
        eLpNorm (g (List.ofFn w)) p (volume.restrict U) :=
      Finset.single_le_sum (f := fun w : Fin l.length → Fin d =>
        eLpNorm (g (List.ofFn w)) p (volume.restrict U)) (fun _ _ => bot_le) (Finset.mem_univ l.get)
    _ ≤ _ := Finset.single_le_sum (f := fun j : ℕ =>
      ∑ w : Fin j → Fin d, eLpNorm (g (List.ofFn w)) p (volume.restrict U))
      (fun _ _ => bot_le) hj

theorem sum_family {ι : Type*} (s : Finset ι) {u : ι → Vec d → ℝ}
    {g : ι → List (Fin d) → Vec d → ℝ} (h : ∀ j ∈ s, IsWkp U p k (u j) (g j)) :
    IsWkp U p k (fun x => ∑ j ∈ s, u j x) (fun l x => ∑ j ∈ s, g j l x) := by
  refine ⟨?_, ?_, ?_⟩
  · funext x
    exact Finset.sum_congr rfl fun j hj => congrFun (h j hj).nil x
  · intro l hl
    exact memLp_finsetSum s fun j hj => (h j hj).memLp l hl
  · intro l i hl
    exact hasWeakPartialDerivative_finset_sum s fun j hj => (h j hj).weak l i hl

theorem norm_sum {ι : Type*} (hp : 1 ≤ p) (s : Finset ι)
    (g : ι → List (Fin d) → Vec d → ℝ) :
    wkpNorm U p k (fun l x => ∑ j ∈ s, g j l x) ≤ ∑ j ∈ s, wkpNorm U p k (g j) := by
  unfold wkpNorm
  calc _ ≤ ∑ m ∈ Finset.range (k + 1), ∑ w : Fin m → Fin d,
      ∑ j ∈ s, eLpNorm (g j (List.ofFn w)) p (volume.restrict U) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun w _ => ?_
        have he : (fun x => ∑ j ∈ s, g j (List.ofFn w) x) =
            ∑ j ∈ s, g j (List.ofFn w) := by
          funext x
          simp only [Finset.sum_apply]
        change eLpNorm (fun x => ∑ j ∈ s, g j (List.ofFn w) x) p (volume.restrict U) ≤ _
        rw [he]
        exact eLpNorm_sum_le hp
    _ = ∑ m ∈ Finset.range (k + 1), ∑ j ∈ s, ∑ w : Fin m → Fin d,
        eLpNorm (g j (List.ofFn w)) p (volume.restrict U) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem weak_list_sum {i : Fin d} {α : Type*} (L : List α)
    {f g : α → Vec d → ℝ} (h : ∀ a ∈ L, HasWeakPartialDerivative U i (f a) (g a)) :
    HasWeakPartialDerivative U i (fun x => (L.map fun a => f a x).sum)
      (fun x => (L.map fun a => g a x).sum) := by
  induction L with
  | nil => simpa using hasWeakPartialDerivative_zero U i
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact hasWeakPartialDerivative_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem memLp_list_sum {α : Type*} (L : List α) {f : α → Vec d → ℝ}
    (h : ∀ a ∈ L, MemLp (f a) p (volume.restrict U)) :
    MemLp (fun x => (L.map fun a => f a x).sum) p (volume.restrict U) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- The Leibniz family for a smooth compactly supported multiplier on any open set.
Its support need not lie inside the set. -/
theorem mul_family {u χ : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u g) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    IsWkp U p k (fun x => u x * χ x) (leibnizFamily g χ) := by
  constructor
  · funext x
    rw [leibnizFamily_nil, hu.nil]
  · intro l hl
    refine memLp_list_sum _ fun s hs => ?_
    obtain ⟨hs1, hs2, _⟩ := listDerivative_smooth hχ hχc s.2
    obtain ⟨M, hM⟩ := hs1.continuous.bounded_above_of_compact_support hs2
    exact memLp_mul_of_forall_norm_le' (hu.memLp s.1 ((length_le_of_mem_listSplits hs).trans hl))
      hs1.continuous hM
  · intro l i hl
    have he : leibnizFamily g χ (i :: l) = fun x => ((listSplits l).map fun s =>
        g (i :: s.1) x * listDerivative s.2 χ x +
          g s.1 x * coordinateDerivative i (listDerivative s.2 χ) x).sum :=
        funext (leibnizFamily_cons g χ i l)
    rw [he]
    refine weak_list_sum _ fun s hs => ?_
    obtain ⟨hs1, hs2, _⟩ := listDerivative_smooth hχ hχc s.2
    have h := (hu.weak s.1 i ((length_le_of_mem_listSplits hs).trans_lt hl)).smooth_mul hs1 hs2
    convert h using 1
    · funext x; ring
    · funext x; ring

theorem leibniz_zero_off_support {g : List (Fin d) → Vec d → ℝ} {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (l : List (Fin d)) {x : Vec d} (hx : x ∉ tsupport χ) :
    leibnizFamily g χ l x = 0 := by
  unfold leibnizFamily
  have he : ∀ s : List (Fin d) × List (Fin d),
      g s.1 x * listDerivative s.2 χ x = 0 := by
    intro s
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((listDerivative_smooth hχ hχc s.2).2.2 h)),
      mul_zero]
  simp [he]

private theorem split_length_right_le {l : List (Fin d)}
    {s : List (Fin d) × List (Fin d)} (hs : s ∈ listSplits l) :
    s.2.length ≤ l.length := by
  induction l generalizing s with
  | nil => simp [listSplits] at hs; simp [hs]
  | cons i l ih =>
    simp only [listSplits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (ih ht).trans (by simp)
    · simpa using ih ht

private theorem split_count (l : List (Fin d)) : (listSplits l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [listSplits]
  | cons i l ih =>
    simp only [listSplits, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    omega

private theorem lpNorm_list_le {α : Type*} (hp : 1 ≤ p) (L : List α) {f : α → Vec d → ℝ}
    {N : ℝ≥0∞} (h : ∀ a ∈ L, eLpNorm (f a) p (volume.restrict U) ≤ N) :
    eLpNorm (fun x => (L.map fun a => f a x).sum) p (volume.restrict U) ≤
      (L.length : ℝ≥0∞) * N := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (eLpNorm_add_le hp).trans
      ((add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))).trans_eq (add_comm _ _))

/-- One bound for the multiplier and each of its derivatives of order at most k. -/
private theorem exists_listDerivative_bound {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l : List (Fin d), l.length ≤ k →
      ∀ x, ‖listDerivative l χ x‖ ≤ M := by
  classical
  have h : ∀ l : List (Fin d), ∃ B : ℝ, ∀ x, ‖listDerivative l χ x‖ ≤ B := by
    intro l
    obtain ⟨hs, hc, _⟩ := listDerivative_smooth hχ hχc l
    exact hs.continuous.bounded_above_of_compact_support hc
  choose B hB using h
  let L : Finset (List (Fin d)) := (Finset.range (k + 1)).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin d)).image List.ofFn
  let M := ∑ l ∈ L, max 0 (B l)
  refine ⟨M, Finset.sum_nonneg fun _ _ => le_max_left _ _, fun l hl x => ?_⟩
  have hmem : l ∈ L := Finset.mem_biUnion.mpr
    ⟨l.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩⟩
  exact (hB l x).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_left _ _) hmem))

/-- A smooth compactly supported multiplier has one W^{k,p} bound on every
domain. It uses only derivatives of the multiplier of order at most k. -/
theorem exists_norm_mul_bound (hp : 1 ≤ p) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (Vec d)) (u : Vec d → ℝ)
      (g : List (Fin d) → Vec d → ℝ), IsWkp U p k u g →
      wkpNorm U p k (leibnizFamily g χ) ≤ ENNReal.ofReal C * wkpNorm U p k g := by
  obtain ⟨M, hM, hm⟩ := exists_listDerivative_bound (k := k) hχ hχc
  let N : ℕ := ∑ j ∈ Finset.range (k + 1), Fintype.card (Fin j → Fin d)
  refine ⟨N * 2 ^ k * M, by positivity, fun U u g hu => ?_⟩
  have hbound : ∀ l : List (Fin d), l.length ≤ k →
      eLpNorm (leibnizFamily g χ l) p (volume.restrict U) ≤
        (2 : ℝ≥0∞) ^ k * (ENNReal.ofReal M * wkpNorm U p k g) := by
    intro l hl
    have h := lpNorm_list_le (U := U) (p := p) hp (listSplits l)
      (f := fun s x => g s.1 x * listDerivative s.2 χ x)
      (N := ENNReal.ofReal M * wkpNorm U p k g) fun s hs =>
        (eLpNorm_mul_le_of_forall_norm_le'
          (hu.memLp s.1 ((length_le_of_mem_listSplits hs).trans hl)).aestronglyMeasurable
          (contDiff_listDerivative hχ s.2).continuous
          (hm s.2 ((split_length_right_le hs).trans hl))).trans
          (mul_le_mul_right (component_le_norm g s.1 ((length_le_of_mem_listSplits hs).trans hl)) _)
    unfold leibnizFamily
    rw [split_count, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hl) _)
  unfold wkpNorm
  calc _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
        (2 : ℝ≥0∞) ^ k * (ENNReal.ofReal M * wkpNorm U p k g) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
        hbound (List.ofFn w) (by simp; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← ENNReal.ofReal_natCast]
      change ENNReal.ofReal (N : ℝ) * ((2 : ℝ≥0∞)^k * (ENNReal.ofReal M * wkpNorm U p k g)) = _
      have htwo : ENNReal.ofReal (2^k : ℝ) = (2 : ℝ≥0∞)^k := by
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) * 2^k),
        ENNReal.ofReal_mul (Nat.cast_nonneg N), htwo]
      simp only [mul_assoc, wkpNorm]

private theorem pair_transfer {B K : Set (Vec d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hKB : K ⊆ B) (hUV : U ∩ B = V ∩ B) {f : Vec d → ℝ}
    (hf : ∀ x ∉ K, f x = 0) (ψ : Vec d → ℝ) :
    ∫ x in V, U.indicator f x * ψ x = ∫ x in U, f x * ψ x := by
  rw [← integral_indicator hVm, ← integral_indicator hUm]
  congr 1
  funext x
  by_cases hxK : x ∈ K
  · have he : x ∈ U ↔ x ∈ V := by
      constructor
      · intro hxU
        exact (show x ∈ V ∩ B by rw [← hUV]; exact ⟨hxU, hKB hxK⟩).1
      · intro hxV
        exact (show x ∈ U ∩ B by rw [hUV]; exact ⟨hxV, hKB hxK⟩).1
    by_cases hxU : x ∈ U
    · simp [hxU, he.mp hxU]
    · simp [hxU, mt he.mpr hxU]
  · by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;> simp [hxU, hxV, hf x hxK]

/-- A Sobolev family supported in compact K transfers to any set V agreeing
with U on an open neighborhood B of K. The family is extended by zero off U. -/
theorem transfer {B K : Set (Vec d)} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hB : IsOpen B) (hK : IsCompact K) (hKB : K ⊆ B) (hUV : U ∩ B = V ∩ B)
    (hp : 1 ≤ p) {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U p k u g) (hg0 : ∀ l, l.length ≤ k → ∀ x ∉ K, g l x = 0) :
    IsWkp V p k (U.indicator u) (fun l => U.indicator (g l)) ∧
      wkpNorm V p k (fun l => U.indicator (g l)) ≤ wkpNorm U p k g := by
  obtain ⟨χ, hχ, _, hχB, _, hχ1⟩ := exists_cutoff_of_isCompact hB hK hKB
  have hm : ∀ l, l.length ≤ k → MemLp (U.indicator (g l)) p volume :=
    fun l hl => (memLp_indicator_iff_restrict hUm).2 (hu.memLp l hl)
  refine ⟨⟨by rw [hu.nil], fun l hl => (hm l hl).restrict V, ?_⟩, ?_⟩
  · intro l i hl
    have hl' : (i :: l).length ≤ k := by simp; omega
    refine ⟨((hm l hl.le).locallyIntegrable hp).locallyIntegrableOn _,
      ((hm (i :: l) hl').locallyIntegrable hp).locallyIntegrableOn _, ?_⟩
    intro φ hφ
    have hχφ : IsSpatialTest U (fun y => χ y * φ y) := by
      refine ⟨hχ.mul hφ.1, hφ.2.1.mul_left, ?_⟩
      intro x hx
      have h1 : x ∈ B := hχB (tsupport_mul_subset_left hx)
      have h2 : x ∈ V := hφ.2.2 (tsupport_mul_subset_right hx)
      exact (show x ∈ U ∩ B by rw [hUV]; exact ⟨h2, h1⟩).1
    have hw := (hu.weak l i hl).2.2 _ hχφ
    have hD : ∀ x ∈ K, coordinateDerivative i (fun y => χ y * φ y) x =
        coordinateDerivative i φ x := by
      intro x hx
      have hloc : (fun y => χ y * φ y) =ᶠ[𝓝 x] φ :=
        (hχ1 x hx).mono fun y hy => by change χ y * φ y = φ y; rw [hy, one_mul]
      simp only [coordinateDerivative]
      rw [hloc.fderiv_eq]
    rw [pair_transfer hUm hVm hKB hUV (hg0 l hl.le),
      pair_transfer hUm hVm hKB hUV (hg0 (i :: l) hl')]
    have e₁ : ∫ x in U, g l x * coordinateDerivative i φ x =
        ∫ x in U, g l x * coordinateDerivative i (fun y => χ y * φ y) x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change g l x * coordinateDerivative i φ x = g l x * coordinateDerivative i (fun y => χ y * φ y) x
      by_cases hx : x ∈ K
      · rw [hD x hx]
      · simp [hg0 l hl.le x hx]
    have e₂ : ∫ x in U, g (i :: l) x * φ x =
        ∫ x in U, g (i :: l) x * (χ x * φ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change g (i :: l) x * φ x = g (i :: l) x * (χ x * φ x)
      by_cases hx : x ∈ K
      · rw [(hχ1 x hx).self_of_nhds, one_mul]
      · simp [hg0 (i :: l) hl' x hx]
    rwa [e₁, e₂]
  · unfold wkpNorm
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
    calc eLpNorm (U.indicator (g (List.ofFn w))) p (volume.restrict V) ≤
        eLpNorm (U.indicator (g (List.ofFn w))) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hUm

end QSH.SteinLipschitz
