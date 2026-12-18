import QuantitativeStochasticHomogenization.AppB.HigherFractionalSpecialApprox
import QuantitativeStochasticHomogenization.AppB.HigherFractionalLower
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzExtension

/-!
# Higher fractional orders on a special Lipschitz domain

Precompose the integer Stein operator with a fixed smooth cutoff equal to one
on the support of the localized datum. This supplies a single linear map with
both adjacent integer bounds on *all* input functions, and with the right
inverse property on the localized data. The approximation estimates and
continuous-scale Tonelli bound apply to this map directly.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH.SteinLipschitz
open Wkp

variable {d : ℕ}

private def cutoffLinear (η : Vec d → ℝ) : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) where
  toFun u := fun x => u x*η x
  map_add' f g := by funext x; simp [add_mul]
  map_smul' c f := by funext x; simp [mul_assoc]

/-- A common linear map with integer–order bounds after a fixed cutoff. The
cutoff is part of the map and is fixed before the derivative order or datum. -/
theorem exists_specialExtension_cutoff_allOrders (H : Depth d) (k : ℕ)
    {p : ℝ} (hp : 1 < p) {η : Vec d → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    ∃ E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ), ∀ m : ℕ, m ≤ k → ∃ C : ℝ≥0,
      ∀ u g, IsWkp H.interior (ENNReal.ofReal p) m u g →
        ∃ G, IsWkp univ (ENNReal.ofReal p) m (E u) G ∧
          EqOn (E u) (fun x => u x*η x) H.interior ∧
          wkpNorm univ (ENNReal.ofReal p) m G ≤ C*wkpNorm H.interior (ENNReal.ofReal p) m g := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨L,hL⟩ := exists_specialExtensionLinear H k
  refine ⟨L.comp (cutoffLinear η),fun m hm => ?_⟩
  obtain ⟨C₀,hC₀,hb₀⟩ := exists_norm_mul_bound (k := m) hq hη hηc
  obtain ⟨C₁,hC₁,hb₁⟩ := specialExtension_supported_bound H hm hp
  refine ⟨(C₁*C₀).toNNReal, fun u g hu => ?_⟩
  let f := fun x => u x*η x
  let F := leibnizFamily g η
  have hf : IsWkp H.interior q m f F := mul_family hu hη hηc
  have hfmem : MemLp f q (volume.restrict H.interior) := by
    rw [← hf.nil]
    exact hf.memLp [] (by simp)
  have hfA := admissible_of_memLp H hq hfmem
  obtain ⟨G,hG,hGb⟩ := hb₁ hf ⟨tsupport η,hηc.isCompact,
    fun x hx => by simp [f,image_eq_zero_of_notMem_tsupport hx]⟩
  have he : (L.comp (cutoffLinear η)) u = specialExtension H k f := hL f hfA
  refine ⟨G,?_,?_,?_⟩
  · rw [he]; exact hG
  · rw [he]
    exact specialExtension_on_interior H k f
  · calc _ ≤ ENNReal.ofReal C₁*wkpNorm H.interior q m F := hGb
      _ ≤ ENNReal.ofReal C₁*(ENNReal.ofReal C₀*wkpNorm H.interior q m g) :=
        mul_le_mul_right (hb₀ _ _ _ hu) _
      _ = _ := by
        rw [ENNReal.ofNNReal_toNNReal,ENNReal.ofReal_mul hC₁,mul_assoc]

/-- The full (B.3) norm is finite on the stated fractional family. -/
theorem fractionalSobolevNormOn_ne_top_of_isWkαp {U : Set (Vec d)} {p : ℝ≥0∞}
    {m : ℕ} {α : ℝ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkαp U p m α u g) :
    fractionalSobolevNormOn m α p U g ≠ ⊤ := by
  unfold fractionalSobolevNormOn wkpNorm
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 (fun j hj => ?_),?_⟩
  · exact ENNReal.sum_ne_top.2 fun w _ =>
      (hu.1.memLp (List.ofFn w) (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj))).eLpNorm_ne_top
  · exact ENNReal.sum_ne_top.2 fun w _ => (hu.2 w).ne

/-- Special-domain extension on fixed compactly supported inputs of any
fractional order m+α (0<α<1). The extension map is selected once for the
support set and both integer orders. -/
theorem exists_specialExtension_fractional_supported (H : Depth d) (hd : 0 < d)
    (m : ℕ) {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (K : Set (Vec d)) (hK : IsCompact K) :
    ∃ (E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) (C : ℝ≥0),
      (∀ u g, IsWkp H.interior (ENNReal.ofReal p) m u g → (∀ x ∉ K, u x = 0) →
        ∃ G, IsWkp univ (ENNReal.ofReal p) m (E u) G ∧ EqOn (E u) u H.interior) ∧
      ∀ u g, IsWkαp H.interior (ENNReal.ofReal p) m α u g →
        (∀ l, Measurable (g l)) → (∀ x ∉ K, u x = 0) →
        ∃ G, IsWkαp univ (ENNReal.ofReal p) m α (E u) G ∧ EqOn (E u) u H.interior ∧
          fractionalSobolevNormOn m α (ENNReal.ofReal p) univ G ≤
            C*fractionalSobolevNormOn m α (ENNReal.ofReal p) H.interior g := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  let U := H.interior
  obtain ⟨η,hη,hηc,_,_,hη1⟩ := exists_cutoff_of_isCompact isOpen_univ hK (subset_univ K)
  obtain ⟨E,hE⟩ := exists_specialExtension_cutoff_allOrders H (m+1) hp hη hηc
  obtain ⟨C₀,hE₀⟩ := hE m (Nat.le_succ _)
  obtain ⟨C₁,hE₁⟩ := hE (m+1) le_rfl
  have hE₀' : ∀ u g, IsWkp U q m u g → ∃ G, IsWkp univ q m (E u) G ∧
      wkpNorm univ q m G ≤ C₀*wkpNorm U q m g := by
    intro u g hu
    obtain ⟨G,hG,_,hb⟩ := hE₀ u g hu
    exact ⟨G,hG,hb⟩
  have hE₁' : ∀ u g, IsWkp U q (m+1) u g → ∃ G, IsWkp univ q (m+1) (E u) G ∧
      wkpNorm univ q (m+1) G ≤ C₁*wkpNorm U q (m+1) g := by
    intro u g hu
    obtain ⟨G,hG,_,hb⟩ := hE₁ u g hu
    exact ⟨G,hG,hb⟩
  obtain ⟨L,hL,C₂,happrox⟩ := exists_specialMollifier_oneScale H hp m
  obtain ⟨C₃,hC₃⟩ := exists_extendedDerivative_fractional_bound hd hα hα1 hp hL m
    E hE₀' hE₁' (C₂ := C₂)
  obtain ⟨C₄,hC₄⟩ := exists_lowerDerivative_fractional_bound hd hα hα1 hp m
  let M : ℝ≥0∞ := max 1 ((C₄ : ℝ≥0∞)*C₀)
  let Z := ENNReal.ofReal (1-α)
  let A := (derivativeComponentCount d m : ℝ≥0∞)*Z⁻¹*M^p
  let B : ℝ≥0∞ := ((C₃ : ℝ≥0∞)*(1+A))^p⁻¹
  let C' : ℝ≥0∞ := C₀+(Fintype.card (Fin m → Fin d) : ℝ≥0∞)*B
  have hZ : Z ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hα1)).ne'
  have hZtop : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC' : C' ≠ ⊤ := by
    dsimp [C',B,A,M]
    have hZinv : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ
    finiteness
  have hE_support : ∀ u g, IsWkp U q m u g → (∀ x ∉ K, u x = 0) →
      ∃ G, IsWkp univ q m (E u) G ∧ EqOn (E u) u U := by
    intro u g hu huK
    obtain ⟨G,hG,hEq,_⟩ := hE₀ u g hu
    refine ⟨G,hG,fun x hx => ?_⟩
    rw [hEq hx]
    change u x*η x = u x
    by_cases hxK : x ∈ K
    · rw [(hη1 x hxK).self_of_nhds,mul_one]
    · simp [huK x hxK]
  refine ⟨E,C'.toNNReal,hE_support,fun u g hu hg huK => ?_⟩
  have huC : HasCompactSupport u :=
    hK.of_isClosed_subset (isClosed_tsupport u) (closure_minimal
      (fun x hx => by by_contra hn; exact hx (huK x hn)) hK.isClosed)
  obtain ⟨G,hG,hEq,hGb⟩ := hE₀ u g hu.1
  have he : EqOn (E u) u U := fun x hx => by
    rw [hEq hx]
    change u x*η x = u x
    by_cases hxK : x ∈ K
    · rw [(hη1 x hxK).self_of_nhds,mul_one]
    · simp [huK x hxK]
  let N := fractionalSobolevNormOn m α q U g
  have hN : N ≠ ⊤ := fractionalSobolevNormOn_ne_top_of_isWkαp hu
  have hNW : wkpNorm U q m g ≤ N := le_self_add
  have hlower (l : List (Fin d)) (hl : l.length ≤ m) :
      fractionalSeminormOn α q U (g l) ≤ M*N := by
    rcases lt_or_eq_of_le hl with hlt | heq
    · have hb := hC₄ U u (E u) g G H.interior_open hu.1 hG
        ((ae_restrict_mem H.interior_open.measurableSet).mono fun x hx => (he hx).symm) l hlt
      calc _ ≤ (C₄ : ℝ≥0∞)*(C₀*wkpNorm U q m g) := hb.trans (mul_le_mul_right hGb _)
        _ ≤ M*N := by rw [← mul_assoc]; exact mul_le_mul' (le_max_right _ _) hNW
    · have hs : fractionalSeminormOn α q U (g l) ≤ N := by
        subst m
        refine (show fractionalSeminormOn α q U (g l) ≤
          ∑ w : Fin l.length → Fin d, fractionalSeminormOn α q U (g (List.ofFn w)) by
          simpa only [List.ofFn_get] using (Finset.single_le_sum
            (f := fun w : Fin l.length → Fin d => fractionalSeminormOn α q U (g (List.ofFn w)))
            (fun _ _ => bot_le) (Finset.mem_univ l.get))).trans le_add_self
      exact hs.trans (le_mul_of_one_le_left' (le_max_left _ _))
  have hJ (l : List (Fin d)) (hl : l.length ≤ m) :
      gagliardoIntegral α p U (g l) ≤ Z⁻¹*M^p*N^p := by
    calc gagliardoIntegral α p U (g l) =
        Z⁻¹*(Z*gagliardoIntegral α p U (g l)) := (ENNReal.inv_mul_cancel_left hZ hZtop).symm
      _ ≤ Z⁻¹*(M*N)^p := by
        rw [← fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp0]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (hlower l hl) hp0.le) _
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]
  have hJtotal : (∫⁻ z : Vec d × Vec d, ENNReal.ofReal
        (euclideanNorm (z.1-z.2)^(-((d : ℝ)+α*p)))*derivativePairDensity U p m g z
          ∂(volume.prod volume)) ≤ A*N^p := by
    rw [lintegral_derivativePairDensity_kernel_eq H.interior_open.measurableSet α p m g hg]
    calc _ ≤ ∑ j ∈ Finset.range (m+1), ∑ w : Fin j → Fin d, Z⁻¹*M^p*N^p :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
          hJ (List.ofFn w) (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
          Fintype.card_fin,A,derivativeComponentCount,Nat.cast_sum,Nat.cast_pow,Finset.sum_mul]
        simp_rw [mul_assoc]
  have hApx (t : ℝ) (ht : 0 < t) (ht1 : t < 1) := happrox u g hu.1 hg huC t ht ht1
  have hfrac (l : List (Fin d)) (hl : l.length = m) :
      fractionalSeminormOn α q univ (G l) ≤ B*N := by
    have hh := hC₃ u g G (derivativePairDensity U p m g) ((wkpNorm U q m g)^p)
      hu.1 hG hGb le_rfl (measurable_derivativePairDensity H.interior_open.measurableSet p m hg)
      (derivativePairDensity_diag hp0 m g)
      (fun t ht ht1 => by
        obtain ⟨v,h,hv,_,hb⟩ := hApx t ht ht1
        exact ⟨v,h,hv,hb⟩) l hl
    apply (ENNReal.rpow_le_rpow_iff hp0).1
    refine hh.trans ?_
    calc _ ≤ (C₃ : ℝ≥0∞)*(N^p+A*N^p) :=
        mul_le_mul_right (add_le_add (ENNReal.rpow_le_rpow hNW hp0.le) hJtotal) _
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hp0.ne',ENNReal.rpow_one]
        ring
  have hB : B ≠ ⊤ := by
    dsimp [B,A,M]
    have hZinv : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ
    finiteness
  refine ⟨G,⟨hG,fun w => (hfrac _ (by simp)).trans_lt (ENNReal.mul_lt_top hB.lt_top hN.lt_top)⟩,he,?_⟩
  rw [ENNReal.coe_toNNReal hC']
  unfold fractionalSobolevNormOn
  calc _ ≤ C₀*N + ∑ _w : Fin m → Fin d, B*N :=
      add_le_add (hGb.trans (mul_le_mul_right hNW _)) (Finset.sum_le_sum fun w _ => hfrac _ (by simp))
    _ = _ := by simp [C',Finset.sum_const,nsmul_eq_mul,add_mul,mul_assoc]; rfl

end QSH.SteinLipschitz
