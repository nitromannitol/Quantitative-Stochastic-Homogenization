import QuantitativeStochasticHomogenization.AppE.LemmaE8Region
import QuantitativeStochasticHomogenization.AppE.LemmaE8Interfaces

/-!
# Appendix E: Lemma E.8, Step 1 — the limit `δ → 0`

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, AKM.txt 30672-30676: "This implies that there is a u
satisfying (E.28) such that u_δ converges uniformly to u away from (0, y) and, for any ε > 0,
u_δ → u weakly in H¹_par((ε², ∞) × ℝ^d), and hence u, extended as zero in (−∞, 0) is a continuous
weak solution outside of (0, y)."

* `uDelta_limit` (pole `0`, `d ⩾ 1`): a sequence `δ_k → 0`, solutions `u_k = u_{δ_k}` of (E.34)
  with (E.35), and a limit `u`, continuous on `(0, ∞) × ℝ^d`, such that the continuous
  representatives of `u_k` converge to `u` uniformly on the compacts of `(0, ∞) × ℝ^d`, and `u`
  solves the equation there with a gradient `Du`, the weak gradient of `u(t, ·)` for almost every
  `t > 0`, whose energy on cylinders is at most the `liminf` of those of `∇u_k`. The compactness
  inputs are the library statements `localArzelaAscoli_statement` and
  `weakL2Compactness_statement` (AppE/LemmaE8Interfaces.lean; proved in the library cards of the
  E.8 split), fed by `uDelta_region_bounds`, `uDelta_continuous` and `uDelta_energy_le`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- `IsUDelta` is monotone in the constant of (E.35). -/
theorem IsUDelta.mono {Λ α C C' δ : ℝ} {hδ : 0 < δ} {a : CoefficientField d Λ}
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (h : IsUDelta Λ α C hδ a u)
    (hCC : C ≤ C') : IsUDelta Λ α C' hδ a u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun t ht => (h4 t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have : 0 ≤ (t + δ ^ 2) ^ ((d : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  nlinarith

/-- **Step 1: the limit `δ → 0`** (AKM.txt 30672-30676), at the pole `0`, for `d ⩾ 1`. The
constants `C` (exponent `α`) and `C' α'` (every `α' ∈ (0, Λ⁻¹)`) of (E.35) do not depend on `a`. -/
theorem uDelta_limit (hd : 1 ≤ d) {Λ γ₃ CE : ℝ}
    (hCD : cauchyDirichletBall_existence_statement d Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) (hAA : localArzelaAscoli_statement d)
    (hWL : weakL2Compactness_statement d Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ C' : ℝ → ℝ, ∀ a : CoefficientField d Λ,
    ∃ (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k)
      (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
      (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
      Tendsto δs atTop (𝓝 0) ∧ (∀ k, δs k ≤ 1 / 2) ∧
      (∀ k, IsUDelta Λ α C (hδs k) a (us k)) ∧
      (∀ α' ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ k, IsUDelta Λ α' (C' α') (hδs k) a (us k)) ∧
      (∀ k, ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δs k) →
        (us k).toFun z = 0 ∧ (us k).grad z = 0) ∧
      (∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
        TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K) ∧
      ContinuousOn u (univ ×ˢ Ioi 0) ∧
      IsHalfSpaceParabolicSolution a u Du ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) ∧
      ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ : ℝ, 0 < t₀ →
        ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
          liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq ((us k).grad z)))
            atTop := by
  obtain ⟨δ₀, hδ₀, hE35⟩ := uDelta_E35 (d := d) (Λ := Λ)
  obtain ⟨C₀, hC₀⟩ := hE35 α hα
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  choose! C' hC' using hE35
  refine ⟨C, hC0, C', fun a => ?_⟩
  set δ₁ : ℝ := min (1 / 2) δ₀ with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) hδ₀
  set δs : ℕ → ℝ := fun k => δ₁ * (1 / ((k : ℝ) + 1)) with hδsdef
  have hδs : ∀ k, 0 < δs k := fun k => mul_pos hδ₁0 (by positivity)
  have hδsle : ∀ k, δs k ≤ δ₁ := fun k => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    calc δs k = δ₁ * (1 / ((k : ℝ) + 1)) := rfl
      _ ≤ δ₁ * 1 := mul_le_mul_of_nonneg_left h1 hδ₁0.le
      _ = δ₁ := mul_one _
  have hδslim : Tendsto δs atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ₁
    rwa [mul_zero] at h
  have hex : ∀ k, ∃ u : PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0),
      IsParabolicSolution a (ball (0 : Vec d) (1 / δs k)) (Ici 0) u (fun _ => 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) (1 / δs k)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) ∧
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δs k))),
        u.toFun (x, 0) = gammaDelta (hδs k) x) ∧
      ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δs k) → u.toFun z = 0 ∧ u.grad z = 0 :=
    fun k => exists_uDelta hd hCD a (hδs k)
  choose us hsol hH01 hinit hext using hex
  have hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k) := fun k =>
    IsUDelta.mono ⟨hsol k, hH01 k, hinit k, hC₀ (δs k) (hδs k)
      ((hδsle k).trans (min_le_right _ _)) a (us k) (hsol k) (hH01 k) (hinit k)
      (fun z hz => (hext k z hz).1)⟩ (le_max_left _ _)
  have hE3 : propositionE3_balls_statement d Λ := ⟨γ₃, hγ₃, CE, hC⟩
  set β : ℝ := min γ₃ 1
  have hβ : 0 < β := lt_min hγ₃ one_pos
  set f : ℕ → Vec d × ℝ → ℝ := fun k => HolderRep.holderRep (us k).toFun with hfdef
  -- the hypothesis of the local Arzelà–Ascoli theorem
  have hbounds : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → ∃ M : ℝ, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∀ z ∈ K, ∀ w ∈ K, |f k z| ≤ M ∧ |f k z - f k w| ≤ M * parabolicDist z w ^ β := by
    intro K hKΩ hK
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, 0, fun k _ z hz => by simp [hKe] at hz⟩
    obtain ⟨R₁, hR₁⟩ := hK.exists_bound_of_continuousOn
      (continuous_euclideanNorm.comp continuous_fst).continuousOn
    obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMinOn hKne continuous_snd.continuousOn
    set t₀ : ℝ := z₀.2
    have ht₀ : 0 < t₀ := (hKΩ hz₀K).2
    set R₀ : ℝ := max R₁ 0
    set ε : ℝ := min 1 (Real.sqrt t₀)
    have hε : 0 < ε := lt_min one_pos (Real.sqrt_pos.2 ht₀)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ^ 2 ≤ t₀ := by
      have h := pow_le_pow_left₀ hε.le (min_le_right 1 (Real.sqrt t₀)) 2
      rwa [Real.sq_sqrt ht₀.le] at h
    obtain ⟨M, hM⟩ := uDelta_region_bounds hγ₃ hC hα.1 hε hε1 (α := α) (C := C) (d := d)
    have hc : 0 < min (ε / 2) (1 / (R₀ + 3)) :=
      lt_min (by positivity) (one_div_pos.2 (by linarith [le_max_right R₁ 0]))
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hδslim.eventually (Iic_mem_nhds hc))
    refine ⟨M, k₀, fun k hk z hz w hw => ?_⟩
    have hδk : δs k ≤ min (ε / 2) (1 / (R₀ + 3)) := hk₀ k hk
    have hreg : ∀ p ∈ K, p ∈ regionE8 (d := d) ε R₀ := fun p hp =>
      ⟨((le_abs_self _).trans (by simpa using hR₁ p hp)).trans (le_max_left _ _),
        (hKΩ hp).2, Or.inr (hε2.trans (isMinOn_iff.1 hz₀ p hp))⟩
    exact hM R₀ (le_max_right _ _) (δs k) (hδs k) (hδk.trans (min_le_left _ _))
      (hδk.trans (min_le_right _ _)) a (us k) (hU k) z (hreg z hz) w (hreg w hw)
  obtain ⟨φ, g, hφ, hgc, hconv⟩ := hAA (univ ×ˢ Ioi 0) (isOpen_univ.prod isOpen_Ioi) β hβ f hbounds
  have hδφ : Tendsto (fun k => δs (φ k)) atTop (𝓝 0) := hδslim.comp hφ.tendsto_atTop
  -- the hypotheses of the passage to the limit in the equation
  have hsolk : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∀ᶠ k in atTop,
      ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
        v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] f (φ k) ∧
        (∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = (us (φ k)).grad z) ∧
        IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁) v (fun _ => 0) := by
    intro R hR t₀ t₁ ht₀ _
    filter_upwards [hδφ.eventually (Iic_mem_nhds (one_div_pos.2 hR))] with k hk
    have hRk : R ≤ 1 / δs (φ k) := (le_one_div hR (hδs _)).2 hk
    have hsub : ball (0 : Vec d) R ⊆ ball (0 : Vec d) (1 / δs (φ k)) := fun y hy =>
      lt_of_lt_of_le hy hRk
    have hJ : Icc t₀ t₁ ⊆ Ici (0 : ℝ) := fun τ hτ => mem_Ici.2 (ht₀.le.trans hτ.1)
    have hδ1 : δs (φ k) < 1 := ((hδsle _).trans (min_le_left _ _)).trans_lt (by norm_num)
    have hcont := uDelta_continuous (hδs (φ k)) hE3 hδ1 a (hsol (φ k)) (hH01 (φ k)) (hinit (φ k))
    refine ⟨PDE.Parabolic.NashLower.restrictParH1 hsub hJ (us (φ k)), ?_, fun z _ => rfl,
      E7.isParabolicSolution_restrict hsub hJ (hsol (φ k))⟩
    have hsub2 : ball (0 : Vec d) R ×ˢ Icc t₀ t₁ ⊆ ball (0 : Vec d) (1 / δs (φ k)) ×ˢ Ioi 0 :=
      prod_mono hsub fun τ hτ => lt_of_lt_of_le ht₀ hτ.1
    exact (ae_restrict_of_ae_restrict_of_subset hsub2 hcont.2).mono fun z hz => hz.symm
  have henergy : ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq ((us (φ k)).grad z)) ≤
        ENNReal.ofReal M := by
    intro R hR t₀ t₁ ht₀ ht
    refine ⟨((t₀ ^ ((d : ℝ) / 2)) ^ 2)⁻¹ * (C * 2 * (t₁ + 2) ^ ((d : ℝ) / 4)) ^ 2, ?_⟩
    filter_upwards [hδφ.eventually (Iic_mem_nhds (one_div_pos.2 hR))] with k hk
    exact uDelta_energy_le hα.1.le hC0 (hδs _).le
      (((hδsle _).trans (min_le_left _ _)).trans (by norm_num)) ht₀ ht.le
      ((le_one_div hR (hδs _)).2 hk) (hU (φ k)).2.2.2
  obtain ⟨Du, hsolDu, hgrad, hen⟩ := hWL a (fun k => f (φ k)) (fun k => (us (φ k)).grad) g hsolk
    henergy hgc fun K hK hKc => hconv K hK hKc
  refine ⟨fun k => δs (φ k), fun k => hδs (φ k), fun k => us (φ k), g, Du, hδφ,
    fun k => (hδsle _).trans (min_le_left _ _), fun k => hU (φ k), fun α' hα' k => ?_,
    fun k => hext (φ k),
    hconv, hgc, hsolDu, hgrad, hen⟩
  exact ⟨hsol (φ k), hH01 (φ k), hinit (φ k), hC' α' hα' (δs (φ k)) (hδs (φ k))
    ((hδsle _).trans (min_le_right _ _)) a (us (φ k)) (hsol (φ k)) (hH01 (φ k)) (hinit (φ k))
    (fun z hz => (hext (φ k) z hz).1)⟩

end E8

end QSH
