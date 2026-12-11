import QuantitativeStochasticHomogenization.AppE.LemmaE8E31
import QuantitativeStochasticHomogenization.AppE.LocalArzelaAscoliInterface
import QuantitativeStochasticHomogenization.AppE.WeakL2CompactnessAssembly

/-!
# Appendix E: Lemma E.8 at the pole `0` — the limit with every clause

Armstrong–Kuusi–Mourrat, Lemma E.8 (AKM.txt 30603-30660) and its proof (AKM.txt 30661-30752),
at the pole `0`, `d ⩾ 1`: `exists_limit_with_column` collects

* the limit of Step 1 and the clauses (E.27), (E.29), (E.30), (E.32)-(E.33)
  (`exists_limit_partial`, with the compactness inputs `localArzelaAscoli`, `weakL2Compactness`);
* the gradient changed on a null set of times so that it is the weak gradient of `u(t, ·)` at every
  `t > 0` (`exists_slice_grad`, `exists_regrad`; filled gap);
* (E.28) (`limit_E28`, with `β = min γ₃ ½`) and (E.31) (`E31_every`) for the new gradient.

The constants `C α = max(C_{(E.30)}(α), C_{(E.31)}(α))` do not depend on the coefficient field.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **Lemma E.8 at the pole `0` with the sequence of Step 1** (R1): the constants `β`, `C`, `C'`
are chosen before the coefficient field `a`; for each `a`, the sequence `u_{δ_k}` of Step 1
converges to `u`, and `(u, Du)` satisfies every clause of Lemma E.8 at the pole `0` (the body of
`lemmaE8_statement` with `y = 0`). -/
theorem exists_limit_with_column (hd : 1 ≤ d) {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ)
    (hCD : cauchyDirichletBall_existence_statement d Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∃ C C' : ℝ → ℝ, ∀ a : CoefficientField d Λ,
      ∃ (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k)
        (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
        (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
      Tendsto δs atTop (𝓝 0) ∧ (∀ k, δs k ≤ 1 / 2) ∧
      (∀ α' ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ k, IsUDelta Λ α' (C' α') (hδs k) a (us k)) ∧
      (∀ k, ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δs k) →
        (us k).toFun z = 0 ∧ (us k).grad z = 0) ∧
      (∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
        TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K) ∧
      -- (E.27)
      (∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z) ∧ IsHalfSpaceParabolicSolution a u Du ∧
      HasInitialDirac u 0 ∧
      (∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) ∧
      -- (E.28)
      (∀ ε : ℝ, 0 < ε →
        (∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, ε ^ 2 < t₀ → t₀ < t₁ →
          ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
            ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.toFun z = u z ∧ v.grad z = Du z) ∧
        (∀ R : ℝ, 0 < R → ∀ t₁ : ℝ, 0 < t₁ →
          ∃ v : PDE.ParH1Function (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε})
              (Ioc 0 t₁),
            ∀ z ∈ (ball (0 : Vec d) R \ {x : Vec d | euclideanNorm (x - 0) ≤ ε}) ×ˢ Ioc 0 t₁,
              v.toFun z = u z ∧ v.grad z = Du z) ∧
        IsParabolicHolder β ((univ ×ˢ Ioi 0) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2))) u) ∧
      (∀ t : ℝ, 0 < t →
        -- (E.29)
        ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 ∧
        ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ x : Vec d,
          -- (E.30)
          |u (x, t)| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t)) ∧
          -- (E.31)
          (∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
            ENNReal.ofReal r *
                normalizedLqNorm (ball x r) 2
                  (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
              ENNReal.ofReal
                (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t))))) ∧
      -- (E.32)–(E.33)
      ∀ (f : Vec d → ℝ) (k : ℝ), 0 < k → Integrable f volume →
        Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - 0))) volume →
        Tendsto (fun h => ⨍ x in ball 0 h, |f x - f 0|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun t => ∫ x, u (x, t) * f x) (𝓝[>] 0) (𝓝 (f 0)) := by
  have hd0 : 0 < d := hd
  have hΛ0 : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨Cf, C'f, hlim⟩ := exists_limit_partial hd hΛ hCD hγ₃ hC (localArzelaAscoli d)
    (weakL2Compactness d Λ)
  -- the exponent `α₁ = (α + Λ⁻¹)/2` and the constant `K = max (Cf α₁) 0` of (E.30) used below
  set A : ℝ → ℝ := fun α => (α + Λ⁻¹) / 2 with hAdef
  have hA : ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, A α ∈ Ioo (0 : ℝ) Λ⁻¹ ∧ α < A α := fun α hα =>
    ⟨⟨by simp only [A]; linarith [hα.1], by simp only [A]; linarith [hα.2]⟩,
      by simp only [A]; linarith [hα.2]⟩
  have h31 : ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ)
      (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
      IsHalfSpaceParabolicSolution a u Du → ContinuousOn u (univ ×ˢ Ioi 0) →
      (∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        |u (x, t)| ≤ max (Cf (A α)) 0 * t ^ (-(d : ℝ) / 2) *
          Real.exp (-A α * euclideanSq (x - 0) / (4 * t))) →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
        ENNReal.ofReal r *
            normalizedLqNorm (ball x r) 2 (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t))) :=
    fun α hα => E31_every hd0 hΛ (le_max_right _ _) hα.1 (hA α hα).2
  choose! C31 hC31pos hC31 using h31
  refine ⟨min γ₃ (1 / 2), ⟨lt_min hγ₃ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun α => max (Cf α) (C31 α), C'f, fun a => ?_⟩
  obtain ⟨δs, hδs, us, u, Du, hl, hδ2, hU', hext, hconv, hcont, hgr, hen, hnn, hsol, hdirac,
    hmg, hE33⟩ := hlim a
  -- (E.30) with the constant `max (Cf α) 0`
  have hbdK : ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ max (Cf α) 0 * t ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - 0) / (4 * t)) := by
    intro α hα t ht x
    refine ((hmg t ht).2 α hα x).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- the gradient at every time
  set α₀ : ℝ := Λ⁻¹ / 2 with hα₀def
  have hα₀ : α₀ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by simp only [α₀]; linarith⟩
  have hex : ∀ t : ℝ, 0 < t → ∃ G : Vec d → Vec d, HasWeakGradient univ (PDE.parSlice u t) G :=
    fun t ht => exists_slice_grad hd0 hΛ (le_max_right _ _) hα₀.1.le hsol hcont hgr
      (hbdK α₀ hα₀) ht
  obtain ⟨Du', hsol', hW', hae'⟩ := exists_regrad hsol hgr hex
  have hgr' : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du' t) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hW' t ht)
  have hen' : ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ : ℝ, 0 < t₀ →
      ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du' z)) ≤
        liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq ((us k).grad z)))
          atTop := by
    intro U hUo hUb t₀ t₁ ht₀
    have hm : MeasurableSet (U ×ˢ Icc t₀ t₁) := hUo.measurableSet.prod measurableSet_Icc
    have he : ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du' z)) =
        ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae', ae_restrict_mem hm] with z h hz
      rw [h (lt_of_lt_of_le ht₀ hz.2.1)]
    rw [he]
    exact hen U hUo hUb t₀ t₁ ht₀
  have hE28 := limit_E28 hγ₃ hC hα₀.1 (le_max_right (C'f α₀) 0) (le_max_right (Cf α₀) 0) δs hδs
    hl hδ2 a us (fun k => (hU' α₀ hα₀ k).mono (le_max_left _ _)) u Du' hconv hcont hsol' hgr'
    hen' (hbdK α₀ hα₀)
  refine ⟨δs, hδs, us, u, Du', hl, hδ2, hU', hext, hconv, hnn, hsol', hdirac, hW', hE28,
    fun t ht => ⟨(hmg t ht).1, fun α hα x => ⟨?_, fun r hr => ?_⟩⟩, hE33⟩
  · refine ((hmg t ht).2 α hα x).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (hC31 α hα a u Du' hsol' hcont hW' (hbdK (A α) (hA α hα).1) t ht x r hr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end E8

end QSH
