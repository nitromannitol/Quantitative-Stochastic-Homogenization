import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Borel
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Transfer

/-!
# Theorem 5.32: the measurable embedding of `H^{-γ}_loc(ℝ^d; ℝ^d)` into `ℝ^ℕ`

For the measurability of every version of the random fields of Theorem 5.32 and for the
convergence in law (the finite-dimensional pairings determine a law on `H^{-γ}_loc`):

* `exists_hMinusLoc_measurableEmbedding`: for `γ ≥ 0` and `d ≥ 1` there are test fields `G_k`,
  `k ∈ ℕ`, such that `u ↦ (⟨u, G_k⟩)_k` is a measurable embedding of `H^{-γ}_loc` into `ℝ^ℕ`. The
  family is the separating family of `exists_hMinusLoc_borel_eq_iSup_comap`; the map is continuous
  and injective on a Polish space (Lusin–Souslin).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Countably many pairings embed `H^{-γ}_loc` measurably into `ℝ^ℕ`** (`γ ≥ 0`, `d ≥ 1`):
the separating family of `exists_hMinusLoc_borel_eq_iSup_comap`, and Lusin–Souslin. -/
theorem exists_hMinusLoc_measurableEmbedding (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ G : ℕ → TestVecField d,
      MeasurableEmbedding fun u : HMinusLoc γ d => fun k => u.1 (G k) := by
  obtain ⟨G, hsep, -⟩ := exists_hMinusLoc_borel_eq_iSup_comap hd hγ
  have := hMinusLoc_secondCountableTopology hd hγ
  have : TopologicalSpace.IsCompletelyMetrizableSpace (HMinusLoc γ d) :=
    ⟨⟨hMinusLocMetricSpace hγ, rfl, hMinusLoc_completeSpace hγ⟩⟩
  exact ⟨G, (continuous_pi fun k => continuous_hMinusLoc_apply hγ (G k)).measurableEmbedding
    fun u v h => hsep u v fun k => congrFun h k⟩

/-- A family of measurable pairings has an `H^{-γ}_loc` version if its finite-dimensional laws
are those of an `H^{-γ}_loc` random element. Apply the measurable inverse of the separating
pairings. For any additional test, transfer the almost sure identity with those pairings
and that test jointly. -/
theorem exists_hMinusLoc_version_of_map_fin_eq (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P']
    {X : TestVecField d → Ω → ℝ} (hX : ∀ g, Measurable (X g))
    {Y' : Ω' → HMinusLoc γ d} (hY' : Measurable Y')
    (hlaw : ∀ (n : ℕ) (F : Fin n → TestVecField d),
      P'.map (fun o j => (Y' o).1 (F j)) = P.map (fun o j => X (F j) o)) :
    ∃ Y : Ω → HMinusLoc γ d, Measurable Y ∧
      ∀ g : TestVecField d, (fun o => (Y o).1 g) =ᵐ[P] X g := by
  obtain ⟨G, hG⟩ := exists_hMinusLoc_measurableEmbedding hd hγ
  have : Nonempty (HMinusLoc γ d) :=
    ⟨⟨0, fun n => by rw [negSobolevBallNorm_zero]; exact ENNReal.zero_ne_top⟩⟩
  refine ⟨fun o => hG.invFun (fun k => X (G k) o),
    hG.measurable_invFun.comp (measurable_pi_iff.2 fun k => hX (G k)), fun g => ?_⟩
  let F : Option ℕ → TestVecField d := fun
    | none => g
    | some k => G k
  let S : Set (Option ℕ → ℝ) :=
    {v | (hG.invFun (fun k => v (some k))).1 g = v none}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((continuous_hMinusLoc_apply hγ g).measurable.comp
      (hG.measurable_invFun.comp (measurable_pi_iff.2 fun k => measurable_pi_apply (some k))))
    (measurable_pi_apply none)
  have h := WhiteNoise.ae_pi_mem_of_map_fin_eq
    (X := fun i o => (Y' o).1 (F i)) (X' := fun i o => X (F i) o)
    (fun i => (continuous_hMinusLoc_apply hγ (F i)).measurable.comp hY')
    (fun i => hX (F i)) (fun n J => hlaw n (F ∘ J)) hS
    (Filter.Eventually.of_forall fun o => by
      change (hG.invFun (fun k => (Y' o).1 (G k))).1 g = (Y' o).1 g
      rw [hG.leftInverse_invFun (Y' o)])
  exact h

end QSH
