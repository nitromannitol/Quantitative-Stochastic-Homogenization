import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTaylorPolynomial
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitHigherDerivative

/-!
# Lemma 8.11: from the bounds of the full derivatives to the bounds of the Taylor remainder

Armstrong–Kuusi–Mourrat, Section 8.3, Lemma 8.11 and Exercise 8.10 (AKM 19733-19735: "Apply (8.30)
and Taylor's remainder theorem to get the desired estimate"). The remainder of the parabolic
Taylor polynomial (`CaloricTaylor.exists_caloricTaylorPolynomial`) is controlled by the spatial
derivatives of the time derivatives `∂ₜᵐ v` along the time slices (its hypothesis `hM`), while
the interior estimate (8.30) at unit scale (`exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le`)
bounds the full space-time derivatives `‖Dⁿ v‖`. The print speaks of "the derivatives of `w`"
without distinguishing the two; the comparison is a filled gap:

* `norm_iteratedFDeriv_slice_le`: the `j`-th derivative of the slice `y ↦ F(y, t)` is the `j`-th
  derivative of `F` restricted to the spatial directions, so its norm is at most `‖DʲF(x, t)‖`;
* `norm_iteratedFDeriv_parTimeDeriv_le`: `∂ₜF = Df(·)(0, 1)`, so `‖Dʲ∂ₜF‖ ≤ ‖Dʲ⁺¹F‖`;
* `norm_iteratedFDeriv_slice_timeDerivIter_le`: together, `‖Dʲ_y ∂ₜᵐ F(x, t)‖ ≤ ‖Dʲ⁺ᵐF(x, t)‖`;
* `timeDerivIter_slice_bound_of_norm_iteratedFDeriv_le`: bounds `‖Dⁿ v‖ ≤ M` for `n ≤ k + 2`
  give the hypothesis `hM` of `exists_caloricTaylorPolynomial`;
* `exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral`: with (8.30) at unit scale,
  the commutator integral of `w` satisfies `hM` with `M = C(k, d) ∫_{Q_1} |w|`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

namespace CaloricTaylor

variable {d : ℕ} {N : Set (Vec d × ℝ)}

/-- **Spatial slices.** For `F` smooth on an open set containing `(x, t)`, the `j`-th derivative
of `y ↦ F(y, t)` at `x` is `DʲF(x, t)` restricted to the directions `(h, 0)`, so its norm is at
most `‖DʲF(x, t)‖`. -/
theorem norm_iteratedFDeriv_slice_le (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {x : Vec d} {t : ℝ} (hz : (x, t) ∈ N) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => F (y, t)) x‖ ≤ ‖iteratedFDeriv ℝ j F (x, t)‖ := by
  set a : Vec d × ℝ := ((0 : Vec d), t) with ha
  set s : Set (Vec d × ℝ) := (fun q => q + a) ⁻¹' N with hsdef
  have hs : IsOpen s := hN.preimage (continuous_id.add continuous_const)
  have hFt : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => F (q + a)) s :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hq => hq
  set g : Vec d →L[ℝ] Vec d × ℝ := ContinuousLinearMap.inl ℝ (Vec d) ℝ with hg
  have hslice : (fun y => F (y, t)) = (fun q => F (q + a)) ∘ g := by
    funext y
    simp [hg, ha]
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hx : g x ∈ s := by
    show g x + a ∈ N
    simpa [hg, ha] using hz
  have h := g.iteratedFDerivWithin_comp_right hFt hs.uniqueDiffOn hgs.uniqueDiffOn hx (i := j)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hgs hx, iteratedFDerivWithin_of_isOpen j hs hx,
    ← hslice, iteratedFDeriv_comp_add_right] at h
  have hxa : g x + a = (x, t) := by simp [hg, ha]
  rw [h, hxa]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin j, ‖g‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ (Vec d) ℝ)
  calc ‖iteratedFDeriv ℝ j F (x, t)‖ * ∏ _i : Fin j, ‖g‖
      ≤ ‖iteratedFDeriv ℝ j F (x, t)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _

/-- **One time derivative.** For `F` smooth on an open set containing `z`, `∂ₜF = DF(·)(0, 1)`,
so `‖Dʲ(∂ₜF)(z)‖ ≤ ‖Dʲ⁺¹F(z)‖`. -/
theorem norm_iteratedFDeriv_parTimeDeriv_le (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {z : Vec d × ℝ} (hz : z ∈ N) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (PDE.parTimeDeriv F) z‖ ≤ ‖iteratedFDeriv ℝ (j + 1) F z‖ := by
  set L : ((Vec d × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : Vec d), (1 : ℝ)) with hL
  have hT : PDE.parTimeDeriv F = ⇑L ∘ fderiv ℝ F := rfl
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F) z :=
    (hF.contDiffAt (hN.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  rw [hT, L.iteratedFDeriv_comp_left hf (i := j) (by exact_mod_cast le_top),
    ← norm_iteratedFDeriv_fderiv]
  set A := iteratedFDeriv ℝ j (fderiv ℝ F) z with hA
  have h01 : ‖((0 : Vec d), (1 : ℝ))‖ ≤ 1 := by simp
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun u => ?_
  rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hL,
    ContinuousLinearMap.apply_apply]
  calc ‖A u ((0 : Vec d), (1 : ℝ))‖ ≤ ‖A u‖ * ‖((0 : Vec d), (1 : ℝ))‖ := (A u).le_opNorm _
    _ ≤ ‖A u‖ * 1 := mul_le_mul_of_nonneg_left h01 (norm_nonneg _)
    _ = ‖A u‖ := mul_one _
    _ ≤ ‖A‖ * ∏ i, ‖u i‖ := A.le_opNorm u

/-- **Time derivatives.** `‖Dʲ(∂ₜᵐF)(z)‖ ≤ ‖Dʲ⁺ᵐF(z)‖` for `F` smooth on an open set containing
`z`. -/
theorem norm_iteratedFDeriv_timeDerivIter_le (hN : IsOpen N) (m : ℕ) :
    ∀ {F : Vec d × ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F N → ∀ {z : Vec d × ℝ}, z ∈ N → ∀ j : ℕ,
      ‖iteratedFDeriv ℝ j (timeDerivIter m F) z‖ ≤ ‖iteratedFDeriv ℝ (j + m) F z‖ := by
  induction m with
  | zero =>
    intro F _ z _ j
    rfl
  | succ m ih =>
    intro F hF z hz j
    have he : timeDerivIter (m + 1) F = timeDerivIter m (PDE.parTimeDeriv F) :=
      Function.iterate_succ_apply _ _ _
    rw [he]
    exact (ih (contDiffOn_parTimeDeriv hN hF) hz j).trans
      (norm_iteratedFDeriv_parTimeDeriv_le hN hF hz (j + m))

/-- **The slice derivatives of `∂ₜᵐF` by the full derivatives** (filled gap):
`‖Dʲ_y ∂ₜᵐF(x, t)‖ ≤ ‖Dʲ⁺ᵐF(x, t)‖` for `F` smooth on an open set containing `(x, t)`. -/
theorem norm_iteratedFDeriv_slice_timeDerivIter_le (hN : IsOpen N) {F : Vec d × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {z : Vec d × ℝ} (hz : z ∈ N) (m j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m F (y, z.2)) z.1‖ ≤
      ‖iteratedFDeriv ℝ (j + m) F z‖ :=
  (norm_iteratedFDeriv_slice_le hN (contDiffOn_timeDerivIter hN m hF) (x := z.1) (t := z.2) hz
    j).trans
    (norm_iteratedFDeriv_timeDerivIter_le hN m hF hz j)

/-- **The hypothesis `hM` of `exists_caloricTaylorPolynomial` from bounds of the full
derivatives**: if `‖Dⁿv‖ ≤ M` on the cutoff neighborhood for every `n ≤ k + 2`, then the slice
derivatives `Dʲ_y ∂ₜᵐ v` with `2m + j ≤ k + 2` are bounded by `M` there. -/
theorem timeDerivIter_slice_bound_of_norm_iteratedFDeriv_le {k : ℕ} {M : ℝ}
    {v : Vec d × ℝ → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (caloricUnitCutoffNeighborhood d))
    (hb : ∀ n ≤ k + 2, ∀ z ∈ caloricUnitCutoffNeighborhood d, ‖iteratedFDeriv ℝ n v z‖ ≤ M) :
    ∀ m j : ℕ, 2 * m + j ≤ k + 2 → ∀ z ∈ caloricUnitCutoffNeighborhood d,
      ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m v (y, z.2)) z.1‖ ≤ M :=
  fun m j hmj z hz => (norm_iteratedFDeriv_slice_timeDerivIter_le
    (isOpen_caloricUnitCutoffNeighborhood d) hv hz m j).trans (hb (j + m) (by omega) z hz)

/-- **(8.30) at unit scale feeds the Taylor remainder**: there is `C(k, d)` such that, for every
`w` integrable on `Q_1`, the commutator integral `v` of `w` is smooth on the cutoff neighborhood
and satisfies the hypothesis `hM` of `exists_caloricTaylorPolynomial` with
`M = C ∫_{Q_1} |w|`. -/
theorem exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Vec d × ℝ → ℝ,
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ContDiffOn ℝ (⊤ : ℕ∞) (caloricUnitCommutatorIntegral w)
          (caloricUnitCutoffNeighborhood d) ∧
        ∀ m j : ℕ, 2 * m + j ≤ k + 2 → ∀ z ∈ caloricUnitCutoffNeighborhood d,
          ‖iteratedFDeriv ℝ j (fun y => timeDerivIter m (caloricUnitCommutatorIntegral w)
            (y, z.2)) z.1‖ ≤ C * ∫ x in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w x| := by
  choose C hC0 hC using fun n => exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le d n
  refine ⟨∑ n ∈ Finset.range (k + 3), C n,
    Finset.sum_pos (fun n _ => hC0 n) ⟨0, by simp⟩, fun w hw => ?_⟩
  have hv := contDiffOn_infty_caloricUnitCommutatorIntegral hw
  refine ⟨hv, timeDerivIter_slice_bound_of_norm_iteratedFDeriv_le hv fun n hn z hz => ?_⟩
  have hI : 0 ≤ ∫ x in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w x| :=
    integral_nonneg fun _ => abs_nonneg _
  have hCn : C n ≤ ∑ n ∈ Finset.range (k + 3), C n :=
    Finset.single_le_sum (fun i _ => (hC0 i).le) (Finset.mem_range.mpr (by omega))
  exact (hC n w hw z hz).trans (mul_le_mul_of_nonneg_right hCn hI)

end CaloricTaylor

end QSH
