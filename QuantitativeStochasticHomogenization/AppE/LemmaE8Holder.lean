import QuantitativeStochasticHomogenization.AppE.LemmaE8Region

/-!
# Appendix E: Lemma E.8 — the Hölder clause of (E.28) for the limit

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, AKM.txt 30671-30676: "the norm of u_δ in the
parabolic Hölder space away from (0, y) is uniformly bounded in δ ... This implies that there is a u
satisfying (E.28)".

* `limit_region_bounds`: the bounds of `uDelta_region_bounds` (sup and Hölder with exponent
  `min γ₃ 1`, constant independent of `δ` and of the radius `R₀`) pass to the pointwise limit `u`
  on `(ℝ^d × (0, ∞)) \ (B_ε × (0, ε²))`.
* `limit_isParabolicHolder`: `u ∈ C^{0,β'}_par` there with `β' = min γ₃ ½ < 1` (pairs at distance
  `> 1` by the sup bound).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **The bounds of `uDelta_region_bounds` for the limit** on
`(ℝ^d × (0, ∞)) \ (B_ε × (0, ε²))` (AKM.txt 30671-30676). -/
theorem limit_region_bounds {Λ γ₃ CE : ℝ} (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C : ℝ} (hα : 0 < α) (δs : ℕ → ℝ)
    (hδs : ∀ k, 0 < δs k) (hlim : Tendsto δs atTop (𝓝 0)) (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (u : Vec d × ℝ → ℝ)
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ (univ ×ˢ Ioi (0 : ℝ)) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2)),
      ∀ w ∈ (univ ×ˢ Ioi (0 : ℝ)) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2)),
        |u z| ≤ M ∧ |u z - u w| ≤ M * parabolicDist z w ^ min γ₃ 1 := by
  set ε' : ℝ := min ε 1 with hε'def
  have hε' : 0 < ε' := lt_min hε one_pos
  obtain ⟨M, hM⟩ := uDelta_region_bounds hγ₃ hC hα hε' (min_le_right _ _) (α := α) (C := C)
    (d := d)
  have hmemR : ∀ z ∈ (univ ×ˢ Ioi (0 : ℝ)) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2)), ∀ R₀ : ℝ,
      euclideanNorm z.1 ≤ R₀ → z ∈ regionE8 ε' R₀ := by
    rintro ⟨x, t⟩ ⟨⟨-, ht⟩, hnot⟩ R₀ hR₀
    refine ⟨hR₀, ht, ?_⟩
    by_contra h
    push Not at h
    apply hnot
    refine ⟨?_, ht, ?_⟩
    · show euclideanNorm (x - 0) < ε
      rw [sub_zero]
      exact h.1.trans_le (min_le_left _ _)
    · have : ε' ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hε'.le (min_le_left _ _) 2
      exact lt_of_lt_of_le h.2 this
  have hpt : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ),
      Tendsto (fun k => HolderRep.holderRep (us k).toFun z) atTop (𝓝 (u z)) := fun z hz =>
    (hconv {z} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at (mem_singleton _)
  refine ⟨max M 0, le_max_right _ _, fun z hz w hw => ?_⟩
  set R₀ : ℝ := max (euclideanNorm z.1) (euclideanNorm w.1)
  have hR₀ : 0 ≤ R₀ := le_max_of_le_left (Real.sqrt_nonneg _)
  have hzR := hmemR z hz R₀ (le_max_left _ _)
  have hwR := hmemR w hw R₀ (le_max_right _ _)
  have hev : ∀ᶠ k in atTop, δs k ≤ ε' / 2 ∧ δs k ≤ 1 / (R₀ + 3) :=
    (hlim.eventually (Iic_mem_nhds (by positivity))).and
      (hlim.eventually (Iic_mem_nhds (by positivity)))
  have hbk : ∀ᶠ k in atTop, |HolderRep.holderRep (us k).toFun z| ≤ M ∧
      |HolderRep.holderRep (us k).toFun z - HolderRep.holderRep (us k).toFun w| ≤
        M * parabolicDist z w ^ min γ₃ 1 := by
    filter_upwards [hev] with k hk
    exact hM R₀ hR₀ (δs k) (hδs k) hk.1 hk.2 a (us k) (hU k) z hzR w hwR
  have hz' := hpt z hz.1
  have hw' := hpt w hw.1
  have hD : 0 ≤ parabolicDist z w ^ min γ₃ 1 :=
    Real.rpow_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _
  exact ⟨(le_of_tendsto ((continuous_abs.tendsto _).comp hz') (hbk.mono fun k hk => hk.1)).trans
      (le_max_left _ _),
    (le_of_tendsto ((continuous_abs.tendsto _).comp (hz'.sub hw')) (hbk.mono fun k hk => hk.2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)⟩

/-- **The Hölder clause of (E.28) for the limit**: `u ∈ C^{0,β'}_par` on
`(ℝ^d × (0, ∞)) \ (B_ε × (0, ε²))` with `β' = min γ₃ ½ ∈ (0, 1)`. -/
theorem limit_isParabolicHolder {Λ γ₃ CE : ℝ} (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) {α C : ℝ} (hα : 0 < α) (δs : ℕ → ℝ)
    (hδs : ∀ k, 0 < δs k) (hlim : Tendsto δs atTop (𝓝 0)) (a : CoefficientField d Λ)
    (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
    (hU : ∀ k, IsUDelta Λ α C (hδs k) a (us k)) (u : Vec d × ℝ → ℝ)
    (hconv : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
      TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K)
    (hcont : ContinuousOn u (univ ×ˢ Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    IsParabolicHolder (min γ₃ (1 / 2))
      ((univ ×ˢ Ioi (0 : ℝ)) \ (ball (0 : Vec d) ε ×ˢ Ioo 0 (ε ^ 2))) u := by
  obtain ⟨M, hM0, hM⟩ := limit_region_bounds hγ₃ hC hα δs hδs hlim a us hU u hconv hε
  set β' : ℝ := min γ₃ (1 / 2) with hβ'def
  have hβ'0 : 0 < β' := lt_min hγ₃ (by norm_num)
  have hββ' : β' ≤ min γ₃ 1 := min_le_min le_rfl (by norm_num)
  refine ⟨hcont.mono sdiff_subset, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt (iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (hM z hz z hz).1)
      ENNReal.ofReal_lt_top
  · refine lt_of_le_of_lt (iSup₂_le fun z hz => iSup₂_le fun w hw =>
      ENNReal.ofReal_le_ofReal (?_ : _ ≤ 2 * M)) ENNReal.ofReal_lt_top
    set D : ℝ := parabolicDist z w with hDdef
    have hD : 0 ≤ D := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rcases (Real.rpow_nonneg hD β').eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]
      positivity
    have hDpos : 0 < D := by
      rcases hD.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow hβ'0.ne'] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact h
    rw [div_le_iff₀ hpos]
    obtain ⟨hz1, hzw⟩ := hM z hz w hw
    by_cases hD1 : D ≤ 1
    · calc |u z - u w| ≤ M * D ^ min γ₃ 1 := hzw
        _ ≤ M * D ^ β' :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hDpos hD1 hββ') hM0
        _ ≤ 2 * M * D ^ β' := by nlinarith [Real.rpow_nonneg hD β']
    · have h1 : 1 ≤ D ^ β' := Real.one_le_rpow (by linarith) hβ'0.le
      have hw1 := (hM w hw z hz).1
      have hz2 := abs_le.1 hz1
      have hw2 := abs_le.1 hw1
      calc |u z - u w| ≤ 2 * M := abs_le.2 ⟨by linarith, by linarith⟩
        _ = 2 * M * 1 := (mul_one _).symm
        _ ≤ 2 * M * D ^ β' := mul_le_mul_of_nonneg_left h1 (by positivity)

end E8

end QSH
