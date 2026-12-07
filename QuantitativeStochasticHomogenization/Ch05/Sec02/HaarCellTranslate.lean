import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseLimit

/-!
# The Haar fields of the translated unit cells

Step 1 of the proof of Proposition 5.14 builds `W_n` on all of `ℝ^d` from the cells `z + D₀`,
`z ∈ ℤ^d`, with independent coefficients. Steps 2a–2e and the limit across Haar levels
(`unitCubeWhiteNoise_limit`) treat the unit cube `D₀`. This file moves those estimates to the cell
`z + D₀`. There are two ingredients:

* **Translation.** The pairing of a translated field `u(· - z)` with a test supported in
  `{‖x‖ ≤ R}` obeys the endpoint duality bound with the same constant `C(d, α)`. Heat flow commutes
  with translations, and the sup norm is translation invariant, so the left side of (5.34) is the
  same for `u` and `u(· - z)`.
* **Relabelling.** `dyadicHaarShift d z` shifts the level-`0` cells by `z` and the level-`k`
  positions by `2^k z`. Composing the Gaussian sample with it preserves the law `gaussSeq`, so the
  majorants of (5.34) evaluated at the relabelled sample keep their stochastic bounds.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Translation -/

/-- Heat flow commutes with translations: `Φ(t) ∗ u(· - z) = (Φ(t) ∗ u)(· - z)`. -/
theorem heatSmooth_comp_sub (t : ℝ) (u : Vec d → ℝ) (z : Vec d) :
    heatSmooth t (fun x => u (x - z)) = fun y => heatSmooth t u (y - z) := by
  funext y
  rw [heatSmooth_eq_kconv, heatSmooth_eq_kconv, kconv_apply, kconv_apply,
    ← integral_add_right_eq_self (fun w => euclideanHeatKernel t (y - w) * u (w - z)) z]
  congr 1
  funext v
  rw [add_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm]

/-- The sup norm is translation invariant. -/
theorem eLpNormEssSup_comp_sub (u : Vec d → ℝ) (z : Vec d) :
    eLpNormEssSup (fun x => u (x - z)) volume = eLpNormEssSup u volume := by
  have h := (MeasurableEquiv.subRight z).measurableEmbedding.eLpNormEssSup_map_measure
    (g := u) (μ := (volume : Measure (Vec d)))
  have hm : Measure.map ⇑(MeasurableEquiv.subRight z) (volume : Measure (Vec d)) = volume :=
    (measurePreserving_sub_right volume z).map_eq
  rw [hm] at h
  exact h.symm

/-- The left side of (5.34) for a translated field: the time integral of the translate of the
level-`n` Haar field is that of the field. -/
theorem lintegral_heatSmooth_unitCubeHaarInitial_comp_sub (n : ℕ) (α : ℝ) (z : Vec d)
    (ξ : DyadicHaarGlobalIndex d → ℝ) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (α / 2 - 1)) *
      eLpNormEssSup (heatSmooth t fun x => unitCubeHaarInitial d n ξ (x - z)) volume) =
        unitCubeHeatHaarTimeIntegral d n α ξ := by
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [heatSmooth_comp_sub, eLpNormEssSup_comp_sub, heatSmooth_unitCubeHaarInitial ht.1]

/-- **The duality bound on the cell `z + D₀`**: for `α > 0` there is `C(d, α)` such that, for
every `R ≥ 0`, translation `z` and test `f` supported in `{‖x‖ ≤ R}`,
`|∫ u_n(0)(x - z) f(x) dx| ≤ C (∫_0^1 t^{α/2-1} ‖u_n(t)‖_∞ dt) ‖f‖_{W^{α,1}}`. -/
theorem abs_integral_unitCubeHaarInitial_comp_sub_mul_le {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ (n : ℕ) (z : Vec d)
      (ξ : DyadicHaarGlobalIndex d → ℝ) (f : NoiseTest d),
      (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R) →
        ENNReal.ofReal |∫ x, unitCubeHaarInitial d n ξ (x - z) * f x| ≤
          ENNReal.ofReal C * unitCubeHeatHaarTimeIntegral d n α ξ * smoothSobolevOneNorm α f := by
  obtain ⟨C, hC, h⟩ := abs_integral_mul_le_heatTimeIntegral_of_norm_le (d := d) α
  refine ⟨C * (1 + (α : ℝ) / 2), by positivity, fun {R} hR n z ξ f hf => ?_⟩
  have hu : MemLp (fun x => unitCubeHaarInitial d n ξ (x - z)) (ENNReal.ofReal 2) volume :=
    (memLp_two_unitCubeHaarInitial d n ξ).comp_measurePreserving
      (measurePreserving_sub_right volume z)
  have hb := h hR (by norm_num : (1 : ℝ) < 2) _ hu f hf
  rw [lintegral_heatSmooth_unitCubeHaarInitial_comp_sub, heatSmooth_comp_sub,
    eLpNormEssSup_comp_sub, heatSmooth_unitCubeHaarInitial one_pos] at hb
  calc _ ≤ _ := hb
    _ ≤ ENNReal.ofReal C * (unitCubeHeatHaarTimeIntegral d n α ξ +
          ENNReal.ofReal ((α : ℝ) / 2) * unitCubeHeatHaarTimeIntegral d n α ξ) *
          smoothSobolevOneNorm α f :=
        mul_le_mul' (mul_le_mul' le_rfl (add_le_add le_rfl
          (eLpNormEssSup_unitCubeHeatHaarIncrement_one_le hα ξ))) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one]
        ring

/-! ## Relabelling the Gaussian coefficients -/

/-- Composing with a permutation of the index set preserves the law of independent standard
Gaussians. -/
theorem measurePreserving_comp_equiv {ι : Type*} (e : ι ≃ ι) :
    MeasurePreserving (fun ξ : ι → ℝ => ξ ∘ e) (gaussSeq ι) (gaussSeq ι) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (e i), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ι => gaussianReal 0 1)
    (X := fun _ : ι => ℝ) e.symm
  convert h using 2
  funext ξ i
  have hi := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm ξ (e i)
  rw [e.symm_apply_apply] at hi
  exact hi.symm

/-- The relabelling `σ_z` of the Haar coefficients that moves the cell `D₀` to `z + D₀`: the
level-`0` cell `w` goes to `w + z` and the level-`k` position `p` to `p + 2^k z`. -/
def dyadicHaarShift (d : ℕ) (z : Fin d → ℤ) :
    DyadicHaarGlobalIndex d ≃ DyadicHaarGlobalIndex d where
  toFun
    | .inl w => .inl (w + z)
    | .inr (k, p, m) => .inr (k, p + (2 ^ k : ℤ) • z, m)
  invFun
    | .inl w => .inl (w - z)
    | .inr (k, p, m) => .inr (k, p - (2 ^ k : ℤ) • z, m)
  left_inv := by
    rintro (w | ⟨k, p, m⟩) <;> simp <;> rfl
  right_inv := by
    rintro (w | ⟨k, p, m⟩) <;> simp <;> rfl

/-- The relabelled sample `ξ ∘ σ_z` has the law of `ξ`. -/
theorem measurePreserving_comp_dyadicHaarShift (d : ℕ) (z : Fin d → ℤ) :
    MeasurePreserving (fun ξ : DyadicHaarGlobalIndex d → ℝ => ξ ∘ dyadicHaarShift d z)
      (gaussSeq (DyadicHaarGlobalIndex d)) (gaussSeq (DyadicHaarGlobalIndex d)) :=
  measurePreserving_comp_equiv _

/-- (5.34) at the relabelled sample: almost surely, for every level, the time integral of the
cell-`z` field is at most its majorant. -/
theorem unitCubeHeatHaarTimeIntegral_comp_shift_le_majorant_ae (hd : 0 < d) {α : ℝ}
    (hα : 0 < α) (z : Fin d → ℤ) :
    ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d), ∀ n : ℕ,
      unitCubeHeatHaarTimeIntegral d n α (ξ ∘ dyadicHaarShift d z) ≤
        ENNReal.ofReal (unitCubeHeatHaarTimeIntegralMajorant d n α (ξ ∘ dyadicHaarShift d z)) :=
  (measurePreserving_comp_dyadicHaarShift d z).quasiMeasurePreserving.ae
    (ae_all_iff.2 fun n => unitCubeHeatHaarTimeIntegral_le_majorant_ae hd n hα)

/-- The majorants of (5.34) at the relabelled sample are almost surely summable, and their sum is
`O₂(C)` with `C = C(d, α)`. -/
theorem summable_and_osBound_tsum_majorant_comp_shift (hd : 0 < d) {α : ℝ}
    (hα : (d : ℝ) / 2 < α) (z : Fin d → ℤ) :
    (∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d),
        Summable fun n => unitCubeHeatHaarTimeIntegralMajorant d n α (ξ ∘ dyadicHaarShift d z)) ∧
      ∃ θ : ℝ, OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (fun ξ => ∑' n, unitCubeHeatHaarTimeIntegralMajorant d n α (ξ ∘ dyadicHaarShift d z))
        2 θ := by
  obtain ⟨hs, θ, hθ⟩ := summable_and_osBound_tsum_unitCubeHeatHaarTimeIntegralMajorant hd hα
  have hT := measurePreserving_comp_dyadicHaarShift d z
  exact ⟨hT.quasiMeasurePreserving.ae hs, θ, hθ.comp_measurePreserving hT⟩

/-- The majorant of Step 2 at the relabelled sample is `O₂(C)`. -/
theorem osBound_unitCubeWhiteNoiseMajorant_comp_shift (hd : 0 < d) {α : ℝ}
    (hα : (d : ℝ) / 2 < α) (z : Fin d → ℤ) :
    ∃ θ : ℝ, OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ξ => unitCubeWhiteNoiseMajorant d α (ξ ∘ dyadicHaarShift d z)) 2 θ := by
  obtain ⟨θ, hθ⟩ := osBound_unitCubeWhiteNoiseMajorant hd hα
  exact ⟨θ, hθ.comp_measurePreserving (measurePreserving_comp_dyadicHaarShift d z)⟩

end QSH.WhiteNoise
