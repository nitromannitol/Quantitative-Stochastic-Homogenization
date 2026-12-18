import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalReplacement
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# Lemma 3.31: the sandwich domain (fill F1 of the gap erratum L331-unif)

Armstrong–Kuusi–Mourrat, Section 3.5, Lemma 3.31 (pp. 111–112): the harmonic approximation `ū`
need only be `ā`-harmonic in `B_{t/2} ∩ U` with `ū = u` on `B_{t/2} ∩ ∂U`. It may therefore be taken
as the `ā`-Dirichlet solution on an open bounded (Lipschitz) domain `W` with
`B_{t/2} ∩ U ⊆ W ⊆ B_{θt} ∩ U`, with data `u` on `∂W`.

* `vanishesOnFrontierWithin_of_sandwich`: `ū - u ∈ H¹₀(W)` gives the frozen clause
  `VanishesOnFrontierWithin (ball 0 ρ) U (ū - u) (Ḡ - G)` of `lemma_3_31_statement`, by
  `H01.vanishesOnFrontierWithin` on `W` and `1_W = 1_U` on `B_ρ`;
* `sandwich_restrict`: the three clauses (`H¹`, the equation, the boundary condition) on `B_ρ ∩ U`
  from those on `W`;
* `scalarRms_le_sqrt_volume_ratio_mul`: `‖f‖_{L̲²(V)} ≤ (|W|/|V|)^{1/2} ‖f‖_{L̲²(W)}` for `V ⊆ W`,
  which turns Theorem 2.18 on `W` into the bound on `B_{t/2} ∩ U` (the constant is the volume
  ratio).

Departure from the printed proof (erratum L331-unif): the print applies Theorem 2.18 on `B_{t/2} ∩ U`, which need not
be Lipschitz; it is applied on a Lipschitz `W` sandwiched between `B_{t/2} ∩ U` and `B_{θt} ∩ U`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The boundary condition by restriction** (F1): if `W` is open and bounded with
`B_ρ ∩ U ⊆ W ⊆ U` and `h ∈ H¹₀(W)` with gradient `H`, then `h` vanishes on `B_ρ ∩ ∂U`:
`VanishesOnFrontierWithin (ball 0 ρ) U h H`. -/
theorem vanishesOnFrontierWithin_of_sandwich {U W : Set (Vec d)} {ρ : ℝ} (hWo : IsOpen W)
    (hWb : Bornology.IsBounded W) (hBW : ball 0 ρ ∩ U ⊆ W) (hWU : W ⊆ U)
    {h : Vec d → ℝ} {H : Vec d → Vec d} (h0 : H01 W h H) :
    VanishesOnFrontierWithin (ball 0 ρ) U h H := by
  have hW := h0.vanishesOnFrontierWithin hWo hWb (isOpen_ball 0 ρ) (isBounded_ball 0 ρ)
  have key : ∀ x ∈ ball (0 : Vec d) ρ, (x ∈ W ↔ x ∈ U) := fun x hx =>
    ⟨fun hxW => hWU hxW, fun hxU => hBW ⟨hx, hxU⟩⟩
  have hf : W.indicator h =ᵐ[volume.restrict (ball 0 ρ)] U.indicator h :=
    (ae_restrict_iff' (measurableSet_ball 0 ρ)).2 (Filter.Eventually.of_forall fun x hx => by
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem ((key x hx).2 hxU), indicator_of_mem hxU]
      · rw [indicator_of_notMem (fun hxW => hxU ((key x hx).1 hxW)), indicator_of_notMem hxU])
  have hg : W.indicator H =ᵐ[volume.restrict (ball 0 ρ)] U.indicator H :=
    (ae_restrict_iff' (measurableSet_ball 0 ρ)).2 (Filter.Eventually.of_forall fun x hx => by
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem ((key x hx).2 hxU), indicator_of_mem hxU]
      · rw [indicator_of_notMem (fun hxW => hxU ((key x hx).1 hxW)), indicator_of_notMem hxU])
  exact HasWeakGradient.congr_ae hW hf hg

/-- **The sandwich solution restricted to `B_ρ ∩ U`** (F1): an `H¹(W)` solution `ū` of
`-∇·(A∇ū) = 0` in `W` with `ū - u ∈ H¹₀(W)`, for open bounded `W` with `B_ρ ∩ U ⊆ W ⊆ U`,
satisfies the three clauses of `lemma_3_31_statement` on `B_ρ ∩ U`. -/
theorem sandwich_restrict {U W : Set (Vec d)} {ρ : ℝ} (hWo : IsOpen W)
    (hWb : Bornology.IsBounded W) (hBW : ball 0 ρ ∩ U ⊆ W) (hWU : W ⊆ U) (A : Mat d)
    {u ubar : Vec d → ℝ} {G Gbar : Vec d → Vec d} (hH1 : H1 W ubar Gbar)
    (hdiv : HasWeakDivergence W (fun x => A.mulVec (Gbar x)) (fun _ => 0))
    (h0 : H01 W (fun x => ubar x - u x) (fun x => Gbar x - G x)) :
    H1 (ball 0 ρ ∩ U) ubar Gbar ∧
      HasWeakDivergence (ball 0 ρ ∩ U) (fun x => A.mulVec (Gbar x)) (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 ρ) U (fun x => ubar x - u x) (fun x => Gbar x - G x) :=
  ⟨hH1.mono hBW, hdiv.mono' hBW, vanishesOnFrontierWithin_of_sandwich hWo hWb hBW hWU h0⟩

/-- **The averaged norm on a smaller set** (F1, the passage from `W` to `B_{t/2} ∩ U`): for
`V ⊆ W` with `|V| > 0`, `|W| < ∞` and `f² ∈ L¹(W)`,
`‖f‖_{L̲²(V)} ≤ (|W|/|V|)^{1/2} ‖f‖_{L̲²(W)}`. -/
theorem scalarRms_le_sqrt_volume_ratio_mul {V W : Set (Vec d)} (hVW : V ⊆ W)
    (hV0 : volume V ≠ 0) (hWt : volume W ≠ ⊤) {f : Vec d → ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2) W) :
    scalarRms volume V f ≤
      Real.sqrt (volume.real W / volume.real V) * scalarRms volume W f := by
  have hVt : volume V ≠ ⊤ := ne_top_of_le_ne_top hWt (measure_mono hVW)
  have hW0 : volume W ≠ 0 := fun h => hV0 (measure_mono_null hVW h)
  have hv : 0 < volume.real V := ENNReal.toReal_pos hV0 hVt
  have hw : 0 < volume.real W := ENNReal.toReal_pos hW0 hWt
  have hmono : ∫ x in V, f x ^ 2 ≤ ∫ x in W, f x ^ 2 :=
    setIntegral_mono_set hf (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
      (LE.le.eventuallySubset hVW)
  unfold scalarRms
  rw [← Real.sqrt_mul (div_nonneg hw.le hv.le)]
  refine Real.sqrt_le_sqrt ?_
  simp only [setAverage_eq, smul_eq_mul]
  calc (volume.real V)⁻¹ * ∫ x in V, f x ^ 2 ≤ (volume.real V)⁻¹ * ∫ x in W, f x ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hv.le)
    _ = volume.real W / volume.real V * ((volume.real W)⁻¹ * ∫ x in W, f x ^ 2) := by
        field_simp

end QSH
