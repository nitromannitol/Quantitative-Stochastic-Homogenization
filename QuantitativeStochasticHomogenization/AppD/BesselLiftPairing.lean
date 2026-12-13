import QuantitativeStochasticHomogenization.AppD.LiftingCutoff

/-!
# Appendix D, the corrected (D.25): the pairing of `u ∈ W^{-α,p}` with tests

Part of the filled gap bsl (ERRATUM E-D.25, the corrected (D.25), `besselLift_statement`), piece B1.
For `u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p`, the pairing `⟨u, Ψ⟩ = distribPairing S f Ψ` is defined
for every smooth `Ψ`; on `C_c^∞` it is the pairing of the norm (B.4) (condition S1 of the route
check: the extended pairing is `distribPairing` itself).

* `ofReal_abs_distribPairing_le_mul`: `|⟨u, g⟩| ≤ ‖u‖_{W^{-(M+σ),q}} ‖g‖_{W^{M+σ,q'}}` for
  `g ∈ C_c^∞`;
* `exists_abs_distribPairing_le`: the same, up to a constant, for a smooth `Ψ` whose derivatives are
  all in `L^{q'}` (the cutoffs `χ_n` of `HeatFlowRepresentation`); the test norm is the one inside
  `negativeFractionalSobolevNormDistrib` (condition S2);
* `distribHeatFlowDeriv`: `∂^ν (u ∗ Φ(t, ·)) = ∑_{l ∈ S} ∂^{l ν} Φ(t, ·) ∗ f_l`, and
  `∫ ∂^ν (u ∗ Φ(t, ·)) h = (-1)^{|ν|} ⟨u, Φ(t, ·) ∗ ∂^ν h⟩` for `h ∈ C_c^∞`.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The norm (B.4) on tests -/

/-- `⟨u, 0⟩ = 0`. -/
theorem distribPairing_zero (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ) :
    distribPairing S f (fun _ => 0) = 0 := by
  have h := distribPairing_const_mul (S := S) f (g := fun _ : Vec d => (0 : ℝ)) contDiff_const 0
  simpa only [zero_mul] using h

/-- **Scaling in the norm (B.4)**: `|⟨u, g⟩| ≤ ‖u‖_{W^{-(M+σ),q}} ‖g‖_{W^{M+σ,q/(q-1)}}` for
`g ∈ C_c^∞` with a finite norm. -/
theorem ofReal_abs_distribPairing_le_mul {M : ℕ} {σ q : ℝ} (hq : 1 < q)
    (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hfin : fractionalSobolevNorm M σ (q / (q - 1)) g ≠ ⊤) :
    ENNReal.ofReal |distribPairing S f g| ≤
      negativeFractionalSobolevNormDistrib M σ q S f *
        fractionalSobolevNorm M σ (q / (q - 1)) g := by
  have hq0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  set B := fractionalSobolevNorm M σ (q / (q - 1)) g with hBdef
  rcases eq_zero_or_pos B with hB0 | hBpos
  · have h0 : eLpNorm g (ENNReal.ofReal (q / (q - 1))) volume = 0 :=
      le_antisymm ((eLpNorm_foldr_le_fractionalSobolevNorm (β := σ) g [] (Nat.zero_le M)).trans
        hB0.le) zero_le
    have hae := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').1 h0
    have hz : g = fun _ => 0 := (hg.continuous.ae_eq_iff_eq volume continuous_const).1 hae
    rw [hz, distribPairing_zero, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · set C := B.toReal with hC
    have hCpos : 0 < C := ENNReal.toReal_pos hBpos.ne' hfin
    have hBC : B = ENNReal.ofReal C := (ENNReal.ofReal_toReal hfin).symm
    set g' : Vec d → ℝ := fun x => C⁻¹ * g x with hg'
    have hg'n : fractionalSobolevNorm M σ (q / (q - 1)) g' ≤ 1 := by
      rw [hg', fractionalSobolevNorm_const_mul hq0 hg, abs_of_pos (inv_pos.mpr hCpos), ← hBdef,
        hBC, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hCpos.ne', ENNReal.ofReal_one]
    have hle := le_iSup (fun g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        fractionalSobolevNorm M σ (q / (q - 1)) g ≤ 1} =>
      ENNReal.ofReal |distribPairing S f g.1|)
      ⟨g', contDiff_const.mul hg, hgc.mul_left, hg'n⟩
    have hint : distribPairing S f g' = C⁻¹ * distribPairing S f g :=
      distribPairing_const_mul (S := S) f hg C⁻¹
    simp only at hle
    rw [hBC, mul_comm]
    calc ENNReal.ofReal |distribPairing S f g|
        = ENNReal.ofReal C * ENNReal.ofReal |distribPairing S f g'| := by
          rw [hint, abs_mul, abs_of_pos (inv_pos.mpr hCpos), ← ENNReal.ofReal_mul hCpos.le,
            ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hle

/-- `⟨u, χ_n Ψ⟩ → ⟨u, Ψ⟩` for a smooth `Ψ` whose derivatives are all in `L^{q'}`. -/
theorem tendsto_distribPairing_heatCutoff_mul {q : ℝ} (hq : 1 < q) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal q) volume)
    {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨq : ∀ m : List (Fin d), MemLp (m.foldr coordinateDerivative Ψ)
      (ENNReal.ofReal (q / (q - 1))) volume) :
    Tendsto (fun n : ℕ => distribPairing S f (fun y => heatCutoff n y * Ψ y)) atTop
      (𝓝 (distribPairing S f Ψ)) := by
  unfold distribPairing
  exact tendsto_finsetSum _ fun l hl =>
    (tendsto_integral_mul_foldr_heatCutoff hq (hf l hl) hΨ hΨq l).const_mul _

/-- **The pairing with a test without compact support**: for `u = ∑ ∂^l f_l`, `f_l ∈ L^q`, and a
smooth `Ψ` whose derivatives are all in `L^{q/(q-1)}`,
`|⟨u, Ψ⟩| ≤ C ‖u‖_{W^{-(M+σ),q}} ‖Ψ‖_{W^{M+σ,q/(q-1)}}`. -/
theorem exists_abs_distribPairing_le {σ q : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hq : 1 < q)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal q) volume) → ∀ Ψ : Vec d → ℝ, ContDiff ℝ ∞ Ψ →
      (∀ m : List (Fin d), MemLp (m.foldr coordinateDerivative Ψ)
        (ENNReal.ofReal (q / (q - 1))) volume) →
      fractionalSobolevNorm M σ (q / (q - 1)) Ψ ≠ ⊤ →
      ENNReal.ofReal |distribPairing S f Ψ| ≤
        ENNReal.ofReal C * negativeFractionalSobolevNormDistrib M σ q S f *
          fractionalSobolevNorm M σ (q / (q - 1)) Ψ := by
  have hq' : 1 < q / (q - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨C, hC, hG⟩ := exists_fractionalSobolevNorm_heatCutoff_mul_le (d := d) hσ0 hσ1 hq' M
  refine ⟨C, hC, fun S f hf Ψ hΨ hΨq hfin => ?_⟩
  have ht := ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp
    (tendsto_distribPairing_heatCutoff_mul hq hf hΨ hΨq)
  refine le_of_tendsto' ht fun n => ?_
  have hn := hG n Ψ hΨ
  calc _ ≤ negativeFractionalSobolevNormDistrib M σ q S f *
        fractionalSobolevNorm M σ (q / (q - 1)) (fun y => heatCutoff n y * Ψ y) :=
        ofReal_abs_distribPairing_le_mul hq S f ((contDiff_heatCutoff n).mul hΨ)
          ((hasCompactSupport_heatCutoff n).mul_right)
          (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hn)
    _ ≤ _ := by rw [mul_assoc, mul_left_comm]; exact mul_le_mul' le_rfl hn

/-! ## Derivatives of the heat flow of `u` -/

/-- `∂^ν (u ∗ Φ(t, ·)) = ∑_{l ∈ S} ∂^{l ν} Φ(t, ·) ∗ f_l` for `u = ∑_{l ∈ S} ∂^l f_l`. -/
def distribHeatFlowDeriv (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ)
    (ν : List (Fin d)) (t : ℝ) (x : Vec d) : ℝ :=
  ∑ l ∈ S, kconv (heatKernelDeriv t (l ++ ν)) (f l) x

theorem distribHeatFlowDeriv_nil (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ)
    (t : ℝ) : distribHeatFlowDeriv S f [] t = distribHeatFlow S f t := by
  funext x
  simp [distribHeatFlowDeriv, distribHeatFlow]

theorem memLp_distribHeatFlowDeriv {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (ν : List (Fin d)) {t : ℝ} (ht : 0 < t) :
    MemLp (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume := by
  have h : distribHeatFlowDeriv S f ν t = ∑ l ∈ S, kconv (heatKernelDeriv t (l ++ ν)) (f l) := by
    funext x
    simp [distribHeatFlowDeriv, Finset.sum_apply]
  rw [h]
  exact memLp_finsetSum' S fun l hl => memLp_kconv_heatKernelDeriv ht hp (hf l hl) _

/-- **The pairing transfer**: `∫ ∂^ν (u ∗ Φ(t, ·)) h = (-1)^{|ν|} ⟨u, Φ(t, ·) ∗ ∂^ν h⟩` for a test
`h`. -/
theorem integral_distribHeatFlowDeriv_mul {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (ν : List (Fin d)) {t : ℝ} (ht : 0 < t) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hch : HasCompactSupport h) :
    ∫ x, distribHeatFlowDeriv S f ν t x * h x =
      (-1) ^ ν.length * distribPairing S f (heatSmooth t (ν.foldr coordinateDerivative h)) := by
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  have hhq : MemLp h (ENNReal.ofReal (p / (p - 1))) volume :=
    hh.continuous.memLp_of_hasCompactSupport hch
  have hν := foldr_coordinateDerivative_smooth hh hch ν
  simp only [distribHeatFlowDeriv, Finset.sum_mul]
  rw [integral_finsetSum _ fun l hl =>
    ((memLp_kconv_heatKernelDeriv ht hp (hf l hl) _).integrable_mul hhq :
      Integrable (fun x => kconv (heatKernelDeriv t (l ++ ν)) (f l) x * h x))]
  unfold distribPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h1 := integral_mul_heatSmooth_foldr_eq ht hp (hf l hl) hh hch (l ++ ν)
  rw [List.foldr_append, ← foldr_coordinateDerivative_heatSmooth ht hν.1 hν.2 l,
    List.length_append] at h1
  set A := ∫ y, kconv (heatKernelDeriv t (l ++ ν)) (f l) y * h y with hA
  rw [h1, pow_add]
  have hs : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  linear_combination (-A) * hs ν.length + (-((-1 : ℝ) ^ ν.length * (-1) ^ ν.length * A)) *
    hs l.length

end QSH
