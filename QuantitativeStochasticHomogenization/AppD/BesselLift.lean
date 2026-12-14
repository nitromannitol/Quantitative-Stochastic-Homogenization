import QuantitativeStochasticHomogenization.AppD.BesselLiftFamily
import QuantitativeStochasticHomogenization.AppD.LiftingObservationFractional
import QuantitativeStochasticHomogenization.AppD.LaplacianLiftStatement

/-!
# Appendix D, the corrected (D.25): `besselLift`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, the estimate (D.25) of the proof of Proposition D.1 in the form of ERRATUM E-D.25
(`besselLift_statement`), piece B6 of the filled gap bsl: the assembly.

For `u = ∑_{l ∈ S} ∂^l f_l` with `N = ‖u‖_{W^{-(m+β),p}} < ∞` and `k ≤ 2M < k + 2`, `m < k`,
`F = (1 - Δ)^{-M} u` is `besselFamily M S f []`, with the family `G = besselFamily M S f` of its
weak derivatives up to the order `n = 2M - m - 1` (`exists_besselFamily`). Then:

* `(1 - Δ)^M F = u` on tests: `∫ F (1 - Δ)^M g = ⟨u, B_M ∗ (1 - Δ)^M g⟩ = ⟨u, g⟩`
  (`besselSmooth_besselBinomial`);
* for `|w| = 2M`, `‖∂_w F‖_{W^{-(m+β),p}} ≤ C N`: `∫ F ∂_w ψ = ⟨u, B_M ∗ ∂_w ψ⟩`, the test
  `B_M ∗ ∂_w ψ` has `‖B_M ∗ ∂_w ψ‖_{W^{m+β,p'}} ≤ C ‖ψ‖_{W^{m+β,p'}}` (the operator of order `0`
  of piece B4) and the pairing is bounded by the cutoff of piece B1
  (`exists_negativeFractionalSobolevNormDeriv_besselFamily_le`);
* `‖F‖_{W^{n + (1-β),p}} ≤ C (‖F‖_{L^p} + ∑_{|w| = 2M} ‖∂_w F‖_{W^{-(m+β),p}})` is the observation
  of Proposition D.5 (`liftingObservation_fractional` at `(q, m, β, k) = (p, n, 1 - β, 2M)`).

Every step holds for every `d`, `d = 0` included (there the seminorms vanish).
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `(1 - Δ)^M g` is a test for a test `g`. -/
theorem besselBinomial_smooth {M : ℕ} {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) :
    ContDiff ℝ ∞ (besselBinomial M g) ∧ HasCompactSupport (besselBinomial M g) := by
  have hsm := iterLaplacian_smooth hg hcg
  have h1 : ContDiff ℝ ∞ (besselBinomial M g) :=
    ContDiff.sum fun j _ => contDiff_const.mul (hsm j).1
  have e : besselBinomial M g = ∑ j ∈ Finset.range (M + 1),
      fun y => (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g y := by
    funext y
    simp only [besselBinomial, Finset.sum_apply]
  refine ⟨h1, ?_⟩
  rw [e]
  exact HasCompactSupport.finset_sum fun j _ => (hsm j).2.mul_left

/-- **The negative norms of `∂_w F`, `|w| = 2M`**: for `p ∈ (1, ∞)`, `β ∈ (0, 1)` and `m < 2M`
there is `C` such that for `u = ∑_{l ∈ S} ∂^l f_l`, `f_l ∈ L^p`, `N = ‖u‖_{W^{-(m+β),p}} < ∞`
and `|w| = 2M`, `‖∂_w F‖_{W^{-(m+β),p}} ≤ C N` for `F = besselFamily M S f []`. -/
theorem exists_negativeFractionalSobolevNormDeriv_besselFamily_le {p : ℝ} (hp : 1 < p) (m : ℕ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {M : ℕ} (hmM : m < 2 * M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
      negativeFractionalSobolevNormDistrib m β p S f < ⊤ →
      ∀ w : List (Fin d), w.length = 2 * M →
        negativeFractionalSobolevNormDeriv m β p w (besselFamily M S f []) ≤
          ENNReal.ofReal C * negativeFractionalSobolevNormDistrib m β p S f := by
  have hM : 1 ≤ M := by omega
  have hp' : 1 < p / (p - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨CF, -, hF⟩ := exists_besselFamily (d := d) hp m hβ0 hβ1 hmM
  obtain ⟨CB, hCB, hB⟩ :=
    exists_fractionalSobolevNorm_kconv_besselKernel_foldr_le (d := d) hM hp' hβ0 m
  obtain ⟨CD, hCD, hD⟩ := exists_abs_distribPairing_le (d := d) hβ0 hβ1 hp m
  refine ⟨CD * CB, mul_nonneg hCD hCB, fun S f hf hN w hw => ?_⟩
  obtain ⟨-, hpair, -⟩ := hF S f hf hN
  set N := negativeFractionalSobolevNormDistrib m β p S f
  refine iSup_le ?_
  rintro ⟨ψ, hψ, hcψ, hψn⟩
  show ENNReal.ofReal |∫ x, besselFamily M S f [] x * w.foldr coordinateDerivative ψ x| ≤ _
  have hwψ := foldr_coordinateDerivative_smooth hψ hcψ w
  have hBl := (integrable_besselKernel (d := d) M).locallyIntegrable
  have hΨ : ContDiff ℝ ∞ (kconv (besselKernel M) (w.foldr coordinateDerivative ψ)) :=
    contDiff_kconv hBl hwψ.1 hwψ.2
  have hΨn := hB w hw ψ hψ hcψ
  have hfin : fractionalSobolevNorm m β (p / (p - 1))
      (kconv (besselKernel M) (w.foldr coordinateDerivative ψ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hψn)) hΨn
  rw [hpair _ hwψ.1 hwψ.2]
  calc ENNReal.ofReal |distribPairing S f (kconv (besselKernel M) (w.foldr coordinateDerivative ψ))|
      ≤ ENNReal.ofReal CD * N * fractionalSobolevNorm m β (p / (p - 1))
          (kconv (besselKernel M) (w.foldr coordinateDerivative ψ)) :=
        hD S f hf _ hΨ (fun v => (memLp_foldr_kconv_besselKernel M hp' hwψ.1 hwψ.2 v).1) hfin
    _ ≤ ENNReal.ofReal CD * N * (ENNReal.ofReal CB * 1) :=
        mul_le_mul' le_rfl (hΨn.trans (mul_le_mul' le_rfl hψn))
    _ = _ := by
        rw [mul_one, ENNReal.ofReal_mul hCD]
        ring

/-- **The corrected (D.25)** (ERRATUM E-D.25, AKM.txt 29967-29973): `besselLift_statement d` for
every `d`, `d = 0` included.

Filled gap (ERRATUM E-D.25: the corrected (D.25) is a cited result, the lifting property of
`W^{s,p} = B^s_{p,p}`, `s ∉ ℕ` (e.g. [128]); no printed proof; FILL ROUTE check lc-chk2 bslp):
`F = B ∗ u` with the Bessel kernel `B = Γ(M)^{−1}∫_0^∞ t^{M−1}e^{−t}Φ(t) dt`; `(1−Δ)^M F = u` by
integration by parts in t; the `L^p` bounds of the family by duality and heat-kernel bounds; the
fractional norm by the observation of Proposition D.5 (`liftingObservation_fractional`), with
`∂_w(1−Δ)^{−M}` bounded by (D.8). -/
theorem besselLift (d : ℕ) : besselLift_statement d := by
  intro p hp m β hβ0 hβ1 k hmk M hkM _
  have hmM : m < 2 * M := lt_of_lt_of_le hmk hkM
  have hM : 1 ≤ M := by omega
  have hnM : 2 * M - m - 1 < 2 * M := by omega
  obtain ⟨CF, hCF, hF⟩ := exists_besselFamily (d := d) hp m hβ0 hβ1 hmM
  obtain ⟨CW, hCW, hW⟩ :=
    exists_negativeFractionalSobolevNormDeriv_besselFamily_le (d := d) hp m hβ0 hβ1 hmM
  obtain ⟨C₀, hC₀, hL⟩ := liftingObservation_fractional (d := d) p hp (2 * M) (2 * M - m - 1)
    (1 - β) (by linarith) (by linarith) hnM
  have hK : (0 : ℝ) ≤ (Fintype.card (Fin (2 * M) → Fin d) : ℝ) := Nat.cast_nonneg _
  refine ⟨C₀ * (CF + (Fintype.card (Fin (2 * M) → Fin d) : ℝ) * CW),
    mul_nonneg hC₀ (add_nonneg hCF (mul_nonneg hK hCW)), fun S f hf hN => ?_⟩
  obtain ⟨hS, hpair, hFn⟩ := hF S f hf hN
  refine ⟨besselFamily M S f [], besselFamily M S f, hS, fun g hg hcg => ?_, ?_⟩
  · -- `(1 - Δ)^M F = u` on tests
    have hb := besselBinomial_smooth (M := M) hg hcg
    refine (hpair _ hb.1 hb.2).trans ?_
    congr 1
    funext x
    rw [kconv_besselKernel_eq M hb.1 hb.2 x, besselSmooth_besselBinomial hM hg hcg x]
  · -- the norm, by the observation of Proposition D.5
    set N := negativeFractionalSobolevNormDistrib m β p S f
    have h1 := hL _ _ hS
    have e1 : 2 * M - (2 * M - m - 1) - 1 = m := by omega
    have e2 : (1 : ℝ) - (1 - β) = β := by ring
    rw [e1, e2] at h1
    have hsum : ∑ w : Fin (2 * M) → Fin d,
        negativeFractionalSobolevNormDeriv m β p (List.ofFn w) (besselFamily M S f []) ≤
          ENNReal.ofReal ((Fintype.card (Fin (2 * M) → Fin d) : ℝ) * CW) * N := by
      calc _ ≤ ∑ _w : Fin (2 * M) → Fin d, ENNReal.ofReal CW * N :=
            Finset.sum_le_sum fun w _ => hW S f hf hN (List.ofFn w) (List.length_ofFn)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK,
              ENNReal.ofReal_natCast]
            ring
    refine h1.trans ?_
    calc ENNReal.ofReal C₀ * (eLpNorm (besselFamily M S f []) (ENNReal.ofReal p) volume +
          ∑ w : Fin (2 * M) → Fin d,
            negativeFractionalSobolevNormDeriv m β p (List.ofFn w) (besselFamily M S f []))
        ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal CF * N +
            ENNReal.ofReal ((Fintype.card (Fin (2 * M) → Fin d) : ℝ) * CW) * N) :=
          mul_le_mul' le_rfl (add_le_add hFn hsum)
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add hCF (mul_nonneg hK hCW), ← mul_assoc,
            ← ENNReal.ofReal_mul hC₀]

end QSH
