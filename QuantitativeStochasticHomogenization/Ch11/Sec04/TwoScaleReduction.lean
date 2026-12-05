import QuantitativeStochasticHomogenization.Ch11.Sec04.EnergyComparison
import QuantitativeStochasticHomogenization.Ch11.Sec04.SlopeContinuity
import QuantitativeStochasticHomogenization.Ch11.Sec04.EffectiveFlux
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleHat

/-!
# Reduction of the `Ĥ⁻¹` estimate to `L²` bounds for the two-scale expansion

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 8, (11.96)–(11.97): if `u^ε` solves the equation of `L`
and `w` is a function with `u^ε - w, w - u ∈ H¹₀(U)`, then the `Ĥ⁻¹(U)` norms of the gradient and
flux errors of `u^ε` against `u` are controlled by the `L²` error `‖w - u‖_{L̲²(U)}`, the pairings
of `D_pL(∇w, ·)` with `H¹₀(U)`, and the `L²` distance of `D_pL(∇w, ·)` to a field `Φ`.

* `vectorHat_sub_add_flux_sub_le_of_twoScale`: the energy comparison (11.97) bounds
  `‖∇u^ε - ∇w‖_{L̲²(U)}` by the pairing constant, the Lipschitz bound (11.7) of the flux turns this
  into a bound for `‖D_pL(∇u^ε, ·) - D_pL(∇w, ·)‖_{L̲²(U)}`, and the `Ĥ⁻¹(U)` norm is subadditive,
  at most `d |U|^{1/d}` times the `L̲²` norm, and at most the `L̲²` norm of `w - u` on gradients
  of `H¹₀(U)`.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Step 8 of Theorem 11.10**: if `u^ε - w, w - u ∈ H¹₀(U)`, `u^ε` solves the equation of `L`,
`‖w - u‖_{L̲²(U)} ≤ a`, the pairings `|⨍_U D_pL(∇w, ·) · ∇χ| ≤ b ‖∇χ‖_{L̲²(U)}` for `χ ∈ H¹₀(U)`,
and `‖D_pL(∇w, ·) - Φ‖_{L̲²(U)} ≤ c`, then the gradient and flux errors of `u^ε` against `u` are
at most `d a + d |U|^{1/d} ((1 + |Λ|) b + c) + ‖Φ - D L̄(∇u)‖_{Ĥ⁻¹(U)}`. -/
theorem vectorHat_sub_add_flux_sub_le_of_twoScale {Λ K : ℝ} (L : Lagrangian d Λ K)
    (P : Measure (Lagrangian d Λ K)) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {uε u w : Vec d → ℝ} {gε g gw Φ : Vec d → Vec d}
    (hεw : H01 U (fun x => uε x - w x) (fun x => gε x - gw x))
    (hwu : H01 U (fun x => w x - u x) (fun x => gw x - g x))
    (hgε : MemLp gε 2 (volume.restrict U)) (hgw : MemLp gw 2 (volume.restrict U))
    (hΦ : MemLp Φ 2 (volume.restrict U))
    (hDL : MemLp (fun x => effFlux P (g x)) 2 (volume.restrict U))
    (hsol : HasWeakDivergence U (fun x => L.flux (gε x) x) (fun _ => 0))
    {a b c : ℝ} (ha : scalarRms volume U (fun x => w x - u x) ≤ a) (hb0 : 0 ≤ b)
    (hb : ∀ (χ : Vec d → ℝ) (h : Vec d → Vec d), H01 U χ h →
      |⨍ x in U, dot (L.flux (gw x) x) (h x)| ≤ b * vectorRms volume U h)
    (hc : vectorRms volume U (fun x => L.flux (gw x) x - Φ x) ≤ c) :
    vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
        vectorHatNegativeSobolevNorm U (fun x => L.flux (gε x) x - effFlux P (g x)) ≤
      ENNReal.ofReal (d * a + d * (volume U).toReal ^ ((1 : ℝ) / d) * ((1 + |Λ|) * b + c)) +
        vectorHatNegativeSobolevNorm U (fun x => Φ x - effFlux P (g x)) := by
  have hsq0 : ∀ v : Vec d, 0 ≤ euclideanSq v := fun v => by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hVpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  set V := (volume U).toReal with hV
  have hs := Real.sqrt_pos.2 hVpos
  have hss : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hVpos.le
  have hrms : ∀ h : Vec d → Vec d,
      vectorRms volume U h = (Real.sqrt V)⁻¹ * Real.sqrt (∫ x in U, euclideanSq (h x)) := by
    intro h
    rw [vectorRms, setAverage_eq, smul_eq_mul, measureReal_def,
      Real.sqrt_mul (inv_nonneg.2 hVpos.le), Real.sqrt_inv]
  have hgw' : MemLp (fun x => gε x - gw x) 2 (volume.restrict U) := hεw.2.1
  have hgu : MemLp (fun x => gw x - g x) 2 (volume.restrict U) := hwu.2.1
  -- the energy comparison (11.97)
  have hgrad : vectorRms volume U (fun x => gε x - gw x) ≤ b := by
    have hB : ∀ (χ : Vec d → ℝ) (h : Vec d → Vec d), H01 U χ h →
        |∫ x in U, dot (L.flux (gw x) x) (h x)| ≤
          (b * Real.sqrt V) * Real.sqrt (∫ x in U, euclideanSq (h x)) := by
      intro χ h hχ
      have h1 := hb χ h hχ
      rw [hrms h, setAverage_eq, smul_eq_mul, measureReal_def, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hVpos.le)] at h1
      have h2 : |∫ x in U, dot (L.flux (gw x) x) (h x)| =
          V * (V⁻¹ * |∫ x in U, dot (L.flux (gw x) x) (h x)|) := by
        field_simp
      rw [h2]
      calc V * (V⁻¹ * |∫ x in U, dot (L.flux (gw x) x) (h x)|)
          ≤ V * (b * ((Real.sqrt V)⁻¹ * Real.sqrt (∫ x in U, euclideanSq (h x)))) :=
            mul_le_mul_of_nonneg_left h1 hVpos.le
        _ = (b * Real.sqrt V) * Real.sqrt (∫ x in U, euclideanSq (h x)) := by
            rw [show V * (b * ((Real.sqrt V)⁻¹ * Real.sqrt (∫ x in U, euclideanSq (h x)))) =
              b * (V * (Real.sqrt V)⁻¹) * Real.sqrt (∫ x in U, euclideanSq (h x)) by ring,
              (mul_inv_eq_iff_eq_mul₀ hs.ne').2 hss.symm]
    have h3 := sqrt_integral_sq_sub_le_of_flux_pairing L hUt hεw hgε hgw hsol
      (mul_nonneg hb0 hs.le) hB
    rw [hrms]
    calc (Real.sqrt V)⁻¹ * Real.sqrt (∫ x in U, euclideanSq (gε x - gw x))
        ≤ (Real.sqrt V)⁻¹ * (b * Real.sqrt V) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hs.le)
      _ = b := by field_simp
  have hF1 : vectorRms volume U (fun x => L.flux (gε x) x - L.flux (gw x) x) ≤ |Λ| * b := by
    have hpt : ∀ x, euclideanSq (L.flux (gε x) x - L.flux (gw x) x) ≤
        |Λ| ^ 2 * euclideanSq (gε x - gw x) := by
      intro x
      have h := L.euclideanNorm_flux_sub_le (gε x) (gw x) x
      have h' : euclideanNorm (L.flux (gε x) x - L.flux (gw x) x) ≤
          |Λ| * euclideanNorm (gε x - gw x) :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) (Real.sqrt_nonneg _))
      have hn := Real.sqrt_nonneg (euclideanSq (L.flux (gε x) x - L.flux (gw x) x))
      calc euclideanSq (L.flux (gε x) x - L.flux (gw x) x)
          = euclideanNorm (L.flux (gε x) x - L.flux (gw x) x) ^ 2 := by
            rw [euclideanNorm, Real.sq_sqrt (hsq0 _)]
        _ ≤ (|Λ| * euclideanNorm (gε x - gw x)) ^ 2 := by gcongr
        _ = |Λ| ^ 2 * euclideanSq (gε x - gw x) := by
            rw [mul_pow, euclideanNorm, Real.sq_sqrt (hsq0 _)]
    have hfε := L.memLp_flux_comp hUt hgε
    have hfw := L.memLp_flux_comp hUt hgw
    have hint := integrable_euclideanSq_of_memLp (hfε.sub hfw)
    have hint' := (integrable_euclideanSq_of_memLp hgw').const_mul (|Λ| ^ 2)
    have havg : ⨍ x in U, euclideanSq (L.flux (gε x) x - L.flux (gw x) x) ≤
        |Λ| ^ 2 * ⨍ x in U, euclideanSq (gε x - gw x) := by
      refine (setAverage_mono_of_integrableOn hint hint' hpt).trans_eq ?_
      rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
      ring
    calc vectorRms volume U (fun x => L.flux (gε x) x - L.flux (gw x) x)
        ≤ Real.sqrt (|Λ| ^ 2 * ⨍ x in U, euclideanSq (gε x - gw x)) :=
          Real.sqrt_le_sqrt havg
      _ = |Λ| * vectorRms volume U (fun x => gε x - gw x) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), vectorRms]
      _ ≤ |Λ| * b := mul_le_mul_of_nonneg_left hgrad (abs_nonneg _)
  have ha0 : 0 ≤ a := (scalarRms_nonneg _ _).trans ha
  have hc0 : 0 ≤ c := (Real.sqrt_nonneg _).trans hc
  have hD : 0 ≤ (d : ℝ) * V ^ ((1 : ℝ) / d) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hVpos.le _)
  have hfε := L.memLp_flux_comp hUt hgε
  have hfw := L.memLp_flux_comp hUt hgw
  have hG : vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ≤
      ENNReal.ofReal (d * V ^ ((1 : ℝ) / d) * b) + ENNReal.ofReal (d * a) := by
    have e : (fun x => gε x - g x) = fun x => (gε x - gw x) + (gw x - g x) := by
      funext x
      abel
    rw [e]
    refine (vectorHatNegativeSobolevNorm_add_le hgw' hgu).trans (add_le_add ?_ ?_)
    · exact (vectorHatNegativeSobolevNorm_le_rms hU0 hUt hgw').trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgrad hD))
    · unfold vectorHatNegativeSobolevNorm
      calc ∑ j : Fin d, hatNegativeSobolevNorm U (fun x => (gw x - g x) j)
          ≤ ∑ _j : Fin d, ENNReal.ofReal a := Finset.sum_le_sum fun j _ =>
            (TwoScale.hatNegativeSobolevNorm_grad_le_of_H01 hUt hwu j).trans
              (ENNReal.ofReal_le_ofReal ha)
        _ = ENNReal.ofReal (d * a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hF : vectorHatNegativeSobolevNorm U (fun x => L.flux (gε x) x - effFlux P (g x)) ≤
      (ENNReal.ofReal (d * V ^ ((1 : ℝ) / d) * (|Λ| * b)) +
        ENNReal.ofReal (d * V ^ ((1 : ℝ) / d) * c)) +
        vectorHatNegativeSobolevNorm U (fun x => Φ x - effFlux P (g x)) := by
    have e : (fun x => L.flux (gε x) x - effFlux P (g x)) = fun x =>
        ((L.flux (gε x) x - L.flux (gw x) x) + (L.flux (gw x) x - Φ x)) +
          (Φ x - effFlux P (g x)) := by
      funext x
      abel
    rw [e]
    have m1 := hfε.sub hfw
    have m2 := hfw.sub hΦ
    refine (vectorHatNegativeSobolevNorm_add_le (m1.add m2) (hΦ.sub hDL)).trans
      (add_le_add_left ?_ _)
    refine (vectorHatNegativeSobolevNorm_add_le m1 m2).trans (add_le_add ?_ ?_)
    · exact (vectorHatNegativeSobolevNorm_le_rms hU0 hUt m1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF1 hD))
    · exact (vectorHatNegativeSobolevNorm_le_rms hU0 hUt m2).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc hD))
  have hsum : ENNReal.ofReal (d * V ^ ((1 : ℝ) / d) * b) + ENNReal.ofReal (d * a) +
      (ENNReal.ofReal (d * V ^ ((1 : ℝ) / d) * (|Λ| * b)) +
        ENNReal.ofReal (d * V ^ ((1 : ℝ) / d) * c)) =
      ENNReal.ofReal (d * a + d * V ^ ((1 : ℝ) / d) * ((1 + |Λ|) * b + c)) := by
    have hl := abs_nonneg Λ
    rw [← ENNReal.ofReal_add (mul_nonneg hD hb0) (mul_nonneg (Nat.cast_nonneg _) ha0),
      ← ENNReal.ofReal_add (mul_nonneg hD (mul_nonneg hl hb0)) (mul_nonneg hD hc0),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc _ ≤ _ := add_le_add hG hF
    _ = _ := by rw [← hsum]; ring

end QSH
