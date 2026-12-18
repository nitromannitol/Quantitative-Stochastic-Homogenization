import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma332Large
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements

/-!
# Lemma 3.29 for every radius, from the radii below the chart scale

Armstrong–Kuusi–Mourrat, Lemma 3.29 (p. 108). The printed proof (pp. 109–111) works in
the chart of `U` at `0`: "we can find `r₀` small enough so that the boundary of `U` is the graph
`x_d = ψ(x′)`" (p. 109), and Steps 3-4 take place in `E_r ⊂ B_{r₀}`. It gives (3.119) for
`R ⩽ R₀(U)`, while the statement (printed and frozen) has every `R > 0`, `C = C(γ, U, d, Λ)`.

Filled gap (3.29, R beyond the chart scale): the printed proof covers `R ⩽ c r₀`; `R > c r₀` by volume ratios and the `L²` Poincaré
bound on `U`, using that `U` is connected. With `R₁ ⩽ min(R₀, δ)` (`δ` the chart scale of
`Lemma332.exists_chart_at_zero`) and `T = D + R₁` (`Ū ⊆ B_D`, so `B_T ∩ U = U`):

1. `R ⩽ R₁`: the small case.
2. `R₁ < R ⩽ T`, `θR ⩽ R₁/8`: the small case at `R₁` with `θ′ = θR/R₁ ∈ (0, 1/8]`, and the
   volume ratio `|B_R ∩ U| / |B_{R₁} ∩ U| ⩽ (T/R₁)^d (2(L+2))^d` (`Lemma332.scalarRms_ratio_le`).
3. `R₁ < R ⩽ T`, `θR > R₁/8`: then `θ > R₁/(8T)`, and the volume ratio alone; no bound on `g`
   (`B_R ∩ U` may be disconnected).
4. `R > T`: `B_R ∩ U = U`; take the slope `∇g(0)`; the volume ratio `|U| / |B_{θR} ∩ U|` is at
   most `θ^{−d} (T/R₁)^d (2(L+2))^d`, and
   `‖g − g(0) − ∇g(0)·x‖_{L̲²(U)} ⩽ C_G T^γ [∇g]_{C^{0,γ}(U)}`
   (`Lemma332.exists_scalarRms_sub_zero_le`, the Sobolev–Poincaré inequality on the connected
   Lipschitz domain `U`, applied to `g − g(0) − ∇g(0)·x`; the Hölder bound extends to the pair
   `(y, 0)`, `0 ∈ Ū`, by continuity of `∇g`).

* `Lemma329.UpTo`: (3.119) for the radii `R ⩽ R₀` with the constant `C`.
* `Lemma329.lemma_3_29_of_upTo`: `UpTo` for some `R₀ > 0` gives (3.119) for every `R > 0`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace QSH

namespace Lemma329

variable {d : ℕ}

/-- **(3.119) for the radii `R ⩽ R₀`**, with the constant `C`, for `A`, `g`, `u` as in
`lemma_3_29_statement`. -/
def UpTo (d : ℕ) (Λ : ℝ) (γ : ℝ≥0) (U : Set (Vec d)) (R₀ C : ℝ) : Prop :=
  ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))

/-- The excess `inf_q ‖u − c − q·x‖_{L̲²(B_ρ ∩ U)}`. -/
def excess (U : Set (Vec d)) (ρ : ℝ) (u : Vec d → ℝ) (c : ℝ) : ℝ :=
  ⨅ q : Vec d, scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - (c + dot q x))

theorem excess_nonneg (U : Set (Vec d)) (ρ : ℝ) (u : Vec d → ℝ) (c : ℝ) :
    0 ≤ excess U ρ u c :=
  Real.iInf_nonneg fun _ => scalarRms_nonneg _ _

theorem excess_le (U : Set (Vec d)) (ρ : ℝ) (u : Vec d → ℝ) (c : ℝ) (q : Vec d) :
    excess U ρ u c ≤ scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - (c + dot q x)) :=
  ciInf_le (Lemma332.bddBelow_range_scalarRms _ fun q x => u x - (c + dot q x)) q

/-- `inf F ⩽ c inf G` from `F ⩽ c G` (`F ⩾ 0`, `c ⩾ 0`). -/
theorem iInf_le_mul_iInf {F G : Vec d → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ q, 0 ≤ F q)
    (h : ∀ q, F q ≤ c * G q) : ⨅ q, F q ≤ c * ⨅ q, G q := by
  rw [Real.mul_iInf_of_nonneg hc]
  exact ciInf_mono ⟨0, by rintro _ ⟨q, rfl⟩; exact hF q⟩ h

/-- **(3.119) in real numbers** at one radius, from its `ℝ≥0∞` form, with the Hölder seminorm
bounded by `h`. -/
theorem real_of_ennreal {U : Set (Vec d)} {C θ ρ γ h : ℝ} {g u : Vec d → ℝ}
    (H : ENNReal.ofReal (⨅ q : Vec d,
          scalarRms volume (ball 0 (θ * ρ) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
        ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
          scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - (g 0 + dot q x))) +
        ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ) *
          (ENNReal.ofReal (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - g x)) +
            ENNReal.ofReal ρ * holderSeminorm γ (ball 0 ρ ∩ U) (gradient g)))
    (hC : 0 ≤ C) (hθ : 0 < θ) (hρ : 0 ≤ ρ)
    (hH : holderSeminorm γ (ball 0 ρ ∩ U) (gradient g) ≤ ENNReal.ofReal h) (hh : 0 ≤ h) :
    excess U (θ * ρ) u (g 0) ≤ C * θ ^ 2 * excess U ρ u (g 0) +
      C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ *
        (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - g x) + ρ * h) := by
  have hall := fun q => Lemma332.flat_of_lemma_3_29 H hC hθ hρ hH hh q
  set B := C * θ ^ (-(d : ℝ) / 2) * ρ ^ γ *
    (scalarRms volume (ball 0 ρ ∩ U) (fun x => u x - g x) + ρ * h)
  have : excess U (θ * ρ) u (g 0) - B ≤ C * θ ^ 2 * excess U ρ u (g 0) := by
    unfold excess
    rw [Real.mul_iInf_of_nonneg (by positivity)]
    exact le_ciInf fun q => by linarith [hall q]
  linarith

/-- The `ℝ≥0∞` form of (3.119) from its real form, the Hölder seminorm being `ofReal h`. -/
theorem ennreal_of_real {J I e C θ R γ h : ℝ} {Hs : ℝ≥0∞} (hHs : Hs = ENNReal.ofReal h)
    (hreal : J ≤ C * θ ^ 2 * I + C * θ ^ (-(d : ℝ) / 2) * R ^ γ * (e + R * h))
    (hC : 0 ≤ C) (hθ : 0 < θ) (hR : 0 ≤ R) (hI : 0 ≤ I) (he : 0 ≤ e) (hh : 0 ≤ h) :
    ENNReal.ofReal J ≤ ENNReal.ofReal (C * θ ^ 2 * I) +
      ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ γ) *
        (ENNReal.ofReal e + ENNReal.ofReal R * Hs) := by
  have hb : 0 ≤ C * θ ^ (-(d : ℝ) / 2) * R ^ γ := by
    have := Real.rpow_nonneg hθ.le (-(d : ℝ) / 2)
    have := Real.rpow_nonneg hR γ
    positivity
  rw [hHs, ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add he (by positivity),
    ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The gradient of `g − (c + q·x)` is `∇g − q`. -/
theorem gradient_sub_affine {g : Vec d → ℝ} (hg : Differentiable ℝ g) (c : ℝ) (q y : Vec d) :
    gradient (fun x => g x - (c + dot q x)) y = gradient g y - q := by
  classical
  let ℓ : Vec d →L[ℝ] ℝ := ∑ i, q i • ContinuousLinearMap.proj i
  have hℓ : (fun x => c + dot q x) = fun x => c + ℓ x := funext fun x => by
    simp [ℓ, dot]
  have h2 : HasFDerivAt (fun x => c + dot q x) ℓ y := by
    rw [hℓ]; exact ℓ.hasFDerivAt.const_add c
  have hfd : HasFDerivAt (fun x => g x - (c + dot q x)) (fderiv ℝ g y - ℓ) y :=
    (hg y).hasFDerivAt.sub h2
  funext i
  show fderiv ℝ (fun x => g x - (c + dot q x)) y (unitVector i) =
    fderiv ℝ g y (unitVector i) - q i
  rw [hfd.fderiv]
  simp [ℓ, unitVector, Pi.single_apply]

/-- **The Hölder bound up to the closure**: `|∇g(y) − ∇g(z)| ⩽ h |y − z|^β` for `y ∈ V`,
`z ∈ V̄`, when `[∇g]_{C^{0,β}(V)} ⩽ h` (`∇g` continuous). -/
theorem norm_gradient_sub_le_of_holder {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {V : Set (Vec d)}
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hH : holderSeminorm β V (gradient g) ≤ ENNReal.ofReal h)
    {y z : Vec d} (hy : y ∈ V) (hz : z ∈ closure V) :
    euclideanNorm (gradient g y - gradient g z) ≤ h * euclideanNorm (y - z) ^ β := by
  have hV : ∀ x ∈ V,
      euclideanNorm (gradient g y - gradient g x) ≤ h * euclideanNorm (y - x) ^ β := by
    intro x hx
    by_cases hxy : y = x
    · subst hxy
      have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [sub_self, sub_self, h0]
      exact mul_nonneg hh (Real.rpow_nonneg le_rfl _)
    · have hpos : 0 < euclideanNorm (y - x) := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => hxy ?_
        exact sub_eq_zero.1 (Lemma332.eq_zero_of_euclideanNorm_eq_zero h0.symm)
      have h1 : ENNReal.ofReal (euclideanNorm (gradient g y - gradient g x) /
          euclideanNorm (y - x) ^ β) ≤ ENNReal.ofReal h := by
        refine le_trans ?_ hH
        unfold holderSeminorm
        exact le_iSup₂_of_le y hy (le_iSup₂_of_le x hx (le_iSup_of_le hxy le_rfl))
      rw [ENNReal.ofReal_le_ofReal_iff hh, div_le_iff₀ (Real.rpow_pos_of_pos hpos _)] at h1
      exact h1
  have hgc := continuous_gradient_of_contDiff hg
  have hcl : IsClosed {x | euclideanNorm (gradient g y - gradient g x) ≤
      h * euclideanNorm (y - x) ^ β} :=
    isClosed_le (Lemma332.continuous_euclideanNorm'.comp (continuous_const.sub hgc))
      (continuous_const.mul ((Lemma332.continuous_euclideanNorm'.comp
        (continuous_const.sub continuous_id)).rpow_const fun _ => Or.inr hβ.le))
  exact closure_minimal hV hcl hz

/-! ## The arithmetic of the four regimes -/

/-- Regime 2: the small case at `R₁` with `θ′ = θR/R₁`, moved to `B_R`. -/
theorem regime2_arith {J I₁ I e₁ e Θ θ P' P R₁ R h C₀ k τ ρ₁γ Rγ : ℝ}
    (hmain : J ≤ C₀ * Θ ^ 2 * I₁ + C₀ * P' * ρ₁γ * (e₁ + R₁ * h))
    (hI : I₁ ≤ k * I) (he : e₁ ≤ k * e) (hΘ : Θ ≤ θ * τ) (hP : P' ≤ P) (hργ : ρ₁γ ≤ Rγ)
    (hR₁ : R₁ ≤ R) (hC₀ : 0 ≤ C₀) (hI₁ : 0 ≤ I₁) (he₁ : 0 ≤ e₁) (hΘ0 : 0 ≤ Θ) (hP' : 0 ≤ P')
    (hρ₁γ : 0 ≤ ρ₁γ) (hh : 0 ≤ h) (hR₁0 : 0 ≤ R₁) (hk : 1 ≤ k) :
    J ≤ (C₀ * τ ^ 2 * k) * θ ^ 2 * I + (C₀ * k) * P * Rγ * (e + R * h) := by
  have h1 : C₀ * Θ ^ 2 * I₁ ≤ (C₀ * τ ^ 2 * k) * θ ^ 2 * I := by
    have hΘ2 : Θ ^ 2 ≤ (θ * τ) ^ 2 := pow_le_pow_left₀ hΘ0 hΘ 2
    calc C₀ * Θ ^ 2 * I₁ ≤ C₀ * (θ * τ) ^ 2 * (k * I) := by gcongr
      _ = (C₀ * τ ^ 2 * k) * θ ^ 2 * I := by ring
  have h2 : e₁ + R₁ * h ≤ k * (e + R * h) := by
    have : R₁ * h ≤ k * (R * h) := by
      calc R₁ * h ≤ R * h := mul_le_mul_of_nonneg_right hR₁ hh
        _ ≤ k * (R * h) := le_mul_of_one_le_left (mul_nonneg (hR₁0.trans hR₁) hh) hk
    nlinarith
  have h3 : C₀ * P' * ρ₁γ * (e₁ + R₁ * h) ≤ (C₀ * k) * P * Rγ * (e + R * h) := by
    have hA : C₀ * P' * ρ₁γ ≤ C₀ * P * Rγ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP hC₀) hργ hρ₁γ (mul_nonneg hC₀ (hP'.trans hP))
    calc C₀ * P' * ρ₁γ * (e₁ + R₁ * h) ≤ C₀ * P * Rγ * (k * (e + R * h)) :=
          mul_le_mul hA h2 (add_nonneg he₁ (mul_nonneg hR₁0 hh))
            (mul_nonneg (mul_nonneg hC₀ (hP'.trans hP)) (hρ₁γ.trans hργ))
      _ = (C₀ * k) * P * Rγ * (e + R * h) := by ring
  linarith

/-- Weakening the two constants of the real form of (3.119) to `C`. -/
theorem weaken {J a b C θ2 I x y z : ℝ} (h : J ≤ a * θ2 * I + b * x * y * z) (ha : a ≤ C)
    (hb : b ≤ C) (hθ2 : 0 ≤ θ2) (hI : 0 ≤ I) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    J ≤ C * θ2 * I + C * x * y * z := by
  have h1 : a * θ2 * I ≤ C * θ2 * I := by gcongr
  have h2 : b * x * y * z ≤ C * x * y * z := by gcongr
  linarith

/-- Regime 4: `|A| ⩽ P k (e + c h T^γ)` gives the form of (3.119) for `R ⩾ T`. -/
theorem regime4_arith {J P k e c h T R Tγ Rγ : ℝ} (hJ : J ≤ P * k * (e + c * (h * Tγ)))
    (hT : 0 < T) (hTR : T ≤ R) (hTγ : 0 < Tγ) (hTγR : Tγ ≤ Rγ) (hP : 0 ≤ P) (hk : 0 ≤ k)
    (he : 0 ≤ e) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    J ≤ (k / Tγ + k * c / T) * P * Rγ * (e + R * h) := by
  have hRγ : 0 ≤ Rγ := hTγ.le.trans hTγR
  have hR : 0 ≤ R := hT.le.trans hTR
  have a1 : P * k * e ≤ k / Tγ * P * Rγ * e := by
    have e1 : P * k * e = k / Tγ * P * Tγ * e := by field_simp
    rw [e1]
    gcongr
  have a2 : P * k * (c * (h * Tγ)) ≤ k * c / T * P * Rγ * (R * h) := by
    have e2 : P * k * (c * (h * Tγ)) = k * c / T * P * Tγ * (T * h) := by field_simp
    rw [e2]
    gcongr
  have a3 : 0 ≤ k / Tγ * P * Rγ * (R * h) := by positivity
  have a4 : 0 ≤ k * c / T * P * Rγ * e := by positivity
  have e3 : (k / Tγ + k * c / T) * P * Rγ * (e + R * h) = k / Tγ * P * Rγ * e +
      k / Tγ * P * Rγ * (R * h) + k * c / T * P * Rγ * e + k * c / T * P * Rγ * (R * h) := by
    ring
  rw [e3]
  have e4 : P * k * (e + c * (h * Tγ)) = P * k * e + P * k * (c * (h * Tγ)) := by ring
  linarith

/-- A continuous function is in `L²(B_ρ ∩ U)` for bounded `U`. -/
theorem memLp_continuous_inter {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {g : Vec d → ℝ} (hg : Continuous g) (ρ : ℝ) :
    MemLp g 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ ∩ U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Lemma332.volume_ball_inter_ne_top ρ).lt_top⟩
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M
    ((ae_restrict_iff' (Lemma332.measurableSet_ball_inter hUo ρ)).2
      (ae_of_all _ fun x hx => hM x (subset_closure hx.2)))

/-- `u − (c + q·x) ∈ L²(B_ρ ∩ U)` for `u ∈ L²(B_ρ ∩ U)`. -/
theorem memLp_sub_affine {U : Set (Vec d)} {ρ : ℝ} {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U))) (c : ℝ) (q : Vec d) :
    MemLp (fun x => u x - (c + dot q x)) 2 (volume.restrict (ball (0 : Vec d) ρ ∩ U)) :=
  hu.sub ((memLp_affine_ball c q ρ).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))

/-- The volume ratio from `B_{R₁}` to `B_R`, `R₁ < R ⩽ T`: `‖f‖_{L̲²(B_{R₁} ∩ U)} ⩽
√K₁ ‖f‖_{L̲²(B_R ∩ U)}`, `K₁ = (T/R₁)^d (2(L+2))^d`. -/
theorem scalarRms_ratio_K {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {s r R T : ℝ} (hs : 0 < s) (hsδ : s ≤ δ) (hsr : s ≤ r) (hrR : r ≤ R) (hRT : R ≤ T)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) :
    scalarRms volume (ball (0 : Vec d) r ∩ U) f ≤
      Real.sqrt ((T / s) ^ d * (2 * (L + 2)) ^ d) *
        scalarRms volume (ball (0 : Vec d) R ∩ U) f := by
  refine (Lemma332.scalarRms_ratio_le hL hcork hs hsδ hsr hrR hf).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (scalarRms_nonneg _ _)
  have hR0 : 0 ≤ R := hs.le.trans (hsr.trans hrR)
  gcongr

/-- **Regime 2** (`R₁ < R ⩽ T`, `θR ⩽ R₁/8`): the small case at `R₁` with `θ′ = θR/R₁`. -/
theorem regime2 {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {γ : ℝ} (hγ : 0 ≤ γ) {C₀ R₁ R T θ h : ℝ} (hC₀ : 0 ≤ C₀) (hR₁ : 0 < R₁) (hR₁δ : R₁ ≤ δ)
    (hR₁R : R₁ < R) (hRT : R ≤ T) (hθ : 0 < θ) (hh : 0 ≤ h) {g u : Vec d → ℝ}
    (hg : Continuous g) (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U)))
    (hH : holderSeminorm γ (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal h)
    (hsm : ENNReal.ofReal (⨅ q : Vec d, scalarRms volume (ball 0 (θ * R / R₁ * R₁) ∩ U)
          (fun x => u x - (g 0 + dot q x))) ≤
        ENNReal.ofReal (C₀ * (θ * R / R₁) ^ 2 * ⨅ q : Vec d,
          scalarRms volume (ball 0 R₁ ∩ U) (fun x => u x - (g 0 + dot q x))) +
        ENNReal.ofReal (C₀ * (θ * R / R₁) ^ (-(d : ℝ) / 2) * R₁ ^ γ) *
          (ENNReal.ofReal (scalarRms volume (ball 0 R₁ ∩ U) (fun x => u x - g x)) +
            ENNReal.ofReal R₁ * holderSeminorm γ (ball 0 R₁ ∩ U) (gradient g))) :
    excess U (θ * R) u (g 0) ≤
      (C₀ * (T / R₁) ^ 2 * Real.sqrt ((T / R₁) ^ d * (2 * (L + 2)) ^ d)) * θ ^ 2 *
          excess U R u (g 0) +
        (C₀ * Real.sqrt ((T / R₁) ^ d * (2 * (L + 2)) ^ d)) * θ ^ (-(d : ℝ) / 2) * R ^ γ *
          (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x) + R * h) := by
  set k := Real.sqrt ((T / R₁) ^ d * (2 * (L + 2)) ^ d) with hk
  have hθ' : 0 < θ * R / R₁ := div_pos (mul_pos hθ (hR₁.trans hR₁R)) hR₁
  have hsub : ball (0 : Vec d) R₁ ∩ U ⊆ ball 0 R ∩ U :=
    inter_subset_inter_left _ (ball_zero_subset_ball_zero hR₁R.le)
  have hH₁ : holderSeminorm γ (ball 0 R₁ ∩ U) (gradient g) ≤ ENNReal.ofReal h :=
    (Lemma332.holderSeminorm_mono hsub _).trans hH
  have hmain := real_of_ennreal hsm hC₀ hθ' hR₁.le hH₁ hh
  have e1 : θ * R / R₁ * R₁ = θ * R := by field_simp
  rw [e1] at hmain
  have hk1 : 1 ≤ k := by
    rw [hk, Real.one_le_sqrt]
    have h1 : 1 ≤ T / R₁ := by rw [le_div_iff₀ hR₁]; linarith
    have h2 : (1 : ℝ) ≤ 2 * (L + 2) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
  have hI : excess U R₁ u (g 0) ≤ k * excess U R u (g 0) := by
    unfold excess
    exact iInf_le_mul_iInf (by positivity) (fun q => scalarRms_nonneg _ _) fun q =>
      scalarRms_ratio_K hL hcork hR₁ hR₁δ le_rfl hR₁R.le hRT (memLp_sub_affine hu _ q)
  have he : scalarRms volume (ball 0 R₁ ∩ U) (fun x => u x - g x) ≤
      k * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x) :=
    scalarRms_ratio_K hL hcork hR₁ hR₁δ le_rfl hR₁R.le hRT
      (hu.sub (memLp_continuous_inter hUo hUb hg R))
  have hθθ' : θ ≤ θ * R / R₁ := by
    rw [le_div_iff₀ hR₁]; nlinarith
  have hΘ : θ * R / R₁ ≤ θ * (T / R₁) := by
    rw [mul_div_assoc]; gcongr
  have hP : (θ * R / R₁) ^ (-(d : ℝ) / 2) ≤ θ ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hθ hθθ' (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hργ : R₁ ^ γ ≤ R ^ γ := Real.rpow_le_rpow hR₁.le hR₁R.le hγ
  exact regime2_arith hmain hI he hΘ hP hργ hR₁R.le hC₀ (excess_nonneg _ _ _ _)
    (scalarRms_nonneg _ _) hθ'.le (Real.rpow_nonneg hθ'.le _) (Real.rpow_nonneg hR₁.le _) hh
    hR₁.le hk1

/-- **Regime 3** (`R ⩽ T`, `θR > R₁/8`): `θ > R₁/(8T)` and the volume ratio. -/
theorem regime3 {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {R₁ R T θ : ℝ} (hR₁ : 0 < R₁) (hR₁δ : R₁ ≤ δ) (hRT : R ≤ T) (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8)
    (hθR : R₁ / 8 < θ * R) {g u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) :
    excess U (θ * R) u (g 0) ≤
      (Real.sqrt ((8 * T / R₁) ^ d * (2 * (L + 2)) ^ d) * (8 * T / R₁) ^ 2) * θ ^ 2 *
        excess U R u (g 0) := by
  set k := Real.sqrt ((8 * T / R₁) ^ d * (2 * (L + 2)) ^ d)
  have hR : 0 < R := by
    by_contra hR
    have hR' := not_lt.1 hR
    nlinarith
  have hs : 0 < R₁ / 8 := by positivity
  have hrR : θ * R ≤ R := by nlinarith
  have e8 : 8 * T / R₁ = T / (R₁ / 8) := by field_simp
  have h1 : excess U (θ * R) u (g 0) ≤ k * excess U R u (g 0) := by
    unfold excess
    refine iInf_le_mul_iInf (by positivity) (fun q => scalarRms_nonneg _ _) fun q => ?_
    have := scalarRms_ratio_K hL hcork hs (by linarith) hθR.le hrR hRT
      (memLp_sub_affine hu (g 0) q)
    rw [← e8] at this
    exact this
  have h2 : 1 ≤ (8 * T / R₁) ^ 2 * θ ^ 2 := by
    rw [← mul_pow]
    refine one_le_pow₀ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hR₁]
    nlinarith
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hE := excess_nonneg U R u (g 0)
  calc excess U (θ * R) u (g 0) ≤ k * excess U R u (g 0) := h1
    _ ≤ k * ((8 * T / R₁) ^ 2 * θ ^ 2) * excess U R u (g 0) := by
        rw [mul_assoc k]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE h2) hk
    _ = _ := by ring

/-- `(θ^{−d/2})² = (θ⁻¹)^d`. -/
theorem rpow_neg_half_sq {θ : ℝ} (hθ : 0 < θ) : (θ ^ (-(d : ℝ) / 2)) ^ 2 = (θ⁻¹) ^ d := by
  rw [← Real.rpow_natCast (θ ^ (-(d : ℝ) / 2)), ← Real.rpow_mul hθ.le, inv_pow,
    ← Real.rpow_natCast θ d, ← Real.rpow_neg hθ.le]
  congr 1
  push_cast
  ring

/-- **Regime 4, the volume ratio**: `‖f‖_{L̲²(B_{θR} ∩ U)} ⩽ θ^{−d/2} √K₁ ‖f‖_{L̲²(U)}` for
`R > T`, `B_T ∩ U = U`. -/
theorem regime4_ratio {U : Set (Vec d)} {δ L : ℝ} {ν : Vec d} (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {R₁ R T θ : ℝ} (hR₁ : 0 < R₁) (hR₁δ : R₁ ≤ δ) (hR₁T : R₁ ≤ T) (hTR : T < R) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hTU : ball (0 : Vec d) T ∩ U = U) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    scalarRms volume (ball (0 : Vec d) (θ * R) ∩ U) f ≤
      θ ^ (-(d : ℝ) / 2) * Real.sqrt ((T / R₁) ^ d * (2 * (L + 2)) ^ d) *
        scalarRms volume U f := by
  set k := Real.sqrt ((T / R₁) ^ d * (2 * (L + 2)) ^ d) with hk
  have hP1 : 1 ≤ θ ^ (-(d : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1 (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hk1 : 1 ≤ k := by
    rw [hk, Real.one_le_sqrt]
    have h1 : 1 ≤ T / R₁ := by rw [le_div_iff₀ hR₁]; linarith
    have h2 : (1 : ℝ) ≤ 2 * (L + 2) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
  have hS := scalarRms_nonneg U f
  rcases le_or_gt T (θ * R) with hθR | hθR
  · have e : ball (0 : Vec d) (θ * R) ∩ U = U :=
      inter_eq_right.2 (fun x hx => ball_zero_subset_ball_zero hθR
        ((inter_eq_right.1 hTU) hx))
    rw [e]
    calc scalarRms volume U f = 1 * 1 * scalarRms volume U f := by ring
      _ ≤ _ := by gcongr
  · set s := min (θ * R) R₁
    have hs : 0 < s := lt_min (by nlinarith) hR₁
    have hsδ : s ≤ δ := (min_le_right _ _).trans hR₁δ
    have hθs : θ * R₁ ≤ s := le_min (by nlinarith) (by nlinarith)
    have hf' : MemLp f 2 (volume.restrict (ball (0 : Vec d) T ∩ U)) := by rwa [hTU]
    have h1 := Lemma332.scalarRms_ratio_le hL hcork hs hsδ (min_le_left _ _) hθR.le hf'
    rw [hTU] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hS)
    have hT0 : 0 ≤ T := hR₁.le.trans hR₁T
    have hTs : T / s ≤ θ⁻¹ * (T / R₁) := by
      rw [div_le_iff₀ hs]
      calc T = θ⁻¹ * (T / R₁) * (θ * R₁) := by field_simp
        _ ≤ θ⁻¹ * (T / R₁) * s := by gcongr
    have hK : (T / s) ^ d * (2 * (L + 2)) ^ d ≤
        (θ ^ (-(d : ℝ) / 2)) ^ 2 * ((T / R₁) ^ d * (2 * (L + 2)) ^ d) := by
      rw [rpow_neg_half_sq hθ, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (div_nonneg hT0 hs.le) hTs d
    calc Real.sqrt ((T / s) ^ d * (2 * (L + 2)) ^ d)
        ≤ Real.sqrt ((θ ^ (-(d : ℝ) / 2)) ^ 2 * ((T / R₁) ^ d * (2 * (L + 2)) ^ d)) :=
          Real.sqrt_le_sqrt hK
      _ = θ ^ (-(d : ℝ) / 2) * k := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hθ.le _)]

/-- **Regime 4, the boundary data**: `‖g − g(0) − ∇g(0)·x‖_{L̲²(U)} ⩽ C_G h T^γ`, by the
Sobolev–Poincaré bound on `U` (`Lemma332.exists_scalarRms_sub_zero_le`) and the Hölder bound of
`∇g` extended to the pair `(y, 0)`. -/
theorem regime4_data {U : Set (Vec d)} {CG : ℝ}
    (hCG : ∀ (g : Vec d → ℝ), ContDiff ℝ 1 g → ∀ S : ℝ, 0 ≤ S →
      (∀ y ∈ U, euclideanNorm (gradient g y) ≤ S) →
      scalarRms volume U (fun x => g x - g 0) ≤ CG * S)
    (h0 : (0 : Vec d) ∈ closure U) {T γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hT0' : 0 ≤ T)
    (hT : ∀ y ∈ U, euclideanNorm y ≤ T) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (hH : holderSeminorm γ U (gradient g) ≤ ENNReal.ofReal h) :
    scalarRms volume U (fun x => g x - (g 0 + dot (gradient g 0) x)) ≤ CG * (h * T ^ γ) := by
  set f : Vec d → ℝ := fun x => g x - (g 0 + dot (gradient g 0) x) with hf
  have hdot : ContDiff ℝ 1 (fun x : Vec d => dot (gradient g 0) x) := by
    unfold dot; fun_prop
  have hfc : ContDiff ℝ 1 f := hg.sub (contDiff_const.add hdot)
  have hf0 : f 0 = 0 := by simp [hf, dot]
  have hT0 : 0 ≤ T ^ γ := Real.rpow_nonneg hT0' _
  have hbd : ∀ y ∈ U, euclideanNorm (gradient f y) ≤ h * T ^ γ := fun y hy => by
    rw [hf, gradient_sub_affine (hg.differentiable (by norm_num))]
    refine (norm_gradient_sub_le_of_holder hg hγ hh hH hy h0).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hT y hy) hγ.le) hh
  have := hCG f hfc (h * T ^ γ) (mul_nonneg hh hT0) hbd
  simpa only [hf0, sub_zero] using this

/-- **Lemma 3.29 for every radius from the radii below `R₀`** (the frozen `lemma_3_29_statement`
after `∃ C, 0 ⩽ C ∧`).

Filled gap (3.29, R beyond the chart scale): the printed
proof covers `R ⩽ c r₀` (pp. 109–110); `R > c r₀` by volume ratios and the `L²` Poincaré bound
on `U`, using that `U` is connected (regimes 2-4 of the module docstring). Uniform form: `C`
depends on `U` only through `(R₀, C₀)`, the Lipschitz chart `(L, δ)` at `0`, `D` (`Ū ⊆ B_D`)
and the Sobolev–Poincaré constant `Csp`, given before `U`. -/
theorem lemma_3_29_of_upTo_uniform {Λ : ℝ} {γ : ℝ≥0} (hd : 2 ≤ d) (hγ : 0 < γ)
    {L δ D Csp R₀ C₀ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hD0 : 0 < D) (hCsp : 0 < Csp)
    (hR₀ : 0 < R₀) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U → LipschitzChartAt U L δ →
      (∀ x ∈ closure U, euclideanNorm x < D) →
      (∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d (2 * d / (d + 2))))
            (fun x => u x - PDE.integralAverage U u) ≤
          ENNReal.ofReal Csp * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x))) →
      UpTo d Λ γ U R₀ C₀ → ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g)) := by
  obtain ⟨CG, hCG0, hCG⟩ := Lemma332.exists_scalarRms_sub_zero_le_uniform hd hL hδ hD0 hCsp
  set R₁ := min R₀ δ with hR₁def
  have hR₁ : 0 < R₁ := lt_min hR₀ hδ
  set T := D + R₁ with hTdef
  have hT : 0 < T := by positivity
  have hR₁T : R₁ ≤ T := by linarith
  set K₁ := Real.sqrt ((T / R₁) ^ d * (2 * (L + 2)) ^ d) with hK₁
  set K₂ := Real.sqrt ((8 * T / R₁) ^ d * (2 * (L + 2)) ^ d) with hK₂
  have hK₁0 : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hK₂0 : 0 ≤ K₂ := Real.sqrt_nonneg _
  have hTγ : 0 < T ^ (γ : ℝ) := Real.rpow_pos_of_pos hT _
  set a₂ := C₀ * (T / R₁) ^ 2 * K₁
  set b₂ := C₀ * K₁
  set a₃ := K₂ * (8 * T / R₁) ^ 2
  set b₄ := K₁ / T ^ (γ : ℝ) + K₁ * CG / T
  have ha₂ : 0 ≤ a₂ := by positivity
  have hb₂ : 0 ≤ b₂ := by positivity
  have ha₃ : 0 ≤ a₃ := by positivity
  have hb₄ : 0 ≤ b₄ := by positivity
  set C := 1 + C₀ + a₂ + b₂ + a₃ + b₄ with hCdef
  refine ⟨C, by positivity, fun U hUo hUb h0 hLip hD hSP hsmall => ?_⟩
  obtain ⟨ν, -, hcork, -⟩ := exists_chart_at_zero_of_lipschitzChartAt hUo h0 hL hδ hLip
  have hTU : ball (0 : Vec d) T ∩ U = U := Lemma332.ball_inter_eq_of_closure hD (by linarith)
  have hCG := hCG U hUo hUb h0 hLip hD hSP
  intro A hAs hA R hR g hg u G hu hdiv hbc θ hθ hθ8
  have hθ1 : θ ≤ 1 := by linarith
  set Hs := holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) with hHsdef
  by_cases hHt : Hs = ⊤
  · have hpos : 0 < C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) := by
      have := Real.rpow_pos_of_pos hθ (-(d : ℝ) / 2)
      have := Real.rpow_pos_of_pos hR (γ : ℝ)
      positivity
    rw [hHt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hR).ne', add_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne', add_top]
    exact le_top
  set h := Hs.toReal with hhdef
  have hHs : Hs = ENNReal.ofReal h := (ENNReal.ofReal_toReal hHt).symm
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  set e := scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x) with hedef
  have he0 : 0 ≤ e := scalarRms_nonneg _ _
  have hP0 : 0 ≤ θ ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hθ.le _
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hX0 : 0 ≤ e + R * h := by positivity
  have hE0 := excess_nonneg U R u (g 0)
  have hreal : excess U (θ * R) u (g 0) ≤ C * θ ^ 2 * excess U R u (g 0) +
      C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) * (e + R * h) := by
    rcases le_or_gt R R₁ with hRR | hRR
    · -- regime 1: the small case
      have h1 := real_of_ennreal (hsmall A hAs hA R hR (hRR.trans (min_le_left _ _)) g hg u G hu
        hdiv hbc θ hθ hθ8) hC₀ hθ hR.le (le_of_eq hHs) hh
      exact weaken h1 (by linarith) (by linarith) (sq_nonneg _) hE0 hP0 hRγ0 hX0
    rcases le_or_gt R T with hRT | hRT
    · rcases le_or_gt (θ * R) (R₁ / 8) with hθR | hθR
      · -- regime 2: the small case at `R₁`
        have hsub : ball (0 : Vec d) R₁ ∩ U ⊆ ball 0 R ∩ U :=
          inter_subset_inter_left _ (ball_zero_subset_ball_zero hRR.le)
        have hθ' : 0 < θ * R / R₁ := by positivity
        have hθ'8 : θ * R / R₁ ≤ 1 / 8 := by rw [div_le_iff₀ hR₁]; linarith
        have hsm := hsmall A hAs hA R₁ hR₁ (min_le_left _ _) g hg u G (hu.mono hsub)
          (hdiv.mono' hsub) (HasWeakGradient.mono (ball_zero_subset_ball_zero hRR.le) hbc)
          (θ * R / R₁) hθ' hθ'8
        have h2 := regime2 hUo hUb hL hcork (γ := (γ : ℝ)) γ.2 hC₀ hR₁ (min_le_right _ _) hRR
          hRT hθ hh hg.continuous hu.1 (le_of_eq hHs) hsm
        exact weaken h2 (by linarith) (by linarith) (sq_nonneg _) hE0 hP0 hRγ0 hX0
      · -- regime 3: the volume ratio alone
        have h3 := regime3 (g := g) hL hcork hR₁ (min_le_right _ _) hRT hθ hθ8 hθR hu.1
        have h4 : 0 ≤ C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) * (e + R * h) := by positivity
        have h5 : a₃ * θ ^ 2 * excess U R u (g 0) ≤ C * θ ^ 2 * excess U R u (g 0) := by
          gcongr; linarith
        linarith
    · -- regime 4: `B_R ∩ U = U`
      have hRU : ball (0 : Vec d) R ∩ U = U := Lemma332.ball_inter_eq_of_closure hD (by linarith)
      have hu' : MemLp u 2 (volume.restrict U) := by rw [← hRU]; exact hu.1
      have hgU : MemLp g 2 (volume.restrict U) := by
        rw [← hRU]; exact memLp_continuous_inter hUo hUb hg.continuous R
      have hF : MemLp (fun x => u x - (g 0 + dot (gradient g 0) x)) 2 (volume.restrict U) := by
        rw [← hRU]; exact memLp_sub_affine hu.1 _ _
      have h1 := regime4_ratio hL hcork hR₁ (min_le_right _ _) hR₁T hRT hθ hθ1 hTU hF
      have hH' : holderSeminorm (γ : ℝ) U (gradient g) ≤ ENNReal.ofReal h := by
        rw [← hRU]; exact le_of_eq hHs
      have h2 := regime4_data hCG (frontier_subset_closure h0) (T := T)
        (by exact_mod_cast hγ) hh hT.le
        (fun y hy => (hD y (subset_closure hy)).le.trans (by linarith))
        hg hH'
      have hG2 : MemLp (fun x => g x - (g 0 + dot (gradient g 0) x)) 2 (volume.restrict U) := by
        rw [← hRU]; exact memLp_sub_affine (memLp_continuous_inter hUo hUb hg.continuous R) _ _
      have he' : e = scalarRms volume U (fun x => u x - g x) := by rw [hedef, hRU]
      have h3 : scalarRms volume U (fun x => u x - (g 0 + dot (gradient g 0) x)) ≤
          e + CG * (h * T ^ (γ : ℝ)) := by
        have e1 : (fun x => u x - (g 0 + dot (gradient g 0) x)) =
            fun x => (u x - g x) + (g x - (g 0 + dot (gradient g 0) x)) := funext fun x => by ring
        rw [e1]
        calc _ ≤ scalarRms volume U (fun x => u x - g x) +
              scalarRms volume U (fun x => g x - (g 0 + dot (gradient g 0) x)) :=
              scalarRms_add_le (hu'.sub hgU) hG2
          _ ≤ _ := by rw [← he']; linarith
      have hJ : excess U (θ * R) u (g 0) ≤
          θ ^ (-(d : ℝ) / 2) * K₁ * (e + CG * (h * T ^ (γ : ℝ))) :=
        (excess_le U (θ * R) u (g 0) (gradient g 0)).trans (h1.trans
          (mul_le_mul_of_nonneg_left h3 (mul_nonneg hP0 hK₁0)))
      have h4 := regime4_arith hJ hT hRT.le hTγ
        (Real.rpow_le_rpow hT.le hRT.le γ.2) hP0 hK₁0 he0 hCG0 hh
      have h5 : b₄ * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) * (e + R * h) ≤
          C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) * (e + R * h) := by
        gcongr; linarith
      have h6 : 0 ≤ C * θ ^ 2 * excess U R u (g 0) := by positivity
      linarith
  exact ennreal_of_real hHs hreal (by positivity) hθ hR.le hE0 he0 hh

/-- **Lemma 3.29 for every radius from the radii below `R₀`** (`lemma_3_29_of_upTo_uniform` with
the numbers of `U`). -/
theorem lemma_3_29_of_upTo {Λ : ℝ} {γ : ℝ≥0} {U : Set (Vec d)} (hd : 2 ≤ d) (hγ : 0 < γ)
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    {R₀ C₀ : ℝ} (hR₀ : 0 < R₀) (hC₀ : 0 ≤ C₀) (hsmall : UpTo d Λ γ U R₀ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g)) := by
  obtain ⟨L, -, -, δ, hL, -, -, hδ, -, hLip⟩ := exists_boundaryChartDataAt_zero hU h0
  obtain ⟨D, hD0, hD⟩ := Lemma332.exists_closure_subset_ball hUb
  obtain ⟨Csp, hCsp, hSP⟩ :=
    Lemma332.exists_sobolevPoincare_two_star hd (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb
  obtain ⟨C, hC, h⟩ := lemma_3_29_of_upTo_uniform (Λ := Λ) hd hγ hL hδ hD0 hCsp hR₀ hC₀
  exact ⟨C, hC, h U hU.1 hUb h0 hLip hD hSP hsmall⟩

end Lemma329

end QSH
