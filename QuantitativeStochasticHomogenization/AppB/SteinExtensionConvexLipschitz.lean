import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexGlue

/-!
# Proposition B.14 on convex domains: the gradient of Stein's extension is Lipschitz

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28487-28505: citation of Stein;
statement), the extension theorem. Filled gap: the book gives no proof and cites Stein, Chapter VI.
The construction versus Stein's weight `ψ`: see the Filled gap note of
`AppB/SteinExtensionConvex.lean`. Plan row X4, the step after `AppB/SteinExtensionConvexGlue.lean`.
Here `u ∈ C²(ℝ^d)` with `|u| ≤ M₀`, `‖Du‖ ≤ M₁`, `‖D²u‖ ≤ M`, and `W = steinGlue u`.

* `steinBlock_le`, `abs_steinNormalCoeff_div_le`: outside `Ū` near `∂U`, the terms of the
  second-derivative bound are bounded by `sup ‖D²u‖`, comparing with the nearest point of `Ū`.
* `eventually_abs_steinGlueDeriv_sub_le_of_notMem`: at every `x ∉ Ū` with `δ(x) < r/8`,
  `|DW(z) v - DW(x) v| ≤ (L M + ε) ‖z - x‖` near `x`, with `L = steinExtLipConst` independent of
  `x`. With `abs_steinGlueDeriv_sub_le_of_mem` this gives one constant on all of `{δ < r/8}`.
* `exists_steinCutoff`: `θ ∈ C²` with compact support, `θ = 1` on `Ū`, `θ = 0` on `{δ ≥ r/16}`.
* `steinExt θ u = θ W` is differentiable with derivative `steinExtDeriv` (`hasFDerivAt_steinExt`),
  and `exists_abs_steinExtDeriv_sub_le`: each `x ↦ D(θW)(x) v` is globally Lipschitz.

Still open (ra180 item 3): the weak second derivatives of `θ W` (Lipschitz gradient, so
`LipschitzWith.hasWeakGradient_lineDerivGradient`), their a.e. identification with the derivatives
bounded in `AppB/SteinExtensionConvexHessian.lean`, and the `L²` bound.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Manifold

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)} {a : Vec d} {r : ℝ}

private theorem norm_le_euclideanNorm_ex (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

private theorem norm_unitVector_le_ex (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases hj : j = i
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]

/-! ## Bounds outside `Ū` in terms of `sup ‖D²u‖` -/

theorem norm_sub_convexProjection_le (hU : Convex ℝ U) (hne : U.Nonempty) (x : Vec d) :
    ‖x - convexProjection U x‖ ≤ euclideanInfDist U x :=
  (norm_le_euclideanNorm_ex _).trans_eq (euclideanNorm_sub_convexProjection hU hne x)

private theorem nonneg_of_ball_ex (hne : U.Nonempty) {R₀ : ℝ} (hR : U ⊆ ball a R₀) : 0 ≤ R₀ := by
  obtain ⟨y, hy⟩ := hne
  exact (euclideanNorm_nonneg _).trans (hR hy).le

/-- **The terms of `∂_w u` are bounded by `sup ‖D²u‖`** outside `Ū` (`‖w‖ ≤ 1`, `δ ≤ r/8`):
`A_1‖D∂_w u‖ + A_2‖D∂_w u‖ + |(A_1 - A_2)∂_w u|/δ ≤ 2 M (1 + κ)`, comparing with the nearest
point of `Ū`. -/
theorem steinBlock_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {w : Vec d} (hw : ‖w‖ ≤ 1) {x : Vec d}
    (hx : x ∉ closure U) (hδ : euclideanInfDist U x ≤ r / 8) :
    steinBlock U a r (fun y => fderiv ℝ u y w) x ≤ 2 * M * (1 + steinLipConst d r R₀) := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
  have hκ0 : 0 ≤ steinLipConst d r R₀ :=
    steinLipConst_nonneg hr (by linarith [nonneg_of_ball_ex hne hR])
  have hp := convexProjection_mem_closure hU hne x
  have hxp := norm_sub_convexProjection_le hU hne x
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  set p := convexProjection U x
  set h : Vec d → ℝ := fun y => fderiv ℝ u y w with hhdef
  have hDh : ∀ y, ‖fderiv ℝ h y‖ ≤ M := fun y =>
    (norm_fderiv_fderiv_apply_le hu w y).trans
      ((mul_le_of_le_one_right (by positivity) hw).trans (hM y))
  have hX : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 2 →
      steinAvg U a r lam (fun y => ‖fderiv ℝ h y‖) x ≤ M := fun lam h0 h2 =>
    (le_abs_self _).trans (abs_steinAvgW_le_of_bound (g := fun y => ‖fderiv ℝ h y‖) hU hne hr
      hR abs_steinBump_le_self hp hδ h0 h2 fun y _ => by rw [abs_norm]; exact hDh y)
  have hhc : Continuous h := (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hA : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 2 →
      |steinAvg U a r lam h x - h p| ≤ M * (steinLipConst d r R₀ * ‖x - p‖) :=
    fun lam h0 h2 => by
      have := abs_steinAvgW_sub_le (a := a) hU hne hr hR continuous_steinBump
        hasCompactSupport_steinBump abs_steinBump_le_self hhc hM0
        (fun y => abs_fderiv_apply_sub_le hu hM hw p y) hp hδ h0 h2
      rwa [integral_steinBump, one_mul] at this
  have hY : |steinAvg U a r 1 h x - steinAvg U a r 2 h x| / euclideanInfDist U x ≤
      2 * M * steinLipConst d r R₀ := by
    rw [div_le_iff₀ hpos]
    have h1 := hA 1 zero_le_one one_le_two
    have h2 := hA 2 zero_le_two le_rfl
    have hd : |steinAvg U a r 1 h x - steinAvg U a r 2 h x| ≤
        2 * (M * (steinLipConst d r R₀ * ‖x - p‖)) :=
      (abs_sub_le _ (h p) _).trans (by rw [abs_sub_comm (h p)]; linarith)
    have := mul_le_mul_of_nonneg_left hxp (mul_nonneg hM0 hκ0)
    nlinarith
  have e : 2 * M * (1 + steinLipConst d r R₀) = M + M + 2 * M * steinLipConst d r R₀ := by ring
  unfold steinBlock
  rw [e]
  linarith [hX 1 zero_le_one one_le_two, hX 2 zero_le_two le_rfl]

theorem steinNormalConst_nonneg (hr : 0 < r) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    0 ≤ steinNormalConst d r R₀ := by
  unfold steinNormalConst
  have : 0 ≤ 4 / r * (r / 8 + R₀) := mul_nonneg (by positivity) (by positivity)
  positivity

/-- `|P(x)|/δ(x) ≤ c_P M κ` outside `Ū` (`abs_steinNormalCoeff_le` at the nearest point). -/
theorem abs_steinNormalCoeff_div_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) :
    |steinNormalCoeff U a r u x| / euclideanInfDist U x ≤
      steinNormalConst d r R₀ * (M * steinLipConst d r R₀) := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
  have hR0 := nonneg_of_ball_ex hne hR
  have hκ0 : 0 ≤ steinLipConst d r R₀ := steinLipConst_nonneg hr (by linarith)
  have hc0 := steinNormalConst_nonneg (d := d) hr hR0
  have hp := convexProjection_mem_closure hU hne x
  have hxp := norm_sub_convexProjection_le hU hne x
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  rw [div_le_iff₀ hpos]
  refine (abs_steinNormalCoeff_le (a := a) hU hne hr hR hu hM hp hδ).trans ?_
  calc steinNormalConst d r R₀ * (M * (steinLipConst d r R₀ * ‖x - convexProjection U x‖))
      ≤ steinNormalConst d r R₀ * (M * (steinLipConst d r R₀ * euclideanInfDist U x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hxp hκ0) hM0) hc0
    _ = _ := by ring

/-! ## The derivative of the glued function is Lipschitz outside `Ū` -/

/-- The Lipschitz constant (per unit of `sup ‖D²u‖`) of the derivative of `steinGlue` on
`{δ < r/8}`. -/
def steinExtLipConst (d : ℕ) (r R₀ : ℝ) : ℝ :=
  (1 + steinGlueConst d r R₀ * steinLipConst d r R₀) +
    (3 * steinDerivConst d r R₀ + Real.sqrt d) * (2 * (1 + steinLipConst d r R₀)) +
    2 * d * Real.sqrt d * (steinNormalConst d r R₀ * steinLipConst d r R₀) +
    Real.sqrt d * ((4 / r * (r / 8 + R₀) * steinDerivConst d r R₀ + 2 * steinDerivConst d r R₀ +
      1 / 2) * (d * (2 * (1 + steinLipConst d r R₀))))

private theorem abs_sub_le_of_hasFDerivAt_ex {f : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, |f z - f x| ≤ (‖fderiv ℝ f x‖ + ε) * ‖z - x‖ := by
  have h := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hf.hasFDerivAt) hε
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs] at hz
  have h2 : |fderiv ℝ f x (z - x)| ≤ ‖fderiv ℝ f x‖ * ‖z - x‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  calc |f z - f x| ≤ |f z - f x - fderiv ℝ f x (z - x)| + |fderiv ℝ f x (z - x)| := by
        have := abs_add_le (f z - f x - fderiv ℝ f x (z - x)) (fderiv ℝ f x (z - x))
        simpa using this
    _ ≤ (‖fderiv ℝ f x‖ + ε) * ‖z - x‖ := by linarith

/-- **The derivative of `steinGlue u` is Lipschitz at the points of `{x ∉ Ū, δ(x) < r/8}`**:
for `‖v‖ ≤ 1` and `ε > 0`, `|DW(z) v - DW(x) v| ≤ (L M + ε) ‖z - x‖` for `z` near `x`. Write
`G_v = T_v + e P` (`fderiv_steinRaw_apply`, `e = Dδ v`): `T_v` and `P` are differentiable at `x`
with derivatives bounded by `sup ‖D²u‖` (`norm_fderiv_steinTangent_le`, `steinBlock_le`), and
`|e(z) - e(x)| |P(z)| ≲ (‖z - x‖/δ(x)) |P(x)|` with `|P(x)|/δ(x) ≲ M`. -/
theorem eventually_abs_steinGlueDeriv_sub_le_of_notMem (hU : Convex ℝ U) (hne : U.Nonempty)
    (hr : 0 < r) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u)
    {M₁ M : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M)
    {x : Vec d} (hx : x ∉ closure U) (hδ : euclideanInfDist U x < r / 8) {v : Vec d}
    (hv : ‖v‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, |steinGlueDeriv U a r u z v - steinGlueDeriv U a r u x v| ≤
      (steinExtLipConst d r R₀ * M + ε) * ‖z - x‖ := by
  have hxT : x ∈ steinRegion U r := ⟨hx, hδ.le⟩
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
  have hR0 := nonneg_of_ball_ex hne hR
  set κ := steinLipConst d r R₀ with hκ
  have hκ0 : 0 ≤ κ := steinLipConst_nonneg hr (by linarith)
  set K := steinDerivConst d r R₀ with hKdef
  have hK : 0 ≤ K := steinDerivConst_nonneg (a := a) hU hne hr hR hδ.le
  set cP := steinNormalConst d r R₀ with hcP
  have hcP0 : 0 ≤ cP := steinNormalConst_nonneg hr hR0
  set c2 := 4 / r * (r / 8 + R₀) * K + 2 * K + 1 / 2 with hc2
  have hc20 : 0 ≤ c2 := by
    have : 0 ≤ 4 / r * (r / 8 + R₀) := mul_nonneg (by positivity) (by positivity)
    positivity
  set h : Vec d → ℝ := fun y => fderiv ℝ u y v with hhdef
  have hh : ContDiff ℝ 1 h := contDiff_fderiv_apply hu v
  have hhM : ∀ y, ‖fderiv ℝ h y‖ ≤ M * ‖v‖ := fun y =>
    (norm_fderiv_fderiv_apply_le hu v y).trans
      (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
  obtain ⟨hTd, hTn⟩ := norm_fderiv_steinTangent_le (a := a) hU hne hr hR hh hhM hxT
  obtain ⟨hPd, hPn⟩ := norm_fderiv_steinNormalCoeff_le (a := a) hU hne hr hR hu hM hxT
  have hB : 0 ≤ 2 * M * (1 + κ) := by positivity
  have hDT : ‖fderiv ℝ (steinTangent U a r h) x‖ ≤ (3 * K + Real.sqrt d) * (2 * M * (1 + κ)) :=
    hTn.trans (mul_le_mul_of_nonneg_left (steinBlock_le hU hne hr hR hu hM hv hx hδ.le)
      (by positivity))
  have hDP : ‖fderiv ℝ (steinNormalCoeff U a r u) x‖ ≤ c2 * (d * (2 * M * (1 + κ))) := by
    refine hPn.trans (mul_le_mul_of_nonneg_left ?_ hc20)
    refine (Finset.sum_le_sum fun k _ => steinBlock_le (a := a) hU hne hr hR hu hM
      (norm_unitVector_le_ex k) hx hδ.le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hPx := abs_steinNormalCoeff_div_le (a := a) hU hne hr hR hu hM hx hδ.le
  set ε' := ε / (4 * (1 + Real.sqrt d)) with hε'
  have hε'0 : 0 < ε' := by positivity
  set c := 2 * d * Real.sqrt d with hcdef
  have hc0 : 0 ≤ c := by positivity
  set η := ε * euclideanInfDist U x / (4 * c + 1) with hη
  have hη0 : 0 < η := by positivity
  have hTo := abs_sub_le_of_hasFDerivAt_ex hTd hε'0
  have hPo := abs_sub_le_of_hasFDerivAt_ex hPd hε'0
  have hPc : ∀ᶠ z in 𝓝 x, |steinNormalCoeff U a r u z| ≤ |steinNormalCoeff U a r u x| + η :=
    ((continuous_abs.continuousAt.comp hPd.continuousAt).eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ hη0))).mono fun z hz => le_of_lt hz
  have hopen : ∀ᶠ z in 𝓝 x, z ∉ closure U := (isOpen_compl_closure U).mem_nhds hx
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  filter_upwards [hTo, hPo, hPc, hopen] with z h1 h2 h3 h4
  have hG : ∀ y, y ∉ closure U → steinGlueDeriv U a r u y v =
      steinTangent U a r h y + fderiv ℝ (euclideanInfDist U) y v * steinNormalCoeff U a r u y :=
    fun y hy => by
      rw [show steinGlueDeriv U a r u y = fderiv ℝ (steinRaw U a r u) y by
        simp [steinGlueDeriv, hy]]
      exact fderiv_steinRaw_apply hU hne hu1 hM₁ hy v
  rw [hG z h4, hG x hx]
  set n := ‖z - x‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  set P := steinNormalCoeff U a r u with hPdef
  set e := fun y => fderiv ℝ (euclideanInfDist U) y v with hedef
  have he : |e z - e x| ≤ c / euclideanInfDist U x * n := by
    refine (abs_fderiv_euclideanInfDist_sub_le hU hne hx h4 v).trans ?_
    rw [hcdef]
    have : 2 * d * Real.sqrt d / euclideanInfDist U x * ‖v‖ ≤
        2 * d * Real.sqrt d / euclideanInfDist U x :=
      mul_le_of_le_one_right (by positivity) hv
    exact mul_le_mul_of_nonneg_right this hn0
  have hex : |e x| ≤ Real.sqrt d := by
    rw [hedef, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      ((mul_le_mul (norm_fderiv_euclideanInfDist_le U x) hv (norm_nonneg v) hsd).trans_eq
        (mul_one _))
  have a3 : |e z - e x| * |P z| ≤ (c * (cP * (M * κ)) + ε / 4) * n := by
    have hq : c / euclideanInfDist U x * (|P x| + η) ≤ c * (cP * (M * κ)) + ε / 4 := by
      have e1 : c / euclideanInfDist U x * (|P x| + η) =
          c * (|P x| / euclideanInfDist U x) + c * ε / (4 * c + 1) := by
        rw [hη]
        field_simp
      rw [e1]
      have e2 : c * ε / (4 * c + 1) ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have e3 := mul_le_mul_of_nonneg_left hPx hc0
      linarith
    calc |e z - e x| * |P z| ≤ c / euclideanInfDist U x * n * (|P x| + η) :=
          mul_le_mul he h3 (abs_nonneg _) (by positivity)
      _ = c / euclideanInfDist U x * (|P x| + η) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq hn0
  have a4 : |e x| * |P z - P x| ≤ Real.sqrt d * ((‖fderiv ℝ P x‖ + ε') * n) :=
    mul_le_mul hex h2 (abs_nonneg _) hsd
  have hid : steinTangent U a r h z + e z * P z - (steinTangent U a r h x + e x * P x) =
      (steinTangent U a r h z - steinTangent U a r h x) + (e z - e x) * P z +
        e x * (P z - P x) := by ring
  show |steinTangent U a r h z + e z * P z - (steinTangent U a r h x + e x * P x)| ≤ _
  rw [hid]
  have hsum : |(steinTangent U a r h z - steinTangent U a r h x) + (e z - e x) * P z +
      e x * (P z - P x)| ≤ (‖fderiv ℝ (steinTangent U a r h) x‖ + ε') * n +
        (c * (cP * (M * κ)) + ε / 4) * n + Real.sqrt d * ((‖fderiv ℝ P x‖ + ε') * n) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 ?_)) ?_)
    · rw [abs_mul]
      exact a3
    · rw [abs_mul]
      exact a4
  refine hsum.trans ?_
  have hε4 : ε' * (1 + Real.sqrt d) = ε / 4 := by
    rw [hε']
    field_simp
  have hcoef : (‖fderiv ℝ (steinTangent U a r h) x‖ + ε') + (c * (cP * (M * κ)) + ε / 4) +
      Real.sqrt d * (‖fderiv ℝ P x‖ + ε') ≤ steinExtLipConst d r R₀ * M + ε := by
    have hL : steinExtLipConst d r R₀ * M = (1 + steinGlueConst d r R₀ * κ) * M +
        (3 * K + Real.sqrt d) * (2 * M * (1 + κ)) + c * (cP * (M * κ)) +
        Real.sqrt d * (c2 * (d * (2 * M * (1 + κ)))) := by
      rw [steinExtLipConst]
      ring
    have hgc : 0 ≤ steinGlueConst d r R₀ := by
      unfold steinGlueConst
      positivity
    have hs1 : 0 ≤ (1 + steinGlueConst d r R₀ * κ) * M := by positivity
    have hs2 := mul_le_mul_of_nonneg_left hDP hsd
    have hε2 : ε' + Real.sqrt d * ε' = ε / 4 := by rw [← hε4]; ring
    have hsP : Real.sqrt d * (‖fderiv ℝ P x‖ + ε') =
        Real.sqrt d * ‖fderiv ℝ P x‖ + Real.sqrt d * ε' := by ring
    rw [hL, hsP]
    linarith
  calc (‖fderiv ℝ (steinTangent U a r h) x‖ + ε') * n + (c * (cP * (M * κ)) + ε / 4) * n +
        Real.sqrt d * ((‖fderiv ℝ P x‖ + ε') * n)
      = ((‖fderiv ℝ (steinTangent U a r h) x‖ + ε') + (c * (cP * (M * κ)) + ε / 4) +
          Real.sqrt d * (‖fderiv ℝ P x‖ + ε')) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hn0

/-! ## The cutoff and the extension `θ W` -/

private theorem abs_sub_le_of_hasFDerivAt_ex' {f : Vec d → ℝ} {f' : Vec d →L[ℝ] ℝ} {x : Vec d}
    (hf : HasFDerivAt f f' x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, |f z - f x| ≤ (‖f'‖ + ε) * ‖z - x‖ := by
  have h := abs_sub_le_of_hasFDerivAt_ex hf.differentiableAt hε
  rwa [hf.fderiv] at h

/-- **A smooth cutoff**: `θ ∈ C²`, `0 ≤ θ ≤ 1`, `θ = 1` on `Ū`, `θ = 0` on `{δ ≥ r/16}`, and `θ` has
compact support (smooth Urysohn, `exists_contMDiffMap_zero_one_of_isClosed`). -/
theorem exists_steinCutoff (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) :
    ∃ θ : Vec d → ℝ, ContDiff ℝ 2 θ ∧ EqOn θ 1 (closure U) ∧
      EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x} ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧
        HasCompactSupport θ := by
  have hs : IsClosed {x : Vec d | r / 16 ≤ euclideanInfDist U x} :=
    isClosed_le continuous_const (continuous_euclideanInfDist U)
  have hd : Disjoint {x : Vec d | r / 16 ≤ euclideanInfDist U x} (closure U) := by
    refine Set.disjoint_left.2 fun x hx hxU => ?_
    have h0 := euclideanInfDist_le x hxU
    have h1 : euclideanNorm (x - x) = 0 := by
      rw [sub_self]
      simp [euclideanNorm, euclideanSq, dot]
    have : r / 16 ≤ 0 := (show r / 16 ≤ euclideanInfDist U x from hx).trans (h1 ▸ h0)
    linarith
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, Vec d)) (n := 2) hs isClosed_closure hd
  have hball : closure U ⊆ Metric.closedBall a R₀ :=
    closure_minimal (fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((norm_le_euclideanNorm_ex _).trans (hR hy).le)) Metric.isClosed_closedBall
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hf1, hf0, hf01, ?_⟩
  refine IsCompact.of_isClosed_subset (isCompact_closedBall a (r / 16 + R₀)) (isClosed_tsupport _)
    (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall)
  have hδ : euclideanInfDist U x < r / 16 := by
    by_contra h
    exact hx (hf0 (not_lt.1 h))
  have hp := hball (convexProjection_mem_closure hU hne x)
  rw [Metric.mem_closedBall, dist_eq_norm] at hp ⊢
  have h1 := norm_sub_convexProjection_le hU hne x
  calc ‖x - a‖ = ‖(x - convexProjection U x) + (convexProjection U x - a)‖ := by
        congr 1
        abel
    _ ≤ ‖x - convexProjection U x‖ + ‖convexProjection U x - a‖ := norm_add_le _ _
    _ ≤ r / 16 + R₀ := by linarith

/-- The extension before the identification with `Ext`: `θ W`, with `W = steinGlue u`. -/
def steinExt (U : Set (Vec d)) (a : Vec d) (r : ℝ) (θ u : Vec d → ℝ) (x : Vec d) : ℝ :=
  θ x * steinGlue U a r u x

/-- The derivative of `θ W`: `θ DW + W Dθ`. -/
def steinExtDeriv (U : Set (Vec d)) (a : Vec d) (r : ℝ) (θ u : Vec d → ℝ) (x : Vec d) :
    Vec d →L[ℝ] ℝ :=
  θ x • steinGlueDeriv U a r u x + steinGlue U a r u x • fderiv ℝ θ x

theorem hasFDerivAt_steinExt (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u θ : Vec d → ℝ} (hu : ContDiff ℝ 2 u) (hθ : Differentiable ℝ θ)
    {M₁ M : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M)
    (x : Vec d) : HasFDerivAt (steinExt U a r θ u) (steinExtDeriv U a r θ u x) x :=
  (hθ x).hasFDerivAt.mul (hasFDerivAt_steinGlue hU hne hr hR hu hM₁ hM x)

/-- **Bounds on `{δ ≤ r/8}`**: `|W| ≤ M₀ + M₁ r/8 + 3 M (κ r/8)²` and
`|DW v| ≤ M₁ + c M κ r/8` (`‖v‖ ≤ 1`), comparing with the nearest point of `Ū`. -/
theorem abs_steinGlue_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M₀ M₁ M : ℝ}
    (hM₀ : ∀ y, |u y| ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {x : Vec d} (hδ : euclideanInfDist U x ≤ r / 8) :
    |steinGlue U a r u x| ≤ M₀ + M₁ * (r / 8) + 3 * (M * (steinLipConst d r R₀ * (r / 8)) ^ 2) ∧
      ∀ v : Vec d, ‖v‖ ≤ 1 → |steinGlueDeriv U a r u x v| ≤
        M₁ + steinGlueConst d r R₀ * (M * (steinLipConst d r R₀ * (r / 8))) := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
  have hM10 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x)
  have hR0 := nonneg_of_ball_ex hne hR
  have hκ0 : 0 ≤ steinLipConst d r R₀ := steinLipConst_nonneg hr (by linarith)
  have hc0 : 0 ≤ steinGlueConst d r R₀ := by
    unfold steinGlueConst
    have := steinNormalConst_nonneg (d := d) hr hR0
    positivity
  have hDu : ∀ y v, ‖v‖ ≤ 1 → |fderiv ℝ u y v| ≤ M₁ := fun y v hv => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      ((mul_le_mul (hM₁ y) hv (norm_nonneg v) hM10).trans_eq (mul_one _))
  by_cases hx : x ∈ closure U
  · rw [show steinGlue U a r u x = u x by simp [steinGlue, hx],
      show steinGlueDeriv U a r u x = fderiv ℝ u x by simp [steinGlueDeriv, hx]]
    refine ⟨(hM₀ x).trans (by nlinarith [sq_nonneg (M * (steinLipConst d r R₀ * (r / 8)))]),
      fun v hv => (hDu x v hv).trans ?_⟩
    have : 0 ≤ steinGlueConst d r R₀ * (M * (steinLipConst d r R₀ * (r / 8))) := by positivity
    linarith
  · rw [show steinGlue U a r u x = steinRaw U a r u x by simp [steinGlue, hx],
      show steinGlueDeriv U a r u x = fderiv ℝ (steinRaw U a r u) x by simp [steinGlueDeriv, hx]]
    have hp := convexProjection_mem_closure hU hne x
    have hxp : ‖x - convexProjection U x‖ ≤ r / 8 :=
      (norm_sub_convexProjection_le hU hne x).trans hδ
    have hn0 := norm_nonneg (x - convexProjection U x)
    set p := convexProjection U x
    have hκn : steinLipConst d r R₀ * ‖x - p‖ ≤ steinLipConst d r R₀ * (r / 8) :=
      mul_le_mul_of_nonneg_left hxp hκ0
    constructor
    · have h1 := abs_steinRaw_sub_le (a := a) hU hne hr hR hu hM hp hδ
      have h2 : |fderiv ℝ u p (x - p)| ≤ M₁ * (r / 8) := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM₁ p) hxp hn0 hM10)
      have h3 : 3 * (M * (steinLipConst d r R₀ * ‖x - p‖) ^ 2) ≤
          3 * (M * (steinLipConst d r R₀ * (r / 8)) ^ 2) := by
        gcongr
      have h4 := hM₀ p
      have e : steinRaw U a r u x = (steinRaw U a r u x - u p - fderiv ℝ u p (x - p)) + u p +
          fderiv ℝ u p (x - p) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (steinRaw U a r u x - u p - fderiv ℝ u p (x - p)) (u p)
      linarith
    · intro v hv
      have h1 := abs_fderiv_steinRaw_apply_sub_le hU hne hr hR hu hM₁ hM hx hp hδ hv
      have h2 : steinGlueConst d r R₀ * (M * (steinLipConst d r R₀ * ‖x - p‖)) ≤
          steinGlueConst d r R₀ * (M * (steinLipConst d r R₀ * (r / 8))) := by
        gcongr
      have h3 := hDu p v hv
      have e : fderiv ℝ (steinRaw U a r u) x v = (fderiv ℝ (steinRaw U a r u) x v -
          fderiv ℝ u p v) + fderiv ℝ u p v := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith

/-- The product of a bounded function with local Lipschitz bounds and a function with local
Lipschitz bounds at `x`: `|f g(z) - f g(x)| ≤ (A L_g + B L_f + ε) ‖z - x‖` near `x`. -/
theorem eventually_abs_mul_sub_le {f g : Vec d → ℝ} {x : Vec d} {A B Lf Lg : ℝ}
    (hA : ∀ z, |f z| ≤ A) (hB : |g x| ≤ B)
    (hf : ∀ ε > 0, ∀ᶠ z in 𝓝 x, |f z - f x| ≤ (Lf + ε) * ‖z - x‖)
    (hg : ∀ ε > 0, ∀ᶠ z in 𝓝 x, |g z - g x| ≤ (Lg + ε) * ‖z - x‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, |f z * g z - f x * g x| ≤ (A * Lg + B * Lf + ε) * ‖z - x‖ := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  set ε₁ := ε / (A + B + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  filter_upwards [hf ε₁ hε₁0, hg ε₁ hε₁0] with z h1 h2
  have hn := norm_nonneg (z - x)
  have e : f z * g z - f x * g x = f z * (g z - g x) + g x * (f z - f x) := by ring
  rw [e]
  have t1 : |f z * (g z - g x)| ≤ A * ((Lg + ε₁) * ‖z - x‖) := by
    rw [abs_mul]
    exact mul_le_mul (hA z) h2 (abs_nonneg _) hA0
  have t2 : |g x * (f z - f x)| ≤ B * ((Lf + ε₁) * ‖z - x‖) := by
    rw [abs_mul]
    exact mul_le_mul hB h1 (abs_nonneg _) hB0
  have hsum : (A + B) * ε₁ ≤ ε := by
    rw [hε₁, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have : (A + B) * ε₁ * ‖z - x‖ ≤ ε * ‖z - x‖ := mul_le_mul_of_nonneg_right hsum hn
  nlinarith

/-- Uniform local Lipschitz bounds give continuity. -/
theorem continuous_of_forall_eventually {f : Vec d → ℝ} {L : ℝ}
    (h : ∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, |f z - f x| ≤ (L + ε) * ‖z - x‖) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc : ∀ s : ℝ, Tendsto (fun z : Vec d => f x + s * ‖z - x‖) (𝓝 x) (𝓝 (f x)) := fun s => by
    have : Continuous fun z : Vec d => f x + s * ‖z - x‖ := by fun_prop
    simpa using this.tendsto x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hc (-(|L| + 1))) (hc (|L| + 1)) ?_ ?_ <;>
  · filter_upwards [h x 1 one_pos] with z hz
    have hn := norm_nonneg (z - x)
    have : (L + 1) * ‖z - x‖ ≤ (|L| + 1) * ‖z - x‖ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) hn
    have := abs_le.1 (hz.trans this)
    linarith

theorem one_add_le_steinExtLipConst (hr : 0 < r) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    1 + steinGlueConst d r R₀ * steinLipConst d r R₀ ≤ steinExtLipConst d r R₀ := by
  have hκ0 : 0 ≤ steinLipConst d r R₀ := steinLipConst_nonneg hr (by linarith)
  have hc0 := steinNormalConst_nonneg (d := d) hr hR₀
  have hK : 0 ≤ steinDerivConst d r R₀ := by
    unfold steinDerivConst
    have : 0 ≤ 4 / r * (r / 8 + Real.sqrt d * (r / 8 + R₀)) := by positivity
    positivity
  have h4 : 0 ≤ 4 / r * (r / 8 + R₀) := by positivity
  unfold steinExtLipConst
  have : 0 ≤ (3 * steinDerivConst d r R₀ + Real.sqrt d) * (2 * (1 + steinLipConst d r R₀)) +
      2 * d * Real.sqrt d * (steinNormalConst d r R₀ * steinLipConst d r R₀) +
      Real.sqrt d * ((4 / r * (r / 8 + R₀) * steinDerivConst d r R₀ +
        2 * steinDerivConst d r R₀ + 1 / 2) * (d * (2 * (1 + steinLipConst d r R₀)))) := by
    positivity
  linarith

/-- **The derivative of the extension `θ W` is Lipschitz**: for `‖v‖ ≤ 1`,
`|D(θW)(y) v - D(θW)(x) v| ≤ L ‖y - x‖`. Local bounds at every point: on `{δ < r/8}` from
`abs_steinGlueDeriv_sub_le_of_mem` (points of `Ū`) and
`eventually_abs_steinGlueDeriv_sub_le_of_notMem` (other points), with the product rule; on
`{δ > r/16}` the derivative vanishes. Then `abs_sub_le_of_forall_eventually`. -/
theorem exists_abs_steinExtDeriv_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u θ : Vec d → ℝ} (hu : ContDiff ℝ 2 u) (hθ : ContDiff ℝ 2 θ)
    (hθ0 : EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x}) (hθ1 : ∀ x, |θ x| ≤ 1)
    {M₀ M₁ M N₁ N₂ : ℝ} (hM₀ : ∀ y, |u y| ≤ M₀) (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) (hN₁ : ∀ y, ‖fderiv ℝ θ y‖ ≤ N₁)
    (hN₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ N₂) :
    ∃ L, ∀ v : Vec d, ‖v‖ ≤ 1 → ∀ x y,
      |steinExtDeriv U a r θ u y v - steinExtDeriv U a r θ u x v| ≤ L * ‖y - x‖ := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) a‖).trans (hM a)
  have hM10 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ a)
  have hM00 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ a)
  have hN10 : 0 ≤ N₁ := (norm_nonneg _).trans (hN₁ a)
  have hN20 : 0 ≤ N₂ := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ θ) a‖).trans (hN₂ a)
  have hR0 := nonneg_of_ball_ex hne hR
  have hκ0 : 0 ≤ steinLipConst d r R₀ := steinLipConst_nonneg hr (by linarith)
  have hgc0 : 0 ≤ steinGlueConst d r R₀ := by
    unfold steinGlueConst
    have := steinNormalConst_nonneg (d := d) hr hR0
    positivity
  have hEL := one_add_le_steinExtLipConst (d := d) hr hR0
  set κ := steinLipConst d r R₀
  set BW := M₀ + M₁ * (r / 8) + 3 * (M * (κ * (r / 8)) ^ 2) with hBW
  set BG := M₁ + steinGlueConst d r R₀ * (M * (κ * (r / 8))) with hBG
  set LG := steinExtLipConst d r R₀ * M with hLG
  have hBW0 : 0 ≤ BW := by positivity
  have hBG0 : 0 ≤ BG := by positivity
  have hLG0 : 0 ≤ LG := mul_nonneg (by nlinarith [mul_nonneg hgc0 hκ0]) hM0
  set L := 1 * LG + BG * N₁ + (N₁ * BG + BW * N₂) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨L, fun v hv => ?_⟩
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  set G : Vec d → ℝ := fun y => steinGlueDeriv U a r u y v with hG
  set W : Vec d → ℝ := steinGlue U a r u with hW
  set k : Vec d → ℝ := fun y => fderiv ℝ θ y v with hk
  have hfE : ∀ y, steinExtDeriv U a r θ u y v = θ y * G y + k y * W y := fun y => by
    simp only [steinExtDeriv, add_apply, smul_apply,
      smul_eq_mul, hG, hk, hW]
    ring
  set F : Vec d → ℝ := fun y => steinExtDeriv U a r θ u y v with hF
  have hloc : ∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, |F z - F x| ≤ (L + ε) * ‖z - x‖ := by
    intro x ε hε
    by_cases hδ : euclideanInfDist U x < r / 8
    · -- local bounds for the four factors
      obtain ⟨hWx, hGx⟩ := abs_steinGlue_le (a := a) hU hne hr hR hu hM₀ hM₁ hM hδ.le
      have hθl : ∀ η > 0, ∀ᶠ z in 𝓝 x, |θ z - θ x| ≤ (N₁ + η) * ‖z - x‖ := fun η hη => by
        filter_upwards [abs_sub_le_of_hasFDerivAt_ex' (hθd x).hasFDerivAt hη] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_right (by linarith [hN₁ x]) (norm_nonneg _))
      have hDW : ‖steinGlueDeriv U a r u x‖ ≤ BG :=
        ContinuousLinearMap.opNorm_le_of_unit_norm hBG0 fun w hw => by
          rw [Real.norm_eq_abs]
          exact hGx w hw.le
      have hWl : ∀ η > 0, ∀ᶠ z in 𝓝 x, |W z - W x| ≤ (BG + η) * ‖z - x‖ := fun η hη => by
        filter_upwards [abs_sub_le_of_hasFDerivAt_ex'
          (hasFDerivAt_steinGlue hU hne hr hR hu hM₁ hM x) hη] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hkl : ∀ η > 0, ∀ᶠ z in 𝓝 x, |k z - k x| ≤ (N₂ + η) * ‖z - x‖ := fun η hη =>
        Filter.Eventually.of_forall fun z =>
          (abs_fderiv_apply_sub_le hθ hN₂ hv x z).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hGl : ∀ η > 0, ∀ᶠ z in 𝓝 x, |G z - G x| ≤ (LG + η) * ‖z - x‖ := by
        intro η hη
        by_cases hx : x ∈ closure U
        · have hb : Metric.ball x (r / 8 / (Real.sqrt d + 1)) ∈ 𝓝 x :=
            Metric.ball_mem_nhds x (by positivity)
          filter_upwards [hb] with z hz
          rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hz
          have hz' : Real.sqrt d * ‖z - x‖ ≤ r / 8 := by
            nlinarith [norm_nonneg (z - x)]
          refine (abs_steinGlueDeriv_sub_le_of_mem hU hne hr hR hu hM₁ hM hx hz' hv).trans ?_
          have := mul_le_mul_of_nonneg_right hEL hM0
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        · exact eventually_abs_steinGlueDeriv_sub_le_of_notMem hU hne hr hR hu hM₁ hM hx hδ hv hη
      have hkb : ∀ z, |k z| ≤ N₁ := fun z => by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ v).trans
          ((mul_le_mul (hN₁ z) hv (norm_nonneg v) hN10).trans_eq (mul_one _))
      have p1 := eventually_abs_mul_sub_le (f := θ) (g := G) hθ1 (hGx v hv) hθl hGl
        (half_pos hε)
      have p2 := eventually_abs_mul_sub_le (f := k) (g := W) hkb hWx hkl hWl (half_pos hε)
      filter_upwards [p1, p2] with z h1 h2
      simp only [hF, hfE]
      have e : θ z * G z + k z * W z - (θ x * G x + k x * W x) =
          (θ z * G z - θ x * G x) + (k z * W z - k x * W x) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [hL]
      ring
    · have hO : IsOpen {y : Vec d | r / 16 < euclideanInfDist U y} :=
        isOpen_lt continuous_const (continuous_euclideanInfDist U)
      have hzero : ∀ y ∈ {y : Vec d | r / 16 < euclideanInfDist U y}, F y = 0 := by
        intro y hy
        have hev : θ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz =>
            hθ0 (show r / 16 ≤ euclideanInfDist U z from le_of_lt hz)
        have hk0 : fderiv ℝ θ y = 0 := by
          rw [hev.fderiv_eq]
          exact fderiv_const_apply 0
        simp only [hF, hfE, hk, hk0, zero_apply, zero_mul, add_zero, hev.eq_of_nhds]
      have hx : x ∈ {y : Vec d | r / 16 < euclideanInfDist U y} := by
        show r / 16 < euclideanInfDist U x
        linarith
      filter_upwards [hO.mem_nhds hx] with z hz
      rw [hzero z hz, hzero x hx, sub_zero, abs_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
  intro x y
  exact abs_sub_le_of_forall_eventually (continuous_of_forall_eventually hloc) hloc x y

end QSH
