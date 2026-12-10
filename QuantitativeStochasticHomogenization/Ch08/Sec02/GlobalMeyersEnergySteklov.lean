import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEnergy
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli

/-!
# Section 8.2, (8.17): the Steklov difference inequality at a fixed time

Armstrong–Kuusi–Mourrat, Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19162).
Filled gap: (8.17) is cited; the energy inequality up to the parabolic boundary is proved by
Steklov averaging (RULING-8-2 item 7). This file is step 2 of the route in
`GlobalMeyersEnergy.lean`.

At a time `t ∈ (t₀, t₁)` where the slice `v(t)` is in `H¹₀(U)`, and for `h > 0`, test the weak
slice identity with `ζ = χ v(t)`, where `χ ≥ 0` is a bounded `C¹` weight. On `(t - h, t]` this is
`fluxWeakSlice_h10`; when `t - h ≤ t₀` it is `fluxWeakSlice_initial_h10`, with `v` extended by
zero before `t₀`. The inequality `(a - b) a ≥ ½ (a² - b²)` then gives
`½ ∫_U χ (v(t)² - ṽ(t - h)²) ≤ -∫_{U × (max(t-h, t₀), t]} G · (χ ∇v(t) + v(t) ∇χ)`
(`steklov_slice_le_pdz`). Here `ṽ` is the zero extension (`zeroExtBefore_pdz`).
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The extension of `v` by zero before `t₀`, at the time `σ`. -/
def zeroExtBefore_pdz (v : Vec d × ℝ → ℝ) (t₀ σ : ℝ) (x : Vec d) : ℝ :=
  if t₀ < σ then v (x, σ) else 0

/-- `½ c (a² - b²) ≤ (a - b) c a` for `c ≥ 0`: the difference is `½ c (a - b)²`. -/
theorem half_mul_sq_sub_le_pdz {a b c : ℝ} (hc : 0 ≤ c) :
    c * (a ^ 2 - b ^ 2) / 2 ≤ a * (c * a) - b * (c * a) := by
  nlinarith [mul_nonneg hc (sq_nonneg (a - b))]

/-- **The Steklov difference inequality at a fixed time (step 2).** Let `∂ₜv = ∇·G` in
`(t₀, t₁) × U`, `G ∈ L²`, with zero initial trace. Let `χ ≥ 0` be a `C¹` weight with
`|χ|, |∂ᵢχ| ≤ M`, and let `t ∈ (t₀, t₁)` be a time where the slice `v(t)` is in `H¹₀(U)`. For
`h > 0`, with `ṽ` the extension of `v` by zero before `t₀` and `ṽ(t - h) ∈ L²(U)`:
`½ ∫_U χ (v(t)² - ṽ(t - h)²) ≤ -∫_{U × (max(t - h, t₀), t]} G · (χ ∇v(t) + v(t) ∇χ)`.
Filled gap (AKM 19150-19162; RULING-8-2 item 7). -/
theorem steklov_slice_le_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hv : IsParabolicFluxSolution U (Ioo t₀ t₁) v G)
    (hinit : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      Tendsto (fun t => ∫ x in U, v.toFun (x, t) * ψ x) (𝓝[>] t₀) (𝓝 0))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M)
    (hχg : ∀ x i, |PDE.spaceGradC1 χ x i| ≤ M) (hχ0 : ∀ x, 0 ≤ χ x)
    {t h : ℝ} (ht : t ∈ Ioo t₀ t₁) (hh : 0 < h)
    (hH : H01 U (PDE.parSlice v.toFun t) (PDE.parSlice v.grad t))
    (hprev : MemLp (zeroExtBefore_pdz v.toFun t₀ (t - h)) 2 (volume.restrict U)) :
    (∫ x in U, χ x * (v.toFun (x, t) ^ 2 - zeroExtBefore_pdz v.toFun t₀ (t - h) x ^ 2)) / 2 ≤
      -∫ z in U ×ˢ Ioc (max (t - h) t₀) t, ∑ i, G z i *
        (χ z.1 * v.grad (z.1, t) i + v.toFun (z.1, t) * PDE.spaceGradC1 χ z.1 i) := by
  set w := hH.toH10Function
  have hut : MemLp (fun x => v.toFun (x, t)) 2 (volume.restrict U) := hH.1
  set a : Vec d → ℝ := fun x => v.toFun (x, t)
  set b : Vec d → ℝ := zeroExtBefore_pdz v.toFun t₀ (t - h)
  have hca : MemLp (fun x => χ x * a x) 2 (volume.restrict U) :=
    memLp_mul_bdd_pdz hχ.continuous hχb hut
  have hcb : MemLp (fun x => χ x * b x) 2 (volume.restrict U) :=
    memLp_mul_bdd_pdz hχ.continuous hχb hprev
  have hI1 : Integrable (fun x => a x * (χ x * a x)) (volume.restrict U) :=
    hut.integrable_mul hca
  have hI2 : Integrable (fun x => b x * (χ x * a x)) (volume.restrict U) :=
    hprev.integrable_mul hca
  have hI3 : Integrable (fun x => χ x * (a x ^ 2 - b x ^ 2) / 2) (volume.restrict U) := by
    have e : (fun x => χ x * (a x ^ 2 - b x ^ 2) / 2) =
        fun x => (a x * (χ x * a x) - b x * (χ x * b x)) / 2 := by
      funext x
      ring
    rw [e]
    exact (hI1.sub (hprev.integrable_mul hcb)).div_const 2
  -- `½ ∫ χ (a² - b²) ≤ ∫ a χ a - ∫ b χ a`
  have hkey : (∫ x in U, χ x * (a x ^ 2 - b x ^ 2)) / 2 ≤
      (∫ x in U, a x * (χ x * a x)) - ∫ x in U, b x * (χ x * a x) := by
    rw [← integral_sub hI1 hI2, ← integral_div]
    exact integral_mono hI3 (hI1.sub hI2) fun x => half_mul_sq_sub_le_pdz (hχ0 x)
  by_cases hA : t₀ < t - h
  · -- `t - h ∈ (t₀, t₁)`: the identity on `(t - h, t]`
    have hbA : b = fun x => v.toFun (x, t - h) := funext fun _ => ite_eq_left hA
    have hσ : t - h ∈ Ioo t₀ t₁ := ⟨hA, by linarith [ht.2]⟩
    have hprev' : MemLp (fun x => v.toFun (x, t - h)) 2 (volume.restrict U) := by
      rw [← hbA]
      exact hprev
    have hid := fluxWeakSlice_h10 hU ordConnected_Ioo v hG hv hχ hχb hχg w hσ ht
      (by linarith) hprev' hut
    have hid' : (∫ x in U, a x * (χ x * a x)) - ∫ x in U, b x * (χ x * a x) =
        -∫ z in U ×ˢ Ioc (t - h) t, ∑ i, G z i *
          (χ z.1 * v.grad (z.1, t) i + v.toFun (z.1, t) * PDE.spaceGradC1 χ z.1 i) := by
      rw [hbA]
      exact hid
    rw [max_eq_left hA.le]
    exact hkey.trans_eq hid'
  · -- `t - h ≤ t₀`: `ṽ(t - h) = 0`, and the identity from the initial time
    have hbB : b = fun _ => 0 := funext fun _ => ite_eq_right hA
    have hid := fluxWeakSlice_initial_h10 hU v hG hv hinit hχ hχb hχg w ht hut
    have hb0 : ∫ x in U, b x * (χ x * a x) = 0 := by
      rw [hbB]
      simp
    rw [max_eq_right (not_lt.1 hA)]
    calc _ ≤ (∫ x in U, a x * (χ x * a x)) - ∫ x in U, b x * (χ x * a x) := hkey
      _ = ∫ x in U, a x * (χ x * a x) := by rw [hb0, sub_zero]
      _ = _ := hid

end QSH
