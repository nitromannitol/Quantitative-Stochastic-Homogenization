import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820CorrectorScale
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallHolder

/-!
# Theorem 8.20: (3.94) above the lattice scale, from (3.85) and the De Giorgi–Nash estimate

Armstrong–Kuusi–Mourrat, Remark 3.19 (p. 102), used in the proof of Theorem 8.20
(pp. 340–341) at every centre `y` above `X_{(σ+d)/2}(y)`.

The book reduces (3.94) to (3.95) by the interpolation inequality (3.96) (Exercise 3.20) and
proves (3.95) by the De Giorgi–Nash estimate (3.2) for `w(x) = e·x + φ_e(x)`, which solves
`-∇·(a∇w) = 0`, with (3.85). Here:

* `exists_correctorOscillationAbove_of_correctorL2Above`: for one coefficient field, (3.85) at `y`
  above `X ⩾ 1` with the exponent `θ` gives (3.94) at `y` above `X` with the exponent `γθ`,
  `γ = β/(β + d)`, `β` the De Giorgi–Nash exponent (`exists_ball_holder`). The De Giorgi–Nash
  estimate is applied in `B_{4r}(y)` to `w - e·y - (φ_e)_{B_{4r}(y)}`, whose `L̲²` norm is at most
  `2(1 + K)4r` by (3.85) (the book's (3.95)).
  Filled gap: the interpolation (3.96), which the book leaves as Exercise 3.20, in the form needed:
  if `|f(z)| = M` and `f` oscillates by at most `D` on `B_ρ(z)`, then
  `(M - D)²|B_ρ| ⩽ ∫_{B_{4r}} f²`; with `ρ = r^{1-γ'}`, `γ' = θ/(β + d)`, both terms are
  `C r^{1-γθ}`. The exponent `γ = β/(β + d)` is smaller than the `2β/(2β + d)` that (3.96) gives
  with the optimal radius, because of this choice of `ρ`; the book's "after shrinking the
  exponent" covers it.
* `theorem820NamedScaleInputs_of_green`: the named input `Theorem820NamedScaleInputs` from
  `Theorem820GreenScaleInputs` ((8.52) and (E.8) only): (3.85) at every centre above the lattice
  scale is `exists_lattice_correctorL2Above`, (3.94) follows by the lemma above, and the lattice
  families are combined by their maximum.
* `theorem_8_20_of_lemmas_and_green_inputs`: Theorem 8.20 from Lemmas 8.22, 8.25 and the named
  inputs (8.52), (E.8) and (8.71).

Input: (3.85) comes from `exists_translated_corrector_bounds`, proved from the printed Lemma 3.17
(`exists_corrector_bounds`); see `Theorem820CorrectorScale.lean`. Known inputs still on the
high-contrast route: see
CORRESPONDENCE.md, section
'Lemma 3.17, Lemma 6.1 and Proposition 6.2: sublinearity of the correctors'.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `e_k · v = v_k`. -/
private theorem dot_unitVector_t820 (k : Fin d) (v : Vec d) : dot (unitVector k) v = v k := by
  simp [dot, unitVector, Pi.single_apply]

/-- `‖f - c‖_{L̲²(B_R(y))} ⩽ M` gives `∫_{B_R(y)} (f - c)² ⩽ M² |B_R|`. -/
private theorem setIntegral_le_of_scalarRms_sub_le {f : Vec d → ℝ} {y : Vec d} {R c M : ℝ}
    (hR : 0 < R) (hM : scalarRms volume (ball y R) (fun x => f x - c) ≤ M) :
    ∫ x in ball y R, (f x - c) ^ 2 ≤ M ^ 2 * volume.real (ball y R) := by
  have hV := volume_real_ball_pos y hR
  have hM' : Real.sqrt (⨍ x in ball y R, (f x - c) ^ 2) ≤ M := hM
  have h0 : 0 ≤ ⨍ x in ball y R, (f x - c) ^ 2 :=
    setAverage_nonneg_of_nonneg fun x => sq_nonneg _
  have hle : ⨍ x in ball y R, (f x - c) ^ 2 ≤ M ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hM' 2
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV] at hle
  linarith

/-! ## Remark 3.19: the pieces -/

/-- Local `L²` on the balls `B_R(0)` gives `L²` on every ball `B_ρ(y)`. -/
private theorem memLp_ball_of_ball_zero_t820 {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R))) (y : Vec d) (ρ : ℝ) :
    MemLp f 2 (volume.restrict (ball y ρ)) ∧ MemLp g 2 (volume.restrict (ball y ρ)) := by
  have hnv : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
  have h1 := h (euclideanNorm y + |ρ| + 1) (by linarith [abs_nonneg ρ])
  have hsub : ball y ρ ⊆ ball 0 (euclideanNorm y + |ρ| + 1) :=
    ball_subset_ball_of_add_le (by rw [sub_zero]; linarith [le_abs_self ρ])
  exact ⟨h1.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h1.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

/-- `x ↦ (x - y)_k + f(x) - c` has the weak gradient `e_k + ∇f`. -/
private theorem hasWeakGradient_affine_sub_t820 {f : Vec d → ℝ} {g : Vec d → Vec d} (k : Fin d)
    (y : Vec d) (c : ℝ) (h : HasWeakGradient univ f g) :
    HasWeakGradient univ (fun x => (x - y) k + (f x - c)) (fun x => unitVector k + g x) := by
  have h2 := (hasWeakGradient_add (hasWeakGradient_dot (unitVector k)) h).sub_const (y k + c)
  have e1 : (fun x => (x - y) k + (f x - c)) =
      fun x => dot (unitVector k) x + f x - (y k + c) := by
    funext x
    simp only [Pi.sub_apply, dot_unitVector_t820]
    ring
  rw [e1]
  exact h2

/-- `x ↦ (x - y)_k + f(x) - c` is in `L²(B_R(y))` if `f` is. -/
private theorem memLp_affine_sub_t820 {f : Vec d → ℝ} {y : Vec d} (k : Fin d) {R c : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball y R))) :
    MemLp (fun x => (x - y) k + (f x - c)) 2 (volume.restrict (ball y R)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y R)
  have hlin : MemLp (fun x : Vec d => (x - y) k) 2 (volume.restrict (ball y R)) := by
    refine MemLp.of_bound
      (by fun_prop : Continuous fun x : Vec d => (x - y) k).aestronglyMeasurable R ?_
    refine ae_restrict_of_forall_mem (measurableSet_ball y R) fun x hx => ?_
    have hx' : euclideanNorm (x - y) < R := hx
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_euclideanNorm (x - y) k).trans hx'.le
  have h := MemLp.add (f := fun x : Vec d => (x - y) k) (g := fun x => f x - c) hlin
    (hf.sub (memLp_const c))
  exact h

/-- The `L̲²` norm of `(x - y)_k + f - c` on `B_R(y)`, from
`∫_{B_R(y)} (f - c)² ⩽ (KR^{1-θ})²|B_R|`: at most `2(1 + K)R` for `R ⩾ 1` (the input of the
book's (3.95)). -/
private theorem scalarRms_affine_sub_le_t820 {f : Vec d → ℝ} {y : Vec d} {k : Fin d} {R c K θ : ℝ}
    (hR : 1 ≤ R) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hf : MemLp f 2 (volume.restrict (ball y R)))
    (hIR : ∫ x in ball y R, (f x - c) ^ 2 ≤ (K * R ^ (1 - θ)) ^ 2 * volume.real (ball y R)) :
    scalarRms volume (ball y R) (fun x => (x - y) k + (f x - c)) ≤ 2 * (1 + K) * R := by
  have hR0 : 0 < R := by linarith
  have hfin : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y R)
  have hVR := volume_real_ball_pos y hR0
  have hint1 : IntegrableOn (fun x => ((x - y) k + (f x - c)) ^ 2) (ball y R) :=
    (memLp_affine_sub_t820 k hf).integrable_sq
  have hint2 : IntegrableOn (fun x => (f x - c) ^ 2) (ball y R) :=
    (hf.sub (memLp_const c)).integrable_sq
  have hpt : ∀ x ∈ ball y R, ((x - y) k + (f x - c)) ^ 2 ≤ 2 * R ^ 2 + 2 * (f x - c) ^ 2 := by
    intro x hx
    have hx' : euclideanNorm (x - y) < R := hx
    have h1 : |(x - y) k| ≤ R := (abs_apply_le_euclideanNorm (x - y) k).trans hx'.le
    have h2 : ((x - y) k) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg ((x - y) k - (f x - c))]
  have hle : ∫ x in ball y R, ((x - y) k + (f x - c)) ^ 2 ≤
      ∫ x in ball y R, (2 * R ^ 2 + 2 * (f x - c) ^ 2) :=
    setIntegral_mono_on hint1 ((integrable_const _).add (Integrable.const_mul hint2 2))
      (measurableSet_ball y R) hpt
  have heq : ∫ x in ball y R, (2 * R ^ 2 + 2 * (f x - c) ^ 2) =
      volume.real (ball y R) * (2 * R ^ 2) + 2 * ∫ x in ball y R, (f x - c) ^ 2 := by
    rw [integral_add (integrable_const _) (Integrable.const_mul hint2 2), integral_const_mul,
      integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  have hRθ : R ^ (1 - θ) ≤ R := by
    calc R ^ (1 - θ) ≤ R ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      _ = R := Real.rpow_one R
  have hKR : (K * R ^ (1 - θ)) ^ 2 ≤ (K * R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hK (Real.rpow_nonneg hR0.le _))
      (mul_le_mul_of_nonneg_left hRθ hK) 2
  have hRV : 0 ≤ R ^ 2 * volume.real (ball y R) := mul_nonneg (sq_nonneg R) hVR.le
  have htot : ∫ x in ball y R, ((x - y) k + (f x - c)) ^ 2 ≤
      (2 * (1 + K) * R) ^ 2 * volume.real (ball y R) := by
    have h1 := hle.trans_eq heq
    have h2 := mul_le_mul_of_nonneg_right hKR hVR.le
    have h3 := mul_nonneg (by nlinarith : (0 : ℝ) ≤ 2 + 8 * K + 2 * K ^ 2) hRV
    nlinarith
  have hpos : 0 ≤ 2 * (1 + K) * R := by nlinarith
  show Real.sqrt (⨍ x in ball y R, ((x - y) k + (f x - c)) ^ 2) ≤ 2 * (1 + K) * R
  calc Real.sqrt (⨍ x in ball y R, ((x - y) k + (f x - c)) ^ 2)
      ≤ Real.sqrt ((2 * (1 + K) * R) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hVR]
        linarith
    _ = 2 * (1 + K) * R := Real.sqrt_sq hpos

/-- The exponents: with `s = r^{θ/(β+d)}`, `r^{-θ} = s^{-β} s^{-d}`, `r^{1-γθ} = r s^{-β}` for
`γ = β/(β + d)`, and `(4r)^{1-θ} ⩽ 4 r s^{-β} s^{-d}`. -/
private theorem t820_exponents {r β θ : ℝ} (hr : 0 < r) (hβ : 0 < β) (hθ : 0 ≤ θ) :
    r ^ (-θ) = (r ^ (θ / (β + d))) ^ (-β) * ((r ^ (θ / (β + d))) ^ d)⁻¹ ∧
    r ^ (1 - β / (β + d) * θ) = r * (r ^ (θ / (β + d))) ^ (-β) ∧
    (4 * r) ^ (1 - θ) ≤
      4 * (r * ((r ^ (θ / (β + d))) ^ (-β) * ((r ^ (θ / (β + d))) ^ d)⁻¹)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβd : (β + d : ℝ) ≠ 0 := by linarith
  have h1 : r ^ (-θ) = (r ^ (θ / (β + d))) ^ (-β) * ((r ^ (θ / (β + d))) ^ d)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
      ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1
    field_simp
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, ← Real.rpow_mul hr.le,
      show -(β / (β + d) * θ) = θ / (β + d) * -β by ring]
  · rw [Real.mul_rpow (by norm_num) hr.le, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, h1]
    have hs0 : 0 < r ^ (θ / (β + d)) := Real.rpow_pos_of_pos hr _
    have hP : 0 ≤ r * ((r ^ (θ / (β + d))) ^ (-β) * ((r ^ (θ / (β + d))) ^ d)⁻¹) :=
      mul_nonneg hr.le (mul_nonneg (Real.rpow_nonneg hs0.le _) (inv_nonneg.2 (pow_pos hs0 d).le))
    refine mul_le_mul_of_nonneg_right ?_ hP
    calc (4 : ℝ) ^ (1 + -θ) ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one 4

/-- The interpolation step (3.96): if `F` oscillates by at most `D ⩽ |F(z)|` on `B_ρ(z) ⊆ U` and
`F = f` almost everywhere there, then `|B_ρ(z)| (|F(z)| - D)² ⩽ ∫_U f²`. -/
private theorem sq_sub_mul_volume_le_t820 {F f : Vec d → ℝ} {z : Vec d} {ρ D : ℝ} {U : Set (Vec d)}
    (hU : ball z ρ ⊆ U) (hf : IntegrableOn (fun x => f x ^ 2) U)
    (hosc : ∀ x ∈ ball z ρ, |F x - F z| ≤ D) (hae : ∀ᵐ x ∂volume, x ∈ ball z ρ → F x = f x)
    (hD : D ≤ |F z|) :
    volume.real (ball z ρ) * (|F z| - D) ^ 2 ≤ ∫ x in U, f x ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (ball z ρ)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z ρ)
  have hlow : ∀ᵐ x ∂volume, x ∈ ball z ρ → (|F z| - D) ^ 2 ≤ f x ^ 2 := by
    filter_upwards [hae] with x hx hxb
    have h1 := hosc x hxb
    have h2 : |F z| - D ≤ |F x| := by
      have := abs_sub_abs_le_abs_sub (F z) (F x)
      rw [abs_sub_comm] at this
      linarith
    rw [hx hxb] at h2
    calc (|F z| - D) ^ 2 ≤ |f x| ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = f x ^ 2 := sq_abs _
  have hA : ∫ _ in ball z ρ, (|F z| - D) ^ 2 ≤ ∫ x in ball z ρ, f x ^ 2 :=
    setIntegral_mono_on_ae (integrable_const _) (hf.mono_set hU) (measurableSet_ball z ρ) hlow
  have hB : ∫ x in ball z ρ, f x ^ 2 ≤ ∫ x in U, f x ^ 2 :=
    setIntegral_mono_set hf (Eventually.of_forall fun x => sq_nonneg _) hU.eventuallyLE
  rw [setIntegral_const, smul_eq_mul] at hA
  exact hA.trans hB

/-- The arithmetic of the interpolation step: from
`(r/s)^d ω (M - D)² ⩽ X² (4r)^d ω` and `X ⩽ 4K r q s^{-d}`, `M - D ⩽ 4·2^d K r q`. -/
private theorem sub_le_of_interp_t820 {M D Xb K r q s ω ρ R : ℝ} (hr : 0 < r) (hs1 : 1 ≤ s)
    (hω : 0 < ω) (hK : 0 ≤ K) (hq : 0 ≤ q) (hMD : D ≤ M) (hX0 : 0 ≤ Xb)
    (hXle : Xb ≤ K * (4 * (r * (q * (s ^ d)⁻¹)))) (hρ : ρ = r / s) (hR : R = 4 * r)
    (key : ρ ^ d * ω * (M - D) ^ 2 ≤ Xb ^ 2 * (R ^ d * ω)) :
    M - D ≤ 4 * 2 ^ d * K * (r * q) := by
  have hs0 : 0 < s := by linarith
  have hsd : 0 < s ^ d := pow_pos hs0 d
  have hsd' : s ^ d ≠ 0 := hsd.ne'
  have hsd1 : 1 ≤ s ^ d := one_le_pow₀ hs1
  have hrd : 0 < r ^ d := pow_pos hr d
  rw [hρ, hR, div_pow, mul_pow] at key
  have key3 : (M - D) ^ 2 ≤ Xb ^ 2 * 4 ^ d * s ^ d := by
    have h1 : r ^ d * (M - D) ^ 2 * ω ≤ r ^ d * (Xb ^ 2 * 4 ^ d * s ^ d) * ω := by
      have := mul_le_mul_of_nonneg_left key hsd.le
      calc r ^ d * (M - D) ^ 2 * ω = s ^ d * (r ^ d / s ^ d * ω * (M - D) ^ 2) := by
            field_simp
        _ ≤ s ^ d * (Xb ^ 2 * (4 ^ d * r ^ d * ω)) := this
        _ = r ^ d * (Xb ^ 2 * 4 ^ d * s ^ d) * ω := by ring
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h1 hω) hrd
  have hY0 : 0 ≤ 4 * K * (r * q) := mul_nonneg (mul_nonneg (by norm_num) hK) (mul_nonneg hr.le hq)
  have hXt : Xb * s ^ d ≤ 4 * K * (r * q) := by
    calc Xb * s ^ d ≤ K * (4 * (r * (q * (s ^ d)⁻¹))) * s ^ d :=
          mul_le_mul_of_nonneg_right hXle hsd.le
      _ = 4 * K * (r * q) := by field_simp
  have hXY : Xb ≤ 4 * K * (r * q) := (le_mul_of_one_le_right hX0 hsd1).trans hXt
  have h4 : (4 : ℝ) ^ d = (2 ^ d) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have key4 : (M - D) ^ 2 ≤ (2 ^ d * (4 * K * (r * q))) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hXt hX0
    have h2 := mul_le_mul_of_nonneg_right hXY hY0
    have h44 : (0 : ℝ) ≤ 4 ^ d := by positivity
    calc (M - D) ^ 2 ≤ Xb ^ 2 * 4 ^ d * s ^ d := key3
      _ = 4 ^ d * (Xb * (Xb * s ^ d)) := by ring
      _ ≤ 4 ^ d * (4 * K * (r * q) * (4 * K * (r * q))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) h44
      _ = (2 ^ d * (4 * K * (r * q))) ^ 2 := by rw [h4]; ring
  have h5 := (pow_le_pow_iff_left₀ (sub_nonneg.2 hMD)
    (mul_nonneg (by positivity) hY0) two_ne_zero).1 key4
  calc M - D ≤ 2 ^ d * (4 * K * (r * q)) := h5
    _ = 4 * 2 ^ d * K * (r * q) := by ring

/-- From `|f - c| ⩽ B` almost everywhere on `B_r(y)`: `|f - (f)_{B_r(y)}| ⩽ 2B` there. -/
private theorem ae_abs_sub_setAverage_le_t820 {f : Vec d → ℝ} {y : Vec d} {r c B : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball y r)) (hae : ∀ᵐ z ∂volume, z ∈ ball y r → |f z - c| ≤ B) :
    ∀ᵐ z ∂(volume.restrict (ball y r)), |f z - ⨍ w in ball y r, f w| ≤ 2 * B := by
  have hV := volume_real_ball_pos y hr
  have havg : |(⨍ w in ball y r, f w) - c| ≤ B := by
    rw [← setAverage_sub_const_of_integrableOn (volume_ball_ne_zero' y hr)
      (volume_ball_ne_top' y r) hf c, setAverage_eq, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hV]
    have h := norm_setIntegral_le_of_norm_le_const_ae' (f := fun z => f z - c) (C := B)
      (lt_top_iff_ne_top.2 (volume_ball_ne_top' y r))
      (hae.mono fun z hz hzb => by rw [Real.norm_eq_abs]; exact hz hzb)
    rw [Real.norm_eq_abs] at h
    rw [inv_mul_le_iff₀ hV]
    linarith
  rw [ae_restrict_iff' (measurableSet_ball y r)]
  filter_upwards [hae] with z hz hzb
  have h1 := hz hzb
  have h2 := abs_sub_le (f z) c (⨍ w in ball y r, f w)
  rw [abs_sub_comm c] at h2
  linarith

/-- **Remark 3.19 at one centre** ((3.85) ⟹ (3.94), De Giorgi–Nash): there are `γ ∈ (0, 1]` and
`C > 0`, depending on `d` and `Λ`, such that for a coefficient field `a` and correctors `φ_{e_k}`
with weak gradients `Dφ_{e_k}`, locally in `L²`, solving `∇·(a(e_k + ∇φ_{e_k})) = 0`, (3.85) at `y`
above `X ⩾ 1` with exponent `θ ⩾ 0` and constant `K ⩾ 0` gives (3.94) at `y` above `X` with
exponent `γθ` and constant `C(1 + K)`. -/
theorem exists_correctorOscillationAbove_of_correctorL2Above (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < C ∧
    ∀ (a : CoefficientField d Λ) (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d)
      (y : Vec d) (X θ K : ℝ),
      (∀ k : Fin d, HasWeakGradient univ (φ (unitVector k)) (Dφ (unitVector k))) →
      (∀ (k : Fin d) (R : ℝ), 0 < R → MemLp (φ (unitVector k)) 2 (volume.restrict (ball 0 R)) ∧
        MemLp (Dφ (unitVector k)) 2 (volume.restrict (ball 0 R))) →
      (∀ k : Fin d, HasWeakDivergence univ
        (fun x => (a x).mulVec (unitVector k + Dφ (unitVector k) x)) (fun _ => 0)) →
      1 ≤ X → 0 ≤ θ → 0 ≤ K → CorrectorL2Above φ y X θ K →
      CorrectorOscillationAbove φ y X (γ * θ) (C * (1 + K)) := by
  obtain ⟨β, CH, hβ, hβ1, hCH, hhol⟩ := exists_ball_holder hd hΛ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hβd : 0 < β + d := by linarith
  refine ⟨β / (β + d), 2 * (8 * CH + 1 + 4 * 2 ^ d), div_pos hβ hβd,
    (div_le_one hβd).2 (by linarith), by linarith, ?_⟩
  intro a φ Dφ y X θ K hwg hloc hdiv hX hθ0 hK hL2 r hr k
  have hr1 : 1 ≤ r := hX.trans hr
  have hr0 : 0 < r := by linarith
  have hmem := memLp_ball_of_ball_zero_t820 (hloc k) y
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * r := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⨍ w in ball y R, φ (unitVector k) w := ⟨_, rfl⟩
  have hL2R := (hL2 R (by linarith) k).2
  rw [← hc] at hL2R
  have hIR := setIntegral_le_of_scalarRms_sub_le hR0 hL2R
  have hQ := scalarRms_affine_sub_le_t820 (k := k) (by linarith) hθ0 hK (hmem R).1 hIR
  have hint2 : IntegrableOn (fun x => (φ (unitVector k) x - c) ^ 2) (ball y R) := by
    have hfin : IsFiniteMeasure (volume.restrict (ball y R)) :=
      isFiniteMeasure_restrict.2 (volume_ball_ne_top' y R)
    exact ((hmem R).1.sub (memLp_const c)).integrable_sq
  have hmg : MemLp (fun x => unitVector k + Dφ (unitVector k) x) 2
      (volume.restrict (ball y R)) := by
    have h := MemLp.add (f := fun _ : Vec d => (unitVector k : Vec d))
      (g := Dφ (unitVector k)) (memLp_const _) (hmem R).2
    exact h
  -- De Giorgi–Nash in `B_R(y)`
  obtain ⟨v, hvu, -, hvH⟩ := hhol a y R hR0 (fun x => (x - y) k + (φ (unitVector k) x - c))
    (fun x => unitVector k + Dφ (unitVector k) x)
    ⟨memLp_affine_sub_t820 k (hmem R).1, hmg,
      (hasWeakGradient_affine_sub_t820 k y c (hwg k)).mono_univ⟩ (hdiv k).mono_univ
  -- the scales `s = r^{θ/(β+d)}`, `q = s^{-β}`, `ρ = r/s`
  obtain ⟨-, hr1γ, hRθ'⟩ := t820_exponents (d := d) hr0 hβ hθ0
  rw [← hRdef] at hRθ'
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r ^ (θ / (β + d)) := ⟨_, rfl⟩
  rw [← hs] at hr1γ hRθ'
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_rpow hr1 (div_nonneg hθ0 hβd.le)
  have hs0 : 0 < s := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = s ^ (-β) := ⟨_, rfl⟩
  rw [← hq] at hr1γ hRθ'
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg hs0.le _
  have hsinv : s⁻¹ ≤ q := by
    rw [hq, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r / s := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hr0 hs0
  have hρr : ρ ≤ r := by rw [hρ]; exact div_le_self hr0.le hs1
  -- balls
  have hball : ∀ z ∈ ball y r, ball z ρ ⊆ ball y (R / 2) := fun z hz =>
    ball_subset_ball_of_add_le (by have : euclideanNorm (z - y) < r := hz; linarith)
  have hballR : ∀ z ∈ ball y r, ball z ρ ⊆ ball y R := fun z hz =>
    ball_subset_ball_of_add_le (by have : euclideanNorm (z - y) < r := hz; linarith)
  have hzR : ∀ z ∈ ball y r, z ∈ ball y (R / 2) := fun z hz => by
    have : euclideanNorm (z - y) < r := hz
    show euclideanNorm (z - y) < R / 2
    linarith
  -- the oscillation of `v - (· - y)_k` on `B_ρ(z)`
  have hosc : ∀ z ∈ ball y r, ∀ x ∈ ball z ρ,
      |(v x - (x - y) k) - (v z - (z - y) k)| ≤ (8 * CH * (1 + K) + 1) * (r * q) := by
    intro z hz x hx
    have hxz : euclideanNorm (x - z) < ρ := hx
    have h1 := hvH x (hball z hz hx) z (hzR z hz)
    have hn0 : 0 ≤ euclideanNorm (x - z) := Real.sqrt_nonneg _
    have hratio : euclideanNorm (x - z) / R ≤ s⁻¹ := by
      rw [div_le_iff₀ hR0]
      have : ρ ≤ s⁻¹ * R := by
        rw [hρ, hRdef, div_eq_mul_inv]
        nlinarith [inv_nonneg.2 hs0.le]
      linarith
    have hpow : (euclideanNorm (x - z) / R) ^ β ≤ q := by
      calc (euclideanNorm (x - z) / R) ^ β ≤ (s⁻¹) ^ β :=
            Real.rpow_le_rpow (div_nonneg hn0 hR0.le) hratio hβ.le
        _ = q := by rw [hq, Real.inv_rpow hs0.le, Real.rpow_neg hs0.le]
    have hQ0 : 0 ≤ scalarRms volume (ball y R)
        (fun x => (x - y) k + (φ (unitVector k) x - c)) := Real.sqrt_nonneg _
    have hv : |v x - v z| ≤ CH * q * (2 * (1 + K) * R) := by
      refine h1.trans ?_
      calc CH * (euclideanNorm (x - z) / R) ^ β *
            scalarRms volume (ball y R) (fun x => (x - y) k + (φ (unitVector k) x - c))
          ≤ CH * q * scalarRms volume (ball y R)
              (fun x => (x - y) k + (φ (unitVector k) x - c)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCH.le) hQ0
        _ ≤ CH * q * (2 * (1 + K) * R) :=
            mul_le_mul_of_nonneg_left hQ (mul_nonneg hCH.le hq0)
    have hl : |(x - y) k - (z - y) k| ≤ r * q := by
      have e : (x - y) k - (z - y) k = (x - z) k := by simp only [Pi.sub_apply]; ring
      rw [e]
      have h2 : ρ ≤ r * q := by
        rw [hρ, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hsinv hr0.le
      linarith [abs_apply_le_euclideanNorm (x - z) k]
    have hb : CH * q * (2 * (1 + K) * R) + r * q = (8 * CH * (1 + K) + 1) * (r * q) := by
      rw [hRdef]
      ring
    have hA := abs_le.1 hv
    have hB := abs_le.1 hl
    rw [abs_le]
    constructor <;> linarith
  -- the interpolation step at every `z ∈ B_r(y)`
  have hω : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos 0 one_pos
  have hFz : ∀ z ∈ ball y r,
      |v z - (z - y) k| ≤ (8 * CH + 1 + 4 * 2 ^ d) * (1 + K) * (r * q) := by
    intro z hz
    have hY0 : 0 ≤ r * q := mul_nonneg hr0.le hq0
    have hfin2 : (8 * CH * (1 + K) + 1) * (r * q) + 4 * 2 ^ d * K * (r * q) ≤
        (8 * CH + 1 + 4 * 2 ^ d) * (1 + K) * (r * q) := by
      have : (8 * CH * (1 + K) + 1) + 4 * 2 ^ d * K ≤ (8 * CH + 1 + 4 * 2 ^ d) * (1 + K) := by
        nlinarith
      nlinarith
    have hE0 : 0 ≤ 4 * 2 ^ d * K * (r * q) := mul_nonneg (mul_nonneg (by positivity) hK) hY0
    rcases le_or_gt (|v z - (z - y) k|) ((8 * CH * (1 + K) + 1) * (r * q)) with hMD | hMD
    · linarith
    have hae' : ∀ᵐ x ∂volume, x ∈ ball z ρ →
        v x - (x - y) k = φ (unitVector k) x - c := by
      filter_upwards [hvu] with x hx hxb
      have hvx : v x = (x - y) k + (φ (unitVector k) x - c) := hx (hball z hz hxb)
      rw [hvx]
      ring
    have key0 := sq_sub_mul_volume_le_t820 (F := fun x => v x - (x - y) k)
      (f := fun x => φ (unitVector k) x - c) (hballR z hz) hint2 (hosc z hz) hae' hMD.le
    have key := key0.trans hIR
    rw [volume_real_ball_eq_mul z hρ0, volume_real_ball_eq_mul y hR0] at key
    have key' : ρ ^ d * volume.real (ball (0 : Vec d) 1) *
        (|v z - (z - y) k| - (8 * CH * (1 + K) + 1) * (r * q)) ^ 2 ≤
        (K * R ^ (1 - θ)) ^ 2 * (R ^ d * volume.real (ball (0 : Vec d) 1)) := key
    have h := sub_le_of_interp_t820 hr0 hs1 hω hK hq0 hMD.le
      (mul_nonneg hK (Real.rpow_nonneg hR0.le _)) (mul_le_mul_of_nonneg_left hRθ' hK) hρ hRdef
      key'
    linarith
  -- (3.94) at `y`
  have hae : ∀ᵐ z ∂volume, z ∈ ball y r →
      |φ (unitVector k) z - c| ≤ (8 * CH + 1 + 4 * 2 ^ d) * (1 + K) * (r * q) := by
    filter_upwards [hvu] with z hz hzb
    have hvz : v z = (z - y) k + (φ (unitVector k) z - c) := hz (hzR z hzb)
    have e : φ (unitVector k) z - c = v z - (z - y) k := by rw [hvz]; ring
    rw [e]
    exact hFz z hzb
  have hfinr : IsFiniteMeasure (volume.restrict (ball y r)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y r)
  have hφr : IntegrableOn (φ (unitVector k)) (ball y r) := (hmem r).1.integrable (by norm_num)
  refine ⟨hφr, ?_⟩
  filter_upwards [ae_abs_sub_setAverage_le_t820 hr0 hφr hae] with z hz
  calc |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w|
      ≤ 2 * ((8 * CH + 1 + 4 * 2 ^ d) * (1 + K) * (r * q)) := hz
    _ = 2 * (8 * CH + 1 + 4 * 2 ^ d) * (1 + K) * r ^ (1 - β / (β + d) * θ) := by
        rw [hr1γ]
        ring

/-! ## The named input reduced to (8.52) and (E.8) -/

/-- **Named input: (8.52) and (E.8) above a lattice family** (the scale of Theorem 8.15,
Proposition E.1): the part of `Theorem820NamedScaleInputs` that does not follow from the hypotheses
of `theorem_8_20_statement` in the library. For `d ⩾ 2`, `Λ > 1`, `σ ∈ (0, d)` there is `C₀` and,
after `CA`, constants `CG, CE`, such that for every law and family `P_a` as in the theorem there is
a lattice family `Yl ⩾ 1`, `Yl(z) ≤ O_{((σ+d)/2+d)/2}(C₀)`, with, almost surely when the lattice
supremum is finite, (8.52) above `latticeSupScale (Yl a)` and (E.8). -/
def Theorem820GreenScaleInputs : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ CA : ℝ → ℝ, ∃ CG CE : ℝ → ℝ,
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Yl : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Yl a z) ∧
    (∀ z, OsBound Pr (fun a => Yl a z) (((σ + d) / 2 + d) / 2) C₀) ∧
    ∀ᵐ a ∂Pr, BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      GreenGradientDecayAbove Λ (DPg a) (latticeSupScale (Yl a)) CG ∧
      ∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound (DPg a) (DyPg a) α' (CE α')

/-- **`Theorem820NamedScaleInputs` from (8.52), (E.8) and the library**: (3.85) at every centre
above the lattice scale (`exists_lattice_correctorL2Above`), then (3.94) by Remark 3.19
(`exists_correctorOscillationAbove_of_correctorL2Above`). The two lattice families are combined by
their maximum; the exponent is `β(d - σ)` with `β = γβ₁/4` (`d - s = (d - σ)/4` at
`s = ((σ+d)/2+d)/2`). -/
theorem theorem820NamedScaleInputs_of_green (h : Theorem820GreenScaleInputs) :
    Theorem820NamedScaleInputs := by
  intro d Λ hd hΛ
  obtain ⟨β₁, K₁, hβ₁, hK₁, hL2⟩ := exists_lattice_correctorL2Above (Λ := Λ) hd hΛ
  obtain ⟨γ, CD, hγ0, -, hCD, hDG⟩ := exists_correctorOscillationAbove_of_correctorL2Above
    (Λ := Λ) hd hΛ.le
  have hd1 : 1 ≤ d := by omega
  refine ⟨γ * β₁ / 4, div_pos (mul_pos hγ0 hβ₁) (by norm_num), fun σ hσ hσd => ?_⟩
  set s := ((σ + d) / 2 + d) / 2 with hsdef
  have hs : 0 < s := by linarith
  have hsd : s < d := by linarith
  have hθ : γ * β₁ / 4 * ((d : ℝ) - σ) = γ * (β₁ * ((d : ℝ) - s)) := by rw [hsdef]; ring
  obtain ⟨C₀, hC₀, h2⟩ := h d Λ hd hΛ σ hσ hσd
  obtain ⟨C₁, hC₁, hL2'⟩ := hL2 s hs hsd
  refine ⟨(2 : ℝ) ^ s⁻¹ * max C₀ C₁, CD * (1 + K₁), mul_pos (by positivity)
    (lt_max_of_lt_left hC₀), fun CA => ?_⟩
  obtain ⟨CG, CE, h3⟩ := h2 CA
  refine ⟨CG, CE, fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  obtain ⟨Y₀, hY₀1, hY₀os, hY₀ae⟩ := h3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨Y₁, hY₁1, hY₁os, hY₁ae⟩ := hL2' Pr hLaw S
  refine ⟨fun a z => max (Y₀ a z) (Y₁ a z), fun a z => (hY₀1 a z).trans (le_max_left _ _),
    fun z => osBound_max (hY₀os z) (hY₁os z), ?_⟩
  have hw := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).weak_gradient
  have hl := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).locally_square_integrable
  have hh := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).harmonic
  filter_upwards [hY₀ae, hY₁ae, hw, hl, hh] with a h0 h1 hwa hla hha hb
  have h0le : ∀ z, Y₀ a z ≤ max (Y₀ a z) (Y₁ a z) := fun z => le_max_left _ _
  have h1le : ∀ z, Y₁ a z ≤ max (Y₀ a z) (Y₁ a z) := fun z => le_max_right _ _
  obtain ⟨hGD, hGE⟩ := h0 (bddAbove_supTerm_mono h0le hb)
  have hL2a := h1 (bddAbove_supTerm_mono h1le hb)
  refine ⟨fun y => ?_, hGD.mono fun z => latticeSupScale_mono h0le hb z, hGE⟩
  have hX1 := one_le_latticeSupScale hd1 (bddAbove_supTerm_mono h1le hb) (hY₁1 a) y
  have hθ0 : 0 ≤ β₁ * ((d : ℝ) - s) := mul_nonneg hβ₁.le (by linarith)
  have hosc := hDG a (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) y
    _ _ K₁ hwa (fun k R hR => hla k R hR) hha hX1 hθ0 hK₁.le (hL2a y)
  rw [hθ]
  exact hosc.mono' hX1 (latticeSupScale_mono h1le hb y) le_rfl
    (max_le le_rfl (mul_pos hCD (by linarith)).le)

/-- **Theorem 8.20 from Lemmas 8.22, 8.25 and the named inputs (8.52), (E.8) and (8.71)**:
(3.94), (3.85), (6.13) and the `CorrectorData` come from the library. -/
theorem theorem_8_20_of_lemmas_and_green_inputs (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hN : Theorem820GreenScaleInputs)
    (hG : Theorem820GradientInput) : theorem_8_20_statement :=
  theorem_8_20_of_lemmas_and_named_inputs h822 h825 (theorem820NamedScaleInputs_of_green hN) hG

end QSH
