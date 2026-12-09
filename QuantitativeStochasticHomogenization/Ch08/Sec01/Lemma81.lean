import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy

/-!
# Lemma 8.1: the parabolic Caccioppoli inequality

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.1. For `u ∈ H¹_par(Q_{2r})` and `u* ∈ L²(I_{2r}; H⁻¹(B_{2r}))` with
`∂ₜu - ∇·(a∇u) = u*` in `Q_{2r}`,

* (8.8) `‖∇u‖_{L̲²(Q_r)} ≤ C r⁻¹ ‖u‖_{L̲²(Q_{2r})} + C ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}`;
* (8.9), erratum 8.1-(8.9): for every `s ∈ I_r`,
  `‖u(s, ·)‖_{L̲²(B_r)} ≤ C r ‖∇u‖_{L̲²(Q_{2r})} + C ‖u‖_{L̲²(Q_{2r})}
  + C r ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}`.

The printed (8.9) has no term in `‖u‖_{L²(Q_{2r})}` and fails for `u = 1`, `u* = 0`; its proof
drops the terms `C r⁻² ∫_{Q_{2r}} u²` in the step "we get" (AKM 18923-18935). The proof here is the
printed one with these terms kept: (8.8) by the test function `η_r² u` (AKM 18842-18902,
`parabolicCaccioppoli_slice_le`), and (8.9) by the test function `η_r² u 1_{t<s}` at every `s`, the
right-hand side of the weak formulation estimated from below "differently"
(`parabolic_flux_lower_grad`, `parabolicCaccioppoli_identity_grad`), the supremum over `s` and the
absorption (`parabolicCaccioppoli_energy_sup`). Here `u*` is written `∇·F` (every element of
`L²(I; H⁻¹(B_{2r}))` has this form) and `u(s, ·)` is the time slice of the representative of `u`
which is weakly continuous in time, for which the supremum over `s` of the book is a supremum over
every `s ∈ I_r`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

open PDE.Parabolic.WeakSlice PDE.Parabolic.Energy

variable {d : ℕ}

theorem volume_real_parabolicCylinder {r : ℝ} :
    volume.real (parabolicCylinder d r) = volume.real (ball (0 : Vec d) r) * r ^ 2 := by
  rw [parabolicCylinder, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, Real.volume_Ioc, sub_neg_eq_add, zero_add,
    ENNReal.toReal_ofReal (sq_nonneg r)]
  rfl

theorem sqrt_mul_add_sq_le {K x y : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (K * (x ^ 2 + y ^ 2)) ≤ Real.sqrt K * (x + y) := by
  rw [Real.sqrt_mul hK]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt ((x + y) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hx hy])
    _ = x + y := Real.sqrt_sq (by linarith)

/-- A library form of the slice bound, not the book's (8.9): the proof of (8.8) gives, for every
`s ∈ I_r`, `‖u(s, ·)‖_{L̲²(B_r)} ≤ C ‖u‖_{L̲²(Q_{2r})} + C r ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}`
(the right side estimated as for (8.8), without the step "differently" of the book), together
with (8.8) `‖∇u‖_{L̲²(Q_r)} ≤ C r⁻¹ ‖u‖_{L̲²(Q_{2r})} + C ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}` by the
book's proof (the test function `η_r² u`, AKM 18842-18902). -/
theorem parabolicCaccioppoli_slice_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
      ∀ (u : PDE.ParH1Function (ball (0 : Vec d) (2 * r)) (Ioc (-(2 * r) ^ 2) 0))
        (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinder d (2 * r)))) →
      IsParabolicSolution a (ball 0 (2 * r)) (Ioc (-(2 * r) ^ 2) 0) u F →
      ENNReal.ofReal (vectorRms volume (parabolicCylinder d r) u.grad) ≤
          ENNReal.ofReal (C * r⁻¹ * scalarRms volume (parabolicCylinder d (2 * r)) u.toFun) +
            ENNReal.ofReal C *
              timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball 0 (2 * r)) F ∧
        ∀ s ∈ Ioc (-r ^ 2) (0 : ℝ),
          ENNReal.ofReal (scalarRms volume (ball (0 : Vec d) r) fun x => u.toFun (x, s)) ≤
            ENNReal.ofReal (C * scalarRms volume (parabolicCylinder d (2 * r)) u.toFun) +
              ENNReal.ofReal (C * r) *
                timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball 0 (2 * r)) F := by
  obtain ⟨CE, hCE, hE⟩ := parabolicCaccioppoli_energy (d := d) hΛ hd
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 ^ (d + 2) * CE := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro a r hr u F hF hu
  have h2r : 0 < 2 * r := by linarith
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- volumes
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hVr : volume.real (ball (0 : Vec d) r) = r ^ d * ω := by
    rw [measureReal_def, ball_eq_euclideanBall 0 hr, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hr
  have hV2 : volume.real (ball (0 : Vec d) (2 * r)) = (2 * r) ^ d * ω := by
    rw [measureReal_def, ball_eq_euclideanBall 0 h2r, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 h2r
  have hQr : volume.real (parabolicCylinder d r) = r ^ d * ω * r ^ 2 := by
    rw [volume_real_parabolicCylinder, hVr]
  have hQ2 : volume.real (parabolicCylinder d (2 * r)) = (2 * r) ^ d * ω * (2 * r) ^ 2 := by
    rw [volume_real_parabolicCylinder, hV2]
  -- the norm of the right-hand side
  obtain ⟨L, hL⟩ : ∃ L, L = ∫⁻ τ in Ioc (-(2 * r) ^ 2) 0,
      negativeSobolevOneNorm 2 (ball (0 : Vec d) (2 * r)) (fun _ => 0) (fun x => F (x, τ)) ^ 2 :=
    ⟨_, rfl⟩
  have hN : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball (0 : Vec d) (2 * r)) F =
      ((volume (Ioc (-(2 * r) ^ 2) (0 : ℝ)))⁻¹ * L) ^ (1 / 2 : ℝ) := by
    rw [hL]
    rfl
  have hI : volume (Ioc (-(2 * r) ^ 2) (0 : ℝ)) = ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [Real.volume_Ioc, sub_neg_eq_add, zero_add]
  by_cases hLtop : L = ⊤
  · have hNtop : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball (0 : Vec d) (2 * r)) F =
        ⊤ := by
      rw [hN, hLtop, hI, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top),
        ENNReal.top_rpow_of_pos (by norm_num)]
    rw [hNtop]
    refine ⟨?_, fun s _ => ?_⟩
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hK)).ne', add_top]
      exact le_top
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos (Real.sqrt_pos.2 hK) hr)).ne', add_top]
      exact le_top
  obtain ⟨Lr, hLr⟩ : ∃ Lr, Lr = L.toReal := ⟨_, rfl⟩
  have hLeq : L = ENNReal.ofReal Lr := by rw [hLr, ENNReal.ofReal_toReal hLtop]
  have hLr0 : 0 ≤ Lr := hLr ▸ ENNReal.toReal_nonneg
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Real.sqrt (Lr / (2 * r) ^ 2) := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := hν ▸ Real.sqrt_nonneg _
  have hν2 : ν ^ 2 = Lr / (2 * r) ^ 2 := by rw [hν, Real.sq_sqrt (by positivity)]
  have hNν : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball (0 : Vec d) (2 * r)) F =
      ENNReal.ofReal ν := by
    rw [hN, hI, hLeq, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul
      (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hν,
      Real.sqrt_eq_rpow, inv_mul_eq_div]
  -- the energy inequality in real form
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∫ z in parabolicCylinder d (2 * r), u.toFun z ^ 2 := ⟨_, rfl⟩
  have hS₂0 : 0 ≤ S₂ := hS₂ ▸ integral_nonneg fun z => sq_nonneg _
  have hreal : ∀ t ∈ Ioc (-r ^ 2) (0 : ℝ),
      (∫ x in ball (0 : Vec d) r, u.toFun (x, t) ^ 2) +
          (∫ z in ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) t, euclideanSq (u.grad z)) ≤
        CE * (r ^ 2)⁻¹ * S₂ + CE * volume.real (ball (0 : Vec d) (2 * r)) * Lr := by
    intro t ht
    have h := hE a r hr u F hF hu t ht
    rw [← hL, ← hS₂, hLeq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  -- normalized quantities
  obtain ⟨m, hm⟩ : ∃ m, m = (volume.real (parabolicCylinder d (2 * r)))⁻¹ * S₂ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ mul_nonneg (inv_nonneg.2 measureReal_nonneg) hS₂0
  have hsm : scalarRms volume (parabolicCylinder d (2 * r)) u.toFun = Real.sqrt m := by
    rw [scalarRms, setAverage_eq, smul_eq_mul, hm, hS₂]
  refine ⟨?_, fun s hs => ?_⟩
  · -- (8.8)
    obtain ⟨B, hB⟩ : ∃ B, B = ∫ z in parabolicCylinder d r, euclideanSq (u.grad z) := ⟨_, rfl⟩
    have hA0 : 0 ≤ ∫ x in ball (0 : Vec d) r, u.toFun (x, 0) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have h0 := hreal 0 ⟨by linarith, le_rfl⟩
    have hB' : B ≤ CE * (r ^ 2)⁻¹ * S₂ + CE * volume.real (ball (0 : Vec d) (2 * r)) * Lr := by
      rw [hB]
      exact (le_add_of_nonneg_left hA0).trans h0
    have hvr : vectorRms volume (parabolicCylinder d r) u.grad =
        Real.sqrt ((volume.real (parabolicCylinder d r))⁻¹ * B) := by
      rw [vectorRms, setAverage_eq, smul_eq_mul, hB]
    have hclaim : (volume.real (parabolicCylinder d r))⁻¹ * B ≤
        K * ((r⁻¹ * Real.sqrt m) ^ 2 + ν ^ 2) := by
      have hQr0 : 0 < volume.real (parabolicCylinder d r) := by rw [hQr]; positivity
      have h1 := mul_le_mul_of_nonneg_left hB' (inv_nonneg.2 hQr0.le)
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hm0, hν2, hm, hQr, hQ2, hV2, hKdef]
      field_simp
      ring
    rw [hvr, hNν, hsm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt ((volume.real (parabolicCylinder d r))⁻¹ * B)
        ≤ Real.sqrt (K * ((r⁻¹ * Real.sqrt m) ^ 2 + ν ^ 2)) := Real.sqrt_le_sqrt hclaim
      _ ≤ Real.sqrt K * (r⁻¹ * Real.sqrt m + ν) :=
          sqrt_mul_add_sq_le hK.le (by positivity) hν0
      _ = Real.sqrt K * r⁻¹ * Real.sqrt m + Real.sqrt K * ν := by ring
  · -- the slice bound
    obtain ⟨A, hA⟩ : ∃ A, A = ∫ x in ball (0 : Vec d) r, u.toFun (x, s) ^ 2 := ⟨_, rfl⟩
    have hB0 : 0 ≤ ∫ z in ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) s, euclideanSq (u.grad z) :=
      integral_nonneg fun z => by
        unfold euclideanSq dot
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hA' : A ≤ CE * (r ^ 2)⁻¹ * S₂ + CE * volume.real (ball (0 : Vec d) (2 * r)) * Lr := by
      rw [hA]
      exact (le_add_of_nonneg_right hB0).trans (hreal s hs)
    have hsr : scalarRms volume (ball (0 : Vec d) r) (fun x => u.toFun (x, s)) =
        Real.sqrt ((volume.real (ball (0 : Vec d) r))⁻¹ * A) := by
      rw [scalarRms, setAverage_eq, smul_eq_mul, hA]
    have hclaim : (volume.real (ball (0 : Vec d) r))⁻¹ * A ≤
        K * (Real.sqrt m ^ 2 + (r * ν) ^ 2) := by
      have hVr0 : 0 < volume.real (ball (0 : Vec d) r) := by rw [hVr]; positivity
      have h1 := mul_le_mul_of_nonneg_left hA' (inv_nonneg.2 hVr0.le)
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hm0, hν2, hm, hVr, hQ2, hV2, hKdef]
      field_simp
      ring
    rw [hsr, hNν, hsm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt ((volume.real (ball (0 : Vec d) r))⁻¹ * A)
        ≤ Real.sqrt (K * (Real.sqrt m ^ 2 + (r * ν) ^ 2)) := Real.sqrt_le_sqrt hclaim
      _ ≤ Real.sqrt K * (Real.sqrt m + r * ν) :=
          sqrt_mul_add_sq_le hK.le (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt K * Real.sqrt m + Real.sqrt K * r * ν := by ring

/-- The pointwise lower bound of the elliptic part in the proof of (8.9), the step "estimating
the right-hand side of the weak formulation from below differently" (AKM 18904-18921): for
`|e|² ≤ (64/r)²`, `∇u · a∇(η²u) ≥ -131072 Λ² |∇u|² - η² u² / (32 r²)`, by the nonnegativity of
`η² ∇u · a∇u`, `|a∇u| ≤ Λ |∇u|` and Young's inequality for `2ηu a∇u · ∇η`. -/
theorem parabolic_flux_lower_grad {Λ : ℝ} {A : Mat d} (hA : PDE.IsEllipticMatrix 1 Λ A)
    (g e : Vec d) (η w : ℝ) {r : ℝ} (hr : 0 < r) (he : PDE.vecNormSq e ≤ (64 / r) ^ 2) :
    -(131072 * Λ ^ 2 * PDE.vecNormSq g) - η ^ 2 * w ^ 2 / (32 * r ^ 2) ≤
      ∑ i, PDE.matVecMul A g i * (η ^ 2 * g i + 2 * η * w * e i) := by
  have hsum : ∑ i, PDE.matVecMul A g i * (η ^ 2 * g i + 2 * η * w * e i) =
      η ^ 2 * PDE.vecDot g (PDE.matVecMul A g) +
        2 * η * w * PDE.vecDot (PDE.matVecMul A g) e := by
    simp only [PDE.vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hΛ : 0 < Λ := hA.Lam_pos
  obtain ⟨P, hP⟩ : ∃ P, P = PDE.vecDot g (PDE.matVecMul A g) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = PDE.vecNormSq (PDE.matVecMul A g) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = PDE.vecNormSq g := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = PDE.vecDot (PDE.matVecMul A g) e := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact PDE.DGNM.vecDot_matVecMul_self_nonneg hA g
  have hG0 : 0 ≤ G := by rw [hG]; exact PDE.vecNormSq_nonneg g
  have he0 : 0 ≤ PDE.vecNormSq e := PDE.vecNormSq_nonneg e
  have hNP : N ≤ Λ * P := by
    rw [hN, hP]; exact PDE.vecNormSq_matVecMul_le_mul_vecDot_of_isEllipticMatrix hA g
  have hPsq : P ^ 2 ≤ G * N := by
    rw [hP, hG, hN]; exact PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq g _
  have hPG : P ≤ Λ * G := by
    by_contra h
    push Not at h
    have hpos : 0 < P := lt_of_le_of_lt (mul_nonneg hΛ.le hG0) h
    have h1 : G * N ≤ G * (Λ * P) := mul_le_mul_of_nonneg_left hNP hG0
    nlinarith
  have hDsq : D ^ 2 ≤ N * PDE.vecNormSq e :=
    by rw [hD, hN]; exact PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq _ e
  rw [← hP, ← hG, ← hD]
  have hX : (2 * η * w * D) ^ 2 ≤ (η ^ 2 * w ^ 2 / (16 * r ^ 2)) * (262144 * Λ * P) := by
    have h1 : D ^ 2 ≤ Λ * P * (64 / r) ^ 2 :=
      hDsq.trans (mul_le_mul hNP he he0 (mul_nonneg hΛ.le hP0))
    calc (2 * η * w * D) ^ 2 = 4 * (η ^ 2 * w ^ 2) * D ^ 2 := by ring
      _ ≤ 4 * (η ^ 2 * w ^ 2) * (Λ * P * (64 / r) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp; ring
  have hab := PDE.abs_le_add_halves_of_sq_le_mul hX (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) hΛ.le) hP0)
  have h2 := neg_abs_le (2 * η * w * D)
  have h3 : 0 ≤ η ^ 2 * P := mul_nonneg (sq_nonneg _) hP0
  have h4 : 131072 * Λ * P ≤ 131072 * Λ ^ 2 * G := by
    have := mul_le_mul_of_nonneg_left hPG (by positivity : (0 : ℝ) ≤ 131072 * Λ)
    nlinarith
  have h5 : η ^ 2 * w ^ 2 / (16 * r ^ 2) / 2 = η ^ 2 * w ^ 2 / (32 * r ^ 2) := by
    field_simp; ring
  have h6 : 262144 * Λ * P / 2 = 131072 * Λ * P := by ring
  linarith

/-- The energy identity for the test function `η_r² u 1_{t<s}` of the proof of (8.9), with the
elliptic part estimated from below "differently" (`parabolic_flux_lower_grad`) and the
time-derivative term as in (8.8): for `t ∈ (-3r², 0]` and `J = (-3r², t]`,
`½ ∫_U η_r(t)² u(t)² - 131072 Λ² ∫_J ∫_U |∇u|² - (32 r²)⁻¹ ∫_J ∫_U η_r² u² - M/(2r²) ∫_J ∫_U u²
  ≤ |∫_J ∫_U F · ∇(η_r² u)|`. -/
theorem parabolicCaccioppoli_identity_grad {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {r : ℝ}
    (hr : 0 < r) {M : ℝ} (hM : ∀ y, |rampDeriv y| ≤ M) {U : Set (Vec d)}
    (hU : U = ball (0 : Vec d) (2 * r)) {I : Set ℝ} (hI : I = Ioc (-(2 * r) ^ 2) 0)
    (u : PDE.ParH1Function U I) {F : Vec d × ℝ → Vec d}
    (hF' : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ I)))
    (hu : IsParabolicSolution a U I u F) {t : ℝ}
    (ht : t ∈ Ioc (-3 * r ^ 2) (0 : ℝ)) :
    1 / 2 * (∫ x in U, (parabolicCutoff hr).toFun (x, t) ^ 2 * u.toFun (x, t) ^ 2) -
      131072 * Λ ^ 2 * (∫ z in U ×ˢ Ioc (-3 * r ^ 2) t, PDE.vecNormSq (u.grad z)) -
      1 / (32 * r ^ 2) * (∫ z in U ×ˢ Ioc (-3 * r ^ 2) t,
        (parabolicCutoff hr).toFun z ^ 2 * u.toFun z ^ 2) -
      M / (2 * r ^ 2) * (∫ z in U ×ˢ Ioc (-3 * r ^ 2) t, u.toFun z ^ 2) ≤
    |∫ z in U ×ˢ Ioc (-3 * r ^ 2) t, ∑ i, F z i *
        ((parabolicCutoff hr).toFun z ^ 2 * u.grad z i + 2 * (parabolicCutoff hr).toFun z *
          u.toFun z * PDE.parSpaceGrad (parabolicCutoff hr).toFun z i)| := by
  have hΛ0 : 0 < Λ := by linarith
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have h2r : 0 < 2 * r := by linarith
  have hUo : IsOpen U := by
    rw [hU, ball_eq_euclideanBall 0 h2r]; exact PDE.isOpen_euclideanBall 0 (2 * r)
  have hIo : I.OrdConnected := by rw [hI]; exact ordConnected_Ioc
  have hu' : IsParabolicFluxSolution U I u (fun z => (a z.1).mulVec (u.grad z) + F z) := hu
  have hG := memLp_parabolicFlux hΛ a u hF'
  obtain ⟨η, hη⟩ : ∃ η : Vec d × ℝ → ℝ, η = (parabolicCutoff (d := d) hr).toFun := ⟨_, rfl⟩
  have hη0 : ∀ z, 0 ≤ η z := hη ▸ parabolicCutoff_nonneg hr
  have hη1 : ∀ z, η z ≤ 1 := hη ▸ parabolicCutoff_le_one hr
  have hηt : ∀ z, |PDE.parTimeDeriv η z| ≤ M / (2 * r ^ 2) :=
    hη ▸ abs_parTimeDeriv_parabolicCutoff_le hM hr
  have hηx : ∀ z, PDE.vecNormSq (PDE.parSpaceGrad η z) ≤ (64 / r) ^ 2 :=
    hη ▸ vecNormSq_parSpaceGrad_parabolicCutoff_le hr
  have hηC : ContDiff ℝ 1 η := hη ▸ (parabolicCutoff (d := d) hr).contDiff
  have hηc : Continuous η := hηC.continuous
  have hηxc : ∀ i, Continuous fun z => PDE.parSpaceGrad η z i := fun i =>
    (hηC.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηxi : ∀ z i, |PDE.parSpaceGrad η z i| ≤ 64 / r := by
    intro z i
    have h1 := (sq_apply_le_vecNormSq (PDE.parSpaceGrad η z) i).trans (hηx z)
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs])
  rw [← hη]
  have hs₀ : -3 * r ^ 2 ∈ I := by rw [hI]; exact ⟨by nlinarith, by nlinarith⟩
  have htI : t ∈ I := by rw [hI]; exact ⟨by nlinarith [ht.1], ht.2⟩
  have hs₀t : -3 * r ^ 2 < t := ht.1
  obtain ⟨φ, hφ⟩ : ∃ φ : PDE.ParCutoff U I, φ.toFun = (parabolicCutoff (d := d) hr).toFun := by
    subst hU hI
    exact ⟨parabolicCutoff hr, rfl⟩
  obtain ⟨hAi, hBi, hid⟩ := fluxEnergyIdentity hUo hIo u hG hu' φ hs₀ htI hs₀t
  rw [hφ, ← hη] at hAi hBi hid
  obtain ⟨J, hJdef⟩ : ∃ J : Set ℝ, J = Ioc (-3 * r ^ 2) t := ⟨_, rfl⟩
  rw [← hJdef] at hAi hBi hid ⊢
  have hJI : J ⊆ I := by
    rw [hJdef, hI]; exact Ioc_subset_Ioc (by nlinarith) ht.2
  have hsub : U ×ˢ J ⊆ U ×ˢ I := prod_mono subset_rfl hJI
  have hle : volume.restrict (U ×ˢ J) ≤ volume.restrict (U ×ˢ I) :=
    Measure.restrict_mono hsub le_rfl
  have hu2 : MemLp u.toFun 2 (volume.restrict (U ×ˢ J)) := u.memL2.mono_measure hle
  have hg2 : ∀ i, MemLp (fun z => u.grad z i) 2 (volume.restrict (U ×ˢ J)) := fun i =>
    (u.gradMemL2 i).mono_measure hle
  have hF2 : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ J)) := fun i =>
    (hF' i).mono_measure hle
  have hSint : IntegrableOn (fun z => u.toFun z ^ 2) (U ×ˢ J) := hu2.integrable_sq
  have hgsq : IntegrableOn (fun z => PDE.vecNormSq (u.grad z)) (U ×ˢ J) := by
    unfold PDE.vecNormSq PDE.vecDot
    exact integrable_finsetSum _ fun i _ => (hg2 i).integrable_mul (hg2 i)
  have hW2 : ∀ i, MemLp (fun z => η z ^ 2 * u.grad z i +
      2 * η z * u.toFun z * PDE.parSpaceGrad η z i) 2 (volume.restrict (U ×ˢ J)) := by
    intro i
    refine MemLp.add ?_ ?_
    · refine (hg2 i).of_le_mul (c := 1) ((hηc.pow 2).aestronglyMeasurable.mul
        (hg2 i).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (pow_le_one₀ (hη0 z) (hη1 z)) (norm_nonneg _)
    · refine hu2.of_le_mul (c := 2 * (64 / r))
        (((continuous_const.mul hηc).aestronglyMeasurable.mul hu2.aestronglyMeasurable).mul
          (hηxc i).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hη0 z), Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      have h1 := hη1 z
      have h2 := hηxi z i
      have h3 := abs_nonneg (u.toFun z)
      have h4 := hη0 z
      calc 2 * η z * |u.toFun z| * |PDE.parSpaceGrad η z i| ≤ 2 * 1 * |u.toFun z| * (64 / r) := by
            gcongr
        _ = 2 * (64 / r) * |u.toFun z| := by ring
  set b₁ : Vec d × ℝ → ℝ := fun z => ∑ i, (a z.1).mulVec (u.grad z) i *
    (η z ^ 2 * u.grad z i + 2 * η z * u.toFun z * PDE.parSpaceGrad η z i) with hb₁
  set b₂ : Vec d × ℝ → ℝ := fun z => ∑ i, F z i *
    (η z ^ 2 * u.grad z i + 2 * η z * u.toFun z * PDE.parSpaceGrad η z i) with hb₂
  have hB2int : IntegrableOn b₂ (U ×ˢ J) :=
    integrable_finsetSum _ fun i _ => (hF2 i).integrable_mul (hW2 i)
  have hsplit : ∀ z, (∑ i, ((a z.1).mulVec (u.grad z) + F z) i *
      (η z ^ 2 * u.grad z i + 2 * η z * u.toFun z * PDE.parSpaceGrad η z i)) = b₁ z + b₂ z := by
    intro z
    simp only [hb₁, hb₂, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hB1int : IntegrableOn b₁ (U ×ˢ J) := by
    refine (hBi.sub hB2int).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [hsplit z]
    ring
  have hBeq : ∫ z in U ×ˢ J, (∑ i, ((a z.1).mulVec (u.grad z) + F z) i *
      (η z ^ 2 * u.grad z i + 2 * η z * u.toFun z * PDE.parSpaceGrad η z i)) =
      (∫ z in U ×ˢ J, b₁ z) + ∫ z in U ×ˢ J, b₂ z := by
    rw [← integral_add hB1int hB2int]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  -- the lower bound of the elliptic part, estimated "differently"
  have hPint : IntegrableOn (fun z => η z ^ 2 * u.toFun z ^ 2) (U ×ˢ J) := by
    refine hSint.bdd_mul (c := 1) (hηc.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hη0 z) (hη1 z)
  have hlowpt : ∀ z, -(131072 * Λ ^ 2 * PDE.vecNormSq (u.grad z)) -
      1 / (32 * r ^ 2) * (η z ^ 2 * u.toFun z ^ 2) ≤ b₁ z := by
    intro z
    have h := parabolic_flux_lower_grad (coefficientField_isEllipticMatrix a hΛ le_rfl z.1)
      (u.grad z) (PDE.parSpaceGrad η z) (η z) (u.toFun z) hr (hηx z)
    have e : η z ^ 2 * u.toFun z ^ 2 / (32 * r ^ 2) =
        1 / (32 * r ^ 2) * (η z ^ 2 * u.toFun z ^ 2) := by ring
    rw [e] at h
    exact h
  have hlow : -(131072 * Λ ^ 2 * ∫ z in U ×ˢ J, PDE.vecNormSq (u.grad z)) -
      1 / (32 * r ^ 2) * (∫ z in U ×ˢ J, η z ^ 2 * u.toFun z ^ 2) ≤ ∫ z in U ×ˢ J, b₁ z := by
    have h := integral_mono ((hgsq.const_mul (131072 * Λ ^ 2)).neg.sub
      (hPint.const_mul (1 / (32 * r ^ 2)))) hB1int hlowpt
    have e : ∫ z in U ×ˢ J, (-(131072 * Λ ^ 2 * PDE.vecNormSq (u.grad z)) -
        1 / (32 * r ^ 2) * (η z ^ 2 * u.toFun z ^ 2)) =
        -(131072 * Λ ^ 2 * ∫ z in U ×ˢ J, PDE.vecNormSq (u.grad z)) -
        1 / (32 * r ^ 2) * (∫ z in U ×ˢ J, η z ^ 2 * u.toFun z ^ 2) := by
      rw [integral_sub, integral_neg, integral_const_mul, integral_const_mul]
      · exact (hgsq.const_mul _).neg
      · exact hPint.const_mul _
    rw [← e]
    exact h
  -- the bound of the time-derivative term
  have hApt : ∀ z, u.toFun z ^ 2 * η z * PDE.parTimeDeriv η z ≤
      M / (2 * r ^ 2) * u.toFun z ^ 2 := by
    intro z
    have h1 : η z * PDE.parTimeDeriv η z ≤ M / (2 * r ^ 2) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hη0 z)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hη1 z)).trans (hηt z))
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (u.toFun z))
    linarith
  have hA : (∫ z in U ×ˢ J, u.toFun z ^ 2 * η z * PDE.parTimeDeriv η z) ≤
      M / (2 * r ^ 2) * ∫ z in U ×ˢ J, u.toFun z ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hAi (hSint.const_mul _) hApt
  -- the energy identity, with the vanishing of the cutoff at `-3r²`
  have hE0 : ∫ x in U, η (x, -3 * r ^ 2) ^ 2 * u.toFun (x, -3 * r ^ 2) ^ 2 = 0 := by
    have h0 : ∀ x, η (x, -3 * r ^ 2) = 0 := fun x => by
      rw [hη]
      exact parabolicCutoff_eq_zero hr x le_rfl
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    show η (x, -3 * r ^ 2) ^ 2 * u.toFun (x, -3 * r ^ 2) ^ 2 = 0
    rw [h0 x]
    ring
  rw [hE0, hBeq] at hid
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∫ z in U ×ˢ J, u.toFun z ^ 2 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∫ z in U ×ˢ J, PDE.vecNormSq (u.grad z) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = ∫ z in U ×ˢ J, η z ^ 2 * u.toFun z ^ 2 := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = ∫ x in U, η (x, t) ^ 2 * u.toFun (x, t) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = ∫ z in U ×ˢ J, b₂ z := ⟨_, rfl⟩
  rw [← hD', ← hP'] at hlow
  rw [← hS', ← hD', ← hP']
  rw [← hS'] at hA
  rw [← hE', ← hB₂] at hid
  rw [← hE', ← hB₂]
  linarith only [hid, hlow, hA, neg_le_abs B₂]

/-- **The energy step of (8.9) at one time** (AKM 18904-18935, with the dropped terms restored,
erratum 8.1-(8.9)). For a weak solution of `∂ₜu - ∇·(a∇u) = ∇·F` in `Q_{2r}` and
`τ ∈ (-3r², 0]`, the
test function `η_r² u 1_{t<τ}` (`parabolicCaccioppoli_identity_grad`: the elliptic part estimated
"differently" and the time-derivative term `C r⁻² ∫ u²`) and the pairing term
(`parabolicCaccioppoli_rhs`) give
`½ ∫_U η_r²u²(τ) ≤ C ∫_{Q_{2r}} |∇u|² + C r⁻² ∫_{Q_{2r}} u² + 4d² |B_{2r}| L + (32 r²)⁻¹ ∫∫ η_r²u²`,
the last integral over `B_{2r} × (-3r², 0]`, which is at most `3r² sup_t ∫ η_r²u²(t)`. -/
theorem parabolicCaccioppoli_energy_step {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (a : CoefficientField d Λ) (r : ℝ) (hr : 0 < r)
      (u : PDE.ParH1Function (ball (0 : Vec d) (2 * r)) (Ioc (-(2 * r) ^ 2) 0))
      (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinder d (2 * r)))) →
      IsParabolicSolution a (ball 0 (2 * r)) (Ioc (-(2 * r) ^ 2) 0) u F →
      ∀ Lr : ℝ, 0 ≤ Lr → (∫⁻ τ in Ioc (-(2 * r) ^ 2) 0,
          negativeSobolevOneNorm 2 (ball (0 : Vec d) (2 * r)) (fun _ => 0)
            (fun x => F (x, τ)) ^ 2) = ENNReal.ofReal Lr →
      ∀ τ ∈ Ioc (-3 * r ^ 2) (0 : ℝ),
        1 / 2 * (∫ x in ball (0 : Vec d) (2 * r),
            (parabolicCutoff hr).toFun (x, τ) ^ 2 * u.toFun (x, τ) ^ 2) ≤
          (131072 * Λ ^ 2 + 1 / 8) * (∫ z in ball (0 : Vec d) (2 * r) ×ˢ Ioc (-(2 * r) ^ 2) 0,
              PDE.vecNormSq (u.grad z)) +
            C₀ * (r ^ 2)⁻¹ *
              (∫ z in ball (0 : Vec d) (2 * r) ×ˢ Ioc (-(2 * r) ^ 2) 0, u.toFun z ^ 2) +
            4 * d ^ 2 * volume.real (ball (0 : Vec d) (2 * r)) * Lr +
            1 / (32 * r ^ 2) * (∫ z in ball (0 : Vec d) (2 * r) ×ˢ Ioc (-3 * r ^ 2) 0,
              (parabolicCutoff hr).toFun z ^ 2 * u.toFun z ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_rampDeriv_bound
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁, c₁ = ω ^ (-(1 : ℝ) / d) := ⟨_, rfl⟩
  have hc₁ : 0 ≤ c₁ := hc₁def ▸ Real.rpow_nonneg hω.le _
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = M / 2 + (c₁ / 2 + 128 * d) ^ 2 / (8 * d ^ 2) := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; positivity
  have hd2 : 0 < (d : ℝ) ^ 2 := pow_pos hdR 2
  refine ⟨C₀, hC₀, ?_⟩
  intro a r hr
  have h2r : 0 < 2 * r := by linarith
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set U := ball (0 : Vec d) (2 * r) with hUdef
  set I := Ioc (-(2 * r) ^ 2) (0 : ℝ) with hIdef
  intro u F hF hu Lr hLr0 hLr τ hτ
  have hUe : U = PDE.euclideanBall 0 (2 * r) := ball_eq_euclideanBall 0 h2r
  have hUvol : (volume U).toReal = (2 * r) ^ d * ω := by
    rw [hUe, hωdef]; exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 h2r
  have hρ : (volume U).toReal ^ (-(1 : ℝ) / d) = c₁ / (2 * r) := by
    rw [hUvol, Real.mul_rpow (by positivity) hω.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h2r.le]
    have e : (d : ℝ) * (-(1 : ℝ) / d) = -1 := by field_simp
    rw [e, Real.rpow_neg_one, hc₁def]
    ring
  have hF' : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ I)) := hF
  obtain ⟨η, hη⟩ : ∃ η : Vec d × ℝ → ℝ, η = (parabolicCutoff (d := d) hr).toFun := ⟨_, rfl⟩
  have hη0 : ∀ z, 0 ≤ η z := hη ▸ parabolicCutoff_nonneg hr
  have hη1 : ∀ z, η z ≤ 1 := hη ▸ parabolicCutoff_le_one hr
  have hηc : Continuous η := (hη ▸ (parabolicCutoff (d := d) hr).contDiff).continuous
  have hη21 : ∀ z, η z ^ 2 ≤ 1 := fun z => pow_le_one₀ (hη0 z) (hη1 z)
  have hSint : IntegrableOn (fun z => u.toFun z ^ 2) (U ×ˢ I) :=
    (u.memL2 : MemLp u.toFun 2 (volume.restrict (U ×ˢ I))).integrable_sq
  have hgsq : IntegrableOn (fun z => PDE.vecNormSq (u.grad z)) (U ×ˢ I) := by
    unfold PDE.vecNormSq PDE.vecDot
    exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)
  have hPint : IntegrableOn (fun z => η z ^ 2 * u.toFun z ^ 2) (U ×ˢ I) := by
    refine hSint.bdd_mul (c := 1) (hηc.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη21 z
  have hDint : IntegrableOn (fun z => η z ^ 2 * PDE.vecNormSq (u.grad z)) (U ×ˢ I) := by
    refine hgsq.bdd_mul (c := 1) (hηc.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη21 z
  set J₀ := Ioc (-3 * r ^ 2) (0 : ℝ) with hJ₀def
  have hJ₀I : J₀ ⊆ I := Ioc_subset_Ioc (by nlinarith) le_rfl
  have hU0 : 0 ≤ volume.real U := measureReal_nonneg
  have hmono : ∀ {f : Vec d × ℝ → ℝ} {J : Set ℝ}, J ⊆ I → IntegrableOn f (U ×ˢ I) →
      (∀ z, 0 ≤ f z) → ∫ z in U ×ˢ J, f z ≤ ∫ z in U ×ˢ I, f z := fun hJ hf hf0 =>
    setIntegral_mono_set hf (Eventually.of_forall hf0)
      (Eventually.of_forall (prod_mono subset_rfl hJ))
  rw [← hη]
  obtain ⟨G, hGdef⟩ : ∃ G, G = ∫ z in U ×ˢ I, PDE.vecNormSq (u.grad z) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∫ z in U ×ˢ I, u.toFun z ^ 2 := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀def⟩ : ∃ P₀, P₀ = ∫ z in U ×ˢ J₀, η z ^ 2 * u.toFun z ^ 2 := ⟨_, rfl⟩
  obtain ⟨Eτ, hEτ⟩ : ∃ Eτ, Eτ = ∫ x in U, η (x, τ) ^ 2 * u.toFun (x, τ) ^ 2 := ⟨_, rfl⟩
  rw [← hGdef, ← hSdef, ← hP₀def, ← hEτ]
  have hid := parabolicCaccioppoli_identity_grad hΛ a hr hM rfl rfl u hF' hu hτ
  have hJI : Ioc (-3 * r ^ 2) τ ⊆ I := Ioc_subset_Ioc (by nlinarith) hτ.2
  have hJJ₀ : Ioc (-3 * r ^ 2) τ ⊆ J₀ := Ioc_subset_Ioc le_rfl hτ.2
  have hrhs := parabolicCaccioppoli_rhs hd hr rfl u hF' hJI
  rw [← hη] at hid hrhs
  rw [hρ, hLr] at hrhs
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (c₁ / (2 * r) + 2 * d * (64 / r)) ^ 2 / (8 * d ^ 2) :=
    ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; positivity
  rw [← hβdef] at hrhs
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∫ z in U ×ˢ Ioc (-3 * r ^ 2) τ, u.toFun z ^ 2 := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = ∫ z in U ×ˢ Ioc (-3 * r ^ 2) τ, PDE.vecNormSq (u.grad z) :=
    ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' =
      ∫ z in U ×ˢ Ioc (-3 * r ^ 2) τ, η z ^ 2 * PDE.vecNormSq (u.grad z) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = ∫ z in U ×ˢ Ioc (-3 * r ^ 2) τ, η z ^ 2 * u.toFun z ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = ∫ z in U ×ˢ Ioc (-3 * r ^ 2) τ, ∑ i, F z i *
      (η z ^ 2 * u.grad z i + 2 * η z * u.toFun z * PDE.parSpaceGrad η z i) := ⟨_, rfl⟩
  rw [← hEτ, ← hS', ← hG', ← hP', ← hB₂] at hid
  rw [← hS', ← hD', ← hB₂] at hrhs
  have hS'0 : 0 ≤ S' := hS' ▸ integral_nonneg fun z => sq_nonneg _
  have hD'0 : 0 ≤ D' := hD' ▸ integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (PDE.vecNormSq_nonneg _)
  have hc0 : 0 ≤ 4 * (d : ℝ) ^ 2 * volume.real U := mul_nonneg (by positivity) hU0
  have hc1 : 0 ≤ 4 * (d : ℝ) ^ 2 * volume.real U * Lr := mul_nonneg hc0 hLr0
  have hc2 : 0 ≤ β * S' + 1 / 8 * D' :=
    add_nonneg (mul_nonneg hβ0 hS'0) (mul_nonneg (by norm_num) hD'0)
  rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add hc1 hc2] at hrhs
  have hB : |B₂| ≤ 4 * d ^ 2 * volume.real U * Lr + (β * S' + 1 / 8 * D') :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hc1 hc2)).1 hrhs
  have hSS : S' ≤ S := by rw [hS', hSdef]; exact hmono hJI hSint fun z => sq_nonneg _
  have hGG : G' ≤ G := by
    rw [hG', hGdef]; exact hmono hJI hgsq fun z => PDE.vecNormSq_nonneg _
  have hDG : D' ≤ G := by
    have h1 : D' ≤ ∫ z in U ×ˢ I, η z ^ 2 * PDE.vecNormSq (u.grad z) := by
      rw [hD']
      exact hmono hJI hDint fun z => mul_nonneg (sq_nonneg _) (PDE.vecNormSq_nonneg _)
    refine h1.trans ?_
    rw [hGdef]
    exact integral_mono hDint hgsq fun z =>
      mul_le_of_le_one_left (PDE.vecNormSq_nonneg _) (hη21 z)
  have hPP : P' ≤ P₀ := by
    rw [hP', hP₀def]
    exact setIntegral_mono_set (hPint.mono_set (prod_mono subset_rfl hJ₀I))
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall (prod_mono subset_rfl hJJ₀))
  have hγ : M / (2 * r ^ 2) + β = C₀ * (r ^ 2)⁻¹ := by
    rw [hβdef, hC₀def]
    field_simp
    ring
  have e1 := mul_le_mul_of_nonneg_left hGG (by positivity : (0 : ℝ) ≤ 131072 * Λ ^ 2)
  have e2 := mul_le_mul_of_nonneg_left hPP (by positivity : (0 : ℝ) ≤ 1 / (32 * r ^ 2))
  have e3 := mul_le_mul_of_nonneg_left hSS
    (by positivity : (0 : ℝ) ≤ M / (2 * r ^ 2) + β)
  have e4 : (M / (2 * r ^ 2) + β) * S = C₀ * (r ^ 2)⁻¹ * S := by rw [hγ]
  linarith [hid, hB, e1, e2, e3, e4, hDG]

/-- The Fubini bound of the absorption step: if `∫_U f(·, τ) ≤ m` for every `τ ∈ (a, b]`, then
`∫_{U × (a, b]} f ≤ (b - a) m`. -/
theorem setIntegral_prod_Ioc_le {U : Set (Vec d)} {a b : ℝ} (hab : a ≤ b)
    {f : Vec d × ℝ → ℝ} (hf : IntegrableOn f (U ×ˢ Ioc a b)) {m : ℝ}
    (h : ∀ τ ∈ Ioc a b, ∫ x in U, f (x, τ) ≤ m) :
    ∫ z in U ×ˢ Ioc a b, f z ≤ (b - a) * m := by
  have hmeas : (volume.restrict U).prod (volume.restrict (Ioc a b)) =
      (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc a b) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint : Integrable f ((volume.restrict U).prod (volume.restrict (Ioc a b))) := by
    rw [hmeas]
    exact hf
  rw [← hmeas, integral_prod_symm _ hint]
  calc ∫ τ in Ioc a b, ∫ x in U, f (x, τ) ≤ ∫ τ in Ioc a b, m :=
        setIntegral_mono_on hint.integral_prod_right
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc h
    _ = (b - a) * m := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]

/-- **The energy step of (8.9)** (AKM 18904-18936, with the dropped terms restored, erratum
8.1-(8.9)). For a weak solution of `∂ₜu - ∇·(a∇u) = ∇·F` in `Q_{2r}`, every `s ∈ (-r², 0]` has
`∫_{B_r} u(s)² ≤ C ∫_{Q_{2r}} |∇u|² + C r⁻² ∫_{Q_{2r}} u²
+ C |B_{2r}| ∫_{I_{2r}} ‖∇·F‖²_{H̲⁻¹(B_{2r})}` with `C(d, Λ)`. The test function `η_r² u 1_{t<τ}` at
every `τ` (`parabolicCaccioppoli_energy_step`, `parabolicCaccioppoli_identity_grad`), the elliptic
part estimated "differently", the time-derivative term `C r⁻² ∫ u²` and the pairing term
(`parabolicCaccioppoli_rhs`) give
`½ ∫ η_r²u²(τ) ≤ C ‖∇u‖² + C r⁻² ‖u‖² + C ‖u*‖² + (32 r²)⁻¹ ∫∫ η_r²u²`, and the last term is at most
`(3/32) sup_t ∫ η_r²u²(t)` by Fubini (`setIntegral_prod_Ioc_le`); the supremum over `τ` and the
absorption conclude. -/
theorem parabolicCaccioppoli_energy_sup {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
      ∀ (u : PDE.ParH1Function (ball (0 : Vec d) (2 * r)) (Ioc (-(2 * r) ^ 2) 0))
      (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinder d (2 * r)))) →
      IsParabolicSolution a (ball 0 (2 * r)) (Ioc (-(2 * r) ^ 2) 0) u F →
      ∀ Lr : ℝ, 0 ≤ Lr → (∫⁻ τ in Ioc (-(2 * r) ^ 2) 0,
          negativeSobolevOneNorm 2 (ball (0 : Vec d) (2 * r)) (fun _ => 0)
            (fun x => F (x, τ)) ^ 2) = ENNReal.ofReal Lr →
      ∀ s ∈ Ioc (-r ^ 2) (0 : ℝ),
        ∫ x in ball (0 : Vec d) r, u.toFun (x, s) ^ 2 ≤
          C * (∫ z in parabolicCylinder d (2 * r), euclideanSq (u.grad z)) +
            C * (r ^ 2)⁻¹ * (∫ z in parabolicCylinder d (2 * r), u.toFun z ^ 2) +
            C * volume.real (ball (0 : Vec d) (2 * r)) * Lr := by
  obtain ⟨C₀, hC₀, hstep₀⟩ := parabolicCaccioppoli_energy_step (d := d) hΛ hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = 131072 * Λ ^ 2 + 1 / 8 := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by rw [hK₁def]; positivity
  have hd2 : 0 < (d : ℝ) ^ 2 := pow_pos hdR 2
  refine ⟨3 * K₁ + 3 * C₀ + 12 * d ^ 2, by linarith, ?_⟩
  intro a r hr
  have h2r : 0 < 2 * r := by linarith
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set U := ball (0 : Vec d) (2 * r) with hUdef
  set I := Ioc (-(2 * r) ^ 2) (0 : ℝ) with hIdef
  intro u F hF hu Lr hLr0 hLr s hs
  have hUe : U = PDE.euclideanBall 0 (2 * r) := ball_eq_euclideanBall 0 h2r
  have hUo : IsOpen U := by rw [hUe]; exact PDE.isOpen_euclideanBall 0 (2 * r)
  obtain ⟨η, hη⟩ : ∃ η : Vec d × ℝ → ℝ, η = (parabolicCutoff (d := d) hr).toFun := ⟨_, rfl⟩
  have hη0 : ∀ z, 0 ≤ η z := hη ▸ parabolicCutoff_nonneg hr
  have hη1 : ∀ z, η z ≤ 1 := hη ▸ parabolicCutoff_le_one hr
  have hηc : Continuous η := (hη ▸ (parabolicCutoff (d := d) hr).contDiff).continuous
  have hη21 : ∀ z, η z ^ 2 ≤ 1 := fun z => pow_le_one₀ (hη0 z) (hη1 z)
  have hSint : IntegrableOn (fun z => u.toFun z ^ 2) (U ×ˢ I) :=
    (u.memL2 : MemLp u.toFun 2 (volume.restrict (U ×ˢ I))).integrable_sq
  have hPint : IntegrableOn (fun z => η z ^ 2 * u.toFun z ^ 2) (U ×ˢ I) := by
    refine hSint.bdd_mul (c := 1) (hηc.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη21 z
  obtain ⟨G, hGdef⟩ : ∃ G, G = ∫ z in U ×ˢ I, PDE.vecNormSq (u.grad z) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∫ z in U ×ˢ I, u.toFun z ^ 2 := ⟨_, rfl⟩
  set J₀ := Ioc (-3 * r ^ 2) (0 : ℝ) with hJ₀def
  have hJ₀I : J₀ ⊆ I := Ioc_subset_Ioc (by nlinarith) le_rfl
  obtain ⟨P₀, hP₀def⟩ : ∃ P₀, P₀ = ∫ z in U ×ˢ J₀, η z ^ 2 * u.toFun z ^ 2 := ⟨_, rfl⟩
  set E : ℝ → ℝ := fun τ => ∫ x in U, η (x, τ) ^ 2 * u.toFun (x, τ) ^ 2 with hEdef
  have hG0 : 0 ≤ G := hGdef ▸ integral_nonneg fun z => PDE.vecNormSq_nonneg _
  have hS0 : 0 ≤ S := hSdef ▸ integral_nonneg fun z => sq_nonneg _
  have hU0 : 0 ≤ volume.real U := measureReal_nonneg
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = K₁ * G + C₀ * (r ^ 2)⁻¹ * S + 4 * d ^ 2 * volume.real U * Lr :=
    ⟨_, rfl⟩
  -- the estimate at every `τ ∈ J₀` (`parabolicCaccioppoli_energy_step`)
  have hstep : ∀ τ ∈ J₀, 1 / 2 * E τ ≤ Y + 1 / (32 * r ^ 2) * P₀ := by
    intro τ hτ
    have h := hstep₀ a r hr u F hF hu Lr hLr0 hLr τ hτ
    rw [← hη] at h
    rw [hYdef, hK₁def, hGdef, hSdef, hP₀def]
    exact h
  -- the supremum over `τ ∈ J₀` and the absorption
  have hbdd : BddAbove (E '' J₀) := by
    refine ⟨2 * Y + 1 / (16 * r ^ 2) * P₀, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have := hstep τ hτ
    have e : 1 / (16 * r ^ 2) * P₀ = 2 * (1 / (32 * r ^ 2) * P₀) := by ring
    linarith
  obtain ⟨Smax, hSmaxdef⟩ : ∃ Smax, Smax = sSup (E '' J₀) := ⟨_, rfl⟩
  have hESmax : ∀ τ ∈ J₀, E τ ≤ Smax := fun τ hτ => by
    rw [hSmaxdef]; exact le_csSup hbdd ⟨τ, hτ, rfl⟩
  have hP₀Smax : P₀ ≤ 3 * r ^ 2 * Smax := by
    have h := setIntegral_prod_Ioc_le (U := U) (show -3 * r ^ 2 ≤ (0 : ℝ) by nlinarith)
      (hPint.mono_set (prod_mono subset_rfl hJ₀I)) hESmax
    rw [hP₀def]
    refine h.trans (le_of_eq ?_)
    ring
  have hSmax : Smax ≤ 2 * Y + 3 / 16 * Smax := by
    rw [hSmaxdef]
    refine csSup_le ⟨E 0, 0, ⟨by nlinarith, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 := hstep τ hτ
    have h2 := mul_le_mul_of_nonneg_left hP₀Smax (by positivity : (0 : ℝ) ≤ 1 / (32 * r ^ 2))
    have e : 1 / (32 * r ^ 2) * (3 * r ^ 2 * Smax) = 3 / 32 * Smax := by field_simp
    rw [← hSmaxdef]
    linarith
  -- the left-hand side at `s ∈ (-r², 0]`
  have hsJ₀ : s ∈ J₀ := ⟨by nlinarith [hs.1], hs.2⟩
  have hsI : s ∈ I := hJ₀I hsJ₀
  have hBr : ball (0 : Vec d) r ⊆ U := fun x hx => by
    change euclideanNorm (x - 0) < 2 * r
    have : euclideanNorm (x - 0) < r := hx
    linarith
  have hEint : IntegrableOn (fun x => η (x, s) ^ 2 * u.toFun (x, s) ^ 2) U := by
    have := slice_integrable hUo u (parabolicCutoff hr) hsI
    rwa [← hη] at this
  have hLHS : ∫ x in ball (0 : Vec d) r, u.toFun (x, s) ^ 2 ≤ E s := by
    calc ∫ x in ball (0 : Vec d) r, u.toFun (x, s) ^ 2 =
        ∫ x in ball (0 : Vec d) r, η (x, s) ^ 2 * u.toFun (x, s) ^ 2 := by
          refine setIntegral_congr_fun (measurableSet_ball 0 r) fun x hx => ?_
          rw [hη, parabolicCutoff_eq_one hr hx hs.1.le]
          ring
      _ ≤ ∫ x in U, η (x, s) ^ 2 * u.toFun (x, s) ^ 2 :=
          setIntegral_mono_set hEint
            (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (Eventually.of_forall hBr)
  have hGeq : (∫ z in parabolicCylinder d (2 * r), euclideanSq (u.grad z)) = G := by
    rw [hGdef]
    rfl
  have hSeq : (∫ z in parabolicCylinder d (2 * r), u.toFun z ^ 2) = S := by
    rw [hSdef]
    rfl
  rw [hGeq, hSeq]
  have hY0 : 0 ≤ Y := by
    have h1 := mul_nonneg hK₁ hG0
    have h2 := mul_nonneg (mul_nonneg hC₀ (inv_nonneg.2 hr2.le)) hS0
    have h3 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * d ^ 2) hU0) hLr0
    rw [hYdef]
    linarith
  have hfin : E s ≤ 3 * Y := by
    have := hESmax s hsJ₀
    linarith
  have hc1 : 3 * K₁ * G ≤ (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * G :=
    mul_le_mul_of_nonneg_right (by linarith) hG0
  have hc2 : 3 * C₀ * ((r ^ 2)⁻¹ * S) ≤ (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * ((r ^ 2)⁻¹ * S) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc3 : 12 * d ^ 2 * (volume.real U * Lr) ≤
      (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * (volume.real U * Lr) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e : 3 * Y = 3 * K₁ * G + 3 * C₀ * ((r ^ 2)⁻¹ * S) +
      12 * d ^ 2 * (volume.real U * Lr) := by rw [hYdef]; ring
  have e' : (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * G +
      (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * (r ^ 2)⁻¹ * S +
      (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * volume.real U * Lr =
      (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * G +
      (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * ((r ^ 2)⁻¹ * S) +
      (3 * K₁ + 3 * C₀ + 12 * d ^ 2) * (volume.real U * Lr) := by ring
  rw [e']
  linarith

theorem sqrt_mul_add_sq_three_le {K x y z : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : Real.sqrt (K * (x ^ 2 + y ^ 2 + z ^ 2)) ≤ Real.sqrt K * (x + y + z) := by
  rw [Real.sqrt_mul hK]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ Real.sqrt ((x + y + z) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz])
    _ = x + y + z := Real.sqrt_sq (by linarith)

/-- ROUTE DEVIATION (erratum 8.1-(8.9)): the printed (8.9),
`sup_{s ∈ I_r} ‖u(s, ·)‖_{L²(B_r)} ≤ C ‖∇u‖_{L²(Q_{2r})} + C ‖u*‖_{L²(I_{2r}; H⁻¹(B_{2r}))}`,
fails for
`u ≡ 1`, `u* = 0`; the step "we get" (AKM 18923-18935) drops the terms `C r⁻² ∫_{Q_{2r}} u²` of the
estimate it repeats. With them restored (the printed steps 18904-18936 otherwise), (8.9) reads
`sup_{s ∈ I_r} ‖u(s, ·)‖_{L²(B_r)} ≤ C ‖∇u‖_{L²(Q_{2r})} + C r⁻¹ ‖u‖_{L²(Q_{2r})} + C ‖u*‖`,
which in
normalized norms is the second conjunct below.

**Lemma 8.1 (parabolic Caccioppoli inequality).** There is `C(d, Λ)` such that for every
`r > 0`, `u ∈ H¹_par(Q_{2r})` and `u* = ∇·F ∈ L²(I_{2r}; H⁻¹(B_{2r}))` with
`∂ₜu - ∇·(a∇u) = u*` in `Q_{2r}`:
(8.8) `‖∇u‖_{L̲²(Q_r)} ≤ C r⁻¹ ‖u‖_{L̲²(Q_{2r})} + C ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}`, and (8.9)
for
every `s ∈ I_r`,
`‖u(s, ·)‖_{L̲²(B_r)} ≤ C r ‖∇u‖_{L̲²(Q_{2r})} + C ‖u‖_{L̲²(Q_{2r})}
+ C r ‖u*‖_{L̲²(I_{2r}; H̲⁻¹(B_{2r}))}`. -/
theorem lemma_8_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
      ∀ (u : PDE.ParH1Function (ball (0 : Vec d) (2 * r)) (Ioc (-(2 * r) ^ 2) 0))
        (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinder d (2 * r)))) →
      IsParabolicSolution a (ball 0 (2 * r)) (Ioc (-(2 * r) ^ 2) 0) u F →
      ENNReal.ofReal (vectorRms volume (parabolicCylinder d r) u.grad) ≤
          ENNReal.ofReal (C * r⁻¹ * scalarRms volume (parabolicCylinder d (2 * r)) u.toFun) +
            ENNReal.ofReal C *
              timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball 0 (2 * r)) F ∧
        ∀ s ∈ Ioc (-r ^ 2) (0 : ℝ),
          ENNReal.ofReal (scalarRms volume (ball (0 : Vec d) r) fun x => u.toFun (x, s)) ≤
            ENNReal.ofReal (C * r * vectorRms volume (parabolicCylinder d (2 * r)) u.grad) +
              ENNReal.ofReal (C * scalarRms volume (parabolicCylinder d (2 * r)) u.toFun) +
              ENNReal.ofReal (C * r) *
                timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball 0 (2 * r)) F := by
  obtain ⟨C₁, hC₁, hlib⟩ := parabolicCaccioppoli_slice_le (d := d) hΛ hd
  obtain ⟨CE, hCE, hE⟩ := parabolicCaccioppoli_energy_sup (d := d) hΛ hd
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 ^ (d + 2) * CE := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₁ (Real.sqrt K) := ⟨_, rfl⟩
  have hC₁C : C₁ ≤ C := hCdef ▸ le_max_left _ _
  have hKC : Real.sqrt K ≤ C := hCdef ▸ le_max_right _ _
  have hC0 : 0 ≤ C := (hC₁.trans_le hC₁C).le
  refine ⟨C, hC₁.trans_le hC₁C, ?_⟩
  intro a r hr u F hF hu
  have h2r : 0 < 2 * r := by linarith
  refine ⟨?_, fun s hs => ?_⟩
  · -- (8.8), by the printed route (`parabolicCaccioppoli_slice_le`)
    refine (hlib a r hr u F hF hu).1.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁C (inv_nonneg.2 hr.le)) (Real.sqrt_nonneg _)
    · gcongr
  -- (8.9): volumes
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hVr : volume.real (ball (0 : Vec d) r) = r ^ d * ω := by
    rw [measureReal_def, ball_eq_euclideanBall 0 hr, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hr
  have hV2 : volume.real (ball (0 : Vec d) (2 * r)) = (2 * r) ^ d * ω := by
    rw [measureReal_def, ball_eq_euclideanBall 0 h2r, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 h2r
  have hQ2 : volume.real (parabolicCylinder d (2 * r)) = (2 * r) ^ d * ω * (2 * r) ^ 2 := by
    rw [volume_real_parabolicCylinder, hV2]
  -- the norm of the right-hand side
  obtain ⟨L, hL⟩ : ∃ L, L = ∫⁻ τ in Ioc (-(2 * r) ^ 2) 0,
      negativeSobolevOneNorm 2 (ball (0 : Vec d) (2 * r)) (fun _ => 0) (fun x => F (x, τ)) ^ 2 :=
    ⟨_, rfl⟩
  have hN : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball (0 : Vec d) (2 * r)) F =
      ((volume (Ioc (-(2 * r) ^ 2) (0 : ℝ)))⁻¹ * L) ^ (1 / 2 : ℝ) := by
    rw [hL]
    rfl
  have hI : volume (Ioc (-(2 * r) ^ 2) (0 : ℝ)) = ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [Real.volume_Ioc, sub_neg_eq_add, zero_add]
  by_cases hLtop : L = ⊤
  · have hNtop : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball (0 : Vec d) (2 * r)) F =
        ⊤ := by
      rw [hN, hLtop, hI, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top),
        ENNReal.top_rpow_of_pos (by norm_num)]
    rw [hNtop, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (mul_pos (hC₁.trans_le hC₁C) hr)).ne', add_top]
    exact le_top
  obtain ⟨Lr, hLr⟩ : ∃ Lr, Lr = L.toReal := ⟨_, rfl⟩
  have hLeq : L = ENNReal.ofReal Lr := by rw [hLr, ENNReal.ofReal_toReal hLtop]
  have hLr0 : 0 ≤ Lr := hLr ▸ ENNReal.toReal_nonneg
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Real.sqrt (Lr / (2 * r) ^ 2) := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := hν ▸ Real.sqrt_nonneg _
  have hν2 : ν ^ 2 = Lr / (2 * r) ^ 2 := by rw [hν, Real.sq_sqrt (by positivity)]
  have hNν : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) 0) (ball (0 : Vec d) (2 * r)) F =
      ENNReal.ofReal ν := by
    rw [hN, hI, hLeq, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul
      (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hν,
      Real.sqrt_eq_rpow, inv_mul_eq_div]
  -- the energy step and normalized quantities
  have hA' := hE a r hr u F hF hu Lr hLr0 (by rw [← hL]; exact hLeq) s hs
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x in ball (0 : Vec d) r, u.toFun (x, s) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Gq, hGq⟩ : ∃ Gq, Gq = ∫ z in parabolicCylinder d (2 * r), euclideanSq (u.grad z) :=
    ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∫ z in parabolicCylinder d (2 * r), u.toFun z ^ 2 := ⟨_, rfl⟩
  rw [← hA, ← hGq, ← hS₂] at hA'
  have hS₂0 : 0 ≤ S₂ := hS₂ ▸ integral_nonneg fun z => sq_nonneg _
  have hGq0 : 0 ≤ Gq := hGq ▸ integral_nonneg fun z => euclideanSq_nonneg _
  obtain ⟨m, hm⟩ : ∃ m, m = (volume.real (parabolicCylinder d (2 * r)))⁻¹ * S₂ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ mul_nonneg (inv_nonneg.2 measureReal_nonneg) hS₂0
  obtain ⟨g, hg⟩ : ∃ g, g = (volume.real (parabolicCylinder d (2 * r)))⁻¹ * Gq := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ mul_nonneg (inv_nonneg.2 measureReal_nonneg) hGq0
  have hsm : scalarRms volume (parabolicCylinder d (2 * r)) u.toFun = Real.sqrt m := by
    rw [scalarRms, setAverage_eq, smul_eq_mul, hm, hS₂]
  have hvg : vectorRms volume (parabolicCylinder d (2 * r)) u.grad = Real.sqrt g := by
    rw [vectorRms, setAverage_eq, smul_eq_mul, hg, hGq]
  have hsr : scalarRms volume (ball (0 : Vec d) r) (fun x => u.toFun (x, s)) =
      Real.sqrt ((volume.real (ball (0 : Vec d) r))⁻¹ * A) := by
    rw [scalarRms, setAverage_eq, smul_eq_mul, hA]
  have hclaim : (volume.real (ball (0 : Vec d) r))⁻¹ * A ≤
      K * ((r * Real.sqrt g) ^ 2 + Real.sqrt m ^ 2 + (r * ν) ^ 2) := by
    have hVr0 : 0 < volume.real (ball (0 : Vec d) r) := by rw [hVr]; positivity
    have h1 := mul_le_mul_of_nonneg_left hA' (inv_nonneg.2 hVr0.le)
    refine h1.trans (le_of_eq ?_)
    simp only [mul_pow]
    rw [Real.sq_sqrt hg0, Real.sq_sqrt hm0, hν2, hg, hm, hVr, hQ2, hV2, hKdef]
    field_simp
    ring
  have hp1 : 0 ≤ C * r * Real.sqrt g := by positivity
  have hp2 : 0 ≤ C * Real.sqrt m := by positivity
  have hp3 : 0 ≤ C * r * ν := by positivity
  rw [hsr, hNν, hsm, hvg, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hp1 hp2,
    ← ENNReal.ofReal_add (add_nonneg hp1 hp2) hp3]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsK : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  calc Real.sqrt ((volume.real (ball (0 : Vec d) r))⁻¹ * A)
      ≤ Real.sqrt (K * ((r * Real.sqrt g) ^ 2 + Real.sqrt m ^ 2 + (r * ν) ^ 2)) :=
        Real.sqrt_le_sqrt hclaim
    _ ≤ Real.sqrt K * (r * Real.sqrt g + Real.sqrt m + r * ν) :=
        sqrt_mul_add_sq_three_le hK.le (by positivity) (Real.sqrt_nonneg _) (by positivity)
    _ ≤ C * (r * Real.sqrt g + Real.sqrt m + r * ν) :=
        mul_le_mul_of_nonneg_right hKC (by positivity)
    _ = C * r * Real.sqrt g + C * Real.sqrt m + C * r * ν := by ring

end QSH
