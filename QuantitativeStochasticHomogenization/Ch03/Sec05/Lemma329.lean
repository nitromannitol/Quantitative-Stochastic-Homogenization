import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Small
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329FlatDecay
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformCharts

/-!
# Lemma 3.29

Armstrong–Kuusi–Mourrat, Lemma 3.29 (pp. 109–111). Below the chart scale the proof is done in
the flat coordinates of a chart ball `(Q, i, ψ)` at `0 ∈ ∂U` with `∇ψ(0) = 0`
(`Lemma329Small`): Step 3 (`step3`) compares `ũ = u ∘ Ψ` on `E_{R/8}` with the solution `w̃` of
the constant-coefficient problem (3.130), Step 4 (`flat_decay`) is the decay of the flat
excess of `w̃`, and the excesses of `u` and `ũ` are compared through `Ψ`.

* `scalarRms_le_add_of_abs_sub_le`: `‖f‖ ≤ ‖g‖ + M` when `|f − g| ≤ M`.
* `transfer_top`, `transfer_small`: the excesses of `u` on `B_R ∩ U` and of `ũ` on `E_{R/8}`,
  and of `ũ` on `E_{2θR}` and of `u` on `B_{θR} ∩ U`. Filled gap: the book passes between the
  affine classes of `x` and `y = Φ(x)` without comment; here `(Qᵀp)·Ψ(y) − p·y` is bounded by
  `|p| H s^{1+γ}` (3.124), `|p|` by the excess and the size of `ũ` (the slope of a linear
  function on a half ball), and the volumes of `O_s = Φ(B_s ∩ U)` by those of half balls
  (`E_{s/2} ⊆ O_s ⊆ E_{2s}`).
* `upToFlat`: (3.119) for `R ≤ R₀` and `g(0) = 0`, `∇g(0) = 0`; `upToFlat_uniform`: `R₀` and `C`
  from the chart numbers `(L, H, r, δ)` at `0` (`BoundaryChartDataAt`), before the domain.
* `lemma_3_29`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix

noncomputable section

namespace QSH

namespace Lemma329

variable {d : ℕ}

/-- `‖f‖_{L̲²(S)} ≤ ‖g‖_{L̲²(S)} + M` when `|f − g| ≤ M` on `S`. -/
theorem scalarRms_le_add_of_abs_sub_le {S : Set (Vec d)} (hS : volume S ≠ ⊤) {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x ∈ S, |f x - g x| ≤ M) :
    scalarRms volume S f ≤ scalarRms volume S g + M := by
  have h1 := scalarRms_add_le (U := S) hg (hf.sub hg)
  simp only [Pi.sub_apply, add_sub_cancel] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  exact Lemma332.scalarRms_le_of_forall_abs_le hS hM fun x hx => by simpa using h x hx

theorem rms_le_add {S : Set (Vec d)} (f g F : Vec d → ℝ) (hf : MemLp f 2 (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict S)) (hF : ∀ y, F y = f y + g y) :
    scalarRms volume S F ≤ scalarRms volume S f + scalarRms volume S g := by
  have h := scalarRms_add_le hf hg
  have e : (fun x => f x + g x) = F := funext fun y => (hF y).symm
  rwa [e] at h

theorem rms_le_sub {S : Set (Vec d)} (f g F : Vec d → ℝ) (hf : MemLp f 2 (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict S)) (hF : ∀ y, F y = f y - g y) :
    scalarRms volume S F ≤ scalarRms volume S f + scalarRms volume S g := by
  have h := scalarRms_sub_le hf hg
  have e : (fun x => f x - g x) = F := funext fun y => (hF y).symm
  rwa [e] at h

/-- `√((1/(16θ))^d 4^d) ≤ θ^{-d/2}`. -/
theorem sqrt_ratio_le {θ : ℝ} (hθ : 0 < θ) :
    Real.sqrt ((1 / (16 * θ)) ^ d * 4 ^ d) ≤ θ ^ (-(d : ℝ) / 2) := by
  have e : θ ^ (-(d : ℝ) / 2) = Real.sqrt ((1 / θ) ^ d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
      Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le]
    ring_nf
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hθ]
  nlinarith

/-- The arithmetic of the small scales `θ ≤ 1/16` (`Θ = θ^{-d/2}`, `Rγ = R^γ`, `Rh = R h`). -/
theorem small_arith {J I e Rh Rγ θ Θ Fwt Fwr Ir D Y b T Cf K1 G4 G8 B Mc : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hΘ : 1 ≤ Θ) (hRγ : 0 ≤ Rγ) (he : 0 ≤ e) (hRh : 0 ≤ Rh) (hCf : 0 ≤ Cf)
    (hK1 : 0 ≤ K1) (hG4 : 0 ≤ G4) (hG8 : 0 ≤ G8) (hB : 0 ≤ B) (hMc : 0 ≤ Mc) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hbB : b ≤ B * Rγ) (hD0 : 0 ≤ D) (hY0 : 0 ≤ Y) (hT0 : 0 ≤ T) (hT : T ≤ Θ)
    (hI0 : 0 ≤ I)
    (h1 : J ≤ G4 * (2 * Fwt + T * D + b * (T * (Y + D))))
    (h2 : Fwt ≤ Cf * (16 * θ) ^ 2 * Fwr) (h3 : Fwr ≤ Ir + D) (h4 : Ir ≤ 2 * G8 * I + 2 * b * Y)
    (h5 : Y ≤ G8 * e + Mc * Rh) (h6 : D ≤ K1 * Rγ * (e + Rh)) :
    J ≤ G4 * (1024 * Cf * G8 + 512 * Cf * (2 * B * (G8 + Mc) + K1) + (2 * K1 + B * (G8 + Mc))) *
        θ ^ 2 * I +
      G4 * (1024 * Cf * G8 + 512 * Cf * (2 * B * (G8 + Mc) + K1) + (2 * K1 + B * (G8 + Mc))) *
        Θ * Rγ * (e + Rh) := by
  set S := Rγ * (e + Rh) with hS
  have hS0 : 0 ≤ S := by positivity
  have hY' : Y ≤ (G8 + Mc) * (e + Rh) := by nlinarith [mul_nonneg hG8 hRh, mul_nonneg hMc he]
  have hbY : b * Y ≤ B * (G8 + Mc) * S := by
    calc b * Y ≤ B * Rγ * Y := mul_le_mul_of_nonneg_right hbB hY0
      _ ≤ B * Rγ * ((G8 + Mc) * (e + Rh)) := mul_le_mul_of_nonneg_left hY' (by positivity)
      _ = B * (G8 + Mc) * S := by rw [hS]; ring
  have hD' : D ≤ K1 * S := by rw [hS]; linarith
  have hW1 : 2 * b * Y + D ≤ (2 * B * (G8 + Mc) + K1) * S := by linarith
  have hW2 : 2 * D + b * Y ≤ (2 * K1 + B * (G8 + Mc)) * S := by linarith
  have hFwt : Fwt ≤ 256 * Cf * θ ^ 2 * (2 * G8 * I + (2 * B * (G8 + Mc) + K1) * S) := by
    have h0 : 0 ≤ Cf * (16 * θ) ^ 2 := by positivity
    calc Fwt ≤ Cf * (16 * θ) ^ 2 * Fwr := h2
      _ ≤ Cf * (16 * θ) ^ 2 * (2 * G8 * I + (2 * B * (G8 + Mc) + K1) * S) :=
          mul_le_mul_of_nonneg_left (by linarith) h0
      _ = _ := by ring
  have hTD : T * D + b * (T * (Y + D)) ≤ Θ * ((2 * K1 + B * (G8 + Mc)) * S) := by
    have hbD : b * D ≤ D := by nlinarith [mul_le_mul_of_nonneg_right hb1 hD0]
    calc T * D + b * (T * (Y + D)) = T * (D + b * Y + b * D) := by ring
      _ ≤ T * (2 * D + b * Y) := mul_le_mul_of_nonneg_left (by linarith) hT0
      _ ≤ Θ * ((2 * K1 + B * (G8 + Mc)) * S) := mul_le_mul hT hW2 (by positivity) (by linarith)
  have hθ2 : θ ^ 2 ≤ Θ := (pow_le_one₀ hθ hθ1).trans hΘ
  set k := 1024 * Cf * G8 + 512 * Cf * (2 * B * (G8 + Mc) + K1) + (2 * K1 + B * (G8 + Mc))
    with hk
  have hA : 0 ≤ 2 * B * (G8 + Mc) + K1 := by positivity
  have hA' : 0 ≤ 2 * K1 + B * (G8 + Mc) := by positivity
  have e1 : 512 * Cf * θ ^ 2 * ((2 * B * (G8 + Mc) + K1) * S) ≤
      512 * Cf * Θ * ((2 * B * (G8 + Mc) + K1) * S) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2 (by positivity)) (by positivity)
  have hJ : J ≤ G4 * (1024 * Cf * G8 * θ ^ 2 * I + 512 * Cf * Θ * ((2 * B * (G8 + Mc) + K1) * S) +
      Θ * ((2 * K1 + B * (G8 + Mc)) * S)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hG4)
    linarith
  refine hJ.trans ?_
  have hΘ0 : 0 ≤ Θ := by linarith
  have q1 : 0 ≤ G4 * ((512 * Cf * (2 * B * (G8 + Mc) + K1) + (2 * K1 + B * (G8 + Mc))) * θ ^ 2 *
      I) := by positivity
  have q2 : 0 ≤ G4 * (1024 * Cf * G8 * Θ * S) := by positivity
  have e2 : G4 * k * θ ^ 2 * I + G4 * k * Θ * Rγ * (e + Rh) -
      G4 * (1024 * Cf * G8 * θ ^ 2 * I + 512 * Cf * Θ * ((2 * B * (G8 + Mc) + K1) * S) +
        Θ * ((2 * K1 + B * (G8 + Mc)) * S)) =
      G4 * ((512 * Cf * (2 * B * (G8 + Mc) + K1) + (2 * K1 + B * (G8 + Mc))) * θ ^ 2 * I) +
        G4 * (1024 * Cf * G8 * Θ * S) := by rw [hk, hS]; ring
  exact le_of_sub_nonneg (by rw [e2]; exact add_nonneg q1 q2)

section Chart

variable {U : Set (Vec d)} {γ : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

/-- **`Ψ` preserves `L²`** (scalar functions). -/
theorem _root_.QSH.IsC1HolderChartBall.memLp_comp
    (h : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hUo : IsOpen U) {s : ℝ} (hs : s ≤ ρ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) s ∩ U))) :
    MemLp (fun y => f (chartUnflatten Q i ψ y)) 2
      (volume.restrict (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i})) := by
  have hV : MeasurableSet (ball (0 : Vec d) s ∩ U) :=
    ((isOpen_ball_vitali 0 s).inter hUo).measurableSet
  have hVW := h.ball_subset_chartDomain hs (inter_subset_left (s := ball (0 : Vec d) s) (t := U))
  have hmap := map_restrict_preimage_chartUnflatten h.2.1 Metric.isOpen_ball
    h.differentiableOn_zero hV hVW
  have hm := aemeasurable_chartUnflatten h.2.1 Metric.isOpen_ball h.differentiableOn_zero hV hVW
  rw [← h.preimage_chartUnflatten_ball_inter hs]
  rw [← hmap] at hf
  exact hf.comp_of_map hm

theorem transpose_mulVec_mulVec (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (q : Vec d) :
    Qᵀ *ᵥ (Q *ᵥ q) = q := by
  have h1 : Qᵀ * Q = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 hQ
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem sqrt_pow_sq (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : Real.sqrt ((a ^ 2) ^ n) = a ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg ha n)]

theorem memLp_dot_inter (q : Vec d) (s : ℝ) (V : Set (Vec d)) :
    MemLp (fun x => dot q x) 2 (volume.restrict (ball (0 : Vec d) s ∩ V)) :=
  (memLp_dot_ball q s).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)

/-- `E_{R/8} ⊆ O_R` for `2R ≤ ρ`, `H R^γ ≤ 1`. -/
theorem halfBall_eighth_subset (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) :
    ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} ⊆
      chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i} := fun y hy =>
  ⟨ball_zero_subset_ball_zero (by linarith)
    (chartUnflatten_mem_quarter hch hH0 hUo h0 hD hR hRρ hHR hy).1, hy.2⟩

/-- `|B_R ∩ U| = |O_R| ≤ |E_{2R}| ≤ 64^d |E_{R/8}|`. -/
theorem volume_ratio_top (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) :
    volume.real (ball (0 : Vec d) R ∩ U) ≤
      64 ^ d * volume.real (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) := by
  have hRρ' : R ≤ ρ := by linarith
  have hOv := hch.volume_preimage hUo hRρ'
  rw [measureReal_def, ← hOv, ← measureReal_def]
  have hO2 : volume.real (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i}) ≤
      volume.real (ball (0 : Vec d) (2 * R) ∩ {y | 0 < y i}) :=
    measureReal_mono (hch.preimage_subset_halfBall hH0 hUo h0 hD hR hRρ' hHR)
      (volume_halfBall_ne_top' i _)
  have hr := volume_real_halfBall_ratio i (s := R / 8) (r := R / 8) (t := 2 * R)
    (by positivity) le_rfl (by linarith)
  rw [show 2 * R / (R / 8) = 16 by field_simp; ring] at hr
  calc _ ≤ _ := hO2
    _ ≤ _ := hr
    _ = _ := by rw [← mul_pow]; norm_num

/-- `‖f ∘ Ψ‖_{L̲²(E_{R/8})} ≤ 8^d ‖f‖_{L̲²(B_R ∩ U)}`. -/
theorem scalarRms_comp_le_top (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) :
    scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
        (fun y => f (chartUnflatten Q i ψ y)) ≤
      8 ^ d * scalarRms volume (ball (0 : Vec d) R ∩ U) f := by
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  set O := chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i} with hO
  have hEO : E ⊆ O := halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR
  have hRρ' : R ≤ ρ := by linarith
  have hfO := hch.memLp_comp hUo hRρ' hf
  have hOv := hch.volume_preimage hUo hRρ'
  have hOt : volume O ≠ ⊤ := by rw [hOv]; exact Lemma332.volume_ball_inter_ne_top _
  have hEt : volume E ≠ ⊤ := ne_top_of_le_ne_top hOt (measure_mono hEO)
  have hE0 : 0 < volume.real E := ENNReal.toReal_pos (volume_halfBall_ne_zero i (by positivity))
    hEt
  have h2 := scalarRms_le_of_subset hEO hOt.lt_top hE0 hfO.integrable_sq
  rw [hch.scalarRms_comp_chartUnflatten hUo hRρ' hf.aestronglyMeasurable] at h2
  have hOE : volume.real O ≤ 64 ^ d * volume.real E := by
    rw [measureReal_def, hOv, ← measureReal_def]
    exact volume_ratio_top hch hH0 hUo h0 hD hR hRρ hHR
  have h3 : Real.sqrt (volume.real O / volume.real E) ≤ 8 ^ d := by
    rw [← sqrt_pow_sq 8 (by norm_num) d]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hE0]
    norm_num
    exact hOE
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (scalarRms_nonneg _ _))

/-- **(3.133) in `L̲²`**: `‖f‖_{L̲²(E_{R/8})} ≤ (64^d K)^{1/2} R^γ (‖u − g‖_{L̲²(B_R ∩ U)} + R h)`
from `∫_{E_{R/8}} f² ≤ K R^{2γ} (∫_{B_R ∩ U} (u − g)² + |B_R ∩ U| R² h²)`. -/
theorem rms_of_step3 (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) {f u g : Vec d → ℝ} {K h : ℝ}
    (hK0 : 0 ≤ K) (hh : 0 ≤ h)
    (hint : (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i}, f y ^ 2) ≤
      K * (R ^ (γ : ℝ)) ^ 2 * ((∫ x in ball 0 R ∩ U, (u x - g x) ^ 2) +
        volume.real (ball (0 : Vec d) R ∩ U) * R ^ 2 * h ^ 2)) :
    scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) f ≤
      Real.sqrt (64 ^ d * K) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h) := by
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  set B := ball (0 : Vec d) R ∩ U with hB
  have hE0 : 0 < volume.real E := ENNReal.toReal_pos (volume_halfBall_ne_zero i (by positivity))
    (volume_halfBall_ne_top' i _)
  have hEV := volume_halfBall_eighth_le hch hH0 hUo h0 hD hR hRρ hHR (i := i)
  have hV0 : 0 < volume.real B := lt_of_lt_of_le hE0 hEV
  have hVE := volume_ratio_top hch hH0 hUo h0 hD hR hRρ hHR (i := i)
  rw [setIntegral_sq_eq_mul_scalarRms hE0.ne', setIntegral_sq_eq_mul_scalarRms (S := B) hV0.ne'
    (fun x => u x - g x)] at hint
  set n := scalarRms volume E f with hn
  set e := scalarRms volume B (fun x => u x - g x) with he
  have hn0 : 0 ≤ n := scalarRms_nonneg _ _
  have he0 : 0 ≤ e := scalarRms_nonneg _ _
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hP0 : 0 ≤ K * (R ^ (γ : ℝ)) ^ 2 := by positivity
  have h1 : volume.real E * n ^ 2 ≤
      volume.real E * (64 ^ d * K * (R ^ (γ : ℝ)) ^ 2 * (e + R * h) ^ 2) := by
    refine hint.trans ?_
    have hsq : e ^ 2 + R ^ 2 * h ^ 2 ≤ (e + R * h) ^ 2 := by nlinarith [mul_nonneg he0 hR.le]
    calc K * (R ^ (γ : ℝ)) ^ 2 * (volume.real B * e ^ 2 + volume.real B * R ^ 2 * h ^ 2)
        = K * (R ^ (γ : ℝ)) ^ 2 * volume.real B * (e ^ 2 + R ^ 2 * h ^ 2) := by ring
      _ ≤ K * (R ^ (γ : ℝ)) ^ 2 * (64 ^ d * volume.real E) * (e + R * h) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hVE hP0) hsq (by positivity) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 hE0
  have h3 : n ^ 2 ≤ (Real.sqrt (64 ^ d * K) * R ^ (γ : ℝ) * (e + R * h)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  exact (pow_le_pow_iff_left₀ hn0 (by positivity) two_ne_zero).1 h3

/-- **The top scale under the chart**: `‖ũ − (Qq)·y‖_{L̲²(E_{R/8})} ≤
8^d ‖u − q·x‖_{L̲²(B_R ∩ U)} + |q| H (R/8)^{1+γ}`. Filled gap (the affine classes under `Φ`). -/
theorem transfer_top (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) (q : Vec d) :
    scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
        (fun y => u (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y) ≤
      8 ^ d * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - dot q x) +
        euclideanNorm q * (H * (R / 8) ^ (1 + (γ : ℝ))) := by
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  set O := chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i} with hO
  have hEO : E ⊆ O := halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR
  have hRρ' : R ≤ ρ := by linarith
  have hF : MemLp (fun x => u x - dot q x) 2 (volume.restrict (ball (0 : Vec d) R ∩ U)) :=
    hu.sub (memLp_dot_inter q R U)
  have hFO := hch.memLp_comp hUo hRρ' hF
  have huO := hch.memLp_comp hUo hRρ' hu
  have hEm : volume.restrict E ≤ volume.restrict O := Measure.restrict_mono hEO le_rfl
  have hOv := hch.volume_preimage hUo hRρ'
  have hOt : volume O ≠ ⊤ := by rw [hOv]; exact Lemma332.volume_ball_inter_ne_top _
  have hEt : volume E ≠ ⊤ := ne_top_of_le_ne_top hOt (measure_mono hEO)
  -- the affine functions
  have h1 : scalarRms volume E (fun y => u (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y) ≤
      scalarRms volume E (fun y => u (chartUnflatten Q i ψ y) - dot q (chartUnflatten Q i ψ y)) +
        euclideanNorm q * (H * (R / 8) ^ (1 + (γ : ℝ))) := by
    refine scalarRms_le_add_of_abs_sub_le hEt
      (f := fun y => u (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y)
      (g := fun y => u (chartUnflatten Q i ψ y) - dot q (chartUnflatten Q i ψ y))
      ((huO.mono_measure hEm).sub (memLp_dot_inter _ _ _)) (hFO.mono_measure hEm)
      (mul_nonneg (euclideanNorm_nonneg _) (mul_nonneg hH0 (Real.rpow_nonneg (by positivity) _)))
      fun y hy => ?_
    have := hch.abs_dot_chartUnflatten_sub_le hH0 hUo h0 hD (s := R / 8) (by linarith) (Q *ᵥ q)
      hy.1
    rw [transpose_mulVec_mulVec hch.2.1, BoundaryChartNormal.euclideanNorm_mulVec hch.2.1] at this
    rw [show u (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y -
      (u (chartUnflatten Q i ψ y) - dot q (chartUnflatten Q i ψ y)) =
        dot q (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y by ring]
    exact this
  have h2 := scalarRms_comp_le_top hch hH0 hUo h0 hD hR hRρ hHR hF (i := i)
  linarith

/-- **The small scale under the chart**: for `θ ≤ 1/16`,
`‖u − (Qᵀp)·x‖_{L̲²(B_{θR} ∩ U)} ≤ 4^d (‖ũ − p·y‖_{L̲²(E_{2θR})} + |p| H (2θR)^{1+γ})`.
Filled gap (the affine classes under `Φ` and `E_{θR/2} ⊆ O_{θR} ⊆ E_{2θR}`). -/
theorem transfer_small (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R θ : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) (hθ : 0 < θ)
    (hθ16 : θ ≤ 1 / 16) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) (p : Vec d) :
    scalarRms volume (ball (0 : Vec d) (θ * R) ∩ U) (fun x => u x - dot (Qᵀ *ᵥ p) x) ≤
      4 ^ d * (scalarRms volume (ball (0 : Vec d) (2 * (θ * R)) ∩ {y | 0 < y i})
          (fun y => u (chartUnflatten Q i ψ y) - dot p y) +
        euclideanNorm p * (H * (2 * (θ * R)) ^ (1 + (γ : ℝ)))) := by
  set s := θ * R with hs
  have hs0 : 0 < s := by positivity
  have hsR : s ≤ R / 16 := by rw [hs]; nlinarith
  have hRρ' : R ≤ ρ := by linarith
  have hsρ : s ≤ ρ := by linarith
  have hHs : ∀ t : ℝ, 0 ≤ t → t ≤ R → H * t ^ (γ : ℝ) ≤ 1 := fun t ht htR =>
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htR γ.2) hH0) hHR
  set E2 := ball (0 : Vec d) (2 * s) ∩ {y | 0 < y i} with hE2
  set Os := chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i} with hOs
  have hOE : Os ⊆ E2 := hch.preimage_subset_halfBall hH0 hUo h0 hD hs0 hsρ
    (hHs s hs0.le (by linarith))
  have hEO : ball (0 : Vec d) (s / 2) ∩ {y | 0 < y i} ⊆ Os :=
    hch.halfBall_subset_preimage hH0 hUo h0 hD hs0 hsρ (hHs _ (by positivity) (by linarith))
  have hE2R : E2 ⊆ chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i} :=
    (inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))).trans
      (halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR)
  set F : Vec d → ℝ := fun x => u x - dot (Qᵀ *ᵥ p) x with hFdef
  have hF : MemLp F 2 (volume.restrict (ball (0 : Vec d) R ∩ U)) :=
    hu.sub (memLp_dot_inter _ R U)
  have hFs : MemLp F 2 (volume.restrict (ball (0 : Vec d) s ∩ U)) :=
    hF.mono_measure (Measure.restrict_mono (inter_subset_inter_left _
      (ball_zero_subset_ball_zero (by linarith))) le_rfl)
  have hm2 : volume.restrict E2 ≤ volume.restrict
      (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i}) :=
    Measure.restrict_mono hE2R le_rfl
  have hFE := (hch.memLp_comp hUo hRρ' hF).mono_measure hm2
  have huE := (hch.memLp_comp hUo hRρ' hu).mono_measure hm2
  have hE2t : volume E2 ≠ ⊤ := volume_halfBall_ne_top' i _
  have hE0 : 0 < volume.real (ball (0 : Vec d) (s / 2) ∩ {y | 0 < y i}) :=
    ENNReal.toReal_pos (volume_halfBall_ne_zero i (by positivity)) (volume_halfBall_ne_top' i _)
  have hO0 : 0 < volume.real Os :=
    lt_of_lt_of_le hE0 (measureReal_mono hEO (ne_top_of_le_ne_top hE2t (measure_mono hOE)))
  have h1 := scalarRms_le_of_subset hOE hE2t.lt_top hO0 hFE.integrable_sq
  rw [hch.scalarRms_comp_chartUnflatten hUo hsρ hFs.aestronglyMeasurable] at h1
  have hratio : volume.real E2 ≤ 16 ^ d * volume.real Os := by
    have hr := volume_real_halfBall_ratio i (s := s / 2) (r := s / 2) (t := 2 * s)
      (by positivity) le_rfl (by linarith)
    rw [show 2 * s / (s / 2) = 4 by field_simp; ring] at hr
    calc volume.real E2 ≤ _ := hr
      _ = 16 ^ d * volume.real (ball (0 : Vec d) (s / 2) ∩ {y | 0 < y i}) := by
          rw [← mul_pow]; norm_num
      _ ≤ 16 ^ d * volume.real Os := mul_le_mul_of_nonneg_left
          (measureReal_mono hEO (ne_top_of_le_ne_top hE2t (measure_mono hOE))) (by positivity)
  have h3 : Real.sqrt (volume.real E2 / volume.real Os) ≤ 4 ^ d := by
    rw [← sqrt_pow_sq 4 (by norm_num) d]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hO0]
    norm_num
    exact hratio
  have h2 : scalarRms volume E2 (fun y => F (chartUnflatten Q i ψ y)) ≤
      scalarRms volume E2 (fun y => u (chartUnflatten Q i ψ y) - dot p y) +
        euclideanNorm p * (H * (2 * s) ^ (1 + (γ : ℝ))) := by
    refine scalarRms_le_add_of_abs_sub_le hE2t (f := fun y => F (chartUnflatten Q i ψ y))
      (g := fun y => u (chartUnflatten Q i ψ y) - dot p y) hFE (huE.sub (memLp_dot_inter _ _ _))
      (mul_nonneg (euclideanNorm_nonneg _) (mul_nonneg hH0 (Real.rpow_nonneg (by positivity) _)))
      fun y hy => ?_
    have := hch.abs_dot_chartUnflatten_sub_le hH0 hUo h0 hD (s := 2 * s) (by linarith) p hy.1
    rw [show F (chartUnflatten Q i ψ y) - (u (chartUnflatten Q i ψ y) - dot p y) =
      -(dot (Qᵀ *ᵥ p) (chartUnflatten Q i ψ y) - dot p y) by rw [hFdef]; ring, abs_neg]
    exact this
  calc scalarRms volume (ball (0 : Vec d) s ∩ U) F
      ≤ Real.sqrt (volume.real E2 / volume.real Os) *
          scalarRms volume E2 (fun y => F (chartUnflatten Q i ψ y)) := h1
    _ ≤ 4 ^ d * (scalarRms volume E2 (fun y => u (chartUnflatten Q i ψ y) - dot p y) +
        euclideanNorm p * (H * (2 * s) ^ (1 + (γ : ℝ)))) :=
      mul_le_mul h3 h2 (scalarRms_nonneg _ _) (by positivity)

/-- The constant of the slope of a linear function on a half ball,
`κ₀ ρ |p| ≤ ‖p·y‖_{L̲²(E_ρ)}` (`slope_le_scalarRms_halfBall`). -/
def slopeConst (d : ℕ) : ℝ := 1 / 16 * Real.sqrt ((1 / 16 : ℝ) ^ d)

theorem slopeConst_pos (d : ℕ) : 0 < slopeConst d := by
  unfold slopeConst; positivity

theorem bddBelow_scalarRms (S : Set (Vec d)) (F : Vec d → Vec d → ℝ) :
    BddBelow (Set.range fun p => scalarRms volume S (F p)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact scalarRms_nonneg _ _⟩

/-- `|p| H ρ'^{1+γ} ≤ (H R^γ / κ₀) ‖p·y‖_{L̲²(E_{ρ'})}` for `ρ' ≤ R`. -/
theorem slope_term (i : Fin d) {H R ρ' : ℝ} {γ : ℝ≥0} (hH0 : 0 ≤ H) (hρ' : 0 < ρ')
    (hρ'R : ρ' ≤ R) (p : Vec d) :
    euclideanNorm p * (H * ρ' ^ (1 + (γ : ℝ))) ≤
      H / slopeConst d * R ^ (γ : ℝ) *
        scalarRms volume (ball (0 : Vec d) ρ' ∩ {y | 0 < y i}) (fun y => dot p y) := by
  have hs := slope_le_scalarRms_halfBall i hρ' p
  have hκ := slopeConst_pos d
  have hs' : ρ' * euclideanNorm p ≤
      scalarRms volume (ball (0 : Vec d) ρ' ∩ {y | 0 < y i}) (fun y => dot p y) / slopeConst d := by
    rw [le_div_iff₀ hκ]; unfold slopeConst; linarith
  have hγ : ρ' ^ (γ : ℝ) ≤ R ^ (γ : ℝ) := Real.rpow_le_rpow hρ'.le hρ'R γ.2
  rw [Real.rpow_add hρ', Real.rpow_one]
  have hp := euclideanNorm_nonneg p
  have hρg := Real.rpow_nonneg hρ'.le (γ : ℝ)
  calc euclideanNorm p * (H * (ρ' * ρ' ^ (γ : ℝ))) = H * ρ' ^ (γ : ℝ) * (ρ' * euclideanNorm p) := by
        ring
    _ ≤ H * R ^ (γ : ℝ) * (scalarRms volume (ball (0 : Vec d) ρ' ∩ {y | 0 < y i})
          (fun y => dot p y) / slopeConst d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hγ hH0) hs' (mul_nonneg hρ'.le hp)
          (mul_nonneg hH0 (Real.rpow_nonneg (hρ'.le.trans hρ'R) _))
    _ = _ := by ring

/-- **The excess of `ũ` at the top scale** (`h4`): `inf_p ‖ũ − p·y‖_{L̲²(E_{R/8})} ≤
2·8^d inf_q ‖u − q·x‖_{L̲²(B_R ∩ U)} + 2b ‖ũ‖_{L̲²(E_{R/8})}`, `b = H R^γ / κ₀ ≤ 1/2`. -/
theorem bound_Ir (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1)
    (hb : H / slopeConst d * R ^ (γ : ℝ) ≤ 1 / 2) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) :
    (⨅ p : Vec d, scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
        (fun y => u (chartUnflatten Q i ψ y) - dot p y)) ≤
      2 * 8 ^ d * excess U R u 0 + 2 * (H / slopeConst d * R ^ (γ : ℝ)) *
        scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
          (fun y => u (chartUnflatten Q i ψ y)) := by
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  set b := H / slopeConst d * R ^ (γ : ℝ) with hbdef
  set Y := scalarRms volume E (fun y => u (chartUnflatten Q i ψ y)) with hY
  have hb0 : 0 ≤ b := by
    have := slopeConst_pos d; have := Real.rpow_nonneg hR.le (γ : ℝ); positivity
  have hRρ' : R ≤ ρ := by linarith
  have huE := (hch.memLp_comp hUo hRρ' hu).mono_measure
    (Measure.restrict_mono (halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR) le_rfl)
  have hEt : volume E ≠ ⊤ := volume_halfBall_ne_top' i _
  have key : ∀ q : Vec d, (⨅ p : Vec d, scalarRms volume E
      (fun y => u (chartUnflatten Q i ψ y) - dot p y)) ≤
      2 * 8 ^ d * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - (0 + dot q x)) +
        2 * b * Y := by
    intro q
    set X := scalarRms volume E (fun y => u (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y)
    have h1 := transfer_top hch hH0 hUo h0 hD hR hRρ hHR hu q (i := i)
    have h2 := slope_term i (R := R) hH0 (by positivity : (0 : ℝ) < R / 8) (by linarith) (Q *ᵥ q)
      (γ := γ)
    rw [BoundaryChartNormal.euclideanNorm_mulVec hch.2.1] at h2
    have h3 : scalarRms volume E (fun y => dot (Q *ᵥ q) y) ≤ Y + X := by
      exact rms_le_sub _ (fun y => u (chartUnflatten Q i ψ y) - dot (Q *ᵥ q) y) _ huE
        (huE.sub (memLp_dot_inter (Q *ᵥ q) _ _)) fun y => by ring
    have h4 : b * scalarRms volume E (fun y => dot (Q *ᵥ q) y) ≤ b * (Y + X) :=
      mul_le_mul_of_nonneg_left h3 hb0
    have h1' : X ≤ 8 ^ d * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - dot q x) +
        euclideanNorm q * (H * (R / 8) ^ (1 + (γ : ℝ))) := h1
    have h2' : euclideanNorm q * (H * (R / 8) ^ (1 + (γ : ℝ))) ≤
        b * scalarRms volume E (fun y => dot (Q *ᵥ q) y) := h2
    have hX0 : 0 ≤ X := scalarRms_nonneg _ _
    have hbX : b * X ≤ X / 2 := by nlinarith
    have hX : X ≤ 2 * 8 ^ d * scalarRms volume (ball (0 : Vec d) R ∩ U)
        (fun x => u x - dot q x) + 2 * b * Y := by linarith
    simp only [zero_add]
    exact (ciInf_le (bddBelow_scalarRms E _) (Q *ᵥ q)).trans hX
  have h8 : (0 : ℝ) < 2 * 8 ^ d := by positivity
  have hle : ((⨅ p : Vec d, scalarRms volume E
      (fun y => u (chartUnflatten Q i ψ y) - dot p y)) - 2 * b * Y) / (2 * 8 ^ d) ≤
      excess U R u 0 :=
    le_ciInf fun q => by rw [div_le_iff₀ h8]; linarith [key q]
  rw [div_le_iff₀ h8] at hle
  linarith

/-- `h3`: `inf_p ‖w̃ − p·y‖ ≤ inf_p ‖ũ − p·y‖ + ‖w̃ − ũ‖` on `B_s ∩ V`. -/
theorem bound_Fwr {s : ℝ} {V : Set (Vec d)} {w ut : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (ball (0 : Vec d) s ∩ V)))
    (hut : MemLp ut 2 (volume.restrict (ball (0 : Vec d) s ∩ V))) :
    (⨅ p : Vec d, scalarRms volume (ball (0 : Vec d) s ∩ V) (fun y => w y - dot p y)) ≤
      (⨅ p : Vec d, scalarRms volume (ball (0 : Vec d) s ∩ V) (fun y => ut y - dot p y)) +
        scalarRms volume (ball (0 : Vec d) s ∩ V) (fun y => w y - ut y) := by
  set S := ball (0 : Vec d) s ∩ V
  have key : ∀ p : Vec d, (⨅ p : Vec d, scalarRms volume S (fun y => w y - dot p y)) -
      scalarRms volume S (fun y => w y - ut y) ≤ scalarRms volume S (fun y => ut y - dot p y) := by
    intro p
    have h1 := rms_le_add (S := S) (fun y => ut y - dot p y) (fun y => w y - ut y)
      (fun y => w y - dot p y) (hut.sub (memLp_dot_inter p s V)) (hw.sub hut) fun y => by ring
    have h2 := ciInf_le (bddBelow_scalarRms S fun p y => w y - dot p y) p
    linarith
  have := le_ciInf key
  linarith

/-- `h5`: `‖ũ‖_{L̲²(E_{R/8})} ≤ 8^d ‖u − g‖_{L̲²(B_R ∩ U)} + c_Ψ R h` when `g(0) = 0`,
`∇g(0) = 0` and `|∇g| ≤ h R^γ` on `B_R ∩ U`. -/
theorem bound_Y (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    (hD : fderiv ℝ ψ 0 = 0) {R : ℝ} (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hR1 : R ≤ 1)
    (hHR : H * R ^ (γ : ℝ) ≤ 1) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (hg00 : g 0 = 0)
    (hg0 : gradient g 0 = 0) {h : ℝ} (hh : 0 ≤ h)
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ))
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U))) :
    scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
        (fun y => u (chartUnflatten Q i ψ y)) ≤
      8 ^ d * scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) +
        Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2)) * (R * h) := by
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  have hRρ' : R ≤ ρ := by linarith
  have hgB := memLp_continuous_inter hUo hUb hg.continuous R
  have hug : MemLp (fun x => u x - g x) 2 (volume.restrict (ball (0 : Vec d) R ∩ U)) :=
    hu.sub hgB
  have hm : volume.restrict E ≤ volume.restrict
      (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) R ∩ {y | 0 < y i}) :=
    Measure.restrict_mono (halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR) le_rfl
  have h1 := rms_le_add (S := E)
    (fun y => u (chartUnflatten Q i ψ y) - g (chartUnflatten Q i ψ y))
    (fun y => g (chartUnflatten Q i ψ y)) (fun y => u (chartUnflatten Q i ψ y))
    ((hch.memLp_comp hUo hRρ' hug).mono_measure hm)
    ((hch.memLp_comp hUo hRρ' hgB).mono_measure hm) fun y => by ring
  have h2 := scalarRms_comp_le_top hch hH0 hUo h0 hD hR hRρ hHR hug (i := i)
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hRγ1 : R ^ (γ : ℝ) ≤ 1 := Real.rpow_le_one hR.le hR1 γ.2
  have hH8 : H * (R / 8) ^ (γ : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) γ.2)
      hH0) hHR
  have h3 : scalarRms volume E (fun y => g (chartUnflatten Q i ψ y)) ≤
      Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2)) * (R * h) := by
    refine Lemma332.scalarRms_le_of_forall_abs_le (volume_halfBall_ne_top' i _) (by positivity)
      fun y hy => ?_
    have h4 := hch.abs_comp_le hH0 hUo h0 hD (hg.differentiable one_ne_zero) hg00 hg0
      (s := R / 8) (M := h * R ^ (γ : ℝ)) (by positivity) (by linarith) hH8 (by positivity)
      (fun x hx => hgM x ⟨ball_zero_subset_ball_zero (by linarith) hx.1, hx.2⟩) hy
    have hy0 : euclideanNorm y < R / 8 := by
      have : euclideanNorm (y - 0) < R / 8 := hy.1
      rwa [sub_zero] at this
    have hc := Real.sqrt_nonneg (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))
    have hhR : h * R ^ (γ : ℝ) ≤ h := mul_le_of_le_one_right hh hRγ1
    calc |g (chartUnflatten Q i ψ y)| ≤ _ := h4
      _ ≤ R * (Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2)) * h) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hhR hc) (by positivity) hR.le
      _ = _ := by ring
  linarith

/-- `h1`: the excess of `u` at scale `θR ≤ R/16` in terms of the flat excess of `w̃` at scale
`2θR`, `D = ‖w̃ − ũ‖_{L̲²(E_{R/8})}`, `Y = ‖ũ‖_{L̲²(E_{R/8})}` and `T = ((1/(16θ))^d 4^d)^{1/2}`. -/
theorem bound_J (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R θ : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1)
    (hb : H / slopeConst d * R ^ (γ : ℝ) ≤ 1 / 2) (hθ : 0 < θ) (hθ16 : θ ≤ 1 / 16)
    {u w : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U)))
    (hw : MemLp w 2 (volume.restrict (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}))) :
    excess U (θ * R) u 0 ≤ 4 ^ d * (2 * (⨅ p : Vec d,
        scalarRms volume (ball (0 : Vec d) (2 * (θ * R)) ∩ {y | 0 < y i})
          (fun y => w y - dot p y)) +
      Real.sqrt ((1 / (16 * θ)) ^ d * 4 ^ d) * scalarRms volume
        (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) (fun y => w y - u (chartUnflatten Q i ψ y)) +
      H / slopeConst d * R ^ (γ : ℝ) * (Real.sqrt ((1 / (16 * θ)) ^ d * 4 ^ d) *
        (scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
          (fun y => u (chartUnflatten Q i ψ y)) +
        scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
          (fun y => w y - u (chartUnflatten Q i ψ y))))) := by
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  set t := 2 * (θ * R) with ht
  set Et := ball (0 : Vec d) t ∩ {y | 0 < y i} with hEt
  set b := H / slopeConst d * R ^ (γ : ℝ) with hbdef
  set T := Real.sqrt ((1 / (16 * θ)) ^ d * 4 ^ d) with hT
  set ut : Vec d → ℝ := fun y => u (chartUnflatten Q i ψ y) with hut
  set D := scalarRms volume E (fun y => w y - ut y) with hDdef
  set Y := scalarRms volume E ut with hY
  have hb0 : 0 ≤ b := by
    have := slopeConst_pos d; have := Real.rpow_nonneg hR.le (γ : ℝ); positivity
  have ht0 : 0 < t := by positivity
  have htr : t ≤ R / 8 := by rw [ht]; nlinarith
  have hRρ' : R ≤ ρ := by linarith
  have huE : MemLp ut 2 (volume.restrict E) := (hch.memLp_comp hUo hRρ' hu).mono_measure
    (Measure.restrict_mono (halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR) le_rfl)
  have hmt : volume.restrict Et ≤ volume.restrict E :=
    Measure.restrict_mono (inter_subset_inter_left _ (ball_zero_subset_ball_zero htr)) le_rfl
  have huEt := huE.mono_measure hmt
  have hwEt := hw.mono_measure hmt
  have hratio : ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict E) →
      scalarRms volume Et F ≤ T * scalarRms volume E F := fun hF => by
    have := scalarRms_halfBall_ratio_le i (s := t) (r := t) (t := R / 8) ht0 le_rfl htr hF
    rwa [show R / 8 / t = 1 / (16 * θ) by rw [ht]; field_simp; ring] at this
  have hDt := hratio (F := fun y => w y - ut y) (hw.sub huE)
  have hwt : scalarRms volume Et w ≤ T * (Y + D) := by
    refine (hratio hw).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact rms_le_add ut (fun y => w y - ut y) w huE (hw.sub huE) fun y => by ring
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have key : ∀ p : Vec d, (excess U (θ * R) u 0 / 4 ^ d - T * D - b * (T * (Y + D))) / 2 ≤
      scalarRms volume Et (fun y => w y - dot p y) := by
    intro p
    have h1 := excess_le U (θ * R) u 0 (Qᵀ *ᵥ p)
    simp only [zero_add] at h1
    have h2 := transfer_small hch hH0 hUo h0 hD hR hRρ hHR hθ hθ16 hu p
    have h3 := rms_le_sub (S := Et) (fun y => w y - dot p y) (fun y => w y - ut y)
      (fun y => ut y - dot p y) (hwEt.sub (memLp_dot_inter p t _)) (hwEt.sub huEt)
      fun y => by ring
    have h4 := slope_term i (R := R) hH0 ht0 (by linarith) p (γ := γ)
    have h5 := rms_le_sub (S := Et) w (fun y => w y - dot p y) (fun y => dot p y) hwEt
      (hwEt.sub (memLp_dot_inter p t _)) fun y => by ring
    have h6 := mul_le_mul_of_nonneg_left h5 hb0
    have h7 := mul_le_mul_of_nonneg_left hwt hb0
    have hN0 : 0 ≤ scalarRms volume Et (fun y => w y - dot p y) := scalarRms_nonneg _ _
    have h8 : b * scalarRms volume Et (fun y => w y - dot p y) ≤
        scalarRms volume Et (fun y => w y - dot p y) := by nlinarith
    have h4d : (0 : ℝ) < 4 ^ d := by positivity
    have hJ : excess U (θ * R) u 0 / 4 ^ d ≤ scalarRms volume Et (fun y => ut y - dot p y) +
        euclideanNorm p * (H * t ^ (1 + (γ : ℝ))) := by
      rw [div_le_iff₀ h4d]; linarith
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hle := le_ciInf key
  have h4d : (0 : ℝ) < 4 ^ d := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), sub_sub, sub_le_iff_le_add, div_le_iff₀ h4d] at hle
  linarith

/-- **(3.119) for `θ ≤ 1/16`** below the chart scale, from Step 3 (in the form `hwu`) and
Step 4 (in the form `hflat`). -/
theorem small_case (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    (hD : fderiv ℝ ψ 0 = 0) {R θ h K1 Cf : ℝ} (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hR1 : R ≤ 1)
    (hHR : H * R ^ (γ : ℝ) ≤ 1) (hb : H / slopeConst d * R ^ (γ : ℝ) ≤ 1 / 2) (hθ : 0 < θ)
    (hθ16 : θ ≤ 1 / 16) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (hg00 : g 0 = 0)
    (hg0 : gradient g 0 = 0) (hh : 0 ≤ h)
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ))
    {u w : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U)))
    (hw : MemLp w 2 (volume.restrict (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})))
    (hK1 : 0 ≤ K1)
    (hwu : scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
        (fun y => w y - u (chartUnflatten Q i ψ y)) ≤
      K1 * R ^ (γ : ℝ) * (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h))
    (hCf : 0 ≤ Cf)
    (hflat : (⨅ p : Vec d, scalarRms volume (ball (0 : Vec d) (16 * θ * (R / 8)) ∩ {y | 0 < y i})
        (fun y => w y - dot p y)) ≤
      Cf * (16 * θ) ^ 2 * ⨅ p : Vec d,
        scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) (fun y => w y - dot p y)) :
    excess U (θ * R) u 0 ≤
      4 ^ d * (1024 * Cf * 8 ^ d + 512 * Cf * (2 * (H / slopeConst d) *
        (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))) + K1) +
        (2 * K1 + H / slopeConst d * (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))))) *
          θ ^ 2 * excess U R u 0 +
      4 ^ d * (1024 * Cf * 8 ^ d + 512 * Cf * (2 * (H / slopeConst d) *
        (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))) + K1) +
        (2 * K1 + H / slopeConst d * (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))))) *
          θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
            (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h) := by
  have hRρ' : R ≤ ρ := by linarith
  have huE := (hch.memLp_comp hUo hRρ' hu).mono_measure
    (Measure.restrict_mono (halfBall_eighth_subset hch hH0 hUo h0 hD hR hRρ hHR) le_rfl)
  have h1 := bound_J hch hH0 hUo h0 hD hR hRρ hHR hb hθ hθ16 hu hw
  rw [show 16 * θ * (R / 8) = 2 * (θ * R) by ring] at hflat
  have h3 := bound_Fwr hw huE
  have h4 := bound_Ir hch hH0 hUo h0 hD hR hRρ hHR hb hu (i := i)
  have h5 := bound_Y hch hH0 hUo hUb h0 hD hR hRρ hR1 hHR hg hg00 hg0 hh hgM hu (i := i)
  have hκ := slopeConst_pos d
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hΘ : 1 ≤ θ ^ (-(d : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ (by linarith)
      (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  exact small_arith (b := H / slopeConst d * R ^ (γ : ℝ)) hθ.le (by linarith) hΘ hRγ0
    (scalarRms_nonneg _ _) (mul_nonneg hR.le hh) hCf hK1 (by positivity) (by positivity)
    (by positivity) (Real.sqrt_nonneg _) (by positivity) (by linarith) le_rfl
    (scalarRms_nonneg _ _) (scalarRms_nonneg _ _) (Real.sqrt_nonneg _) (sqrt_ratio_le hθ)
    (excess_nonneg _ _ _ _) h1 hflat h3 h4 h5 hwu

/-- (3.119) in real numbers at one radius `R`, all `θ ≤ 1/8`: `small_case` for `θ ≤ 1/16`,
`regime3` for `θ ∈ (1/16, 1/8]`. -/
theorem bound_real (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    (hD : fderiv ℝ ψ 0 = 0) {δU L : ℝ} {ν : Vec d} (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δU → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {R θ h K Cf Cs kr : ℝ} (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hR1 : R ≤ 1)
    (hHR : H * R ^ (γ : ℝ) ≤ 1) (hb : H / slopeConst d * R ^ (γ : ℝ) ≤ 1 / 2)
    (hRδ : R / 2 ≤ δU) (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (hg00 : g 0 = 0) (hg0 : gradient g 0 = 0) (hh : 0 ≤ h)
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ))
    {u w : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R ∩ U)))
    (hw : MemLp w 2 (volume.restrict (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})))
    (hwu : scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
        (fun y => w y - u (chartUnflatten Q i ψ y)) ≤
      Real.sqrt (64 ^ d * K) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h))
    (hCf : 0 ≤ Cf)
    (hfl : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (⨅ p : Vec d, scalarRms volume (ball (0 : Vec d) (t * (R / 8)) ∩ {y | 0 < y i})
        (fun y => w y - dot p y)) ≤
      Cf * t ^ 2 * ⨅ p : Vec d,
        scalarRms volume (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) (fun y => w y - dot p y))
    (hCs : Cs = 4 ^ d * (1024 * Cf * 8 ^ d + 512 * Cf * (2 * (H / slopeConst d) *
      (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))) + Real.sqrt (64 ^ d * K)) +
      (2 * Real.sqrt (64 ^ d * K) + H / slopeConst d *
        (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))))))
    (hkr : kr = Real.sqrt ((8 * 1 / (1 / 2)) ^ d * (2 * (L + 2)) ^ d) * (8 * 1 / (1 / 2)) ^ 2) :
    excess U (θ * R) u 0 ≤ (Cs + kr + 1) * θ ^ 2 * excess U R u 0 +
      (Cs + kr + 1) * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h) := by
  have hI0 := excess_nonneg U R u 0
  have hΘ0 := Real.rpow_nonneg hθ.le (-(d : ℝ) / 2)
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have he0 : 0 ≤ scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) :=
    scalarRms_nonneg _ _
  have hS0 : 0 ≤ θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
      (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h) := by
    have := mul_nonneg hR.le hh
    positivity
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    have := slopeConst_pos d
    positivity
  have hkr0 : 0 ≤ kr := by rw [hkr]; positivity
  have hθI : 0 ≤ θ ^ 2 * excess U R u 0 := by positivity
  by_cases hθ16 : θ ≤ 1 / 16
  · have hfl' := hfl (16 * θ) (by positivity) (by linarith)
    have hsc := small_case hch hH0 hUo hUb h0 hD hR hRρ hR1 hHR hb hθ hθ16 hg hg00 hg0 hh hgM
      hu hw (Real.sqrt_nonneg _) hwu hCf hfl'
    rw [← hCs] at hsc
    have e1 : Cs * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h) =
        Cs * (θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h)) := by ring
    have e2 : (Cs + kr + 1) * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h) =
        (Cs + kr + 1) * (θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ) *
        (scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) + R * h)) := by ring
    rw [e1] at hsc
    rw [e2]
    have := mul_le_mul_of_nonneg_right (by linarith : Cs ≤ Cs + kr + 1) hS0
    have := mul_le_mul_of_nonneg_right (by linarith : Cs ≤ Cs + kr + 1) hθI
    nlinarith
  · have hreg := regime3 hL hcork (R₁ := R / 2) (by positivity) hRδ le_rfl hθ hθ8
      (by have := not_le.mp hθ16; nlinarith) (g := g) hu
    rw [hg00, show 8 * R / (R / 2) = 8 * 1 / (1 / 2) by field_simp, ← hkr] at hreg
    have := mul_le_mul_of_nonneg_right (by linarith : kr ≤ Cs + kr + 1) hθI
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Cs + kr + 1) hS0
    nlinarith

end Chart

/-- The end of the proof of `upToFlat` at one radius, from Step 3 (`hW`) and Step 4 (`hfl`). -/
theorem upToFlat_tail {U : Set (Vec d)} {γ : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
    {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε)
    (hH0 : 0 ≤ H) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    (hD : fderiv ℝ ψ 0 = 0) {δU L : ℝ} {ν : Vec d} (hL : 0 ≤ L)
    (hcork : ∀ ρ : ℝ, 0 < ρ → ρ ≤ δU → ball ((ρ / 2) • ν) (ρ / (2 * (L + 2))) ⊆ ball 0 ρ ∩ U)
    {A : Mat d} {R θ h K Cf Cs kr : ℝ} (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hR1 : R ≤ 1)
    (hHR : H * R ^ (γ : ℝ) ≤ 1) (hb : H / slopeConst d * R ^ (γ : ℝ) ≤ 1 / 2)
    (hRδ : R / 2 ≤ δU) (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (hg00 : g 0 = 0) (hg0 : gradient g 0 = 0) (hh : 0 ≤ h)
    (hHs' : holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) = ENNReal.ofReal h)
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ))
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G) (hK0 : 0 ≤ K)
    (hCf : 0 ≤ Cf)
    (hCs : Cs = 4 ^ d * (1024 * Cf * 8 ^ d + 512 * Cf * (2 * (H / slopeConst d) *
      (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))) + Real.sqrt (64 ^ d * K)) +
      (2 * Real.sqrt (64 ^ d * K) + H / slopeConst d *
        (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))))))
    (hkr : kr = Real.sqrt ((8 * 1 / (1 / 2)) ^ d * (2 * (L + 2)) ^ d) * (8 * 1 / (1 / 2)) ^ 2)
    (hW : ∃ (w : Vec d → ℝ) (Gw : Vec d → Vec d),
      H1 (ball 0 (R / 8) ∩ {y | 0 < y i}) w Gw ∧
      HasWeakDivergence (ball 0 (R / 8) ∩ {y | 0 < y i}) (fun y => (Q * A * Qᵀ).mulVec (Gw y))
        (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (R / 8)) {y | 0 < y i} w Gw ∧
      (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i}, (w y - u (chartUnflatten Q i ψ y)) ^ 2) ≤
        K * (R ^ (γ : ℝ)) ^ 2 * ((∫ x in ball 0 R ∩ U, (u x - g x) ^ 2) +
          volume.real (ball (0 : Vec d) R ∩ U) * R ^ 2 * h ^ 2))
    (hfl : ∀ (w : Vec d → ℝ) (Gw : Vec d → Vec d),
      H1 (ball 0 (R / 8) ∩ {y | 0 < y i}) w Gw →
      HasWeakDivergence (ball 0 (R / 8) ∩ {y | 0 < y i}) (fun y => (Q * A * Qᵀ).mulVec (Gw y))
        (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 (R / 8)) {y | 0 < y i} w Gw →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        ⨅ q : Vec d, scalarRms volume (ball 0 (t * (R / 8)) ∩ {y | 0 < y i})
            (fun y => w y - dot q y) ≤
          Cf * t ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 (R / 8) ∩ {y | 0 < y i}) (fun y => w y - dot q y)) :
    ENNReal.ofReal (⨅ q : Vec d,
        scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (0 + dot q x))) ≤
      ENNReal.ofReal ((Cs + kr + 1) * θ ^ 2 * ⨅ q : Vec d,
        scalarRms volume (ball 0 R ∩ U) (fun x => u x - (0 + dot q x))) +
      ENNReal.ofReal ((Cs + kr + 1) * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
        (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
          ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g)) := by
  obtain ⟨w, Gw, hw, hwdiv, hv, hint⟩ := hW
  have hwu := rms_of_step3 hch hH0 hUo h0 hD hR hRρ hHR
    (f := fun y => w y - u (chartUnflatten Q i ψ y)) hK0 hh hint
  have hreal := bound_real hch hH0 hUo hUb h0 hD hL hcork hR hRρ hR1 hHR hb hRδ hθ hθ8 hg hg00
    hg0 hh hgM hu.1 hw.1 hwu hCf (fun t ht ht1 => hfl w Gw hw hwdiv hv t ht ht1) hCs hkr
  have hI0 := excess_nonneg U R u 0
  have he0 : 0 ≤ scalarRms volume (ball (0 : Vec d) R ∩ U) (fun x => u x - g x) :=
    scalarRms_nonneg _ _
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    have := slopeConst_pos d
    positivity
  have hkr0 : 0 ≤ kr := by rw [hkr]; positivity
  unfold excess at hreal hI0
  exact ennreal_of_real hHs' hreal (by positivity) hθ hR.le hI0 he0 hh

theorem radius_bounds {R R₀ ρ r ρ₀ δU : ℝ} (hRR₀ : R ≤ R₀)
    (hR₀ : R₀ = min (min (ρ / 2) 1) (min r (min (4 * ρ₀ / 3) (2 * δU)))) :
    2 * R ≤ ρ ∧ R ≤ 1 ∧ R ≤ r ∧ 3 * R / 4 ≤ ρ₀ ∧ R / 2 ≤ δU := by
  subst hR₀
  have h1 := hRR₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hRR₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hRR₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hRR₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 := hRR₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨by linarith, h2, h3, by linarith, by linarith⟩

theorem params_of_eta {D Λ H Rγ κ η : ℝ} (hD : 0 < D) (hΛ : 0 < Λ) (hκ : 0 < κ)
    (hx0 : 0 ≤ H * Rγ) (hx : H * Rγ ≤ η) (hη1 : η ≤ 1) (hηκ : η ≤ κ / 2)
    (hηd : η ≤ 1 / (4 * D ^ 4 * Λ * (1 + D))) :
    H * Rγ ≤ 1 ∧ H / κ * Rγ ≤ 1 / 2 ∧
      D * (2 * D ^ 2 * Λ * (1 + D * (H * Rγ)) * (D * (H * Rγ))) ≤ 1 / 2 := by
  refine ⟨hx.trans hη1, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hκ]; linarith
  · set x := H * Rγ
    have hP : 0 < 4 * D ^ 4 * Λ * (1 + D) := by positivity
    have hxd : x * (4 * D ^ 4 * Λ * (1 + D)) ≤ 1 := by
      rw [le_div_iff₀ hP] at hηd
      linarith [mul_le_mul_of_nonneg_right hx hP.le]
    have hdx : D * x ≤ D := by nlinarith [hx.trans hη1]
    calc D * (2 * D ^ 2 * Λ * (1 + D * x) * (D * x)) = 2 * D ^ 4 * Λ * x * (1 + D * x) := by
          ring
      _ ≤ 2 * D ^ 4 * Λ * x * (1 + D) := by gcongr
      _ = x * (4 * D ^ 4 * Λ * (1 + D)) / 2 := by ring
      _ ≤ 1 / 2 := by linarith

theorem gradient_bound {U : Set (Vec d)} {γ : ℝ≥0} (hγ0 : (0 : ℝ) < γ)
    (h0 : (0 : Vec d) ∈ frontier U) {R h : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : gradient g 0 = 0) (hh : 0 ≤ h)
    (hHs : holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) ≤ ENNReal.ofReal h) :
    ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ) := by
  have h0cl : (0 : Vec d) ∈ closure (ball (0 : Vec d) R ∩ U) :=
    (isOpen_ball_vitali 0 R).inter_closure ⟨by
      show euclideanNorm ((0 : Vec d) - 0) < R
      simpa [euclideanNorm, euclideanSq, dot] using hR, frontier_subset_closure h0⟩
  intro x hx'
  have h1 := norm_gradient_sub_le_of_holder hg hγ0 hh hHs hx' h0cl
  rw [hg0, sub_zero, sub_zero] at h1
  have hxR : euclideanNorm x < R := by
    have : euclideanNorm (x - 0) < R := hx'.1
    rwa [sub_zero] at this
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (euclideanNorm_nonneg _) hxR.le γ.2) hh)

/-- **(3.119) below the chart scale** for `g(0) = 0`, `∇g(0) = 0` (Steps 1-4 of the proof of
Lemma 3.29, with Step 4 from `flat_decay`). The scales `θ ∈ (1/16, 1/8]` are covered by
`regime3` (the excess at `θR` is at most a constant times the excess at `R`). Uniform form: `R₀`
and `C` are chosen from the chart numbers `(L, H, r, δ)` at `0` before `U` (the chart with
`∇ψ(0) = 0` of `exists_normalChart_uniform`, `K` of `step3_uniform`, the star-shaped radius of
`exists_starShaped_ball_inter_uniform`, the Lipschitz chart `(L, δ)`). -/
theorem upToFlat_uniform (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {γ : ℝ≥0} (hγ0 : 0 < γ)
    {L Hc rc δU : ℝ} (hL : 0 ≤ L) (hHc : 0 ≤ Hc) (hrc : 0 < rc) (hδU : 0 < δU) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U → BoundaryChartDataAt U γ L Hc rc δU → UpToFlat d Λ γ U R₀ C := by
  obtain ⟨H, ρ, ε, hH0, hρ, -, hnormal⟩ := exists_normalChart_uniform d hγ0 hL hHc hrc
  obtain ⟨K, hK0, hS3⟩ := step3_uniform (γ := γ) (ε := ε) hd hΛ hH0
  obtain ⟨Cf, hCf0, hflat⟩ := flat_decay hd hΛ
  obtain ⟨ρ₀, hρ₀, hstar⟩ := exists_starShaped_ball_inter_uniform d hγ0 (L := L) hHc hrc
  have hκ := slopeConst_pos d
  have hγ0' : (0 : ℝ) < γ := by exact_mod_cast hγ0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (min (slopeConst d / 2) (1 / (4 * d ^ 4 * Λ * (1 + d)))) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hηκ : η ≤ slopeConst d / 2 := hη ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hηd : η ≤ 1 / (4 * d ^ 4 * Λ * (1 + d)) :=
    hη ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (η / (H + 1)) ^ ((γ : ℝ)⁻¹) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos (by positivity) _
  have hrη : ∀ R : ℝ, 0 ≤ R → R ≤ r → H * R ^ (γ : ℝ) ≤ η := by
    intro R hR0 hRr
    have h1 : R ^ (γ : ℝ) ≤ r ^ (γ : ℝ) := Real.rpow_le_rpow hR0 hRr γ.2
    have h2 : r ^ (γ : ℝ) = η / (H + 1) := by
      rw [hr]; exact Real.rpow_inv_rpow (by positivity) hγ0'.ne'
    rw [h2] at h1
    calc H * R ^ (γ : ℝ) ≤ H * (η / (H + 1)) := mul_le_mul_of_nonneg_left h1 hH0
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = min (min (ρ / 2) 1) (min r (min (4 * ρ₀ / 3) (2 * δU))) :=
    ⟨_, rfl⟩
  have hR₀0 : 0 < R₀ := by
    rw [hR₀]
    exact lt_min (lt_min (by positivity) one_pos)
      (lt_min hr0 (lt_min (by positivity) (by positivity)))
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ,
      Cs = 4 ^ d * (1024 * Cf * 8 ^ d + 512 * Cf * (2 * (H / slopeConst d) *
      (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))) + Real.sqrt (64 ^ d * K)) +
      (2 * Real.sqrt (64 ^ d * K) + H / slopeConst d *
        (8 ^ d + Real.sqrt (2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2))))) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  obtain ⟨kr, hkr⟩ : ∃ kr : ℝ, kr = Real.sqrt ((8 * 1 / (1 / 2)) ^ d * (2 * (L + 2)) ^ d) *
      (8 * 1 / (1 / 2)) ^ 2 := ⟨_, rfl⟩
  have hkr0 : 0 ≤ kr := by rw [hkr]; positivity
  refine ⟨R₀, Cs + kr + 1, hR₀0, by positivity, fun U hUo hUb h0 ⟨hC1, hLip⟩ => ?_⟩
  obtain ⟨Q, i, ψ, hch, hD⟩ := hnormal U hUo h0 hC1
  obtain ⟨ν, -, hcork, -⟩ := exists_chart_at_zero_of_lipschitzChartAt hUo h0 hL hδU hLip
  intro A hAs hA R hR hRR₀ g hg hg00 hg0 u G hu hdiv hbc θ hθ hθ8
  obtain ⟨hRρ, hR1, hRr, hRρ₀, hRδ⟩ := radius_bounds hRR₀ hR₀
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  obtain ⟨hHR, hb, hδR⟩ := params_of_eta hd0 hΛ0 hκ (mul_nonneg hH0 hRγ0) (hrη R hR.le hRr)
    hη1 hηκ hηd
  rw [hg00]
  by_cases hHs : holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) = ⊤
  · rw [hHs, ENNReal.mul_top (ENNReal.ofReal_pos.2 hR).ne', add_top,
      ENNReal.mul_top, add_top]
    · exact le_top
    · refine (ENNReal.ofReal_pos.2 ?_).ne'
      have := Real.rpow_pos_of_pos hθ (-(d : ℝ) / 2)
      have := Real.rpow_pos_of_pos hR (γ : ℝ)
      positivity
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ,
    h = (holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g)).toReal := ⟨_, rfl⟩
  have hHs' : holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) = ENNReal.ofReal h := by
    rw [hhdef]; exact (ENNReal.ofReal_toReal hHs).symm
  have hh : 0 ≤ h := hhdef ▸ ENNReal.toReal_nonneg
  have hgM := gradient_bound hγ0' h0 hR hg hg0 hh hHs'.le
  obtain ⟨p, hp, hpstar⟩ := hstar U hUo h0 hC1 (3 * R / 4) (by positivity) hRρ₀
  obtain ⟨hAbs, hAbB⟩ := homogenizedMatrixBounds_conj hch hAs hA
  exact upToFlat_tail hch hH0 hUo hUb h0 hD hL hcork hR hRρ hR1 hHR hb hRδ hθ hθ8 hg hg00 hg0 hh
    hHs' hgM hu hK0 hCf0 hCs hkr
    (hS3 hUo hUb h0 hch hD A hAs hA R hR hRρ hR1 hHR hδR p hp hpstar g hg hg00 hg0 h hh hgM u G hu
      hdiv hbc)
    (hflat (Q * A * Qᵀ) hAbs hAbB i (R / 8) (by positivity))

/-- **(3.119) below the chart scale** for `g(0) = 0`, `∇g(0) = 0` (`upToFlat_uniform` with the chart
numbers of `U` at `0`). -/
theorem upToFlat (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {γ : ℝ≥0} (hγ0 : 0 < γ) {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U)
    (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ UpToFlat d Λ γ U R₀ C := by
  obtain ⟨L, H, r, δ, hL, hH, hr, hδ, hch⟩ := exists_boundaryChartDataAt_zero hU h0
  obtain ⟨R₀, C, hR₀, hC, h⟩ := upToFlat_uniform hd hΛ hγ0 hL hH hr hδ
  exact ⟨R₀, C, hR₀, hC, h U hU.1 hUb h0 hch⟩

/-- **Lemma 3.29** (pp. 109–111). -/
theorem lemma_3_29 : lemma_3_29_statement := by
  intro d Λ γ U hd hΛ hγ0 _hγ1 hU hUb h0
  obtain ⟨R₀, C₀, hR₀, hC₀, h⟩ := upToFlat hd hΛ hγ0 hU hUb h0
  exact lemma_3_29_of_upTo hd hγ0 hU hUb h0 hR₀ hC₀ (upTo_of_upToFlat h)

end Lemma329

end QSH
