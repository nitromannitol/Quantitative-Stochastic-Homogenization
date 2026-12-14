import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338StepFour

/-!
# Theorem 3.38, (3.47) on `H_e` above a random scale (plan row H11b)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), the implication (3.47) (AKM 6157-6517) on the half balls `E_r = B_r ∩ H_e`,
above a random scale: `(i)_k` and `(ii)_{k+1}` on half balls give `(i)_{k+1}` on half balls
(`statementI_succ_halfSpace`, the analogue of `statementI_succ`, step by step).

As the model: `δ = 2/(2m+1) ⩽ δ₀` with `δ₀` of (3.50) on half balls
(`HalfSpace347.H50_halfSpace`), `θ` and `C` of (3.50) at index `k + 1` (flatness degree
`k + 2`), the constant of (3.27) on half balls
(`scalarRms_homogeneousComponents_halfBall (k + 1 + 1)`), the random scale `X` the
maximum of the scales of the inputs, and the deterministic Step 4 for each field
(`implication_347_halfSpace`, which carries the filled gap G9). The half-space substitution
adds one input: `lemma_3_31_half_space`, whose per-field conclusion `HalfSpaceApprox` the
trace of the Step 4 polynomial needs; its scale enters the maximum.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace338 HalfSpace346 HalfSpace347 HalfSpace350

variable {n : ℕ}

/-- **(3.47) on half balls above a random scale, for every `k`** (the analogue of
`statementI_succ`): `(i)_k` and `(ii)_{k+1}` on half balls give `(i)_{k+1}` on half balls,
through `H50_halfSpace`, `lemma_3_31_half_space`, (3.27) on half balls and the deterministic
`implication_347_halfSpace` (with its filled gap G9). -/
theorem statementI_succ_halfSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < (n + 1 : ℕ)) {k : ℕ} (hI : HalfStatementI (n + 1) Λ s k)
    (hII : HalfStatementII (n + 1) Λ s (k + 1)) : HalfStatementI (n + 1) Λ s (k + 1) := by
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi1⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii2⟩ := hII
  obtain ⟨δ₀, hδ₀0, -, h50all⟩ := H50_halfSpace hd hΛ hs hsd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈1 / δ₀⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hm' : 1 / δ₀ ≤ m := by rw [hm]; exact Nat.le_ceil _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 / (2 * m + 1) := ⟨_, rfl⟩
  have h2m : (0 : ℝ) < 2 * m + 1 := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδ, div_le_iff₀ h2m]
    rw [div_le_iff₀ hδ₀0] at hm'
    nlinarith
  have hδ1 : δ < 1 := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [hδ, div_lt_one h2m]
    linarith
  obtain ⟨θ, C5, CX5, hCX5, hθC, h50⟩ := h50all δ hδ0 hδδ₀
  obtain ⟨hθ0, hθ1, hC50⟩ := hθC (k + 1)
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_halfBall (n := n) (k + 1 + 1)
  obtain ⟨α, hα, h331⟩ := lemma_3_31_half_space (n + 1) Λ hd hΛ
  obtain ⟨C31, hC31, h331s⟩ := h331 s hs hsd
  have hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s) := mul_pos hα (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, (min_le_left _ _).trans hδ₁2, C₂ * C27 + C₁ * (1 + C27),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX5) C31,
    by positivity, by positivity, fun e he P hP => ?_⟩
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  obtain ⟨X₁, hX₁os, hX₁1, hX₁ae⟩ := hi1 e he P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := hii2 e he P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h50 e he P hP
  obtain ⟨X₃, hX₃os, hX₃1, hX₃ae⟩ := h331s e he P hP
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (X₅ a)) (X₃ a),
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) hX₅os) hX₃os,
    fun a => le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (hX₁1 a))), ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₅ae, hX₃ae] with a ha1 ha2 ha5 ha3
  intro u hu
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (max (X₁ a) (X₂ a)) (X₅ a)) (X₃ a) := ⟨_, rfl⟩
  have hX₁r : X₁ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₅r : X₅ a ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_left (le_max_right _ _)
  obtain ⟨p, hp, hpb⟩ := implication_347_halfSpace (k := k + 1) hd hΛ.le hbd he hβ ha3
    (by omega) hθ0 (by linarith) hC50 hδ0 hδ1 (hX₅1 a) hX₅r
    (fun Q hQ v hv r hr => ha5 (k + 1) (by omega) Q hQ v hv r hr) hC27
    (fun Q hQ r hr => (h27 e he Q hQ r hr).2) hC₁ hC₂ hδ₂0
    (fun q hq => by
      obtain ⟨φ, hφ, htr, hb⟩ := ha2 q hq
      exact ⟨φ, hφ, htr, fun R hR => hb R (hX₂r.trans hR)⟩)
    (fun w hw => by
      obtain ⟨p', hp', hb⟩ := ha1 w hw
      exact ⟨p', hp', fun R hR => hb R (hX₁r.trans hR)⟩)
    hu
  refine ⟨p, hp, fun R hR => hpb R ?_⟩
  rw [hr₀def]
  exact hR

end HalfSpace358

end QSH
