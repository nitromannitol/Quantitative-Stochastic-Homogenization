import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication348

/-!
# The implication (3.48) on half balls above a random scale (plan row H12b)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, AKM 7962-7966: the proof "follows
closely that of Theorem 3.8"), the step (3.48) of the proof of Theorem 3.8 (AKM 6518-6623), on the
half balls `E_r = B_r ∩ H_e`, for zero data, above a random scale, as `implication_348_random`
(Ch03/Sec03/Equation350.lean): (3.146)⁰ above the random scale of Lemma 3.31
(`HalfSpaceFlat0.H50_zeroTrace_halfSpace`, the analogue of `equation_3_50`), `(i)_k` and `(ii)_k`
on half balls (`HalfSpace346.HalfStatementI`, `HalfSpace346.HalfStatementII`), and the
deterministic implication `implication_348_halfSpace` give `HalfSpace346.HalfStatementIIIPrime`.
The conversions:
* `δ ⩽ min(δ_I, δ_II, δ₀)`, and above the scale `1` the bounds of `(i)_k`, `(ii)_k` with the
  exponents `δ_I`, `δ_II` give them with `δ` (as in `statementII_succ_halfSpace`);
* `(ii)_k` is used for `p ∈ Ā_k⁰ ⊆ Ā_k ⊆ Ā_k(H_e)`, its trace clause with `q = p`;
* the book's `r₀ = H ∨ X_s`: the random scale is `max(X_I, X_II, X₅₀, H)`, with `H` deterministic
  for the smallness conditions of `implication_348_halfSpace`, and `OsBound` of the maximum
  (`osBound_max`, `osBound_of_le_const`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

namespace HalfSpace348

open HalfSpace346 HalfSpaceFlat0

/-- A deterministic scale above which three smallness conditions `Kᵢ r^{−δ} ⩽ εᵢ` hold
(`exists_scale_rpow_le` three times). -/
private theorem exists_scale_rpow_le_three (K₁ K₂ K₃ : ℝ) {ε₁ ε₂ ε₃ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hδ : 0 < δ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ r : ℝ, H ≤ r →
      K₁ * r ^ (-δ) ≤ ε₁ ∧ K₂ * r ^ (-δ) ≤ ε₂ ∧ K₃ * r ^ (-δ) ≤ ε₃ := by
  obtain ⟨H₁, hH₁, h₁⟩ := exists_scale_rpow_le K₁ hε₁ hδ
  obtain ⟨H₂, -, h₂⟩ := exists_scale_rpow_le K₂ hε₂ hδ
  obtain ⟨H₃, -, h₃⟩ := exists_scale_rpow_le K₃ hε₃ hδ
  refine ⟨max (max H₁ H₂) H₃, hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun r hr => ⟨h₁ r ?_, h₂ r ?_, h₃ r ?_⟩⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  · exact (le_max_right _ _).trans hr

/-- **The implication (3.48) on half balls above a random scale, for zero data** (plan row H12b,
as `implication_348_random`): `(i)_k` and `(ii)_k` on half balls give `(iii')_k` on half balls,
`HalfStatementIIIPrime`. The proof is the model's: (3.146)⁰ above the random scale
(`H50_zeroTrace_halfSpace`, the role of `equation_3_50`) and the deterministic implication
`implication_348_halfSpace` at the scale `r₀ = max(X_I, X_II, X₅₀, H)` (the book's
`r₀ = H ∨ X_s`), with `δ ⩽ min(δ_I, δ_II, δ₀)`; `(ii)_k` is used for `p ∈ Ā_k⁰`, which lies in
`Ā_k(H_e)`, with its trace clause at `q = p` (so the solution has zero trace).

Filled gap (G9d; lc-chk2 qa-358r: ACCEPT): Theorem 3.38 is left as Exercise 3.39 ('follows closely
that of Theorem 3.8', AKM 7962-7966); on H_e the iteration of the proof of (3.48) (AKM 6545-6583) is
run with the flatness of (3.146) taken over the zero-trace polynomials
Ā_k⁰ = {p ∈ Ā_k : p = 0 on ∂H_e}, for zero boundary data. The printed proof of Lemma 3.35
(AKM 7848-7880) gives a zero-trace approximant when g = 0 (q = 0, and the Taylor polynomial of v_r
vanishes on ∂H_e), and (ii)_k preserves the trace, so every correction has zero trace. With the
infimum over all of Ā_k, the corrections carry nonzero polynomial traces whose data terms in
(3.146) do not decay at the rate θ^{(k+1−δ/2)(n−j)} for k ⩾ 1. -/
theorem halfStatementIIIPrime_of_halfStatements {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ)
    {s : ℝ} (hs : 0 < s) (hsd : s < d) {k : ℕ} (hI : HalfStatementI d Λ s k)
    (hII : HalfStatementII d Λ s k) : HalfStatementIIIPrime d Λ s k := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi1⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii1⟩ := hII
  obtain ⟨δ₀, hδ₀0, -, h50δ⟩ := H50_zeroTrace_halfSpace hd hΛ hs hsd
  refine ⟨min (min δ₁ δ₂) δ₀, lt_min (lt_min hδ₁0 hδ₂0) hδ₀0,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ₁2), fun δ hδ0 hδm => ?_⟩
  have hδ1 : δ ≤ δ₁ := hδm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ δ₂ := hδm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδh : δ ≤ 1 / 2 := hδ1.trans hδ₁2
  obtain ⟨θ, C50, CX50, hCX50, hθC, h50⟩ := h50δ δ hδ0 (hδm.trans (min_le_right _ _))
  obtain ⟨Cg, hCg, h348⟩ := implication_348_halfSpace hd hΛ.le k
  obtain ⟨hθ0, hθ2, hC50⟩ := hθC k
  have hθγ : θ k ^ (1 - δ / 2) < 1 := Real.rpow_lt_one hθ0.le (by linarith) (by linarith)
  have hτ : 0 < θ k ^ ((k : ℝ) + 1 - δ / 2) := Real.rpow_pos_of_pos hθ0 _
  obtain ⟨H, hH1, hHs⟩ := exists_scale_rpow_le_three (C50 k)
    (C₂ * ((1 / θ k) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1)) C₁ (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hτ)
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hτ) (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  refine ⟨((1 / θ k) ^ (((n + 1 : ℕ) : ℝ) / 2) +
      Cg * ((1 / θ k) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ k ^ (1 - δ / 2))) *
      θ k ^ (-((k : ℝ) + 1 - δ / 2)),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX50)
      (H / Real.log 2 ^ s⁻¹), ?_, by positivity, fun e he P hP => ?_⟩
  · have h1 : 0 ≤ Cg * ((1 / θ k) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ k ^ (1 - δ / 2)) :=
      div_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (1 / θ k) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
    exact mul_nonneg (add_nonneg h2 h1) (Real.rpow_nonneg hθ0.le _)
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁os, -, hX₁ae⟩ := hi1 e he P hP
  obtain ⟨X₂, hX₂os, -, hX₂ae⟩ := hii1 e he P hP
  obtain ⟨X₅, hX₅os, -, hX₅ae⟩ := h50 e he P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (X₅ a)) H,
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) hX₅os) hHos,
    fun a => le_max_of_le_right hH1, ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₅ae] with a ha1 ha2 ha5
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (max (X₁ a) (X₂ a)) (X₅ a)) H := ⟨_, rfl⟩
  rw [← hr₀def]
  have hX₁r : X₁ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₅r : X₅ a ≤ r₀ := by rw [hr₀def]; exact le_max_of_le_left (le_max_right _ _)
  have hHr : H ≤ r₀ := by rw [hr₀def]; exact le_max_right _ _
  have hr₀1 : 1 ≤ r₀ := hH1.trans hHr
  obtain ⟨hs50, hs2, hs1⟩ := hHs r₀ hHr
  intro R hR w hw
  refine h348 a (homogenizedMatrix P) hbd e he r₀ (θ k) δ (C50 k) C₁ C₂ (by linarith) hθ0
    (by linarith) hδ0 (by linarith) hC₁ hC₂ ?_ ?_ ?_ hs50 (by convert hs2 using 1; ring) hs1
    R hR w hw
  · -- (3.146)⁰ above `r₀`
    rintro r hr v ⟨G, hG1, hGdiv, hGvan⟩
    have hv : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) v G := by
      simpa [HalfSpace338.gradient_const_eq_zero] using hGvan
    exact ha5 k r (hX₅r.trans hr) v G hG1 hGdiv hv
  · -- `(i)_k` with the exponent `δ`
    intro φ hφ
    obtain ⟨p, hp, hb⟩ := ha1 φ hφ
    refine ⟨p, hp, fun t ht => (hb t (hX₁r.trans ht)).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₁) (scalarRms_nonneg _ _)
    exact Real.rpow_le_rpow_of_exponent_le (hr₀1.trans ht) (by linarith)
  · -- `(ii)_k` for `p ∈ Ā_k⁰ ⊆ Ā_k(H_e)`, its trace clause with `q = p`
    intro p hp
    have hpA : p ∈ harmonicPolys (homogenizedMatrix P) k := hp.1
    obtain ⟨φ, hφ, hφtr, hb⟩ :=
      ha2 p (HalfSpace338.mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hpA)
    refine ⟨φ, hφ, hφtr p hpA EventuallyEq.rfl, fun t ht => (hb t (hX₂r.trans ht)).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₂) (scalarRms_nonneg _ _)
    exact Real.rpow_le_rpow_of_exponent_le (hr₀1.trans ht) (by linarith)

end HalfSpace348

end QSH
