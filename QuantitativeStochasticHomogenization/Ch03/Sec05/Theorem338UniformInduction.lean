import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338UniformScale
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication349
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338StatementISucc
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication348Random
import QuantitativeStochasticHomogenization.Ch03.Sec05.Equation352HalfSpace

/-!
# Theorem 3.38 with one exponent and one random scale for every `k`

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (p. 117: it "follows closely that of
Theorem 3.8"), the induction of the proof of Theorem 3.8 with one exponent and one random scale
(pp. 83–84, model `theorem_3_8_uniform`, Ch03/Sec03/Theorem38UniformScale.lean)
on the half balls `E_r = B_r ∩ H_e`: `theorem_3_38_uniform`.

The random scale is the maximum of the scales of the inputs, none of which depends on `k`:
`statementI_zero` and `statementIIIPrime_zero` (the base case), `lemma_3_31_half_space`
(`HalfSpaceApprox`), `H50_halfSpace` (with the exponent `δ' = 2/(2m+1)` of (3.47)),
`H50_zeroTrace_halfSpace` ((3.146)⁰) and `equation_3_52_halfSpace` ((3.52)). The exponent is
`δ = γ₅₂ ∧ δ₀⁰ ∧ δ₁` (`δ₁ ⩽ ½` the threshold of the base `(iii')₀`). Above
`r₀ = X ∨ H(k)` the key induction (3.43) runs the deterministic forms `ii_succ_at_halfSpace`
((3.46)), `implication_347_halfSpace` ((3.47)), `implication_348_halfSpace` ((3.48), zero data)
and `implication_349_halfSpace` ((3.49) with the data term, filled gap G9e), with the thresholds
`H(k)` and the constants chosen before the law; below `H(k)` the constants are enlarged
(`enlarge_poly_halfSpace`, `enlarge_iii_halfSpace`).

Departure from the printed proof (erratum E-T38c-enlarge, extended to Theorem 3.38): the printed prefactor
H^{d/2} (p. 83) is too small because the right-hand sides change scale too; the factors
are H^{d/2+k} ((i), (ii)) and H^{d/2+k+1} ((iii)). The constants are `C(s, k, d, Λ)` through
`H` (p. 83).
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace338 HalfSpace346 HalfSpace347 HalfSpace348 HalfSpace349 HalfSpace350
  HalfSpace352 HalfSpaceFlat0

variable {n : ℕ} {Λ : ℝ}

/-- The conclusions of the random inputs for one coefficient field above `X`: the bounds of the
homogenized matrix, the base case, (3.146) at `m = k + 1` (`H50_halfSpace`), (3.146)⁰
(`H50_zeroTrace_halfSpace`), (3.52) with the exponent `δ`, and `HalfSpaceApprox` below `X`. -/
private def GoodHalf (P : Measure (CoefficientField (n + 1) Λ)) (e : Vec (n + 1))
    (a : CoefficientField (n + 1) Λ) (X δ δ' α s C31 C₀ : ℝ) (θ5 C5 θ0 C50 C52 : ℕ → ℝ) :
    Prop :=
  HomogenizedMatrixBounds (homogenizedMatrix P) Λ ∧
  (SIh a (homogenizedMatrix P) e 0 X C₀ δ ∧ SIIh a (homogenizedMatrix P) e 0 X C₀ δ ∧
    SIIIph a e 0 X C₀ δ) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k →
    ∀ v : Vec (n + 1) → ℝ, (∀ R : ℝ, 0 < R →
      ∃ G : Vec (n + 1) → Vec (n + 1), H1 (ball 0 R ∩ halfSpace e) v G ∧
        HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => v x - eval x Q)
          (fun x => G x - gradient (fun y => eval y Q) x)) →
    ∀ r : ℝ, X ≤ r →
      familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) v
          (θ5 k * r) ≤
        1 / 4 * θ5 k ^ (((k + 1 : ℕ) : ℝ) + 1 - δ' / 2) *
          familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) v r +
        C5 k * r ^ (-δ') * scalarRms volume (ball 0 r ∩ halfSpace e) v +
        C5 k * polyDataConst Q * r ^ ((k : ℝ) - δ')) ∧
  (∀ (m : ℕ) (r : ℝ), X ≤ r → ∀ v, IsSolutionHalfBall a e r (fun _ => 0) v →
    zeroTraceFlatness (homogenizedMatrix P) e m v (θ0 m * r) ≤
      1 / 4 * θ0 m ^ ((m : ℝ) + 1 - δ / 2) * zeroTraceFlatness (homogenizedMatrix P) e m v r +
        C50 m * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) v) ∧
  (∀ (k : ℕ) (r : ℝ), X ≤ r → ∀ q ∈ harmonicPolys (homogenizedMatrix P) k,
    ∃ u, IsSolutionHalfBall a e r q u ∧
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ≤
        C52 k * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) q) ∧
  ∃ Xa : ℝ, Xa ≤ X ∧ HalfSpaceApprox P e α s C31 Xa a

/-- `u − p ∈ L²(E_t)` for `u ∈ A_k(H_e)` and `p ∈ Ā_k(H_e)`. -/
private theorem memLp_sub_halfBall {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)}
    {e : Vec (n + 1)} {k : ℕ} {u p : Vec (n + 1) → ℝ} (hu : u ∈ halfSpaceGrowthSpace a e k)
    (hp : p ∈ halfSpaceHarmonicSpace A e k) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x => u x - p x) 2 (volume.restrict (ball (0 : Vec (n + 1)) t ∩ halfSpace e)) := by
  obtain ⟨⟨Q, -, hQR⟩, -⟩ := hp
  obtain ⟨G, hG, -⟩ := hQR t ht
  exact (memLp_of_mem_halfSpaceGrowthSpace hu ht).sub hG.1

/-- **One step of the key induction (3.43) on half balls** (the successor case of the model's
`key`): `(i)_k`, `(ii)_k`, `(iii')_k` above `X ∨ H` give `(i)_{k+1}`, `(ii)_{k+1}`,
`(iii')_{k+1}` above `X ∨ H'`, by `ii_succ_at_halfSpace` ((3.46)), `implication_347_halfSpace`
((3.47), index `k + 1`) and `implication_348_halfSpace` ((3.48), zero data, index `k + 1`), with
`H'` and the constant chosen before the law. -/
private theorem key_succ_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) {δ δ' α s C31 C₀ : ℝ}
    {θ5 C5 θ0 C50 C52 : ℕ → ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hδ'0 : 0 < δ')
    (hδ'1 : δ' < 1) (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s))
    (h5 : ∀ k, 0 < θ5 k ∧ θ5 k < 1 / 2 ∧ 0 ≤ C5 k)
    (h0 : ∀ m, 0 < θ0 m ∧ θ0 m < 1 / 2 ∧ 0 ≤ C50 m) (hC52 : ∀ k, 0 ≤ C52 k) (k : ℕ)
    {H C : ℝ} (hH : 1 ≤ H) (hC : 0 ≤ C)
    (ih : ∀ (P : Measure (CoefficientField (n + 1) Λ)) (e : Vec (n + 1))
      (a : CoefficientField (n + 1) Λ) (X : ℝ), euclideanNorm e = 1 → 1 ≤ X →
      GoodHalf P e a X δ δ' α s C31 C₀ θ5 C5 θ0 C50 C52 →
      SIh a (homogenizedMatrix P) e k (max X H) C δ ∧
        SIIh a (homogenizedMatrix P) e k (max X H) C δ ∧ SIIIph a e k (max X H) C δ) :
    ∃ H' C' : ℝ, 1 ≤ H' ∧ 0 ≤ C' ∧ ∀ (P : Measure (CoefficientField (n + 1) Λ))
      (e : Vec (n + 1)) (a : CoefficientField (n + 1) Λ) (X : ℝ), euclideanNorm e = 1 → 1 ≤ X →
      GoodHalf P e a X δ δ' α s C31 C₀ θ5 C5 θ0 C50 C52 →
      SIh a (homogenizedMatrix P) e (k + 1) (max X H') C' δ ∧
        SIIh a (homogenizedMatrix P) e (k + 1) (max X H') C' δ ∧
        SIIIph a e (k + 1) (max X H') C' δ := by
  obtain ⟨Cii, hCii, hii⟩ := ii_succ_at_halfSpace hd hΛ k hδ0 hδ2 hC hC hC (hC52 (k + 1))
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_halfBall (n := n) (k + 1 + 1)
  obtain ⟨Cg, hCg, h348⟩ := implication_348_halfSpace hd hΛ (k + 1)
  obtain ⟨hθ50, hθ51, hC50⟩ := h5 (k + 1)
  obtain ⟨hθ0, hθ1, hC500⟩ := h0 (k + 1)
  have hτ : 0 < θ0 (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) := Real.rpow_pos_of_pos hθ0 _
  have hθγ : θ0 (k + 1) ^ (1 - δ / 2) < 1 :=
    Real.rpow_lt_one hθ0.le (by linarith) (by linarith)
  have hCI0 : 0 ≤ Cii * C27 + C * (1 + C27) := by positivity
  have hDk0 : 0 ≤ ((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) +
      Cg * ((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ0 (k + 1) ^ (1 - δ / 2))) *
      θ0 (k + 1) ^ (-(((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) := by
    have h1 : 0 ≤ Cg * ((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) /
        (1 - θ0 (k + 1) ^ (1 - δ / 2)) := div_nonneg (by positivity) (by linarith)
    exact mul_nonneg (add_nonneg (by positivity) h1) (Real.rpow_nonneg hθ0.le _)
  obtain ⟨H₁, hH₁, hS₁⟩ := exists_scale_rpow_le (max C (Cii * C27 + C * (1 + C27)))
    (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  obtain ⟨H₂, hH₂, hS₂⟩ := exists_scale_rpow_le (C50 (k + 1))
    (by positivity : 0 < 1 / 8 * θ0 (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) hδ0
  obtain ⟨H₃, hH₃, hS₃⟩ := exists_scale_rpow_le
    (Cii * ((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1))
    (by positivity : 0 < 1 / 2 * θ0 (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) hδ0
  refine ⟨max H (max H₁ (max H₂ H₃)), max (max Cii (Cii * C27 + C * (1 + C27)))
    (((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) +
      Cg * ((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ0 (k + 1) ^ (1 - δ / 2))) *
      θ0 (k + 1) ^ (-(((k + 1 : ℕ) : ℝ) + 1 - δ / 2))),
    le_max_of_le_left hH, le_max_of_le_right hDk0, fun P e a X he hX hg => ?_⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = max X (max H (max H₁ (max H₂ H₃))) := ⟨_, rfl⟩
  rw [← hr₀]
  have hXr : X ≤ r₀ := by rw [hr₀]; exact le_max_left _ _
  have hr₀1 : 1 ≤ r₀ := hX.trans hXr
  have hmr : max X H ≤ r₀ := by rw [hr₀]; exact max_le_max le_rfl (le_max_left _ _)
  have hH₁r : H₁ ≤ r₀ := by
    rw [hr₀]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hH₂r : H₂ ≤ r₀ := by
    rw [hr₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hH₃r : H₃ ≤ r₀ := by
    rw [hr₀]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  obtain ⟨hI, hII, hIII⟩ := ih P e a X he hX hg
  have hm0 : 0 ≤ max X H := by linarith [le_max_left X H]
  have hI' := sih_mono hI hm0 hmr le_rfl
  have hII' := siih_mono hII hm0 hmr le_rfl
  have hIII' := siiiph_mono hIII hm0 hmr le_rfl
  obtain ⟨hA, -, h50a, h50z, h52a, Xa, -, ha⟩ := hg
  have hrδ : 0 ≤ r₀ ^ (-δ) := Real.rpow_nonneg (by linarith) _
  have hsC : C * r₀ ^ (-δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hrδ).trans (hS₁ r₀ hH₁r)
  have hsCI : (Cii * C27 + C * (1 + C27)) * r₀ ^ (-δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hrδ).trans (hS₁ r₀ hH₁r)
  -- (3.46)
  have hII1 : SIIh a (homogenizedMatrix P) e (k + 1) r₀ Cii δ :=
    hii a _ hA e he r₀ hr₀1 hsC hI' hII' hIII'
      (fun r hr q hq => h52a (k + 1) r (hXr.trans hr) q hq)
  -- (3.47)
  have hI1 : SIh a (homogenizedMatrix P) e (k + 1) r₀ (Cii * C27 + C * (1 + C27)) δ := by
    intro u hu
    obtain ⟨p, hp, hpb⟩ := implication_347_halfSpace (k := k + 1) hd hΛ hA he hβ ha
      (by omega) hθ50 (by linarith) hC50 hδ'0 hδ'1 hX hXr
      (fun Q hQ v hv r hr => h50a (k + 1) (by omega) Q hQ v hv r hr) hC27
      (fun Q hQ r hr => (h27 e he Q hQ r hr).2) hC hCii hδ0 hII1 hI' hu
    refine ⟨p, hp, fun R hR => ?_⟩
    have h := hpb R hR
    rwa [min_self] at h
  -- (3.48), zero data
  have hIII1 : SIIIph a e (k + 1) r₀ (((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) +
      Cg * ((1 / θ0 (k + 1)) ^ (((n + 1 : ℕ) : ℝ) / 2) + 1) / (1 - θ0 (k + 1) ^ (1 - δ / 2))) *
      θ0 (k + 1) ^ (-(((k + 1 : ℕ) : ℝ) + 1 - δ / 2))) δ := by
    intro R hR w hw
    refine h348 a _ hA e he r₀ (θ0 (k + 1)) δ (C50 (k + 1)) _ Cii (by linarith) hθ0
      (by linarith) hδ0 (by linarith) hCI0 hCii
      (fun r hr v hv => h50z (k + 1) r (hXr.trans hr) v hv) hI1 (fun p hp => ?_)
      (hS₂ r₀ hH₂r) ((le_of_eq (by ring)).trans (hS₃ r₀ hH₃r)) hsCI R hR w hw
    obtain ⟨φ, hφ, hφtr, hb⟩ := hII1 p (mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hp.1)
    exact ⟨φ, hφ, hφtr p hp.1 EventuallyEq.rfl, hb⟩
  exact ⟨sih_mono hI1 (by linarith) le_rfl (le_max_of_le_left (le_max_right _ _)),
    siih_mono hII1 (by linarith) le_rfl (le_max_of_le_left (le_max_left _ _)),
    siiiph_mono hIII1 (by linarith) le_rfl (le_max_right _ _)⟩

/-- **The key induction (3.43) on half balls** (the model's `key`): for every `k` there are
`H(k) ⩾ 1` and `C(k)`, chosen before the law, with `(i)_k`, `(ii)_k` and `(iii')_k` above
`X ∨ H(k)` for every field with the conclusions `GoodHalf` of the random inputs above `X`. -/
private theorem key_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) {δ δ' α s C31 C₀ : ℝ}
    {θ5 C5 θ0 C50 C52 : ℕ → ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hδ'0 : 0 < δ')
    (hδ'1 : δ' < 1) (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s))
    (h5 : ∀ k, 0 < θ5 k ∧ θ5 k < 1 / 2 ∧ 0 ≤ C5 k)
    (h0 : ∀ m, 0 < θ0 m ∧ θ0 m < 1 / 2 ∧ 0 ≤ C50 m) (hC52 : ∀ k, 0 ≤ C52 k) (hC₀ : 0 ≤ C₀)
    (k : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ ∀ (P : Measure (CoefficientField (n + 1) Λ))
      (e : Vec (n + 1)) (a : CoefficientField (n + 1) Λ) (X : ℝ), euclideanNorm e = 1 → 1 ≤ X →
      GoodHalf P e a X δ δ' α s C31 C₀ θ5 C5 θ0 C50 C52 →
      SIh a (homogenizedMatrix P) e k (max X H) C δ ∧
        SIIh a (homogenizedMatrix P) e k (max X H) C δ ∧ SIIIph a e k (max X H) C δ := by
  induction k with
  | zero =>
    refine ⟨1, C₀, le_rfl, hC₀, fun P e a X _ hX hg => ?_⟩
    rw [max_eq_left hX]
    obtain ⟨-, h0, -⟩ := hg
    exact h0
  | succ k ih =>
    obtain ⟨H, C, hH, hC, ih⟩ := ih
    exact key_succ_halfSpace hd hΛ hδ0 hδ2 hδ'0 hδ'1 hβ h5 h0 hC52 k hH hC ih

/-- **(3.49) on half balls with the data term in the key induction** (the model's `key3`):
for every `k ⩾ 1` there are `H'(k) ⩾ 1` and `C(k)`, chosen before the law, with the frozen
`(iii)_k` (3.149) above `X ∨ H'(k)`, by `implication_349_halfSpace` (filled gap G9e) from the
key induction at `k` (`(ii)_k`) and at `k + 1` (`(i)_{k+1}`, `(ii)_{k+1}`, `(iii')_{k+1}` with
`η = k + 2 − δ/2 ⩾ k + 1`). -/
private theorem key3_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) {δ δ' α s C31 C₀ : ℝ}
    {θ5 C5 θ0 C50 C52 : ℕ → ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hδ'0 : 0 < δ')
    (hδ'1 : δ' < 1) (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s))
    (h5 : ∀ k, 0 < θ5 k ∧ θ5 k < 1 / 2 ∧ 0 ≤ C5 k)
    (h0 : ∀ m, 0 < θ0 m ∧ θ0 m < 1 / 2 ∧ 0 ≤ C50 m) (hC52 : ∀ k, 0 ≤ C52 k) (hC₀ : 0 ≤ C₀)
    (hC31 : 0 ≤ C31) (k : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ ∀ (P : Measure (CoefficientField (n + 1) Λ))
      (e : Vec (n + 1)) (a : CoefficientField (n + 1) Λ) (X : ℝ), euclideanNorm e = 1 → 1 ≤ X →
      GoodHalf P e a X δ δ' α s C31 C₀ θ5 C5 θ0 C50 C52 →
      1 ≤ k → SIIIh a e k (max X H) (fun _ => C) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, 0, le_rfl, le_rfl, fun _ _ _ _ _ _ _ h => absurd h (by norm_num)⟩
  obtain ⟨H₀, C₀', hH₀, hC₀', hk0⟩ :=
    key_halfSpace hd hΛ hδ0 hδ2 hδ'0 hδ'1 hβ h5 h0 hC52 hC₀ (C31 := C31) k
  obtain ⟨H₁, C₁', hH₁, hC₁', hk1⟩ :=
    key_halfSpace hd hΛ hδ0 hδ2 hδ'0 hδ'1 hβ h5 h0 hC52 hC₀ (C31 := C31) (k + 1)
  obtain ⟨K₀, K27, hK₀, hK27, h349⟩ := implication_349_halfSpace hd hΛ k hk
  obtain ⟨H₃, hH₃, h349'⟩ := h349 C31 α s hC31 hβ
  obtain ⟨H₅, -, hS₅⟩ := exists_scale_rpow_le (max C₀' C₁') (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  have hM : 0 ≤ max C₀' C₁' := le_max_of_le_left hC₀'
  refine ⟨max (max H₀ H₁) (max H₃ H₅), constant349 K₀ K27 (max C₀' C₁') (max C₀' C₁'),
    le_max_of_le_left (le_max_of_le_left hH₀), by unfold constant349; positivity,
    fun P e a X he hX hg _ => ?_⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = max X (max (max H₀ H₁) (max H₃ H₅)) := ⟨_, rfl⟩
  rw [← hr₀]
  have hXr : X ≤ r₀ := by rw [hr₀]; exact le_max_left _ _
  have hm0 : max X H₀ ≤ r₀ := by
    rw [hr₀]; exact max_le_max le_rfl (le_max_of_le_left (le_max_left _ _))
  have hm1 : max X H₁ ≤ r₀ := by
    rw [hr₀]; exact max_le_max le_rfl (le_max_of_le_left (le_max_right _ _))
  have hH₃r : H₃ ≤ r₀ := by
    rw [hr₀]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hH₅r : H₅ ≤ r₀ := by
    rw [hr₀]; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hX0 : 0 ≤ max X H₀ := by linarith [le_max_left X H₀]
  have hX1 : 0 ≤ max X H₁ := by linarith [le_max_left X H₁]
  obtain ⟨-, hII0, -⟩ := hk0 P e a X he hX hg
  obtain ⟨hI1, hII1, hIII1⟩ := hk1 P e a X he hX hg
  have hII0' := siih_mono hII0 hX0 hm0 (le_max_left C₀' C₁')
  have hI1' := sih_mono hI1 hX1 hm1 (le_max_right C₀' C₁')
  have hII1' := siih_mono hII1 hX1 hm1 (le_max_right C₀' C₁')
  have hIII1' := siiiph_mono hIII1 hX1 hm1 (le_max_right C₀' C₁')
  obtain ⟨hA, -, -, -, -, Xa, hXa, ha⟩ := hg
  intro γ hγ0 _ R hR g hgk u G hG hdiv hvan
  exact h349' P hA e he Xa a ha r₀ δ (max C₀' C₁') (max C₀' C₁') (max C₀' C₁')
    (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) (hXa.trans hXr) hH₃r hδ0 (by linarith) hM hM hM
    (by push_cast; linarith) (hS₅ r₀ hH₅r) hI1'
    (fun p hp => by
      obtain ⟨φ, hφ, hφtr, hb⟩ := hII0' p (mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hp)
      exact ⟨φ, hφ, hφtr p hp EventuallyEq.rfl, hb⟩)
    (fun p hp => by
      obtain ⟨φ, hφ, hφtr, hb⟩ := hII1' p (mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hp)
      exact ⟨φ, hφ, hφtr p hp EventuallyEq.rfl, hb⟩)
    hIII1' γ hγ0 R hR g hgk u G hG hdiv hvan

/-- The conclusions `GoodHalf` of the random inputs for one field above the maximum `Xs` of
their scales. -/
private theorem goodHalf_of_inputs (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField (n + 1) Λ)}
    (hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {a : CoefficientField (n + 1) Λ}
    {δ δ' α s C31 C₀ γ₅₂ XI X3 XA X5 X50 X2 Xs : ℝ} {θ5 C5 θ0 C50 C52 : ℕ → ℝ}
    (hC₀ : 0 ≤ C₀) (hC52 : ∀ k, 0 ≤ C52 k) (hδγ : δ ≤ γ₅₂) (hXs1 : 1 ≤ Xs)
    (hXIs : max XI X3 ≤ Xs) (hXAs : XA ≤ Xs) (hX5s : X5 ≤ Xs) (hX50s : X50 ≤ Xs)
    (hX2s : X2 ≤ Xs)
    (haI : ∀ u ∈ halfSpaceGrowthSpace a e 0,
      ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e 0,
        ∀ δ C : ℝ, 0 ≤ C → ∀ R : ℝ, XI ≤ R →
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
            C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p)
    (ha3 : ∀ R : ℝ, X3 ≤ R → ∀ (c : ℝ) (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      H1 (ball 0 R ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - c) G →
      ∀ r : ℝ, X3 ≤ r → r ≤ R →
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - c) ≤
          C₀ * (r / R) ^ (1 - δ / 2) *
            scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c))
    (haA : HalfSpaceApprox P e α s C31 XA a)
    (ha5 : ∀ k : ℕ, 1 ≤ k → ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k →
      ∀ v : Vec (n + 1) → ℝ, (∀ R : ℝ, 0 < R →
        ∃ G : Vec (n + 1) → Vec (n + 1), H1 (ball 0 R ∩ halfSpace e) v G ∧
          HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
            (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => v x - eval x Q)
            (fun x => G x - gradient (fun y => eval y Q) x)) →
      ∀ r : ℝ, X5 ≤ r →
        familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) v
            (θ5 k * r) ≤
          1 / 4 * θ5 k ^ (((k + 1 : ℕ) : ℝ) + 1 - δ' / 2) *
            familyFlatness (homogenizedMatrix P) (k + 1) (fun t => ball 0 t ∩ halfSpace e) v r +
          C5 k * r ^ (-δ') * scalarRms volume (ball 0 r ∩ halfSpace e) v +
          C5 k * polyDataConst Q * r ^ ((k : ℝ) - δ'))
    (ha50 : ∀ (m : ℕ) (r : ℝ), X50 ≤ r →
      ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) u G →
        zeroTraceFlatness (homogenizedMatrix P) e m u (θ0 m * r) ≤
          1 / 4 * θ0 m ^ ((m : ℝ) + 1 - δ / 2) *
              zeroTraceFlatness (homogenizedMatrix P) e m u r +
            C50 m * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) u)
    (ha2 : ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (k : ℕ) (r : ℝ), X2 ≤ r →
      ∀ q ∈ harmonicPolys (homogenizedMatrix P) k,
        ∃ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)), H1 (ball 0 r ∩ halfSpace e) u G ∧
          HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => (a x).mulVec (G x))
            (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - q x)
            (fun x => G x - gradient q x) ∧
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ≤
            C52 k * r ^ (-γ₅₂) * scalarRms volume (ball 0 r ∩ halfSpace e) q) :
    GoodHalf P e a Xs δ δ' α s C31 C₀ θ5 C5 θ0 C50 C52 := by
  refine ⟨hbd, level_zero_halfSpace hd hΛ hbd he hXIs hXs1 hC₀ (fun u hu => ?_)
    (fun R hR c u G h1 h2 h3 r hr hrR => ha3 R ((le_max_right _ _).trans hR) c u G h1 h2 h3 r
      ((le_max_right _ _).trans hr) hrR),
    fun k hk Q hQ v hv r hr => ha5 k hk Q hQ v hv r (hX5s.trans hr), fun m r hr v hv => ?_,
    fun k r hr q hq => ?_, XA, hXAs, haA⟩
  · obtain ⟨p, hp, hb⟩ := haI u hu
    exact ⟨p, hp, fun δ C hC R hR => hb δ C hC R ((le_max_left _ _).trans hR)⟩
  · obtain ⟨G, hG1, hGdiv, hGvan⟩ := hv
    have hv' : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) v G := by
      simpa [HalfSpace338.gradient_const_eq_zero] using hGvan
    exact ha50 m r (hX50s.trans hr) v G hG1 hGdiv hv'
  · obtain ⟨u, G, h1, h2, h3, hb⟩ := ha2 e he k r (hX2s.trans hr) q hq
    refine ⟨u, Exists.intro G (And.intro h1 (And.intro h2 h3)), hb.trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC52 k))
      (scalarRms_nonneg _ _)
    exact Real.rpow_le_rpow_of_exponent_le (hXs1.trans hr) (by linarith)

/-- Departure from the printed proof (erratum E-T38c-enlarge, extended to Theorem 3.38): the printed prefactor
H^{d/2} (p. 83) is too small because the right-hand sides change scale too; the factors
are H^{d/2+k} ((i), (ii)) and H^{d/2+k+1} ((iii)). The constants are `C(s, k, d, Λ)` through
`H` (p. 83).

**Theorem 3.38 with one exponent and one random scale** (the analogue of
`theorem_3_8_uniform`), for `d ⩾ 2`, `Λ > 1` and `s ∈ (0, d)`: there are `δ(s, d, Λ) ∈ (0, ½]`,
constants `C(k)` and `Cγ(k, γ)` for every `k` and `CX`, all chosen before the unit vector `e` and
the law, and for every unit `e` and every law one random scale `X ⩾ 1` with `X ⩽ O_s(CX)` such
that for a.e. `a` and every `k`: `(i)_k` (3.148), `(ii)_k` with the trace clause of the filled
gap G9 (`SIIh`), and for `k ⩾ 1` the frozen `(iii)_k` (3.149) with the data term, above `X`.
`X` is the maximum of the scales of `statementI_zero`, `statementIIIPrime_zero`,
`lemma_3_31_half_space`, `H50_halfSpace` (`δ' = 2/(2m+1)`), `H50_zeroTrace_halfSpace` and
`equation_3_52_halfSpace`; `δ = γ₅₂ ∧ δ₀⁰ ∧ δ₁` (with `δ₁ ⩽ ½`); the key induction is
`key_halfSpace`, `(iii)_k` is `key3_halfSpace` (`implication_349_halfSpace`, filled gap G9e),
and the constants are enlarged below `H(k)` (`enlarge_poly_halfSpace`,
`enlarge_iii_halfSpace`). -/
theorem theorem_3_38_uniform (hd : 2 ≤ n + 1) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < (n + 1 : ℕ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (Cγ : ℕ → ℝ → ℝ) (CX : ℝ),
      (∀ k, 0 ≤ C k) ∧ (∀ k γ, 0 ≤ Cγ k γ) ∧ 0 < CX ∧
    ∀ e : Vec (n + 1), euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField (n + 1) Λ), LawHypotheses P →
    ∃ X : CoefficientField (n + 1) Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧
      ∀ᵐ a ∂P, ∀ k : ℕ,
        SIh a (homogenizedMatrix P) e k (X a) (C k) δ ∧
        SIIh a (homogenizedMatrix P) e k (X a) (C k) δ ∧
        (1 ≤ k → SIIIh a e k (X a) (Cγ k)) := by
  have hΛ1 : (1 : ℝ) ≤ Λ := hΛ.le
  -- the base case: (i)₀ and (iii')₀
  obtain ⟨CXI, hCXI, hI0⟩ := statementI_zero hd hΛ hs hsd
  obtain ⟨δ₁, hδ₁0, hδ₁2, h3all⟩ := statementIIIPrime_zero hd hΛ hs hsd
  -- Lemma 3.31 at `H_e`
  obtain ⟨α, hα, h331⟩ := lemma_3_31_half_space (n + 1) Λ hd hΛ
  obtain ⟨C31, hC31, h331s⟩ := h331 s hs hsd
  have hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s) := mul_pos hα (by linarith)
  -- (3.146) at `m = k + 1`, with the exponent `δ' = 2 / (2m + 1)` of (3.47)
  obtain ⟨δ₀, hδ₀0, -, h50all⟩ := H50_halfSpace hd hΛ hs hsd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈1 / δ₀⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hm' : 1 / δ₀ ≤ m := by rw [hm]; exact Nat.le_ceil _
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = 2 / (2 * m + 1) := ⟨_, rfl⟩
  have h2m : (0 : ℝ) < 2 * m + 1 := by positivity
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hδ'δ₀ : δ' ≤ δ₀ := by
    rw [hδ', div_le_iff₀ h2m]
    rw [div_le_iff₀ hδ₀0] at hm'
    nlinarith
  have hδ'1 : δ' < 1 := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [hδ', div_lt_one h2m]
    linarith
  obtain ⟨θ5, C5, CX5, hCX5, hθC5, h50⟩ := h50all δ' hδ'0 hδ'δ₀
  -- (3.52) and (3.146)⁰
  obtain ⟨γ₅₂, hγ, C52, CX52, hCX52, hC52, h352⟩ := equation_3_52_halfSpace hd hΛ hs hsd
  obtain ⟨δ₀₀, hδ₀₀, -, h50zall⟩ := H50_zeroTrace_halfSpace hd hΛ hs hsd
  -- the exponent `δ = γ₅₂ ∧ δ₀⁰ ∧ δ₁`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min γ₅₂ δ₀₀) δ₁ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (lt_min hγ hδ₀₀) hδ₁0
  have hδγ : δ ≤ γ₅₂ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ00 : δ ≤ δ₀₀ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ δ₁ := by rw [hδdef]; exact min_le_right _ _
  have hδ2 : δ ≤ 1 / 2 := hδ1.trans hδ₁2
  obtain ⟨C₀, CX3, hC₀, hCX3, h3⟩ := h3all δ hδ0 hδ1
  obtain ⟨θ0, C50, CX50, hCX50, hθC0, h50z⟩ := h50zall δ hδ0 hδ00
  -- the constants, before `e` and the law
  choose H C hH hC hkey using
    key_halfSpace hd hΛ1 hδ0 hδ2 hδ'0 hδ'1 hβ hθC5 hθC0 hC52 hC₀ (C31 := C31)
  choose H3 C3 hH3 hC3 hkey3 using
    key3_halfSpace hd hΛ1 hδ0 hδ2 hδ'0 hδ'1 hβ hθC5 hθC0 hC52 hC₀ hC31.le
  choose Cgr hCgr hgrow using fun k : ℕ => growth_halfSpaceHarmonicSpace hd hΛ1 k
  refine ⟨δ, hδ0, hδ2, fun k => C k * (1 + H k ^ (((n + 1 : ℕ) : ℝ) / 2) * Cgr k * H k ^ k),
    fun k _ => (C3 k + 1) * H3 k ^ (((n + 1 : ℕ) : ℝ) / 2) * H3 k ^ (k + 1),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CXI CX3)
      ((2 : ℝ) ^ s⁻¹ * max C31 CX5)) ((2 : ℝ) ^ s⁻¹ * max CX50 CX52),
    fun k => ?_, fun k _ => ?_, by positivity, fun e he P hP => ?_⟩
  · have h0 : 0 ≤ H k := by linarith [hH k]
    exact mul_nonneg (hC k) (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) (hCgr k)) (pow_nonneg h0 k)))
  · have h0 : 0 ≤ H3 k := by linarith [hH3 k]
    exact mul_nonneg (mul_nonneg (by linarith [hC3 k]) (Real.rpow_nonneg h0 _))
      (pow_nonneg h0 _)
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  obtain ⟨XI, hXIos, hXI1, hXIae⟩ := hI0 e he P hP
  obtain ⟨X3, hX3os, -, hX3ae⟩ := h3 e he P hP
  obtain ⟨XA, hXAos, -, hXAae⟩ := h331s e he P hP
  obtain ⟨X5, hX5os, -, hX5ae⟩ := h50 e he P hP
  obtain ⟨X50, hX50os, -, hX50ae⟩ := h50z e he P hP
  obtain ⟨X2, hX2os, -, hX2ae⟩ := h352 P hP
  refine ⟨fun a => max (max (max (XI a) (X3 a)) (max (XA a) (X5 a))) (max (X50 a) (X2 a)),
    osBound_max (osBound_max (osBound_max hXIos hX3os) (osBound_max hXAos hX5os))
      (osBound_max hX50os hX2os),
    fun a => le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (hXI1 a))), ?_⟩
  filter_upwards [hXIae, hX3ae, hXAae, hX5ae, hX50ae, hX2ae] with a haI ha3 haA ha5 ha50 ha2
  obtain ⟨Xs, hXs⟩ : ∃ Xs,
      Xs = max (max (max (XI a) (X3 a)) (max (XA a) (X5 a))) (max (X50 a) (X2 a)) := ⟨_, rfl⟩
  rw [← hXs]
  have hXIs : max (XI a) (X3 a) ≤ Xs := by rw [hXs]; exact le_max_of_le_left (le_max_left _ _)
  have hXAs : XA a ≤ Xs := by
    rw [hXs]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hX5s : X5 a ≤ Xs := by
    rw [hXs]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hX50s : X50 a ≤ Xs := by rw [hXs]; exact le_max_of_le_right (le_max_left _ _)
  have hX2s : X2 a ≤ Xs := by rw [hXs]; exact le_max_of_le_right (le_max_right _ _)
  have hXs1 : 1 ≤ Xs := (hXI1 a).trans ((le_max_left _ _).trans hXIs)
  have hg := goodHalf_of_inputs hd hΛ1 hbd he hC₀ hC52 hδγ hXs1 hXIs hXAs hX5s hX50s hX2s
    haI ha3 haA ha5 ha50 ha2 (δ' := δ')
  intro k
  obtain ⟨hI, hII, -⟩ := hkey k P e a Xs he hXs1 hg
  have hH0 : 0 < H k := by linarith [hH k]
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun hk => ?_⟩
  · obtain ⟨p, hp, hb⟩ := hI u hu
    exact ⟨p, hp, fun R hR => enlarge_poly_halfSpace he hXs1 (hH k) (hC k) hδ0.le (hCgr k)
      (hgrow k _ hbd e he p hp) (memLp_sub_halfBall hu hp hH0) hb R hR⟩
  · obtain ⟨u, hu, htr, hb⟩ := hII p hp
    exact ⟨u, hu, htr, fun R hR => enlarge_poly_halfSpace he hXs1 (hH k) (hC k) hδ0.le (hCgr k)
      (hgrow k _ hbd e he p hp) (memLp_sub_halfBall hu hp hH0) hb R hR⟩
  · exact enlarge_iii_halfSpace he hXs1 (hH3 k) (fun _ => hC3 k) (hkey3 k P e a Xs he hXs1 hg hk)

end HalfSpace358

end QSH
