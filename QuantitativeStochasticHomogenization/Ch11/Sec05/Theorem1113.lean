import QuantitativeStochasticHomogenization.Ch11.Sec05.Proposition1114
import QuantitativeStochasticHomogenization.Ch11.Sec05.GradientBoundOfApprox
import QuantitativeStochasticHomogenization.Ch11.Sec05.OsGeometricMax

/-!
# Theorem 11.13: the quenched `C^{0,1}`-type estimate

Armstrong–Kuusi–Mourrat, Chapter 11, Theorem 11.13.  For `s ∈ (0, d)` and every law `P`, there is a
stochastic scale `X_s = O_s(C (K^{1/s} + M^{1/s}))` such that, almost surely, every solution `u` of
`-∇·D_p L(∇u, ·) = 0` in `B_R`, `R ≥ X_s`, with `(1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} ≤ M` satisfies
`‖∇u‖_{L̲²(B_r)} ≤ C ((1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} + K)` for `X_s ≤ r ≤ R / 2`.

## Interpretations and departures

* As recorded in the docstring of `QSH.theorem_11_13`: `X_s` is real valued, the estimate holds
  for almost every `L`, `2 ≤ d` is the standing assumption, `1 < Λ` is not assumed, the scale is
  read `C (K^{1/s} + M^{1/s})`, and `r` ranges over `[X_s, R / 2]`.
* The estimate is stated with the oscillation of `u` on `B_R` on the right-hand side, while the
  deterministic gradient bound (`exists_gradient_bound_of_harmonicApprox`) is stated at a fixed
  level `M'` of the oscillation.  The stated form is recovered with the dyadic levels
  `M'_i = K 2^i`.

## Proof outline

* `proposition_11_14` at the level `H (K 2^i + K)`, for every `i`, gives scales `X_i` with
  `X_i = O_s(C_P (K^{1/s} + (H (K 2^i + K))^{1/s}))`, which is at most `2^{-(N-i)/s} Θ` with
  `Θ = C_P (1 + (2H)^{1/s}) (K 2^N)^{1/s}` for `i ≤ N`.
* `N` is the first index with `M ≤ K 2^N` (`exists_level`), so that `K 2^N ≤ 2 (M + K)`; the maximum
  of `X_{N-j}`, `j ≤ N`, is `O_s(2^{1/s} Θ)` (`osBound_sup'_levels`, from
  `osBound_sup'_range_geometric`).
* `X_s` is the maximum of this random variable and the constant `X₀` of the gradient bound.
* For `R ≥ X_s` and a solution of oscillation `o ≤ M`, the first dyadic level `K 2^i ≥ o` has
  `K 2^i ≤ 2 (o + K)` and `i ≤ N`; the gradient bound at this level gives the claim.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The first dyadic level `K 2^i` above a number `o ≥ 0` is at most `2 (o + K)`, and `i` is at most
any index `N` with `K 2^N ≥ o`. -/
private lemma exists_level {K o M : ℝ} (hK : 0 < K) (ho : 0 ≤ o) (hoM : o ≤ M) {N : ℕ}
    (hN : M ≤ K * 2 ^ N) : ∃ i ≤ N, o ≤ K * 2 ^ i ∧ K * 2 ^ i ≤ 2 * (o + K) := by
  classical
  have hex : ∃ i : ℕ, o ≤ K * 2 ^ i := ⟨N, hoM.trans hN⟩
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  have hspec := Nat.find_spec hex
  have hle := Nat.find_min' hex (hoM.trans hN)
  generalize Nat.find hex = i at hmin hspec hle ⊢
  refine ⟨i, hle, hspec, ?_⟩
  cases i with
  | zero => simp only [pow_zero, mul_one]; linarith
  | succ k =>
    have h := not_le.1 (hmin k (Nat.lt_succ_self k))
    rw [pow_succ]
    linarith

/-- `(a + b)^p ≤ 2^p (a^p + b^p)` for `a, b, p ≥ 0`. -/
private lemma add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- The scale of the level `i` is at most `2^{-j/s}` times the scale `Θ` of the level `i + j`. -/
private lemma scale_le {s H CP K : ℝ} (hs : 0 < s) (hH : 1 ≤ H) (hCP : 0 ≤ CP) (hK : 1 ≤ K)
    (i j : ℕ) :
    CP * (K ^ (1 / s) + (H * (K * 2 ^ i + K)) ^ (1 / s)) ≤
      2 ^ (-(j : ℝ) / s) * (CP * (1 + (2 * H) ^ (1 / s)) * (K * 2 ^ (i + j)) ^ (1 / s)) := by
  have hp : 0 ≤ 1 / s := by positivity
  have hK0 : 0 < K := by linarith
  have hKi : 0 < K * 2 ^ i := by positivity
  have h2i : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hKle : K ≤ K * 2 ^ i := by nlinarith
  have hsplit : (K * 2 ^ (i + j)) ^ (1 / s) = (K * 2 ^ i) ^ (1 / s) * 2 ^ ((j : ℝ) / s) := by
    rw [pow_add, ← mul_assoc, Real.mul_rpow hKi.le (by positivity),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_one_div]
  have hcancel : (2 : ℝ) ^ (-(j : ℝ) / s) * 2 ^ ((j : ℝ) / s) = 1 := by
    rw [← Real.rpow_add (by norm_num), show -(j : ℝ) / s + (j : ℝ) / s = 0 by ring,
      Real.rpow_zero]
  have hA : H * (K * 2 ^ i + K) ≤ 2 * H * (K * 2 ^ i) := by nlinarith
  have hB : K ^ (1 / s) ≤ (K * 2 ^ i) ^ (1 / s) := Real.rpow_le_rpow hK0.le hKle hp
  have hC : (H * (K * 2 ^ i + K)) ^ (1 / s) ≤ (2 * H) ^ (1 / s) * (K * 2 ^ i) ^ (1 / s) := by
    rw [← Real.mul_rpow (by linarith) hKi.le]
    exact Real.rpow_le_rpow (by positivity) hA hp
  calc CP * (K ^ (1 / s) + (H * (K * 2 ^ i + K)) ^ (1 / s))
      ≤ CP * ((K * 2 ^ i) ^ (1 / s) + (2 * H) ^ (1 / s) * (K * 2 ^ i) ^ (1 / s)) :=
        mul_le_mul_of_nonneg_left (add_le_add hB hC) hCP
    _ = CP * (1 + (2 * H) ^ (1 / s)) * (K * 2 ^ i) ^ (1 / s) *
          (2 ^ (-(j : ℝ) / s) * 2 ^ ((j : ℝ) / s)) := by rw [hcancel]; ring
    _ = 2 ^ (-(j : ℝ) / s) *
          (CP * (1 + (2 * H) ^ (1 / s)) * (K * 2 ^ i) ^ (1 / s) * 2 ^ ((j : ℝ) / s)) := by ring
    _ = 2 ^ (-(j : ℝ) / s) * (CP * (1 + (2 * H) ^ (1 / s)) * (K * 2 ^ (i + j)) ^ (1 / s)) := by
        rw [hsplit]; ring

/-- **Maximum over the dyadic levels**: if the level `i` scale is `O_s` of
`C_P (K^{1/s} + (H (K 2^i + K))^{1/s})` for every `i ≤ N`, with `K 2^N ≤ 2 (M + K)`, then the
maximum of the scales `X_{N-j}`, `j ≤ N`, is `O_s` of a constant times `K^{1/s} + M^{1/s}`. -/
private lemma osBound_sup'_levels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s H CP K M : ℝ} (hs : 0 < s) (hH : 1 ≤ H) (hCP : 0 < CP) (hK : 1 ≤ K) (hM : 1 ≤ M) {N : ℕ}
    (hNb : K * 2 ^ N ≤ 2 * (M + K)) {X : ℕ → Ω → ℝ} (h1 : ∀ i ω, 1 ≤ X i ω)
    (hX : ∀ i ≤ N,
      OsBound P (X i) s (CP * (K ^ (1 / s) + (H * (K * 2 ^ i + K)) ^ (1 / s)))) :
    OsBound P (fun ω => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X (N - j) ω)) s
      (CP * (1 + (2 * H) ^ (1 / s)) * 8 ^ (1 / s) * (K ^ (1 / s) + M ^ (1 / s))) := by
  have hp : 0 ≤ 1 / s := by positivity
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M := by linarith
  have hΘ : 0 < CP * (1 + (2 * H) ^ (1 / s)) * (K * 2 ^ N) ^ (1 / s) := by positivity
  refine (osBound_sup'_range_geometric hs hΘ N (X := fun j => X (N - j))
    (fun j ω => zero_le_one.trans (h1 _ _)) (fun j hj => ?_)).mono_scale ?_
  · refine (hX (N - j) (Nat.sub_le _ _)).mono_scale ?_
    have h := scale_le (s := s) (H := H) (CP := CP) (K := K) hs hH hCP.le hK (N - j) j
    rwa [Nat.sub_add_cancel hj] at h
  · have e2 : (2 * (K * 2 ^ N)) ^ (1 / s) = 2 ^ (1 / s) * (K * 2 ^ N) ^ (1 / s) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have e4 : (4 * (M + K)) ^ (1 / s) = 4 ^ (1 / s) * (M + K) ^ (1 / s) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have e8 : (8 : ℝ) ^ (1 / s) = 4 ^ (1 / s) * 2 ^ (1 / s) := by
      rw [show (8 : ℝ) = 4 * 2 by norm_num]
      exact Real.mul_rpow (by norm_num) (by norm_num)
    calc 2 ^ (1 / s) * (CP * (1 + (2 * H) ^ (1 / s)) * (K * 2 ^ N) ^ (1 / s))
        = CP * (1 + (2 * H) ^ (1 / s)) * (2 * (K * 2 ^ N)) ^ (1 / s) := by rw [e2]; ring
      _ ≤ CP * (1 + (2 * H) ^ (1 / s)) * (4 * (M + K)) ^ (1 / s) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hp) (by positivity)
          linarith
      _ = CP * (1 + (2 * H) ^ (1 / s)) * (4 ^ (1 / s) * (M + K) ^ (1 / s)) := by
          rw [e4]
      _ ≤ CP * (1 + (2 * H) ^ (1 / s)) * (4 ^ (1 / s) * (2 ^ (1 / s) *
            (K ^ (1 / s) + M ^ (1 / s)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          rw [add_comm M K]
          exact add_rpow_le hK0.le hM0.le hp
      _ = CP * (1 + (2 * H) ^ (1 / s)) * 8 ^ (1 / s) * (K ^ (1 / s) + M ^ (1 / s)) := by
          rw [e8]; ring

/-- **Theorem 11.13** (quenched `C^{0,1}`-type estimate), (11.98)-(11.100).  Fix `s ∈ (0, d)`.
There is `C(s, d, Λ) < ∞` such that, for every `K ∈ [1, ∞)`, every law `P` satisfying the standing
assumptions and every `M ∈ [1, ∞)`, there is a random variable `X_s : Ω → [1, ∞)` with
`X_s = O_s(C (K^{1/s} + M^{1/s}))` such that, for almost every `L`, every `R ≥ X_s` and weak
solution
`u ∈ H¹(B_R)` of `-∇·D_p L(∇u, ·) = 0` in `B_R` with `(1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} ≤ M`, we
have, for every `r ∈ [X_s, R]`,
`‖∇u‖_{L̲²(B_r)} ≤ C ((1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} + K)`.

Departures and interpretations (as `theorem_3_3` and `proposition_3_2`):
* `X_s` is real valued (the book: `[1, ∞]`) and the estimate holds for almost every `L`; `2 ≤ d`
  is the standing assumption; no `1 < Λ`.
* `X_s = O_s(θ)` is `OsBound P X_s s θ`; it is equivalent to `X_s ≤ O_s(θ)` since `X_s ≥ 1`.
* The scale in (11.98) is OCR-garbled (`Os C K s + M s`, each `s` an exponent `1/s`): read
  `θ = C (K^{1/s} + M^{1/s})`, which is equivalent up to a constant depending on `s` to the
  `(C (K + M))^{1/s}` produced by the proof of Proposition 11.14.
* "Weak solution `u ∈ H¹(B_R)`" is `H1 (ball 0 R) u g ∧ L.IsSolution (ball 0 R) u g`.

Range of `r`.  The book prints (11.100) for every `r ∈ [X_s, R]`.  For `r` close to `R` this
cannot hold: with `P = δ_{L₀}`, `L₀ = ½|p|²` (`K = Λ = 1`), `R = r` and `u` a homogeneous harmonic
polynomial of degree `k` with `(1/R)‖u‖_{L̲²(B_R)} = 1`, `‖∇u‖_{L̲²(B_R)}² = k(2k + d)` is unbounded
in `k`.  The proof of the book controls `(1/t)‖u - (u)_{B_t}‖_{L̲²(B_t)}` for `t ∈ [X_s, R]` (the
analogue of (3.17)), and (11.100) follows by the Caccioppoli inequality on `B_r` with `2r ≤ R`;
the statement is given for `r ∈ [X_s, R/2]`. -/
theorem theorem_11_13 (hd : 2 ≤ d) {Λ : ℝ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M →
      ∃ X : Lagrangian d Λ K → ℝ,
        OsBound P X s (C * (K ^ (1 / s) + M ^ (1 / s))) ∧ (∀ L, 1 ≤ X L) ∧ ∀ᵐ L ∂P,
        ∀ R : ℝ, X L ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g →
        1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ≤ M →
        ∀ r : ℝ, X L ≤ r → 2 * r ≤ R →
          vectorRms volume (ball 0 r) g ≤
            C * (1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) +
              K) := by
  obtain ⟨α, hα, h14⟩ := proposition_11_14 (Λ := Λ) hd
  obtain ⟨CP, hCP, h14s⟩ := h14 s hs hsd
  have hγ : 0 < α * ((d : ℝ) - s) := mul_pos hα (by linarith)
  obtain ⟨H, CG, X₀, hH, hCG, hX₀, hT⟩ :=
    exists_gradient_bound_of_harmonicApprox hd Λ hγ hCP.le
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 2 ^ s⁻¹ * max (CP * (1 + (2 * H) ^ (1 / s)) * 8 ^ (1 / s))
      (X₀ / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCs0 : 0 < Cs := by
    rw [hCs]
    exact mul_pos (Real.rpow_pos_of_pos two_pos _)
      (lt_max_of_lt_right (div_pos (by linarith) hl))
  refine ⟨max (3 * CG) Cs, lt_max_of_lt_right hCs0, fun K hK P hP M hM => ?_⟩
  have hK0 : 0 < K := by linarith
  have hP1 : IsProbabilityMeasure P := hP.1
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (M / K) (one_lt_two : (1 : ℝ) < 2)
  have hN₀' : M ≤ K * 2 ^ N₀ := by
    rw [div_lt_iff₀ hK0] at hN₀
    linarith
  obtain ⟨N, -, hMN, hNb⟩ := exists_level hK0 (by linarith : 0 ≤ M) le_rfl hN₀'
  have hlev : ∀ i : ℕ, 1 ≤ H * (K * 2 ^ i + K) := fun i => by
    have h2i : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) ≤ K * 2 ^ i + K := by nlinarith
      _ ≤ H * (K * 2 ^ i + K) := le_mul_of_one_le_left (by positivity) hH
  choose Xi hXiOs hXi1 hXiae using fun i : ℕ => h14s K hK P hP (H * (K * 2 ^ i + K)) (hlev i)
  have hconst : OsBound P (fun _ => X₀) s (X₀ / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith)
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have hsup := osBound_sup'_levels (P := P) hs hH hCP hK hM hNb hXi1 (fun i _ => hXiOs i)
  have hS : 1 ≤ K ^ (1 / s) + M ^ (1 / s) := by
    have h1 := Real.one_le_rpow hK (one_div_pos.2 hs).le
    have h2 := Real.rpow_nonneg (by linarith : 0 ≤ M) (1 / s)
    linarith
  refine ⟨fun L => max ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => Xi (N - j) L)) X₀, ?_, fun L => le_max_of_le_right hX₀, ?_⟩
  · refine (osBound_max hsup hconst).mono_scale ?_
    have hmax0 : 0 ≤ max (CP * (1 + (2 * H) ^ (1 / s)) * 8 ^ (1 / s)) (X₀ / Real.log 2 ^ s⁻¹) :=
      (div_pos (by linarith) hl).le.trans (le_max_right _ _)
    calc (2 : ℝ) ^ s⁻¹ * max (CP * (1 + (2 * H) ^ (1 / s)) * 8 ^ (1 / s) *
          (K ^ (1 / s) + M ^ (1 / s))) (X₀ / Real.log 2 ^ s⁻¹)
        ≤ 2 ^ s⁻¹ * (max (CP * (1 + (2 * H) ^ (1 / s)) * 8 ^ (1 / s))
            (X₀ / Real.log 2 ^ s⁻¹) * (K ^ (1 / s) + M ^ (1 / s))) := by
          refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
          · exact (le_max_right _ _).trans (le_mul_of_one_le_right hmax0 hS)
      _ = Cs * (K ^ (1 / s) + M ^ (1 / s)) := by rw [hCs]; ring
      _ ≤ max (3 * CG) Cs * (K ^ (1 / s) + M ^ (1 / s)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have hall := ae_all_iff.2 hXiae
    filter_upwards [hall] with L hL
    intro R hR u g hu hsol hosc r hr h2r
    have hR1 : 1 ≤ R := hX₀.trans ((le_max_right _ _).trans hR)
    have ho0 : 0 ≤ 1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) :=
      mul_nonneg (by positivity) (scalarRms_nonneg _ _)
    obtain ⟨i, hiN, hoi, hi2⟩ := exists_level hK0 ho0 hosc hMN
    have hXi_le : Xi i L ≤ max ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => Xi (N - j) L)) X₀ := by
      refine le_trans ?_ (le_max_left _ _)
      calc Xi i L = Xi (N - (N - i)) L := by rw [Nat.sub_sub_self hiN]
        _ ≤ _ := Finset.le_sup' (fun j => Xi (N - j) L)
          (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le N i)))
    have h2i : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have hG := hT K hK P hP L (K * 2 ^ i)
      (max ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => Xi (N - j) L)) X₀) (by nlinarith) (le_max_right _ _)
      (fun t ht u g hu hsol hosc' => hL i t (hXi_le.trans ht) u g hu hsol hosc') R hR u g hu
      hsol hoi r hr h2r
    refine hG.trans ?_
    calc CG * (K * 2 ^ i + K)
        ≤ 3 * CG * (1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y)
            + K) := by nlinarith
      _ ≤ max (3 * CG) Cs * (1 / R * scalarRms volume (ball 0 R)
            (fun x => u x - ⨍ y in ball 0 R, u y) + K) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

end QSH
