import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllK

/-!
# Theorem 3.8 with one exponent and one random scale for every `k`

ROUTE DEVIATION (erratum E-T38c-enlarge): the printed prefactor H^{d/2} (AKM 5984-5988) is too
small because the right-hand sides change scale too; the factors are H^{d/2+k} ((i), (ii)) and
H^{d/2+k+1} ((iii)). The printed proof gives the constants `C(s, k, d, Λ)` through `H` (AKM 5987),
while the statement prints `C(k, d, Λ)`.

Armstrong–Kuusi–Mourrat, Theorem 3.8, as printed: one exponent `δ(s, d, Λ)` and one random scale
`X_s ≤ O_s(C(s, d, Λ))` for every `k`, with constants `C(s, k, d, Λ)` (`theorem_3_8_uniform`).

The proof is the book's. The random scale `X_s` is the maximum of the scales of Theorem 3.3
(the base case), of (3.50) (with the exponent `2 / (2n + 1)` of (3.47)), of (3.52) and of the
random form of (3.48); none depends on `k`. The exponent is `δ = γ ∧ δ₀`, with `γ` the exponent of
(3.52) and `δ₀ ≤ ½` the threshold of (3.48). Above `r₀ = H(k) ∨ X_s`, (3.43), the implications
(3.46)-(3.49) are run by induction on `k` with the deterministic forms
`implication_346_homogeneous`, `implication_347`, `implication_348_random` and `implication_349`;
the thresholds `H(k)` and the constants are chosen before the law. Below `H(k)` the constants are
enlarged (the book, AKM 5984-5988: "if `X_s ≤ H`, we may simply enlarge the constant in each
statement"): by
`H^{d/2} C H^k` for `(i)_k` and `(ii)_k` (`enlarge_poly`), and by `H^{d/2} H^{k+1}` for `(iii)_k`,
with `φ = 0` when `R < H` and the estimate at `r' = H` when `r < H ≤ R` (`enlarge_iii`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `(i)_k` for one coefficient field above a deterministic radius `r₀`. -/
private def SI (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k, ∀ R : ℝ, r₀ ≤ R →
    scalarRms volume (ball 0 R) (fun x => u x - p x) ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R) p

/-- `(ii)_k` for one coefficient field above a deterministic radius `r₀`. -/
private def SII (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ p ∈ harmonicPolys A k, ∃ u ∈ solutionGrowthSpace a k, ∀ R : ℝ, r₀ ≤ R →
    scalarRms volume (ball 0 R) (fun x => u x - p x) ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R) p

/-- `(iii')_k`, (3.45), for one coefficient field above a deterministic radius `r₀`. -/
private def SIIIp (a : CoefficientField d Λ) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ R : ℝ, r₀ ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
    ∀ r : ℝ, r₀ ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
      C * (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R) u

/-- `(iii)_k`, (3.41), for one coefficient field above a deterministic radius `r₀`. -/
private def SIII (a : CoefficientField d Λ) (k : ℕ) (r₀ C : ℝ) : Prop :=
  ∀ R : ℝ, r₀ ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
    ∀ r : ℝ, r₀ ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
      C * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u

private theorem si_mono {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {r₀ r₁ C C' δ : ℝ}
    (h : SI a A k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') : SI a A k r₁ C' δ := by
  intro u hu
  obtain ⟨p, hp, hb⟩ := h u hu
  exact ⟨p, hp, fun R hR => (hb R (hr.trans hR)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _))⟩

private theorem sii_mono {a : CoefficientField d Λ} {A : Mat d} {k : ℕ} {r₀ r₁ C C' δ : ℝ}
    (h : SII a A k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') : SII a A k r₁ C' δ := by
  intro p hp
  obtain ⟨u, hu, hb⟩ := h p hp
  exact ⟨u, hu, fun R hR => (hb R (hr.trans hR)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _))⟩

private theorem siiip_mono {a : CoefficientField d Λ} {k : ℕ} {r₀ r₁ C C' δ : ℝ}
    (h : SIIIp a k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') : SIIIp a k r₁ C' δ := by
  intro R hR u hu
  obtain ⟨φ, hφ, hb⟩ := h R (hr.trans hR) u hu
  exact ⟨φ, hφ, fun r hr' hrR => (hb r (hr.trans hr') hrR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    (scalarRms_nonneg _ _))⟩

private theorem siii_mono {a : CoefficientField d Λ} {k : ℕ} {r₀ C C' : ℝ}
    (h : SIII a k r₀ C) (h0 : 0 ≤ r₀) (hC : C ≤ C') : SIII a k r₀ C' := by
  intro R hR u hu
  obtain ⟨φ, hφ, hb⟩ := h R hR u hu
  exact ⟨φ, hφ, fun r hr hrR => (hb r hr hrR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    (scalarRms_nonneg _ _))⟩

/-- The base case above `X ≥ X₀`, from the conclusion of `theorem_3_8_zero` (Theorem 3.3). -/
private theorem level_zero {a : CoefficientField d Λ} {A : Mat d} {X₀ X C₀ δ : ℝ} (hX₀ : 1 ≤ X₀)
    (hX : X₀ ≤ X) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ)
    (h1 : ∀ u ∈ solutionGrowthSpace a 0, ∃ p ∈ harmonicPolys A 0,
      ∀ᵐ x ∂(volume : Measure (Vec d)), u x = p x)
    (h2 : harmonicPolys A 0 ⊆ solutionGrowthSpace a 0)
    (h3 : ∀ R : ℝ, X₀ ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 R)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
      HasWeakGradient (ball 0 R) u g →
      HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      ∃ φ ∈ solutionGrowthSpace a 0, ∀ r : ℝ, X₀ ≤ r → r ≤ R →
        scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C₀ * (r / R) * scalarRms volume (ball 0 R) u) :
    SI a A 0 X C₀ δ ∧ SII a A 0 X C₀ δ ∧ SIIIp a 0 X C₀ δ := by
  have hzero : ∀ (f g : Vec d → ℝ), (∀ᵐ x ∂(volume : Measure (Vec d)), f x = g x) →
      ∀ R : ℝ, scalarRms volume (ball 0 R) (fun x => f x - g x) = 0 := fun f g hfg R => by
    have h0 : scalarRms volume (ball 0 R) (fun x => f x - g x) =
        scalarRms volume (ball 0 R) (fun _ => (0 : ℝ)) :=
      scalarRms_congr_ae (ae_restrict_of_ae (by filter_upwards [hfg] with x hx; rw [hx, sub_self]))
    rw [h0]
    unfold scalarRms
    simp
  have hrhs : ∀ (p : Vec d → ℝ) (R : ℝ), X ≤ R →
      0 ≤ C₀ * R ^ (-δ) * scalarRms volume (ball 0 R) p := fun p R hR =>
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _)
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp, hup⟩ := h1 u hu
    exact ⟨p, hp, fun R hR => by rw [hzero _ _ hup]; exact hrhs p R hR⟩
  · exact ⟨p, h2 hp, fun R hR => by
      rw [hzero _ _ (Eventually.of_forall fun _ => rfl)]; exact hrhs p R hR⟩
  · obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hu
    obtain ⟨φ, hφ, hb⟩ := h3 R (hX.trans hR) u g hL2 hg hgrad hdiv
    refine ⟨φ, hφ, fun r hr hrR => (hb r (hX.trans hr) hrR).trans ?_⟩
    have hr0 : 0 < r := by linarith
    have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
    have hx0 : 0 < r / R := div_pos hr0 hR0
    have hx1 : r / R ≤ 1 := (div_le_one hR0).2 hrR
    have hpow : r / R ≤ (r / R) ^ (((0 : ℕ) : ℝ) + 1 - δ / 2) := by
      conv_lhs => rw [← Real.rpow_one (r / R)]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by push_cast; linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀) (scalarRms_nonneg _ _)

/-- **(3.46) above a deterministic radius**: `(i)_k`, `(ii)_k` and `(iii')_k` above `r₀`, with
`C₁ r₀^{-δ} ≤ ½` and (3.52) for `k + 1` above `r₀`, give `(ii)_{k+1}` above `r₀`; the constant is
chosen before the coefficient field. -/
private theorem ii_succ_at (k : ℕ) {δ C₁ C₂ C₃ C₅₂ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₅₂ : 0 ≤ C₅₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (_ : 1 ≤ Λ) (a : CoefficientField d Λ) (A : Mat d) (r₀ : ℝ), 1 ≤ r₀ →
      C₁ * r₀ ^ (-δ) ≤ 1 / 2 → SI a A k r₀ C₁ δ → SII a A k r₀ C₂ δ → SIIIp a k r₀ C₃ δ →
      (∀ r : ℝ, r₀ ≤ r → ∀ q ∈ harmonicPolys A (k + 1), ∃ u, IsSolutionBall a r u ∧
        scalarRms volume (ball 0 r) (fun x => u x - q x) ≤
          C₅₂ * r ^ (-δ) * scalarRms volume (ball 0 r) q) →
      SII a A (k + 1) r₀ C δ := by
  obtain ⟨K, hK, h346⟩ := implication_346_homogeneous (d := d) (Λ := Λ) (k := k + 1) (by omega)
    hδ0 (by linarith) hC₅₂ hC₃
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) (k + 1)
  refine ⟨Real.sqrt (2 ^ d) * K * 2 ^ (k + 1) * C27 + C₂ * (1 + C27), by positivity, ?_⟩
  intro hΛ a A r₀ hr₀1 hsmall hi hii hiii h52 p hp
  have hr₀ : 0 < r₀ := by linarith
  obtain ⟨⟨Q, hQ, hQe⟩, hph⟩ := id hp
  have hqA := homogeneousComponent_mem_harmonicPolys hp hQ hQe (k + 1)
  have hq : ∀ t : ℝ, 0 < t → ∀ x,
      MvPolynomial.eval (t • x) (MvPolynomial.homogeneousComponent (k + 1) Q) =
        t ^ (k + 1) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q) :=
    fun t _ x => PDE.eval_smul_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous (k + 1) Q) t x
  have hLA : (fun x => ∑ m ∈ Finset.range (k + 1),
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ∈ harmonicPolys A k :=
    finset_sum_mem_harmonicPolys _ fun m hm => harmonicPolys_mono
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      (homogeneousComponent_mem_harmonicPolys hp hQ hQe m)
  have hpdec : ∀ x, p x = (∑ m ∈ Finset.range (k + 1),
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) +
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q) := fun x => by
    rw [hQe x, eval_eq_sum_homogeneousComponent hQ, Finset.sum_range_succ]
  -- the part of degree `k + 1`, by (3.46)
  obtain ⟨uq, huq, hbq⟩ := h346 hΛ a A
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) hqA hq r₀ C₁ hr₀
    hC₁ hsmall (fun r hr => h52 r hr _ hqA)
    (fun R hR w hw => by
      obtain ⟨φ, hφ, hb⟩ := hiii R hR w hw
      refine ⟨φ, hφ, fun r hr hrR => ?_⟩
      have e : ((k + 1 : ℕ) : ℝ) - δ / 2 = (k : ℝ) + 1 - δ / 2 := by push_cast; ring
      rw [e]
      exact hb r hr hrR)
    (fun φ hφ => hi φ hφ)
  -- the part of degree at most `k`, by `(ii)_k`
  obtain ⟨v, hv, hbv⟩ := hii _ hLA
  refine ⟨fun x => uq x + v x,
    add_mem_solutionGrowthSpace huq (solutionGrowthSpace_mono (by omega) hv), fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hmemp : MemLp p 2 (volume.restrict (ball (0 : Vec d) R)) := by
    rw [show p = fun x => MvPolynomial.eval x Q from funext hQe]; exact memLp_eval_ball _ R
  have hq2 : scalarRms volume (ball 0 R)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) ≤
      C27 * scalarRms volume (ball 0 R) p := by
    have h := (h27 Q hQ R hR0).2
    have hs1 := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 R)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)))
      (fun i _ => scalarRms_nonneg _ _) (by simp : k + 1 ∈ Finset.range (k + 1 + 1))
    rw [show (fun x => MvPolynomial.eval x Q) = p from funext fun x => (hQe x).symm] at h
    exact hs1.trans h
  have hcl : scalarRms volume (ball 0 R) (fun x => ∑ m ∈ Finset.range (k + 1),
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
      (1 + C27) * scalarRms volume (ball 0 R) p := by
    have h' := scalarRms_le_add_of_sub (f := p)
      (g := fun x => ∑ m ∈ Finset.range (k + 1),
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) hmemp (hLA.2 R hR0).1
    have e2 : (fun x => p x - ∑ m ∈ Finset.range (k + 1),
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) =
        fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q) :=
      funext fun x => by rw [hpdec x]; ring
    rw [e2] at h'
    linarith
  -- the part of degree `k + 1` on `B_R`, from the dyadic radii
  classical
  have hex : ∃ j : ℕ, R ≤ 2 ^ j * r₀ := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / r₀) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨j, by rw [div_lt_iff₀ hr₀] at hj; linarith⟩
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hj1 : R ≤ 2 ^ j * r₀ := by rw [hjdef]; exact Nat.find_spec hex
  have hj2 : 2 ^ j * r₀ ≤ 2 * R := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, one_mul]; linarith
    · have h := Nat.find_min hex (show j - 1 < Nat.find hex by rw [← hjdef]; omega)
      push Not at h
      have e2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [e2]; nlinarith
  have hρj : 0 < (2 : ℝ) ^ j * r₀ := by positivity
  have hmem : MemLp (fun x => uq x -
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) 2
      (volume.restrict (ball (0 : Vec d) (2 ^ j * r₀))) :=
    (huq.1 _ hρj).1.sub (hqA.2 _ hρj).1
  have h1 := scalarRms_ball_le hR0 hj1 hmem
  have hratio : Real.sqrt ((2 ^ j * r₀ / R) ^ d) ≤ Real.sqrt (2 ^ d) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hR0]; linarith) d)
  have hpow : (2 ^ j * r₀ : ℝ) ^ (-δ) ≤ R ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hR0 hj1 (by linarith)
  have hhom : scalarRms volume (ball 0 (2 ^ j * r₀))
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) ≤
      2 ^ (k + 1) * scalarRms volume (ball 0 R)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) := by
    have ht : 0 < 2 ^ j * r₀ / R := by positivity
    have h := scalarRms_ball_homogeneous (q := fun x =>
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) hq (r := R) ht
    rw [div_mul_cancel₀ _ hR0.ne'] at h
    rw [h]
    have ht2 : 2 ^ j * r₀ / R ≤ 2 := by rw [div_le_iff₀ hR0]; linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht2 _) (scalarRms_nonneg _ _)
  have hs := Real.sqrt_nonneg ((2 : ℝ) ^ d)
  have hRδ : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR0.le _
  have hbq' : scalarRms volume (ball 0 R)
      (fun x => uq x - MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) ≤
      Real.sqrt (2 ^ d) * K * 2 ^ (k + 1) * C27 * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
    calc _ ≤ Real.sqrt (2 ^ d) * (K * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀))
            (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q))) :=
          h1.trans (mul_le_mul hratio (hbq j) (scalarRms_nonneg _ _) hs)
      _ ≤ Real.sqrt (2 ^ d) * (K * R ^ (-δ) * (2 ^ (k + 1) *
            (C27 * scalarRms volume (ball 0 R) p))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hK)
            (hhom.trans (mul_le_mul_of_nonneg_left hq2 (by positivity))) (scalarRms_nonneg _ _)
            (mul_nonneg hK hRδ)) hs
      _ = _ := by ring
  have hbv' : scalarRms volume (ball 0 R) (fun x => v x - ∑ m ∈ Finset.range (k + 1),
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
      C₂ * (1 + C27) * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
    calc _ ≤ C₂ * R ^ (-δ) * scalarRms volume (ball 0 R) (fun x => ∑ m ∈ Finset.range (k + 1),
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := hbv R hR
      _ ≤ C₂ * R ^ (-δ) * ((1 + C27) * scalarRms volume (ball 0 R) p) :=
          mul_le_mul_of_nonneg_left hcl (mul_nonneg hC₂ hRδ)
      _ = _ := by ring
  have e : (fun x => (uq x + v x) - p x) = fun x =>
      (uq x - MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) +
        (v x - ∑ m ∈ Finset.range (k + 1),
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := by
    funext x
    rw [hpdec x]
    ring
  rw [e]
  have hadd := scalarRms_add_le
    (f := fun x => uq x - MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q))
    (g := fun x => v x - ∑ m ∈ Finset.range (k + 1),
      MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q))
    ((huq.1 _ hR0).1.sub (hqA.2 _ hR0).1) ((hv.1 _ hR0).1.sub (hLA.2 _ hR0).1)
  calc _ ≤ _ := hadd
    _ ≤ Real.sqrt (2 ^ d) * K * 2 ^ (k + 1) * C27 * R ^ (-δ) * scalarRms volume (ball 0 R) p +
        C₂ * (1 + C27) * R ^ (-δ) * scalarRms volume (ball 0 R) p := add_le_add hbq' hbv'
    _ = _ := by ring

/-- ROUTE DEVIATION (erratum E-T38c-enlarge): the printed prefactor H^{d/2} (AKM 5984-5988) is
too small because the right-hand sides change scale too; the factors are H^{d/2+k} ((i), (ii)) and
H^{d/2+k+1} ((iii)). The printed proof gives `C(s, k, d, Λ)` through `H` (AKM 5987), while the
statement prints `C(k, d, Λ)`.

**Enlarging the constant below `H`, for `(i)_k` and `(ii)_k`** (AKM 5984-5988): an estimate
`‖u - p‖_{L̲²(B_R)} ≤ C R^{-δ} ‖p‖_{L̲²(B_R)}` for `R ≥ X ∨ H` holds for `R ≥ X ≥ 1` with the
constant `C (1 + H^{d/2} C_g H^k)`, `C_g` the constant of `scalarRms_poly_growth`. -/
private theorem enlarge_poly {A : Mat d} {k : ℕ} {u p : Vec d → ℝ} {X H C δ Cg : ℝ}
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hCg : 0 ≤ Cg)
    (hgrow : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ t s : ℝ, 0 < t → t ≤ s →
      scalarRms volume (ball 0 s) (fun x => MvPolynomial.eval x Q) ≤
        Cg * (s / t) ^ k * scalarRms volume (ball 0 t) (fun x => MvPolynomial.eval x Q))
    (hu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball (0 : Vec d) R)))
    (hp : p ∈ harmonicPolys A k)
    (hb : ∀ R : ℝ, max X H ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
      C * R ^ (-δ) * scalarRms volume (ball 0 R) p) (R : ℝ) (hR : X ≤ R) :
    scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
      C * (1 + Real.sqrt (H ^ d) * Cg * H ^ k) * R ^ (-δ) * scalarRms volume (ball 0 R) p := by
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hRδ : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR0.le _
  have hp0 := scalarRms_nonneg (d := d) (ball 0 R) p
  have hK : 0 ≤ Real.sqrt (H ^ d) * Cg * H ^ k :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCg) (pow_nonneg hH0.le _)
  have hM : 0 ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R) p := mul_nonneg (mul_nonneg hC hRδ) hp0
  by_cases hRH : max X H ≤ R
  · refine (hb R hRH).trans ?_
    have : C * R ^ (-δ) * scalarRms volume (ball 0 R) p ≤
        (1 + Real.sqrt (H ^ d) * Cg * H ^ k) * (C * R ^ (-δ) * scalarRms volume (ball 0 R) p) :=
      le_mul_of_one_le_left hM (by linarith)
    exact this.trans (le_of_eq (by ring))
  · push Not at hRH
    have hRH' : R < H := by
      rcases lt_max_iff.1 hRH with h | h
      · linarith
      · exact h
    have hmaxH : max X H = H := max_eq_right (by linarith)
    obtain ⟨⟨Q, hQ, hQe⟩, hph⟩ := hp
    have hpQ : p = fun x => MvPolynomial.eval x Q := funext hQe
    have hmem : MemLp (fun x => u x - p x) 2 (volume.restrict (ball (0 : Vec d) H)) :=
      (hu H hH0).sub (hph H hH0).1
    have h1 := scalarRms_ball_le hR0 hRH'.le hmem
    have h2 := hb H (by rw [hmaxH])
    have h3 : scalarRms volume (ball 0 H) p ≤ Cg * (H / R) ^ k * scalarRms volume (ball 0 R) p := by
      rw [hpQ]; exact hgrow Q hQ R H hR0 hRH'.le
    have hHR : H / R ≤ H := div_le_self hH0.le hR1
    have hHR0 : 0 ≤ H / R := by positivity
    have hsq : Real.sqrt ((H / R) ^ d) ≤ Real.sqrt (H ^ d) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hHR0 hHR d)
    have hpk : (H / R) ^ k ≤ H ^ k := pow_le_pow_left₀ hHR0 hHR k
    have hHδ : H ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hRH'.le (by linarith)
    calc scalarRms volume (ball 0 R) (fun x => u x - p x)
        ≤ Real.sqrt ((H / R) ^ d) * (C * H ^ (-δ) * scalarRms volume (ball 0 H) p) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt (H ^ d) * (C * R ^ (-δ) * (Cg * H ^ k * scalarRms volume (ball 0 R) p)) := by
          refine mul_le_mul hsq (mul_le_mul (mul_le_mul_of_nonneg_left hHδ hC) (h3.trans ?_)
            (scalarRms_nonneg _ _) (mul_nonneg hC hRδ)) (mul_nonneg (mul_nonneg hC
              (Real.rpow_nonneg hH0.le _)) (scalarRms_nonneg _ _)) (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hCg) hp0
      _ = Real.sqrt (H ^ d) * Cg * H ^ k * (C * R ^ (-δ) * scalarRms volume (ball 0 R) p) := by
          ring
      _ ≤ (1 + Real.sqrt (H ^ d) * Cg * H ^ k) * (C * R ^ (-δ) * scalarRms volume (ball 0 R) p) :=
          mul_le_mul_of_nonneg_right (by linarith) hM
      _ = _ := by ring

/-- ROUTE DEVIATION (erratum E-T38c-enlarge): the printed prefactor H^{d/2} (AKM 5984-5988) is
too small because the right-hand sides change scale too; the factors are H^{d/2+k} ((i), (ii)) and
H^{d/2+k+1} ((iii)). The printed proof gives `C(s, k, d, Λ)` through `H` (AKM 5987), while the
statement prints `C(k, d, Λ)`.

**Enlarging the constant below `H`, for `(iii)_k`** (AKM 5984-5988): `(iii)_k` above `X ∨ H` gives
`(iii)_k` above `X ≥ 1` with the constant `(C + 1) H^{d/2} H^{k+1}`: `φ = 0` when `R < H`, and the
estimate at `r' = H` when `r < H ≤ R`. -/
private theorem enlarge_iii {a : CoefficientField d Λ} {k : ℕ} {X H C : ℝ} (hX : 1 ≤ X)
    (hH : 1 ≤ H) (hC : 0 ≤ C) (h : SIII a k (max X H) C) :
    SIII a k X ((C + 1) * Real.sqrt (H ^ d) * H ^ (k + 1)) := by
  intro R hR u hu
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hsH : 1 ≤ Real.sqrt (H ^ d) := Real.one_le_sqrt.2 (one_le_pow₀ hH)
  have hHk : 1 ≤ H ^ (k + 1) := one_le_pow₀ hH
  have hu0 := scalarRms_nonneg (d := d) (ball 0 R) u
  by_cases hRH : H ≤ R
  · obtain ⟨φ, hφ, hb⟩ := h R (max_le hR hRH) u hu
    refine ⟨φ, hφ, fun r hr hrR => ?_⟩
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 < r := by linarith
    have hrR0 : 0 ≤ (r / R) ^ (k + 1) := by positivity
    by_cases hrH : max X H ≤ r
    · refine (hb r hrH hrR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hrR0) hu0)
      calc C ≤ (C + 1) * 1 * 1 := by linarith
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsH (by linarith)) hHk zero_le_one
            (by positivity)
    · push Not at hrH
      have hrH' : r < H := by
        rcases lt_max_iff.1 hrH with h' | h'
        · linarith
        · exact h'
      have hmaxH : max X H = H := max_eq_right (by linarith)
      have hmem : MemLp (fun x => u x - φ x) 2 (volume.restrict (ball (0 : Vec d) H)) :=
        (hu.mono hRH).1.sub (hφ.1 H hH0).1
      have h1 := scalarRms_ball_le hr0 hrH'.le hmem
      have h2 := hb H (by rw [hmaxH]) hRH
      have hHR : (H / R) ^ (k + 1) ≤ H ^ (k + 1) * (r / R) ^ (k + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hR0]
        nlinarith
      have hsq : Real.sqrt ((H / r) ^ d) ≤ Real.sqrt (H ^ d) :=
        Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (div_le_self hH0.le hr1) d)
      have hN : 0 ≤ Real.sqrt (H ^ d) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
          scalarRms volume (ball 0 R) u := by positivity
      calc scalarRms volume (ball 0 r) (fun x => u x - φ x)
          ≤ Real.sqrt ((H / r) ^ d) * (C * (H / R) ^ (k + 1) * scalarRms volume (ball 0 R) u) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt (H ^ d) * (C * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (ball 0 R) u) :=
            mul_le_mul hsq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHR hC) hu0)
              (mul_nonneg (mul_nonneg hC (by positivity)) hu0) (Real.sqrt_nonneg _)
        _ = C * (Real.sqrt (H ^ d) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (ball 0 R) u) := by ring
        _ ≤ (C + 1) * (Real.sqrt (H ^ d) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (ball 0 R) u) := mul_le_mul_of_nonneg_right (by linarith) hN
        _ = _ := by ring
  · push Not at hRH
    refine ⟨fun _ => 0, zero_mem_solutionGrowthSpace a k, fun r hr hrR => ?_⟩
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 < r := by linarith
    simp only [sub_zero]
    have hsq : Real.sqrt ((R / r) ^ d) ≤ Real.sqrt (H ^ d) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity)
        ((div_le_self hR0.le hr1).trans hRH.le) d)
    have hone : 1 ≤ H ^ (k + 1) * (r / R) ^ (k + 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [mul_div_assoc', le_div_iff₀ hR0]
      nlinarith
    calc scalarRms volume (ball 0 r) u
        ≤ Real.sqrt ((R / r) ^ d) * scalarRms volume (ball 0 R) u := scalarRms_ball_le hr0 hrR hu.1
      _ ≤ Real.sqrt (H ^ d) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
            scalarRms volume (ball 0 R) u := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          calc Real.sqrt ((R / r) ^ d) ≤ Real.sqrt (H ^ d) * 1 := by rw [mul_one]; exact hsq
            _ ≤ _ := mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg _)
      _ ≤ (C + 1) * (Real.sqrt (H ^ d) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
            scalarRms volume (ball 0 R) u) := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring

/-- The part of degree `k + 1` of a polynomial of degree at most `k + 1`, (3.27). -/
private theorem top_component_le (k : ℕ) :
    ∃ C27 : ℝ, 0 ≤ C27 ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k + 1 → ∀ r : ℝ, 0 < r →
      scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (k + 1) Q)) ≤
        C27 * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) (k + 1)
  refine ⟨C27, hC27, fun Q hQ r hr => ?_⟩
  have hs1 := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 r)
    (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)))
    (fun i _ => scalarRms_nonneg _ _) (by simp : k + 1 ∈ Finset.range (k + 1 + 1))
  exact hs1.trans (h27 Q hQ r hr).2

/-- **Theorem 3.8 with one exponent and one random scale**, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`:
there are `δ(s, d, Λ) ∈ (0, ½]`, constants `C(s, k, d, Λ)` for every `k` and `C(s, d, Λ)`, all
chosen before the law, and, for every law satisfying the assumptions, one random scale `X_s ≥ 1`
with `X_s ≤ O_s(C(s, d, Λ))` such that, for almost every coefficient field and every `k`, the
statements `(i)_k`, `(ii)_k` and `(iii)_k` (3.41) hold above `X_s` with the constant
`C(s, k, d, Λ)`.

`k = 0` is included, stronger than printed (the book's `ℕ` starts at `1`, AKM 927); `(i)`-`(iii)`
at `k = 0` is Theorem 3.3 (`theorem_3_8_zero`). -/
theorem theorem_3_8_uniform (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u) := by
  -- Theorem 3.3, the base case
  obtain ⟨C₀, hC₀, h380⟩ := theorem_3_8_zero hd hΛ hs hsd
  -- (3.50), with the exponent `δ' = 2 / (2n + 1)` of (3.47)
  obtain ⟨δ₀, hδ₀0, -, h50all⟩ := equation_3_50 hd hΛ hs hsd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈1 / δ₀⌉₊ := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hn' : 1 / δ₀ ≤ n := by rw [hn]; exact Nat.le_ceil _
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = 2 / (2 * n + 1) := ⟨_, rfl⟩
  have h2n : (0 : ℝ) < 2 * n + 1 := by positivity
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hδ'δ₀ : δ' ≤ δ₀ := by
    rw [hδ', div_le_iff₀ h2n]
    rw [div_le_iff₀ hδ₀0] at hn'
    nlinarith
  obtain ⟨θ, C5, CX5, hCX5, hθC, h50⟩ := h50all δ' hδ'0 hδ'δ₀
  -- (3.52)
  obtain ⟨γ, hγ, C52, CX52, hCX52, hC52, h352⟩ := equation_3_52 hd hΛ hs hsd
  -- (3.48) above a random scale, with the exponent `δ = γ ∧ δ₀`
  obtain ⟨δ₄, hδ₄0, hδ₄2, h348⟩ := implication_348_random hd hΛ hs hsd
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min γ δ₄ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min hγ hδ₄0
  have hδγ : δ ≤ γ := by rw [hδdef]; exact min_le_left _ _
  have hδ4 : δ ≤ δ₄ := by rw [hδdef]; exact min_le_right _ _
  have hδ2 : δ ≤ 1 / 2 := hδ4.trans hδ₄2
  obtain ⟨θ', C48, Cg, CX48, hCX48, hθC', h348δ⟩ := h348 δ hδ0 hδ4
  obtain ⟨Dk, hDk⟩ : ∃ Dk : ℕ → ℝ, Dk = fun k => (Real.sqrt ((1 / θ' k) ^ d) +
      Cg k * (Real.sqrt ((1 / θ' k) ^ d) + 1) / (1 - θ' k ^ (1 - δ / 2))) *
        θ' k ^ (-((k : ℝ) + 1 - δ / 2)) := ⟨_, rfl⟩
  have hDk0 : ∀ k, 0 ≤ Dk k := fun k => by
    obtain ⟨hθ'0, hθ'1, -, hCg0⟩ := hθC' k
    have h1 : 0 < 1 - θ' k ^ (1 - δ / 2) := by
      have : θ' k ^ (1 - δ / 2) < 1 := Real.rpow_lt_one hθ'0.le (by linarith) (by linarith)
      linarith
    have := Real.rpow_pos_of_pos hθ'0 (-((k : ℝ) + 1 - δ / 2))
    rw [hDk]
    positivity
  -- the conclusions of the four results above, for one coefficient field above `X`
  obtain ⟨G, hG⟩ : ∃ G : CoefficientField d Λ → Mat d → ℝ → Prop, G = fun a A X =>
      (SI a A 0 X C₀ δ ∧ SII a A 0 X C₀ δ ∧ SIIIp a 0 X C₀ δ) ∧
      (∀ (k : ℕ) (r : ℝ), X ≤ r → ∀ v, IsSolutionBall a r v →
        harmonicFlatness A k v (θ k * r) ≤
          1 / 4 * θ k ^ ((k : ℝ) + 1 - δ' / 2) * harmonicFlatness A k v r +
            C5 k * r ^ (-δ') * scalarRms volume (ball 0 r) v) ∧
      (∀ (k : ℕ) (r : ℝ), X ≤ r → ∀ q ∈ harmonicPolys A k, ∃ u, IsSolutionBall a r u ∧
        scalarRms volume (ball 0 r) (fun x => u x - q x) ≤
          C52 k * r ^ (-γ) * scalarRms volume (ball 0 r) q) ∧
      (∀ (k : ℕ) (r₀ C₁ C₂ : ℝ), X ≤ r₀ → 0 ≤ C₁ → 0 ≤ C₂ →
        C48 k * r₀ ^ (-δ) ≤ 1 / 8 * θ' k ^ ((k : ℝ) + 1 - δ / 2) →
        C₂ * r₀ ^ (-δ) * (Real.sqrt ((1 / θ' k) ^ d) + 1) ≤
          1 / 2 * θ' k ^ ((k : ℝ) + 1 - δ / 2) →
        C₂ * r₀ ^ (-δ) ≤ 1 / 2 → C₁ * r₀ ^ (-δ) ≤ 1 / 2 → SI a A k r₀ C₁ δ →
        SII a A k r₀ C₂ δ → SIIIp a k r₀ (Dk k) δ) := ⟨_, rfl⟩
  -- `(i)_k`, `(ii)_k` and `(iii')_k` above `r₀ = X ∨ H(k)`, (3.43), by induction on `k`
  have key : ∀ k : ℕ, ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d) (X : ℝ),
      1 ≤ X → G a A X →
      SI a A k (max X H) C δ ∧ SII a A k (max X H) C δ ∧ SIIIp a k (max X H) C δ := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, C₀, le_rfl, hC₀.le, fun a A X hX hg => ?_⟩
      rw [hG] at hg
      rw [max_eq_left hX]
      exact hg.1
    | succ k ih =>
      obtain ⟨H, C, hH, hC, ih⟩ := ih
      obtain ⟨Cii, hCii, hii⟩ := ii_succ_at (d := d) (Λ := Λ) k hδ0 hδ2 hC hC hC (hC52 (k + 1))
      obtain ⟨C27, hC27, h27⟩ := top_component_le (d := d) k
      obtain ⟨hθ0, hθ1, hC50⟩ := hθC (k + 1 + 1)
      obtain ⟨hθ'0, -, hC480, -⟩ := hθC' (k + 1)
      have hβ : 0 < θ' (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) := Real.rpow_pos_of_pos hθ'0 _
      obtain ⟨H₁, hH₁, hS₁⟩ := exists_scale_rpow_le C (by norm_num : (0 : ℝ) < 1 / 2) hδ0
      obtain ⟨H₂, hH₂, hS₂⟩ := exists_scale_rpow_le (C48 (k + 1))
        (by positivity : 0 < 1 / 8 * θ' (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) hδ0
      obtain ⟨H₃, hH₃, hS₃⟩ := exists_scale_rpow_le (Cii * (Real.sqrt ((1 / θ' (k + 1)) ^ d) + 1))
        (by positivity : 0 < 1 / 2 * θ' (k + 1) ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2)) hδ0
      obtain ⟨CI, hCI⟩ : ∃ CI : ℝ, CI = Cii * C27 + C * (1 + C27) := ⟨_, rfl⟩
      have hCI0 : 0 ≤ CI := by rw [hCI]; positivity
      obtain ⟨H₄, hH₄, hS₄m⟩ := exists_scale_rpow_le (max Cii CI)
        (by norm_num : (0 : ℝ) < 1 / 2) hδ0
      have hS₄ : ∀ r : ℝ, H₄ ≤ r → Cii * r ^ (-δ) ≤ 1 / 2 := fun r hr =>
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by linarith) _)).trans (hS₄m r hr)
      have hS₅ : ∀ r : ℝ, H₄ ≤ r → CI * r ^ (-δ) ≤ 1 / 2 := fun r hr =>
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (by linarith) _)).trans (hS₄m r hr)
      refine ⟨max (max H H₁) (max H₂ (max H₃ H₄)), max (max Cii CI) (Dk (k + 1)),
        le_max_of_le_left (le_max_of_le_left hH), le_max_of_le_right (hDk0 _),
        fun a A X hX hg => ?_⟩
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = max X (max (max H H₁) (max H₂ (max H₃ H₄))) := ⟨_, rfl⟩
      rw [← hr₀]
      have hXr : X ≤ r₀ := by rw [hr₀]; exact le_max_left _ _
      have hr₀1 : 1 ≤ r₀ := hX.trans hXr
      have hmr : max X H ≤ r₀ := by
        rw [hr₀]; exact max_le_max le_rfl (le_max_of_le_left (le_max_left _ _))
      have hH₁r : H₁ ≤ r₀ := by
        rw [hr₀]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
      have hH₂r : H₂ ≤ r₀ := by
        rw [hr₀]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have hH₃r : H₃ ≤ r₀ := by
        rw [hr₀]
        exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      have hH₄r : H₄ ≤ r₀ := by
        rw [hr₀]
        exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
      obtain ⟨hI, hII, hIII⟩ := ih a A X hX hg
      have hm0 : 0 ≤ max X H := by linarith [le_max_left X H]
      have hI' := si_mono hI hm0 hmr le_rfl
      have hII' := sii_mono hII hm0 hmr le_rfl
      have hIII' := siiip_mono hIII hm0 hmr le_rfl
      rw [hG] at hg
      obtain ⟨-, h50a, h52a, h48a⟩ := hg
      -- (3.46)
      have hII1 : SII a A (k + 1) r₀ Cii δ := hii hΛ.le a A r₀ hr₀1 (hS₁ r₀ hH₁r) hI' hII' hIII'
        (fun r hr q hq => by
          obtain ⟨u, hu, hb⟩ := h52a (k + 1) r (hXr.trans hr) q hq
          refine ⟨u, hu, hb.trans ?_⟩
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC52 (k + 1)))
            (scalarRms_nonneg _ _)
          exact Real.rpow_le_rpow_of_exponent_le (hr₀1.trans hr) (by linarith))
      -- (3.47)
      have hI1 : SI a A (k + 1) r₀ CI δ := by
        intro u hu
        obtain ⟨p, hp, hpb⟩ := implication_347 (k := k + 1) (n := n) (A := A) (by omega) hθ0
          (by linarith) hC50.le hn1 hδ' hX hXr (fun r hr v hv => h50a (k + 1 + 1) r hr v hv)
          hC hCii hδ0 h27 hII1 hI' hu
        refine ⟨p, hp, fun R hR => ?_⟩
        have h := hpb R hR
        rwa [min_self, ← hCI] at h
      -- (3.48)
      have hIII1 : SIIIp a (k + 1) r₀ (Dk (k + 1)) δ :=
        h48a (k + 1) r₀ CI Cii hXr hCI0 hCii (hS₂ r₀ hH₂r)
          ((le_of_eq (by ring)).trans (hS₃ r₀ hH₃r)) (hS₄ r₀ hH₄r) (hS₅ r₀ hH₄r) hI1 hII1
      exact ⟨si_mono hI1 (by linarith) le_rfl (le_max_of_le_left (le_max_right _ _)),
        sii_mono hII1 (by linarith) le_rfl (le_max_of_le_left (le_max_left _ _)),
        siiip_mono hIII1 (by linarith) le_rfl (le_max_right _ _)⟩
  -- (3.49): `(iii)_k` above `X ∨ H'(k)`
  have key3 : ∀ k : ℕ, ∃ H C : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d)
      (X : ℝ), 1 ≤ X → G a A X → SIII a k (max X H) C := by
    intro k
    obtain ⟨H, C, hH, hC, hk⟩ := key (k + 1)
    obtain ⟨H₅, hH₅, hS₅⟩ := exists_scale_rpow_le C (by norm_num : (0 : ℝ) < 1 / 2) hδ0
    obtain ⟨C27, hC27, h27⟩ := top_component_le (d := d) k
    refine ⟨max H H₅, C + 2 * (1 + C) * C27 * (1 + C), le_max_of_le_left hH, by positivity,
      fun a A X hX hg => ?_⟩
    obtain ⟨hI, hII, hIII⟩ := hk a A X hX hg
    have hm : max X H ≤ max X (max H H₅) := max_le_max le_rfl (le_max_left _ _)
    have hm0 : 0 ≤ max X H := by linarith [le_max_left X H]
    have hr1 : 1 ≤ max X (max H H₅) := hX.trans (le_max_left _ _)
    intro R hR u hu
    exact implication_349 (k := k) (A := A) (δ₃ := δ) hr1 hC hC hC hC27 hδ0 hδ0 (by linarith)
      (hS₅ _ ((le_max_right H H₅).trans (le_max_right _ _))) h27
      (siiip_mono hIII hm0 hm le_rfl) (si_mono hI hm0 hm le_rfl) (sii_mono hII hm0 hm le_rfl) hR hu
  -- the constants, before the law, enlarged below `H(k)`
  choose H C hH hC hkey using key
  choose H3 C3 hH3 hC3 hkey3 using key3
  choose Cgr hCgr hgrow using fun k : ℕ => scalarRms_poly_growth (d := d) k
  have hE3 : ∀ k, 0 ≤ (C3 k + 1) * Real.sqrt (H3 k ^ d) * H3 k ^ (k + 1) := fun k =>
    mul_nonneg (mul_nonneg (by linarith [hC3 k]) (Real.sqrt_nonneg _))
      (pow_nonneg (by linarith [hH3 k]) _)
  refine ⟨δ, hδ0, hδ2, fun k => max (C k * (1 + Real.sqrt (H k ^ d) * Cgr k * H k ^ k))
      ((C3 k + 1) * Real.sqrt (H3 k ^ d) * H3 k ^ (k + 1)),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max C₀ CX5) ((2 : ℝ) ^ s⁻¹ * max CX52 CX48),
    fun k => le_max_of_le_right (hE3 k), by positivity, fun P hP => ?_⟩
  obtain ⟨X₀, hX₀os, hX₀1, hX₀ae⟩ := h380 P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h50 P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := h352 P hP
  obtain ⟨X₄, hX₄os, hX₄1, hX₄ae⟩ := h348δ P hP
  refine ⟨fun a => max (max (X₀ a) (X₅ a)) (max (X₂ a) (X₄ a)),
    osBound_max (osBound_max hX₀os hX₅os) (osBound_max hX₂os hX₄os),
    fun a => le_max_of_le_left (le_max_of_le_left (hX₀1 a)), ?_⟩
  filter_upwards [hX₀ae, hX₅ae, hX₂ae, hX₄ae] with a ha0 ha5 ha2 ha4
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = max (max (X₀ a) (X₅ a)) (max (X₂ a) (X₄ a)) := ⟨_, rfl⟩
  rw [← hXs]
  have hX0s : X₀ a ≤ Xs := by rw [hXs]; exact le_max_of_le_left (le_max_left _ _)
  have hX5s : X₅ a ≤ Xs := by rw [hXs]; exact le_max_of_le_left (le_max_right _ _)
  have hX2s : X₂ a ≤ Xs := by rw [hXs]; exact le_max_of_le_right (le_max_left _ _)
  have hX4s : X₄ a ≤ Xs := by rw [hXs]; exact le_max_of_le_right (le_max_right _ _)
  have hXs1 : 1 ≤ Xs := (hX₀1 a).trans hX0s
  have hg : G a (homogenizedMatrix P) Xs := by
    rw [hG]
    refine ⟨level_zero (hX₀1 a) hX0s hC₀.le hδ0.le ha0.1 ha0.2.1 ha0.2.2,
      fun k r hr v hv => ha5 k r (hX5s.trans hr) v hv,
      fun k r hr q hq => ha2 k r (hX2s.trans hr) q hq,
      fun k r₀ C₁ C₂ hr h0 h1 h2 h3 h4 h5 hi hii => ?_⟩
    rw [hDk]
    exact ha4 k r₀ C₁ C₂ (hX4s.trans hr) h0 h1 h2 h3 h4 h5 hi hii
  intro k
  obtain ⟨hI, hII, -⟩ := hkey k a _ Xs hXs1 hg
  have hIII := enlarge_iii hXs1 (hH3 k) (hC3 k) (hkey3 k a _ Xs hXs1 hg)
  have hle : ∀ (f p : Vec d → ℝ) (R : ℝ), Xs ≤ R →
      scalarRms volume (ball 0 R) f ≤
        C k * (1 + Real.sqrt (H k ^ d) * Cgr k * H k ^ k) * R ^ (-δ) *
          scalarRms volume (ball 0 R) p →
      scalarRms volume (ball 0 R) f ≤
        max (C k * (1 + Real.sqrt (H k ^ d) * Cgr k * H k ^ k))
          ((C3 k + 1) * Real.sqrt (H3 k ^ d) * H3 k ^ (k + 1)) * R ^ (-δ) *
            scalarRms volume (ball 0 R) p := fun f p R hR h =>
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _))
  refine ⟨fun u hu => ?_, fun p hp => ?_, siii_mono hIII (by linarith) (le_max_right _ _)⟩
  · obtain ⟨p, hp, hb⟩ := hI u hu
    exact ⟨p, hp, fun R hR => hle _ _ R hR (enlarge_poly hXs1 (hH k) (hC k) hδ0.le (hCgr k)
      (hgrow k) (fun R' hR' => (hu.1 R' hR').1) hp hb R hR)⟩
  · obtain ⟨u, hu, hb⟩ := hII p hp
    exact ⟨u, hu, fun R hR => hle _ _ R hR (enlarge_poly hXs1 (hH k) (hC k) hδ0.le (hCgr k)
      (hgrow k) (fun R' hR' => (hu.1 R' hR').1) hp hb R hR)⟩

end QSH
