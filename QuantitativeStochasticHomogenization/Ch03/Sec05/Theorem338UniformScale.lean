import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication348Steps

/-!
# Theorem 3.38 with one scale: the per-field statements on `H_e` (plan row H14a)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), the pieces of the proof of Theorem 3.8 with one exponent and one random scale
(AKM 5974-5988, model `theorem_3_8_uniform`, Ch03/Sec03/Theorem38UniformScale.lean) on the half
balls `E_r = B_r ∩ H_e`, for one coefficient field above a deterministic radius `r₀`:

* `SIh`, `SIIh`, `SIIIph`, `SIIIh`: `(i)_k`, `(ii)_k` (with the trace clause of the filled gap
  G9), `(iii')_k` (zero data, zero-trace corrections, G9) and the frozen `(iii)_k` (3.149) above
  `r₀`, as the model's `SI`, `SII`, `SIIIp`, `SIII`; the mono lemmas in `r₀` and the constant.
* `level_zero_halfSpace`: `k = 0`, from the per-field conclusions of
  `HalfSpace338.statementI_zero` and `HalfSpace338.statementIIIPrime_zero` (as the model's
  `level_zero`; `(ii)₀` as in `halfStatements_zero`).
* `ii_succ_at_halfSpace`: (3.46) above `r₀`, the deterministic core of
  `statementII_succ_halfSpace` (as the model's `ii_succ_at`).
* `enlarge_poly_halfSpace`, `enlarge_iii_halfSpace`: the enlargement of the constants below a
  deterministic `H` (AKM 5984-5988), as the model's `enlarge_poly`, `enlarge_iii`; for `(iii)_k`
  the data term of (3.149) is carried.

ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 3.38): the printed prefactor
H^{d/2} (AKM 5984-5988) is too small because the right-hand sides change scale too; the factors
are H^{d/2+k} ((i), (ii)) and H^{d/2+k+1} ((iii)). The constants are `C(s, k, d, Λ)` through
`H` (AKM 5987), while the statement prints `C(k, d, Λ)`.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace338 HalfSpace346 HalfSpace348

variable {n : ℕ} {Λ : ℝ}

/-! ## The statements for one field above a deterministic radius -/

/-- `(i)_k` (3.148) on half balls for one coefficient field above a deterministic radius `r₀`. -/
def SIh (a : CoefficientField (n + 1) Λ) (A : Mat (n + 1)) (e : Vec (n + 1)) (k : ℕ)
    (r₀ C δ : ℝ) : Prop :=
  ∀ u ∈ halfSpaceGrowthSpace a e k, ∃ p ∈ halfSpaceHarmonicSpace A e k, ∀ R : ℝ, r₀ ≤ R →
    scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
      C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p

/-- `(ii)_k` on half balls for one coefficient field above a deterministic radius `r₀`, with the
trace clause of the filled gap G9 (as `HalfStatementII`): the solution has the trace of every
`q ∈ Ā_k` with `p = q` a.e. on `H_e`. -/
def SIIh (a : CoefficientField (n + 1) Λ) (A : Mat (n + 1)) (e : Vec (n + 1)) (k : ℕ)
    (r₀ C δ : ℝ) : Prop :=
  ∀ p ∈ halfSpaceHarmonicSpace A e k, ∃ u ∈ halfSpaceGrowthSpace a e k,
    (∀ q ∈ harmonicPolys A k, p =ᵐ[volume.restrict (halfSpace e)] q →
      ∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R q u) ∧
    ∀ R : ℝ, r₀ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
      C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p

/-- `(iii')_k` on half balls for one coefficient field above a deterministic radius `r₀`: zero
data and zero-trace corrections (the body of `HalfStatementIIIPrime`, filled gap G9). -/
def SIIIph (a : CoefficientField (n + 1) Λ) (e : Vec (n + 1)) (k : ℕ) (r₀ C δ : ℝ) : Prop :=
  ∀ R : ℝ, r₀ ≤ R → ∀ w, IsSolutionHalfBall a e R (fun _ => 0) w →
    ∃ φ ∈ halfSpaceGrowthSpace a e k,
      (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun _ => 0) φ) ∧
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - φ x) ≤
          C * (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R ∩ halfSpace e) w

/-- `(iii)_k` (3.149) on half balls for one coefficient field above a deterministic radius `r₀`
(the body of the frozen `Theorem338Statement`, constant `Cγ γ`). -/
def SIIIh (a : CoefficientField (n + 1) Λ) (e : Vec (n + 1)) (k : ℕ) (r₀ : ℝ)
    (Cγ : ℝ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ R : ℝ, r₀ ≤ R →
    ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g →
    ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      H1 (ball 0 R ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
        (fun x => G x - gradient g x) →
      ∃ φ ∈ halfSpaceGrowthSpace a e k, ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x)) ≤
          ENNReal.ofReal (Cγ γ * (r / R) ^ (k + 1) *
              scalarRms volume (ball 0 R ∩ halfSpace e) u) +
            ENNReal.ofReal (Cγ γ * R ^ ((k : ℝ) + γ)) *
              iteratedHolderSeminorm k γ (ball 0 R ∩ frontier (halfSpace e)) g

/-- `SIh` is monotone in the radius `r₀` and the constant. -/
theorem sih_mono {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)} {e : Vec (n + 1)} {k : ℕ}
    {r₀ r₁ C C' δ : ℝ} (h : SIh a A e k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') :
    SIh a A e k r₁ C' δ := by
  intro u hu
  obtain ⟨p, hp, hb⟩ := h u hu
  exact ⟨p, hp, fun R hR => (hb R (hr.trans hR)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _))⟩

/-- `SIIh` is monotone in the radius `r₀` and the constant. -/
theorem siih_mono {a : CoefficientField (n + 1) Λ} {A : Mat (n + 1)} {e : Vec (n + 1)} {k : ℕ}
    {r₀ r₁ C C' δ : ℝ} (h : SIIh a A e k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') :
    SIIh a A e k r₁ C' δ := by
  intro p hp
  obtain ⟨u, hu, htr, hb⟩ := h p hp
  exact ⟨u, hu, htr, fun R hR => (hb R (hr.trans hR)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _))⟩

/-- `SIIIph` is monotone in the radius `r₀` and the constant. -/
theorem siiiph_mono {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)} {k : ℕ}
    {r₀ r₁ C C' δ : ℝ} (h : SIIIph a e k r₀ C δ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁) (hC : C ≤ C') :
    SIIIph a e k r₁ C' δ := by
  intro R hR w hw
  obtain ⟨φ, hφ, htr, hb⟩ := h R (hr.trans hR) w hw
  exact ⟨φ, hφ, htr, fun r hr' hrR => (hb r (hr.trans hr') hrR).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (scalarRms_nonneg _ _))⟩

/-- `SIIIh` is monotone in the radius `r₀` and the constant. -/
theorem siiih_mono {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)} {k : ℕ}
    {r₀ r₁ : ℝ} {Cγ Cγ' : ℝ → ℝ} (h : SIIIh a e k r₀ Cγ) (h0 : 0 ≤ r₀) (hr : r₀ ≤ r₁)
    (hC : ∀ γ, Cγ γ ≤ Cγ' γ) : SIIIh a e k r₁ Cγ' := by
  intro γ hγ0 hγ1 R hR g hg u G hG hdiv hvan
  obtain ⟨φ, hφ, hb⟩ := h γ hγ0 hγ1 R (hr.trans hR) g hg u G hG hdiv hvan
  refine ⟨φ, hφ, fun r hr' hrR => (hb r (hr.trans hr') hrR).trans ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hr0 : 0 ≤ r := by linarith
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC γ) (by positivity)) (scalarRms_nonneg _ _)))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hC γ) (Real.rpow_nonneg hR0 _))) le_rfl)

/-! ## The base case -/

/-- **The base case above `X ⩾ X₀`** (the model's `level_zero`), from the per-field conclusions
of `HalfSpace338.statementI_zero` (`h1`) and `HalfSpace338.statementIIIPrime_zero` (`h3`, used
with the data `c = 0` and the correction `φ = 0`); `(ii)₀` as in `halfStatements_zero`: `p = q`
a.e. on `H_e` with `q ∈ Ā_0` constant (G3), and `u = q`. -/
theorem level_zero_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) {A : Mat (n + 1)}
    (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {a : CoefficientField (n + 1) Λ} {X₀ X C₀ δ : ℝ} (hX : X₀ ≤ X) (hX1 : 1 ≤ X)
    (hC₀ : 0 ≤ C₀)
    (h1 : ∀ u ∈ halfSpaceGrowthSpace a e 0, ∃ p ∈ halfSpaceHarmonicSpace A e 0,
      ∀ δ C : ℝ, 0 ≤ C → ∀ R : ℝ, X₀ ≤ R →
        scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
          C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p)
    (h3 : ∀ R : ℝ, X₀ ≤ R → ∀ (c : ℝ) (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      H1 (ball 0 R ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - c) G →
      ∀ r : ℝ, X₀ ≤ r → r ≤ R →
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - c) ≤
          C₀ * (r / R) ^ (1 - δ / 2) *
            scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - c)) :
    SIh a A e 0 X C₀ δ ∧ SIIh a A e 0 X C₀ δ ∧ SIIIph a e 0 X C₀ δ := by
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR w hw => ?_⟩
  · obtain ⟨p, hp, hb⟩ := h1 u hu
    exact ⟨p, hp, fun R hR => hb δ C₀ hC₀ R (hX.trans hR)⟩
  · obtain ⟨q, hq, hpq, -⟩ :=
      exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hp
    obtain ⟨c, hc⟩ := eq_const_of_mem_harmonicPolys_zero hq
    have hqc : q = fun _ => c := funext hc
    refine ⟨fun _ => c, const_mem_halfSpaceGrowthSpace a he 0 c,
      fun q' hq' hpq' R _ => ?_, fun R hR => ?_⟩
    · rw [← eq_of_ae_eq_halfSpace he hq hq' (hpq.symm.trans hpq'), hqc]
      exact isSolutionHalfBall_const a e R c
    · have h00 : scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => c - p x) =
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun _ => (0 : ℝ)) :=
        scalarRms_halfBall_congr (by filter_upwards [hpq] with x hx; rw [hx, hc, sub_self]) R
      rw [h00]
      have hz : scalarRms volume (ball 0 R ∩ halfSpace e) (fun _ => (0 : ℝ)) = 0 := by
        unfold scalarRms
        simp
      rw [hz]
      exact mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (by linarith) _)) (scalarRms_nonneg _ _)
  · obtain ⟨G, hG1, hGdiv, hGvan⟩ := hw
    have hv : VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => w x - 0) G := by
      simpa [HalfSpace338.gradient_const_eq_zero] using hGvan
    refine ⟨fun _ => 0, zero_mem_halfSpaceGrowthSpace a e 0,
      fun R' _ => isSolutionHalfBall_const a e R' 0, fun r hr hrR => ?_⟩
    simpa using h3 R (hX.trans hR) 0 w G hG1 hGdiv hv r (hX.trans hr) hrR

/-! ## (3.46) above a deterministic radius -/

/-- **(3.46) on half balls above a deterministic radius** (the model's `ii_succ_at`; the
deterministic core of `statementII_succ_halfSpace`): `(i)_k`, `(ii)_k` and `(iii')_k` above `r₀`,
with `C₁ r₀^{-δ} ⩽ ½` and (3.52) for `k + 1` above `r₀`, give `(ii)_{k+1}` above `r₀`; the
constant is chosen before the coefficient field. Step by step as `statementII_succ_halfSpace`:
`p = q` a.e. on `H_e` with `q ∈ Ā_{k+1}` (G3), `q` = (part of degree `⩽ k`, by `(ii)_k`) +
(part of degree `k + 1`, by `implication_346_homogeneous_halfSpace` and `dyadic_bound`), the sum
by `sum_bound`; the trace of the sum is `q` (G9). -/
theorem ii_succ_at_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ) (k : ℕ) {δ C₁ C₂ C₃ C₅₂ : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₅₂ : 0 ≤ C₅₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField (n + 1) Λ) (A : Mat (n + 1)),
      HomogenizedMatrixBounds A Λ → ∀ e : Vec (n + 1), euclideanNorm e = 1 →
      ∀ r₀ : ℝ, 1 ≤ r₀ → C₁ * r₀ ^ (-δ) ≤ 1 / 2 →
      SIh a A e k r₀ C₁ δ → SIIh a A e k r₀ C₂ δ → SIIIph a e k r₀ C₃ δ →
      (∀ r : ℝ, r₀ ≤ r → ∀ q ∈ harmonicPolys A (k + 1), ∃ u, IsSolutionHalfBall a e r q u ∧
        scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - q x) ≤
          C₅₂ * r ^ (-δ) * scalarRms volume (ball 0 r ∩ halfSpace e) q) →
      SIIh a A e (k + 1) r₀ C δ := by
  obtain ⟨C27, hC27, h27⟩ := growth_halfSpaceHarmonicSpace hd hΛ k
  obtain ⟨K, hK, h346⟩ := implication_346_homogeneous_halfSpace (n := n) (k := k + 1) (by omega)
    hδ0 (by linarith) hC₅₂ hC₃ hC27
  obtain ⟨Cc, hCc, hcomp⟩ := scalarRms_homogeneousComponents_halfBall (n := n) (k + 1)
  refine ⟨2 ^ (((n + 1 : ℕ) : ℝ) / 2) * K * 2 ^ (k + 1) * Cc + C₂ * (1 + Cc), by positivity, ?_⟩
  intro a A hA e he r₀ hr₀1 hsmall hi hii hiii h52 p hp
  have hr₀ : 0 < r₀ := by linarith
  -- (3.143): `p = q` a.e. on `H_e`, `q ∈ Ā_{k+1}`; the parts of `q`
  obtain ⟨q, hq, hpq, -⟩ := exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hp
  obtain ⟨⟨Q, hQ, hQe⟩, -⟩ := id hq
  have hqA := homogeneousComponent_mem_harmonicPolys hq hQ hQe (k + 1)
  have hqhom : ∀ t : ℝ, 0 < t → ∀ x, eval (t • x) (homogeneousComponent (k + 1) Q) =
      t ^ (k + 1) * eval x (homogeneousComponent (k + 1) Q) :=
    fun t _ x => PDE.eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous (k + 1) Q) t x
  have hLA : (fun x => ∑ m ∈ Finset.range (k + 1), eval x (homogeneousComponent m Q)) ∈
      harmonicPolys A k :=
    finset_sum_mem_harmonicPolys _ fun m hm => harmonicPolys_mono
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      (homogeneousComponent_mem_harmonicPolys hq hQ hQe m)
  have hqdec : ∀ x, q x = (∑ m ∈ Finset.range (k + 1), eval x (homogeneousComponent m Q)) +
      eval x (homogeneousComponent (k + 1) Q) := fun x => by
    rw [hQe x, eval_eq_sum_homogeneousComponent hQ, Finset.sum_range_succ]
  -- the part of degree `k + 1`, by (3.46) on half balls
  obtain ⟨uq, huq, huqtr, hbq⟩ := h346 hΛ a A e he
    (fun x => eval x (homogeneousComponent (k + 1) Q)) hqA hqhom r₀ C₁ hr₀ hC₁ hsmall
    (fun r hr => h52 r hr _ hqA)
    (fun R hR w hw => by
      obtain ⟨φ, hφ, hφtr, hb⟩ := hiii R hR w hw
      refine ⟨φ, hφ, hφtr, fun r hr hrR => ?_⟩
      have e : ((k + 1 : ℕ) : ℝ) - δ / 2 = (k : ℝ) + 1 - δ / 2 := by push_cast; ring
      rw [e]
      exact hb r hr hrR)
    (fun φ hφ => hi φ hφ)
    (fun p' hp' t ρ hρ ht => h27 A hA e he p' hp' t ρ hρ ht)
  -- the part of degree at most `k`, by `(ii)_k`
  obtain ⟨v, hv, hvtr, hbv⟩ := hii _ (mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hLA)
  have hvtr' := hvtr _ hLA Filter.EventuallyEq.rfl
  refine ⟨fun x => uq x + v x,
    add_mem_halfSpaceGrowthSpace huq (halfSpaceGrowthSpace_succ hv), ?_, fun R hR => ?_⟩
  · -- the trace of `u` is `q`
    intro q' hq' hpq' R hR
    rw [← eq_of_ae_eq_halfSpace he hq hq' (hpq.symm.trans hpq'),
      show q = fun x => eval x (homogeneousComponent (k + 1) Q) +
        ∑ m ∈ Finset.range (k + 1), eval x (homogeneousComponent m Q) from
        funext fun x => by rw [hqdec x, add_comm]]
    exact (huqtr R hR).add (differentiable_of_mem_harmonicPolys hqA)
      (differentiable_of_mem_harmonicPolys hLA) (hvtr' R hR)
  · have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
    have hL2 : ∀ {f : Vec (n + 1) → ℝ} {g : Vec (n + 1) → ℝ},
        (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R g f) →
        ∀ r : ℝ, 0 < r → MemLp f 2 (volume.restrict (ball 0 r ∩ halfSpace e)) := fun h r hr =>
      memLp_of_isSolutionHalfBall (h r hr)
    have hsub : ∀ {f : Vec (n + 1) → ℝ}, MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) R)) →
        MemLp f 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := fun h =>
      h.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hqL2 : MemLp q 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := by
      rw [show q = fun x => eval x Q from funext hQe]; exact (memLp_eval_halfBall Q e R).1
    have hct : scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent (k + 1) Q)) ≤
        Cc * scalarRms volume (ball 0 R ∩ halfSpace e) q := by
      have h := (hcomp e he Q hQ R hR0).2
      have hs1 := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent m Q)))
        (fun i _ => scalarRms_nonneg _ _) (by simp : k + 1 ∈ Finset.range (k + 1 + 1))
      rw [show (fun x => eval x Q) = q from funext fun x => (hQe x).symm] at h
      exact hs1.trans h
    have hb := sum_bound hqdec hqL2 (hsub (hLA.2 R hR0).1) (hsub (hqA.2 R hR0).1)
      (hL2 huqtr R hR0) (hL2 hvtr' R hR0) (by positivity) hC₂ (hr₀1.trans hR) le_rfl hct
      (dyadic_bound he hqhom (fun r _ => (memLp_eval_halfBall _ e r).1)
        (hL2 huqtr) hr₀ hK hδ0.le hbq hR) (hbv R hR)
    rw [scalarRms_halfBall_congr hpq R,
      scalarRms_halfBall_congr (g := fun x => uq x + v x - q x)
        (by filter_upwards [hpq] with x hx; rw [hx]) R]
    exact hb.trans_eq (by ring)

/-! ## The enlargement below `H` -/

/-- ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 3.38): the printed prefactor
H^{d/2} (AKM 5984-5988) is too small because the right-hand sides change scale too; the factor
is H^{d/2+k}, and the constants are `C(s, k, d, Λ)` through `H` (AKM 5987), while the statement
prints `C(k, d, Λ)`.

**Enlarging the constant below `H`, for `(i)_k` and `(ii)_k` on half balls** (the model's
`enlarge_poly`): an estimate `‖u - p‖_{L̲²(E_R)} ⩽ C R^{-δ} ‖p‖_{L̲²(E_R)}` for `R ⩾ X ∨ H` holds
for `R ⩾ X ⩾ 1` with the constant `C (1 + H^{d/2} C_g H^k)`, `C_g` the constant of the growth of
`p` on half balls (`growth_halfSpaceHarmonicSpace`). -/
theorem enlarge_poly_halfSpace {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    {u p : Vec (n + 1) → ℝ} {X H C δ Cg : ℝ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hCg : 0 ≤ Cg)
    (hgrow : ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t → scalarRms volume (ball 0 (t * ρ) ∩ halfSpace e) p ≤
      Cg * t ^ k * scalarRms volume (ball 0 ρ ∩ halfSpace e) p)
    (hmem : MemLp (fun x => u x - p x) 2 (volume.restrict (ball (0 : Vec (n + 1)) H ∩ halfSpace e)))
    (hb : ∀ R : ℝ, max X H ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
      C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) (R : ℝ) (hR : X ≤ R) :
    scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
      C * (1 + H ^ (((n + 1 : ℕ) : ℝ) / 2) * Cg * H ^ k) * R ^ (-δ) *
        scalarRms volume (ball 0 R ∩ halfSpace e) p := by
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hRδ : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR0.le _
  have hp0 := scalarRms_nonneg (d := n + 1) (ball 0 R ∩ halfSpace e) p
  have hK : 0 ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * Cg * H ^ k := by positivity
  have hM : 0 ≤ C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p :=
    mul_nonneg (mul_nonneg hC hRδ) hp0
  by_cases hRH : max X H ≤ R
  · refine (hb R hRH).trans ?_
    have : C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p ≤
        (1 + H ^ (((n + 1 : ℕ) : ℝ) / 2) * Cg * H ^ k) *
          (C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) :=
      le_mul_of_one_le_left hM (by linarith)
    exact this.trans (le_of_eq (by ring))
  · push Not at hRH
    have hRH' : R < H := by
      rcases lt_max_iff.1 hRH with h | h
      · linarith
      · exact h
    have hmaxH : max X H = H := max_eq_right (by linarith)
    have h1 := scalarRms_halfBall_dir_le he hR0 hRH'.le hmem.integrable_sq
    have h2 := hb H (by rw [hmaxH])
    have h3 : scalarRms volume (ball 0 H ∩ halfSpace e) p ≤
        Cg * (H / R) ^ k * scalarRms volume (ball 0 R ∩ halfSpace e) p := by
      have h := hgrow (H / R) R hR0 (by rw [le_div_iff₀ hR0]; linarith)
      rwa [div_mul_cancel₀ _ hR0.ne'] at h
    have hHR : H / R ≤ H := div_le_self hH0.le hR1
    have hHR0 : 0 ≤ H / R := by positivity
    have hsq : (H / R) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow hHR0 hHR (by positivity)
    have hpk : (H / R) ^ k ≤ H ^ k := pow_le_pow_left₀ hHR0 hHR k
    have hHδ : H ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hRH'.le (by linarith)
    calc scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x)
        ≤ (H / R) ^ (((n + 1 : ℕ) : ℝ) / 2) *
            (C * H ^ (-δ) * scalarRms volume (ball 0 H ∩ halfSpace e) p) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * (C * R ^ (-δ) *
            (Cg * H ^ k * scalarRms volume (ball 0 R ∩ halfSpace e) p)) := by
          refine mul_le_mul hsq (mul_le_mul (mul_le_mul_of_nonneg_left hHδ hC) (h3.trans ?_)
            (scalarRms_nonneg _ _) (mul_nonneg hC hRδ)) (mul_nonneg (mul_nonneg hC
              (Real.rpow_nonneg hH0.le _)) (scalarRms_nonneg _ _)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hCg) hp0
      _ = H ^ (((n + 1 : ℕ) : ℝ) / 2) * Cg * H ^ k *
            (C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) := by ring
      _ ≤ (1 + H ^ (((n + 1 : ℕ) : ℝ) / 2) * Cg * H ^ k) *
            (C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) :=
          mul_le_mul_of_nonneg_right (by linarith) hM
      _ = _ := by ring

/-- The `ENNReal` form of (3.149) after a change of radius: if `a₁ ⩽ M a₂` and `a₂` satisfies
(3.149) with the constant `C`, and `M` times each term is below the term with `C'`, then `a₁`
satisfies (3.149) with the constant `C'`. -/
private theorem ennreal_iii_le {a₁ a₂ M U C C' t t' ρ : ℝ} {D : ENNReal} (hM : 0 ≤ M)
    (h1 : a₁ ≤ M * a₂)
    (h2 : ENNReal.ofReal a₂ ≤ ENNReal.ofReal (C * t * U) + ENNReal.ofReal (C * ρ) * D)
    (h3 : M * (C * t * U) ≤ C' * t' * U) (h4 : M * (C * ρ) ≤ C' * ρ) :
    ENNReal.ofReal a₁ ≤ ENNReal.ofReal (C' * t' * U) + ENNReal.ofReal (C' * ρ) * D := by
  calc ENNReal.ofReal a₁ ≤ ENNReal.ofReal M * ENNReal.ofReal a₂ := by
        rw [← ENNReal.ofReal_mul hM]; exact ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (C * t * U) + ENNReal.ofReal (C * ρ) * D) :=
        mul_le_mul' le_rfl h2
    _ = ENNReal.ofReal (M * (C * t * U)) + ENNReal.ofReal (M * (C * ρ)) * D := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hM]
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal h3)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal h4) le_rfl)

/-- ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 3.38): the printed prefactor
H^{d/2} (AKM 5984-5988) is too small because the right-hand sides change scale too; the factor
is H^{d/2+k+1}, and the constants are `C(s, k, γ, d, Λ)` through `H` (AKM 5987), while the
statement prints `C(k, γ, d, Λ)`.

**Enlarging the constant below `H`, for `(iii)_k` on half balls** (the model's `enlarge_iii`):
`(iii)_k` (3.149) above `X ∨ H` gives `(iii)_k` above `X ⩾ 1` with the constant
`(Cγ γ + 1) H^{d/2} H^{k+1}`: `φ = 0` when `R < H`, and the estimate at `r' = H` when
`r < H ⩽ R`; the data term is carried with the same factor. -/
theorem enlarge_iii_halfSpace {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {k : ℕ} {X H : ℝ} {Cγ : ℝ → ℝ} (hX : 1 ≤ X) (hH : 1 ≤ H)
    (hC : ∀ γ, 0 ≤ Cγ γ) (h : SIIIh a e k (max X H) Cγ) :
    SIIIh a e k X (fun γ => (Cγ γ + 1) * H ^ (((n + 1 : ℕ) : ℝ) / 2) * H ^ (k + 1)) := by
  intro γ hγ0 hγ1 R hR g hg u G hG hdiv hvan
  beta_reduce
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hsH : 1 ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) := Real.one_le_rpow hH (by positivity)
  have hHk : 1 ≤ H ^ (k + 1) := one_le_pow₀ hH
  have hu0 := scalarRms_nonneg (d := n + 1) (ball 0 R ∩ halfSpace e) u
  have hCγ := hC γ
  have hC' : Cγ γ ≤ (Cγ γ + 1) * H ^ (((n + 1 : ℕ) : ℝ) / 2) * H ^ (k + 1) :=
    calc Cγ γ ≤ (Cγ γ + 1) * 1 * 1 := by linarith
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsH (by linarith)) hHk zero_le_one
          (by positivity)
  by_cases hRH : H ≤ R
  · obtain ⟨φ, hφ, hb⟩ := h γ hγ0 hγ1 R (max_le hR hRH) g hg u G hG hdiv hvan
    refine ⟨φ, hφ, fun r hr hrR => ?_⟩
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 < r := by linarith
    have hrR0 : 0 ≤ (r / R) ^ (k + 1) := by positivity
    have hRγ : 0 ≤ R ^ ((k : ℝ) + γ) := Real.rpow_nonneg hR0.le _
    by_cases hrH : max X H ≤ r
    · refine (hb r hrH hrR).trans (add_le_add (ENNReal.ofReal_le_ofReal ?_)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hrR0) hu0
      · exact mul_le_mul_of_nonneg_right hC' hRγ
    · push Not at hrH
      have hrH' : r < H := by
        rcases lt_max_iff.1 hrH with h' | h'
        · linarith
        · exact h'
      have hmaxH : max X H = H := max_eq_right (by linarith)
      have hmem : MemLp (fun x => u x - φ x) 2
          (volume.restrict (ball (0 : Vec (n + 1)) H ∩ halfSpace e)) :=
        (memLp_halfBall_mono hG.1 hRH).sub (memLp_of_mem_halfSpaceGrowthSpace hφ hH0)
      have h1 := scalarRms_halfBall_dir_le he hr0 hrH'.le hmem.integrable_sq
      have h2 := hb H (by rw [hmaxH]) hRH
      have hHR : (H / R) ^ (k + 1) ≤ H ^ (k + 1) * (r / R) ^ (k + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hR0]
        nlinarith
      have hsq : (H / r) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hH0.le hr1) (by positivity)
      have hM0 : 0 ≤ (H / r) ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
      refine ennreal_iii_le hM0 h1 h2 ?_ ?_
      · calc (H / r) ^ (((n + 1 : ℕ) : ℝ) / 2) * (Cγ γ * (H / R) ^ (k + 1) *
              scalarRms volume (ball 0 R ∩ halfSpace e) u)
            ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * (Cγ γ * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
              scalarRms volume (ball 0 R ∩ halfSpace e) u) :=
              mul_le_mul hsq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHR hCγ) hu0)
                (by positivity) (by positivity)
          _ ≤ (Cγ γ + 1) * H ^ (((n + 1 : ℕ) : ℝ) / 2) * H ^ (k + 1) * (r / R) ^ (k + 1) *
              scalarRms volume (ball 0 R ∩ halfSpace e) u := by
              have hN : 0 ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * H ^ (k + 1) * (r / R) ^ (k + 1) *
                  scalarRms volume (ball 0 R ∩ halfSpace e) u := by positivity
              nlinarith
      · calc (H / r) ^ (((n + 1 : ℕ) : ℝ) / 2) * (Cγ γ * R ^ ((k : ℝ) + γ))
            ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * (Cγ γ * R ^ ((k : ℝ) + γ)) :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ ≤ (Cγ γ + 1) * H ^ (((n + 1 : ℕ) : ℝ) / 2) * H ^ (k + 1) * R ^ ((k : ℝ) + γ) := by
              have hN : 0 ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * R ^ ((k : ℝ) + γ) := by positivity
              have hN2 : 0 ≤ (Cγ γ + 1) * (H ^ (((n + 1 : ℕ) : ℝ) / 2) * R ^ ((k : ℝ) + γ)) :=
                by positivity
              nlinarith
  · push Not at hRH
    refine ⟨fun _ => 0, zero_mem_halfSpaceGrowthSpace a e k, fun r hr hrR => ?_⟩
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 < r := by linarith
    simp only [sub_zero]
    have hsq : (R / r) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) ((div_le_self hR0.le hr1).trans hRH.le) (by positivity)
    have hone : 1 ≤ H ^ (k + 1) * (r / R) ^ (k + 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [mul_div_assoc', le_div_iff₀ hR0]
      nlinarith
    refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
    calc scalarRms volume (ball 0 r ∩ halfSpace e) u
        ≤ (R / r) ^ (((n + 1 : ℕ) : ℝ) / 2) * scalarRms volume (ball 0 R ∩ halfSpace e) u :=
          scalarRms_halfBall_dir_le he hr0 hrR hG.1.integrable_sq
      _ ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
            scalarRms volume (ball 0 R ∩ halfSpace e) u := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          calc (R / r) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ H ^ (((n + 1 : ℕ) : ℝ) / 2) * 1 := by
                rw [mul_one]; exact hsq
            _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
      _ ≤ (Cγ γ + 1) * (H ^ (((n + 1 : ℕ) : ℝ) / 2) * (H ^ (k + 1) * (r / R) ^ (k + 1)) *
            scalarRms volume (ball 0 R ∩ halfSpace e) u) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring

end HalfSpace358

end QSH
