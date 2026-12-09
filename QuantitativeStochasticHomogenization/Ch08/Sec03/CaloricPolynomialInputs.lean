import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialEstimate
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationBound

/-!
# Lemma 8.11, row T6: the inputs of `caloricPolyApproximation`

Armstrong–Kuusi–Mourrat, Section 8.3, proof of Lemma 8.11: the passage from the unit-cylinder
estimate (8.33) to `Q_r` uses two standard facts, which the book does not prove.

* **The interior bound (8.30) with `k = l = 0`** (`caloricInteriorBound_statement`). It follows
  from the representative and the bounds at the top of a cylinder of Section 8.2, row M5
  (`exists_caloric_representative_on_open`, `exists_caloric_top_bounds`); see the comment in the
  section `InteriorBound` below. Those theorems are on another branch, so the derivation is
  recorded there rather than repeated here.
* **The equivalence of norms on the polynomials of parabolic degree at most `k`**, with parabolic
  scaling (`parabolicPolyNormEquiv`): the finite-dimensional equivalence of norms (a filled gap).
  - The parabolic rescaling `P(r x, r² t)` keeps the parabolic degree
    (`parabolicDegree_parabolicRescalePoly_le`).
  - The total degree is at most the parabolic degree (`totalDegree_le_parabolicDegree`), so the
    polynomials lie in the finite-dimensional space `restrictTotalDegree _ ℝ k`.
  - On that space the normalized `L²(Q_θ)` norm is a norm, because a polynomial that vanishes
    almost everywhere on `Q_θ` is zero (`eq_zero_of_ae_evalSpaceTime_eq_zero`).
  - The evaluations on `Q_1` are bounded through the coordinates in a basis
    (`exists_abs_evalSpaceTime_le_of_totalDegree_le`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The interior bound -/

section InteriorBound

/- `caloricInteriorBound_statement d Λ` (for `1 ≤ Λ`) from Section 8.2, row M5, on the branch
`lc/qsh-b-25b` (`Ch08/Sec02/CaloricInteriorGrad.lean`).

Let `1 ≤ Λ` and let `w` be a weak solution in `Q_r = B_r × (-r², 0]`; it restricts to a weak
solution on `B_r × (-r², 0)`, because the tests have compact support there.
`exists_caloric_representative_on_open` on `B_r × (-r², 0)` gives `W` with `W = w` and
`∇W = ∇w` a.e., `W` and its spatial derivatives `C¹`. Since `W = w` and `∇W = ∇w` a.e., `W`
satisfies the weak equation of `w` against the `C¹` tests of `exists_caloric_top_bounds`, and
`W` is integrable on bounded subcylinders. For a.e. `z = (x, t) ∈ Q_{r/2}` we have `t < 0`, so
`Q_{r/2}(x, t) ⊆ B_r × (-r², 0)`, and `exists_caloric_top_bounds` gives
`|w(z)| = |W(z)| ≤ C (r/2)^{-(d+2)} ∫_{Q_{r/2}(z)} |W| ≤ C 2^{d+2} r^{-(d+2)} |Q_r| ‖w‖_{L̲²(Q_r)}`.
The constant `C 2^{d+2} |Q_1|` depends only on `(d, Λ)`. -/

end InteriorBound

/-! ## Parabolic degree and total degree -/

section Degrees

/-- The exponent of the image of `tᵃ xᵝ` under `t ↦ t²`. -/
private def doubleTimeExp (m : Option (Fin d) →₀ ℕ) : Option (Fin d) →₀ ℕ :=
  m + Finsupp.single none (m none)

private theorem doubleTimeExp_apply_none (m : Option (Fin d) →₀ ℕ) :
    doubleTimeExp m none = m none + m none := by
  simp [doubleTimeExp]

private theorem doubleTimeExp_apply_some (m : Option (Fin d) →₀ ℕ) (j : Fin d) :
    doubleTimeExp m (some j) = m (some j) := by
  simp [doubleTimeExp]

private theorem doubleTimeExp_injective : Function.Injective (doubleTimeExp (d := d)) := by
  intro m n h
  have hn : m none = n none := by
    have h' := congrArg (fun e => e none) h
    simp only [doubleTimeExp_apply_none] at h'
    omega
  ext i
  cases i with
  | none => exact hn
  | some j =>
    have h' := congrArg (fun e => e (some j)) h
    simpa only [doubleTimeExp_apply_some] using h'

private theorem doubleTimeExp_add (m n : Option (Fin d) →₀ ℕ) :
    doubleTimeExp (m + n) = doubleTimeExp m + doubleTimeExp n := by
  ext i
  rcases i with _ | j
  · simp only [Finsupp.add_apply, doubleTimeExp_apply_none]
    omega
  · simp only [Finsupp.add_apply, doubleTimeExp_apply_some]

private theorem bind₁_parabolicSubstitution_monomial' (m : Option (Fin d) →₀ ℕ) (c : ℝ) :
    MvPolynomial.bind₁ (parabolicSubstitution d) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (doubleTimeExp m) c := by
  induction m using Finsupp.induction generalizing c with
  | zero =>
    have h0 : doubleTimeExp (0 : Option (Fin d) →₀ ℕ) = 0 := by
      ext i
      cases i <;> simp [doubleTimeExp_apply_none, doubleTimeExp_apply_some]
    rw [h0, ← MvPolynomial.C_apply, MvPolynomial.bind₁_C_right]
  | single_add a b f _ _ ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single a b + f) c =
        MvPolynomial.X a ^ b * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsingle : parabolicSubstitution d a ^ b =
        MvPolynomial.monomial (doubleTimeExp (Finsupp.single a b)) (1 : ℝ) := by
      cases a with
      | none =>
        have he : doubleTimeExp (Finsupp.single (none : Option (Fin d)) b) =
            Finsupp.single none (2 * b) := by
          ext i
          rcases i with _ | j
          · rw [doubleTimeExp_apply_none]
            simp only [Finsupp.single_eq_same]
            omega
          · rw [doubleTimeExp_apply_some]
            simp
        rw [show parabolicSubstitution d none = MvPolynomial.X none ^ 2 from rfl, ← pow_mul,
          MvPolynomial.X_pow_eq_monomial, he]
      | some j =>
        have he : doubleTimeExp (Finsupp.single (some j) b) = Finsupp.single (some j) b := by
          ext i
          rcases i with _ | l
          · rw [doubleTimeExp_apply_none]
            simp
          · rw [doubleTimeExp_apply_some]
        rw [show parabolicSubstitution d (some j) = MvPolynomial.X (some j) from rfl,
          MvPolynomial.X_pow_eq_monomial, he]
    rw [hsplit, map_mul, map_pow, MvPolynomial.bind₁_X_right, ih, doubleTimeExp_add,
      hsingle, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_bind₁_parabolicSubstitution' (P : MvPolynomial (Option (Fin d)) ℝ)
    (m : Option (Fin d) →₀ ℕ) :
    (MvPolynomial.bind₁ (parabolicSubstitution d) P).coeff (doubleTimeExp m) = P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [bind₁_parabolicSubstitution_monomial', MvPolynomial.coeff_monomial,
    doubleTimeExp_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

/-- The total degree of a space-time polynomial is at most its parabolic degree. -/
theorem totalDegree_le_parabolicDegree (P : MvPolynomial (Option (Fin d)) ℝ) :
    P.totalDegree ≤ parabolicDegree P := by
  refine Finset.sup_le fun m hm => ?_
  have hmem : doubleTimeExp m ∈ (MvPolynomial.bind₁ (parabolicSubstitution d) P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_bind₁_parabolicSubstitution']
    exact MvPolynomial.mem_support_iff.mp hm
  have hs : ((doubleTimeExp m).sum fun _ e => e) = (m.sum fun _ e => e) + m none := by
    unfold doubleTimeExp
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  calc (m.sum fun _ e => e) ≤ (m.sum fun _ e => e) + m none := Nat.le_add_right _ _
    _ = (doubleTimeExp m).sum fun _ e => e := hs.symm
    _ ≤ parabolicDegree P := MvPolynomial.le_totalDegree hmem

end Degrees

/-! ## The parabolic rescaling of a polynomial -/

section Rescale

/-- The substitution `t ↦ r² t`, `xᵢ ↦ r xᵢ`. -/
private def parabolicScaleSubst (r : ℝ) : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ
  | none => MvPolynomial.C (r ^ 2) * MvPolynomial.X none
  | some i => MvPolynomial.C r * MvPolynomial.X (some i)

/-- The parabolic rescaling `(x, t) ↦ P(r x, r² t)` of a space-time polynomial. -/
def parabolicRescalePoly (r : ℝ) (P : MvPolynomial (Option (Fin d)) ℝ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  MvPolynomial.bind₁ (parabolicScaleSubst r) P

private theorem eval_bind₁_option' (f : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ)
    (P : MvPolynomial (Option (Fin d)) ℝ) (v : Option (Fin d) → ℝ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem evalSpaceTime_parabolicRescalePoly (r : ℝ) (P : MvPolynomial (Option (Fin d)) ℝ)
    (z : Vec d × ℝ) :
    evalSpaceTime (parabolicRescalePoly r P) z = evalSpaceTime P (r • z.1, r ^ 2 * z.2) := by
  unfold evalSpaceTime parabolicRescalePoly
  rw [eval_bind₁_option']
  refine congrArg (fun v => MvPolynomial.eval v P) (funext fun i => ?_)
  cases i with
  | none => simp [parabolicScaleSubst]
  | some j => simp [parabolicScaleSubst]

private theorem totalDegree_bind₁_le_option' (f : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Option (Fin d)) ℝ) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree ≤ ∑ i ∈ s.support, s i :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (s i) (hf i))
    _ = s.sum fun _ e => e := rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- The parabolic rescaling keeps the parabolic degree. -/
theorem parabolicDegree_parabolicRescalePoly_le (r : ℝ) (P : MvPolynomial (Option (Fin d)) ℝ) :
    parabolicDegree (parabolicRescalePoly r P) ≤ parabolicDegree P := by
  set τ : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ := fun i =>
    MvPolynomial.C r * MvPolynomial.X i with hτdef
  have hτ : (fun i => MvPolynomial.bind₁ (parabolicSubstitution d) (parabolicScaleSubst r i)) =
      fun i => MvPolynomial.bind₁ τ (parabolicSubstitution d i) := by
    funext i
    cases i with
    | none => simp [parabolicScaleSubst, parabolicSubstitution, τ, mul_pow, MvPolynomial.C_pow]
    | some j => simp [parabolicScaleSubst, parabolicSubstitution, τ]
  unfold parabolicDegree parabolicRescalePoly
  rw [MvPolynomial.bind₁_bind₁, hτ, ← MvPolynomial.bind₁_bind₁]
  refine totalDegree_bind₁_le_option' τ (fun i => ?_) _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

end Rescale

/-! ## Parabolic rescaling of the normalized norm -/

section RescaleNorm

private theorem euclideanBall_eq_ball (y : Vec d) {R : ℝ} (hR : 0 < R) :
    PDE.euclideanBall y R = ball y R := by
  ext x
  exact PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR

private theorem timeMap_image_Ioc_zero'' {r : ℝ} (hr : 0 < r) (s : ℝ) :
    PDE.Parabolic.Rescale.timeMap 0 r '' Ioc (-(s ^ 2)) 0 = Ioc (-((r * s) ^ 2)) 0 := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  ext t
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    rw [PDE.Parabolic.Rescale.timeMap_apply]
    constructor
    · have := mul_lt_mul_of_pos_left h1 hr2
      rw [mul_pow]
      linarith only [this]
    · have := mul_nonpos_of_nonneg_of_nonpos hr2.le h2
      linarith only [this]
  · rintro ⟨h1, h2⟩
    refine ⟨t / r ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2, mul_pow] at *
      linarith only [h1]
    · exact div_nonpos_of_nonpos_of_nonneg h2 hr2.le
    · rw [PDE.Parabolic.Rescale.timeMap_apply]; field_simp; ring

private theorem cylMap_image_parabolicCylinder'' {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 '' parabolicCylinder d s =
      parabolicCylinder d (r * s) := by
  have hrs : 0 < r * s := mul_pos hr hs
  unfold parabolicCylinder
  rw [PDE.Parabolic.Rescale.cylMap_image_prod, timeMap_image_Ioc_zero'' hr,
    ← euclideanBall_eq_ball 0 hs, ← euclideanBall_eq_ball 0 hrs,
    PDE.Parabolic.Rescale.spaceMap_image_euclideanBall 0 0 hr s]
  simp [PDE.Parabolic.Rescale.spaceMap_apply]

/-- `‖g(r ·, r² ·)‖_{L̲²(Q_s)} = ‖g‖_{L̲²(Q_{rs})}`. -/
theorem scalarRms_comp_parabolicRescale {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (g : Vec d × ℝ → ℝ) :
    scalarRms volume (parabolicCylinder d s) (fun y => g (r • y.1, r ^ 2 * y.2)) =
      scalarRms volume (parabolicCylinder d (r * s)) g := by
  have hFe := PDE.Parabolic.Rescale.cylMap_measurableEmbedding (0 : Vec d) hr 0
  have hmap : (volume.restrict (parabolicCylinder d s)).map
      (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0) =
      ENNReal.ofReal ((r ^ (d + 2))⁻¹) • volume.restrict (parabolicCylinder d (r * s)) := by
    rw [PDE.Parabolic.Rescale.map_restrict_cylMap 0 hr 0,
      cylMap_image_parabolicCylinder'' hr hs]
  have hF : ∀ y : Vec d × ℝ, PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 y =
      (r • y.1, r ^ 2 * y.2) := fun y => by
    simp [PDE.Parabolic.Rescale.cylMap_apply]
  set k : ℝ := (ENNReal.ofReal ((r ^ (d + 2))⁻¹)).toReal with hkdef
  have hk : 0 < k := by
    rw [hkdef, ENNReal.toReal_ofReal (by positivity)]; positivity
  have hI : ∫ y in parabolicCylinder d s, g (r • y.1, r ^ 2 * y.2) ^ 2 =
      k * ∫ y in parabolicCylinder d (r * s), g y ^ 2 := by
    have h := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul hFe hmap (fun y => g y ^ 2)
    simp only [hF, smul_eq_mul] at h
    exact h
  have hV : volume.real (parabolicCylinder d s) = k * volume.real (parabolicCylinder d (r * s)) := by
    have h := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul hFe hmap (fun _ => (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
    exact h
  unfold scalarRms
  congr 1
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hI, hV, mul_inv,
    mul_mul_mul_comm, inv_mul_cancel₀ hk.ne', one_mul]

end RescaleNorm

/-! ## Polynomials vanishing on a cylinder -/

section Vanishing

/-- A space-time polynomial that vanishes almost everywhere on `Q_θ` is zero. -/
theorem eq_zero_of_ae_evalSpaceTime_eq_zero {θ : ℝ} (hθ : 0 < θ)
    {P : MvPolynomial (Option (Fin d)) ℝ}
    (h : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d θ)), evalSpaceTime P z = 0) : P = 0 := by
  set c : ℝ := θ / (d + 1) with hcdef
  have hc : 0 < c := by positivity
  set O : Set (Vec d × ℝ) := (Set.pi univ fun _ => Ioo (-c) c) ×ˢ Ioo (-θ ^ 2) 0 with hOdef
  have hOopen : IsOpen O :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo
  have hOsub : O ⊆ parabolicCylinder d θ := by
    rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
    refine ⟨?_, ht1, ht2.le⟩
    change euclideanNorm (x - 0) < θ
    rw [sub_zero]
    have hsq : euclideanSq x ≤ d * c ^ 2 := by
      unfold euclideanSq dot
      calc ∑ i, x i * x i ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ => by
            have hxi := hx i (mem_univ i)
            have : |x i| < c := abs_lt.mpr ⟨hxi.1, hxi.2⟩
            nlinarith [abs_nonneg (x i), sq_abs (x i)]
        _ = d * c ^ 2 := by simp
    have hlt : (d : ℝ) * c ^ 2 < θ ^ 2 := by
      rw [hcdef, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith [mul_pos (pow_pos hθ 2) (by positivity : (0 : ℝ) < (d : ℝ) ^ 2 + d + 1)]
    unfold euclideanNorm
    rw [Real.sqrt_lt' hθ]
    linarith
  have hcont : Continuous (evalSpaceTime P) := (contDiff_evalSpaceTime P (n := 0)).continuous
  have hEq : EqOn (evalSpaceTime P) (fun _ => (0 : ℝ)) O :=
    Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae_restrict_of_subset hOsub h) hOopen
      hcont.continuousOn continuousOn_const
  set s : Option (Fin d) → Set ℝ := fun i => Option.elim i (Ioo (-θ ^ 2) 0) fun _ => Ioo (-c) c
    with hsdef
  have hs : ∀ i, (s i).Infinite := by
    intro i
    cases i with
    | none => exact Set.Ioo_infinite (by nlinarith [pow_pos hθ 2])
    | some j => exact Set.Ioo_infinite (by linarith)
  refine MvPolynomial.funext_set s hs fun x hx => ?_
  have hzO : ((fun j : Fin d => x (some j)), x none) ∈ O :=
    ⟨fun j _ => hx (some j) (mem_univ _), hx none (mem_univ _)⟩
  have h0 := hEq hzO
  have hx' : (fun i : Option (Fin d) => i.elim (x none) fun j => x (some j)) = x := by
    funext i
    cases i <;> rfl
  simp only [evalSpaceTime, hx'] at h0
  rw [h0, map_zero]

end Vanishing

/-! ## The equivalence of norms -/

section NormEquiv

private theorem eLpNorm_two_eq_sqrt_mul_scalarRms {S : Set (Vec d × ℝ)} (hS0 : 0 < volume.real S)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict S)) :
    eLpNorm f 2 (volume.restrict S) =
      ENNReal.ofReal (Real.sqrt (volume.real S) * scalarRms volume S f) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have e1 : (fun a => ‖f a‖ ^ (ENNReal.toReal 2)) = fun a => f a ^ 2 := by
    funext a
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [e1, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul, ← Real.sqrt_mul hS0.le, ← mul_assoc,
    mul_inv_cancel₀ hS0.ne', one_mul]

/-- A polynomial is bounded on `Q_ρ`. -/
private theorem exists_bound_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) (ρ : ℝ) :
    ∃ B : ℝ, ∀ z ∈ parabolicCylinder d ρ, ‖evalSpaceTime P z‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : Vec d) ρ ×ˢ Icc (-ρ ^ 2) 0) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (contDiff_evalSpaceTime P (n := 0)).continuous.continuousOn
  exact ⟨B, fun z hz => hB z ⟨ball_subset_metric_closedBall 0 ρ hz.1, hz.2.1.le, hz.2.2⟩⟩

/-- **Equivalence of norms for the polynomials of total degree at most `k`**: on `Q_1` they are
bounded by `C ‖p‖_{L̲²(Q_θ)}`, `C = C(θ, k, d)`. -/
theorem exists_abs_evalSpaceTime_le_of_totalDegree_le (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : MvPolynomial (Option (Fin d)) ℝ, P.totalDegree ≤ k →
      ∀ z ∈ parabolicCylinder d 1,
        |evalSpaceTime P z| ≤ C * scalarRms volume (parabolicCylinder d θ) (evalSpaceTime P) := by
  set μ : Measure (Vec d × ℝ) := volume.restrict (parabolicCylinder d θ) with hμdef
  have hQm : MeasurableSet (parabolicCylinder d θ) :=
    (measurableSet_ball' 0 θ).prod measurableSet_Ioc
  have hVpos := volume_real_parabolicCylinder_pos (d := d) hθ
  have hVt : volume (parabolicCylinder d θ) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hVpos
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hVt
  have hmem : ∀ P : MvPolynomial (Option (Fin d)) ℝ, MemLp (evalSpaceTime P) 2 μ := by
    intro P
    obtain ⟨B, hB⟩ := exists_bound_evalSpaceTime P θ
    exact MemLp.of_bound (contDiff_evalSpaceTime P (n := 0)).continuous.aestronglyMeasurable B
      (ae_restrict_of_forall_mem hQm hB)
  set W := MvPolynomial.restrictTotalDegree (Option (Fin d)) ℝ k with hWdef
  -- the map into `L²(Q_θ)`
  let L : W →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun P => (hmem P.1).toLp _
      map_add' := fun P Q => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by
          simp [evalSpaceTime])
      map_smul' := fun c P => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by
          simp [evalSpaceTime]) }
  have hL : ∀ P : W, L P = (hmem P.1).toLp _ := fun P => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    have h1 := (hmem P.1).coeFn_toLp
    rw [← hL, hP] at h1
    have h2 : ∀ᵐ z ∂μ, evalSpaceTime P.1 z = 0 := by
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with z hz1 hz2
      rw [← hz1, hz2]; rfl
    exact Subtype.ext (eq_zero_of_ae_evalSpaceTime_eq_zero hθ h2)
  -- the image of `W` in `L²(Q_θ)`, a finite-dimensional normed space
  set V := LinearMap.range L with hVdef
  set e : W ≃ₗ[ℝ] V := LinearEquiv.ofInjective L hinj with hedef
  have hnorm : ∀ P : W, ‖e P‖ = Real.sqrt (volume.real (parabolicCylinder d θ)) *
      scalarRms volume (parabolicCylinder d θ) (evalSpaceTime P.1) := by
    intro P
    rw [← Submodule.norm_coe, hedef, LinearEquiv.ofInjective_apply, hL, Lp.norm_toLp,
      eLpNorm_two_eq_sqrt_mul_scalarRms hVpos (hmem P.1),
      ENNReal.toReal_ofReal (by unfold scalarRms; positivity)]
  -- the coordinates in a basis
  set b := Module.finBasis ℝ W with hbdef
  set c : Fin (Module.finrank ℝ W) → (V →L[ℝ] ℝ) := fun i =>
    LinearMap.toContinuousLinearMap ((b.coord i).comp e.symm.toLinearMap) with hcdef
  have hB : ∀ i, ∃ B : ℝ, ∀ z ∈ parabolicCylinder d 1, ‖evalSpaceTime (b i).1 z‖ ≤ B :=
    fun i => exists_bound_evalSpaceTime (b i).1 1
  choose B hB using hB
  set C₁ : ℝ := ∑ i, ‖c i‖ * |B i| with hC₁def
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => mul_nonneg (c i).opNorm_nonneg (abs_nonneg _)
  refine ⟨(C₁ + 1) * Real.sqrt (volume.real (parabolicCylinder d θ)), by positivity,
    fun P hP z hz => ?_⟩
  set P' : W := ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP⟩ with hP'def
  have hPP : (P' : MvPolynomial (Option (Fin d)) ℝ) = P := rfl
  have hexp : evalSpaceTime P z = ∑ i, b.repr P' i * evalSpaceTime (b i).1 z := by
    have h := congrArg (fun Q : W => evalSpaceTime Q.1 z) (b.sum_repr P')
    simp only [Submodule.coe_sum, Submodule.coe_smul, evalSpaceTime, map_sum,
      MvPolynomial.smul_eval, hPP] at h
    simp only [evalSpaceTime]
    exact h.symm
  have hcoord : ∀ i, |b.repr P' i| ≤ ‖c i‖ * ‖e P'‖ := by
    intro i
    have h := (c i).le_opNorm (e P')
    have hci : c i (e P') = b.repr P' i := by
      simp [hcdef, b.coord_apply]
    rwa [hci, Real.norm_eq_abs] at h
  have hsum : |evalSpaceTime P z| ≤ C₁ * ‖e P'‖ := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hC₁def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have h1 : |evalSpaceTime (b i).1 z| ≤ |B i| :=
      (by simpa [Real.norm_eq_abs] using hB i z hz : |evalSpaceTime (b i).1 z| ≤ B i).trans
        (le_abs_self _)
    calc |b.repr P' i| * |evalSpaceTime (b i).1 z| ≤ (‖c i‖ * ‖e P'‖) * |B i| :=
          mul_le_mul (hcoord i) h1 (abs_nonneg _)
            (mul_nonneg (c i).opNorm_nonneg (norm_nonneg _))
      _ = ‖c i‖ * |B i| * ‖e P'‖ := by ring
  rw [hnorm, hPP] at hsum
  have hS : 0 ≤ scalarRms volume (parabolicCylinder d θ) (evalSpaceTime P) := Real.sqrt_nonneg _
  have hsq : 0 ≤ Real.sqrt (volume.real (parabolicCylinder d θ)) := Real.sqrt_nonneg _
  calc |evalSpaceTime P z| ≤ C₁ * (Real.sqrt (volume.real (parabolicCylinder d θ)) *
        scalarRms volume (parabolicCylinder d θ) (evalSpaceTime P)) := hsum
    _ ≤ (C₁ + 1) * Real.sqrt (volume.real (parabolicCylinder d θ)) *
        scalarRms volume (parabolicCylinder d θ) (evalSpaceTime P) := by
        nlinarith [mul_nonneg hsq hS]

/-- **`parabolicPolyNormEquiv_statement`**: for `θ ∈ (0, 1]`, a space-time polynomial of
parabolic degree at most `k` is bounded on `Q_r` by `C ‖p‖_{L̲²(Q_{θ r})}`, `C = C(θ, k, d)`.
The finite-dimensional equivalence of norms on `Q_1`
(`exists_abs_evalSpaceTime_le_of_totalDegree_le`) and the parabolic rescaling, which keeps the
parabolic degree. -/
theorem parabolicPolyNormEquiv (d k : ℕ) : parabolicPolyNormEquiv_statement d k := by
  intro θ hθ _
  obtain ⟨C, hC, hunit⟩ := exists_abs_evalSpaceTime_le_of_totalDegree_le (d := d) k hθ
  refine ⟨C, hC, fun P hP r hr z hz => ?_⟩
  have hdeg : (parabolicRescalePoly r P).totalDegree ≤ k :=
    (totalDegree_le_parabolicDegree _).trans
      ((parabolicDegree_parabolicRescalePoly_le r P).trans hP)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- the rescaled point lies in `Q_1`
  have hz' : (r⁻¹ • z.1, z.2 / r ^ 2) ∈ parabolicCylinder d 1 := by
    obtain ⟨hz1, hz2, hz3⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · change euclideanNorm (r⁻¹ • z.1 - 0) < 1
      change euclideanNorm (z.1 - 0) < r at hz1
      rw [sub_zero] at hz1 ⊢
      have h := PDE.Parabolic.Rescale.euclideanSqDist_spaceMap (0 : Vec d) r⁻¹ z.1 0
      have hn : euclideanNorm (r⁻¹ • z.1) = r⁻¹ * euclideanNorm z.1 := by
        unfold euclideanNorm
        have hsq : euclideanSq (r⁻¹ • z.1) = (r⁻¹) ^ 2 * euclideanSq z.1 := by
          simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [hn, inv_mul_lt_iff₀ hr, mul_one]
      exact hz1
    · rw [lt_div_iff₀ hr2]
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg hz3 hr2.le
  have hval : evalSpaceTime (parabolicRescalePoly r P) (r⁻¹ • z.1, z.2 / r ^ 2) =
      evalSpaceTime P z := by
    rw [evalSpaceTime_parabolicRescalePoly]
    congr 1
    ext
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only; field_simp
  have hrms : scalarRms volume (parabolicCylinder d θ) (evalSpaceTime (parabolicRescalePoly r P)) =
      scalarRms volume (parabolicCylinder d (θ * r)) (evalSpaceTime P) := by
    have h := scalarRms_comp_parabolicRescale (d := d) hr hθ (evalSpaceTime P)
    rw [mul_comm r θ] at h
    rw [← h]
    congr 1
    funext y
    exact evalSpaceTime_parabolicRescalePoly r P y
  have h := hunit _ hdeg _ hz'
  rwa [hval, hrms] at h

end NormEquiv

end QSH
