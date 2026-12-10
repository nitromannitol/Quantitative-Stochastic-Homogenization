import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricPointwise
import QuantitativeStochasticHomogenization.Ch08.Sec04.GrowthIterationTools

/-!
# The parabolic (3.27) from the parabolic (3.7)

Armstrong–Kuusi–Mourrat, Section 3.3, (3.26)-(3.27) (AKM 5598-5616), with balls replaced by
parabolic cylinders for Theorem 8.12 (AKM 19812-19814). The print: "We have by (3.7) that
`‖(π_{m,y} - π_{m-1,y}) p‖_{L²(B_r(y))} ≤ r^m |∇^m p(y)| ≤ C_m ‖p‖_{L²(B_r(y))}`. This implies the
equivalence between the following two norms of `A_k`: (3.27)." Here `y = 0`.

Parabolically, the homogeneous part `(π_m - π_{m-1}) p` is the part of parabolic weight `m`,
`parabolicPart P m`. Its coefficients are derivatives of `p` at the origin
(`coeff_pderivTuple`, `iteratedFDeriv_evalSpaceTime_basis`): the coefficient of `x^α t^l` is
`∂^α ∂ₜ^l p(0) / (α! l!)`. Each monomial of weight `m` is at most `r^m` on `Q_r`. So
`‖parabolicPart P m‖_{L̲²(Q_r)} ≤ C r^m max |∂^α ∂ₜ^l p(0)|`, the maximum over `|α| + 2l = m`.
The parabolic (3.7) (`caloricPoly_pointwise_bound`, at the point `0 ∈ Q_{r/2}`) bounds this by
`C ‖p‖_{L̲²(Q_r)}` (`scalarRms_parabolicPart_le_of_caloric`). The first inequality of (3.27) is the
triangle inequality (`scalarRms_le_sum_parabolicPart_cyl`).
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Derivatives of a space-time polynomial at a point, and its coefficients -/

/-- The partial derivatives `∂_{ι 0} ⋯ ∂_{ι (m-1)} P`. -/
def pderivTuple : {m : ℕ} → (Fin m → Option (Fin d)) →
    MvPolynomial (Option (Fin d)) ℝ → MvPolynomial (Option (Fin d)) ℝ
  | 0, _, P => P
  | m + 1, ι, P => pderivTuple (Fin.init ι) (MvPolynomial.pderiv (ι (Fin.last m)) P)

/-- The exponent `∑ₗ e_{ι l}` of the derivative `∂_{ι 0} ⋯ ∂_{ι (m-1)}`. -/
def tupleExponent {m : ℕ} (ι : Fin m → Option (Fin d)) : Option (Fin d) →₀ ℕ :=
  ∑ l, Finsupp.single (ι l) 1

theorem fderiv_evalSpaceTime_basis (P : MvPolynomial (Option (Fin d)) ℝ) (o : Option (Fin d))
    (z : Vec d × ℝ) :
    fderiv ℝ (evalSpaceTime P) z (spaceTimeBasis o) =
      evalSpaceTime (MvPolynomial.pderiv o P) z := by
  cases o with
  | none => exact parTimeDeriv_evalSpaceTime P z
  | some i => exact fderiv_evalSpaceTime_space P i z

/-- The derivative of `evalSpaceTime P` in the directions `ι` is `evalSpaceTime` of the partial
derivative `pderivTuple ι P`. -/
theorem iteratedFDeriv_evalSpaceTime_basis : ∀ (m : ℕ) (P : MvPolynomial (Option (Fin d)) ℝ)
    (ι : Fin m → Option (Fin d)) (z : Vec d × ℝ),
    iteratedFDeriv ℝ m (evalSpaceTime P) z (fun l => spaceTimeBasis (ι l)) =
      evalSpaceTime (pderivTuple ι P) z
  | 0, P, ι, z => by simp [pderivTuple]
  | m + 1, P, ι, z => by
    rw [iteratedFDeriv_succ_apply_right]
    set w := spaceTimeBasis (ι (Fin.last m)) with hw
    have hcd : ContDiff ℝ (m : WithTop ℕ∞) (fun y => fderiv ℝ (evalSpaceTime P) y) :=
      (contDiff_evalSpaceTime (n := ((m + 1 : ℕ) : WithTop ℕ∞)) P).fderiv_right (by norm_cast)
    have hL := (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDeriv_comp_left
      (hcd.contDiffAt (x := z)) le_rfl
    have hcomp : (⇑(ContinuousLinearMap.apply ℝ ℝ w) ∘ fun y => fderiv ℝ (evalSpaceTime P) y) =
        evalSpaceTime (MvPolynomial.pderiv (ι (Fin.last m)) P) :=
      funext fun y => fderiv_evalSpaceTime_basis P _ y
    rw [hcomp] at hL
    have h2 := congrArg (fun M => M (Fin.init fun l => spaceTimeBasis (ι l))) hL
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply] at h2
    rw [← h2]
    exact iteratedFDeriv_evalSpaceTime_basis m _ (Fin.init ι) z

/-- The coefficients of `∂_{ι 0} ⋯ ∂_{ι (m-1)} P` are those of `P`, shifted by the exponent and
multiplied by a positive integer. -/
theorem coeff_pderivTuple : ∀ (m : ℕ) (ι : Fin m → Option (Fin d))
    (P : MvPolynomial (Option (Fin d)) ℝ) (μ : Option (Fin d) →₀ ℕ),
    ∃ c : ℕ, 1 ≤ c ∧ (pderivTuple ι P).coeff μ = P.coeff (μ + tupleExponent ι) * c
  | 0, ι, P, μ => ⟨1, le_rfl, by simp [pderivTuple, tupleExponent]⟩
  | m + 1, ι, P, μ => by
    obtain ⟨c, hc, h⟩ :=
      coeff_pderivTuple m (Fin.init ι) (MvPolynomial.pderiv (ι (Fin.last m)) P) μ
    refine ⟨c * ((μ + tupleExponent (Fin.init ι)) (ι (Fin.last m)) + 1), ?_, ?_⟩
    · simpa using Nat.mul_le_mul hc (Nat.le_add_left 1 _)
    · show (pderivTuple (Fin.init ι) _).coeff μ = _
      rw [h, MvPolynomial.coeff_pderiv]
      have he : tupleExponent ι =
          tupleExponent (Fin.init ι) + Finsupp.single (ι (Fin.last m)) 1 := by
        simp only [tupleExponent]
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [he, add_assoc]
      push_cast
      ring

theorem tupleExponent_append {m n : ℕ} (ι : Fin m → Option (Fin d)) (κ : Fin n → Option (Fin d)) :
    tupleExponent (Fin.append ι κ) = tupleExponent ι + tupleExponent κ := by
  simp [tupleExponent, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Every exponent is the exponent of some tuple of directions. -/
theorem exists_tupleExponent_eq (n : Option (Fin d) →₀ ℕ) :
    ∃ m : ℕ, ∃ ι : Fin m → Option (Fin d), tupleExponent ι = n := by
  induction n using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, by simp [tupleExponent]⟩
  | add f g hf hg =>
    obtain ⟨m, ι, h1⟩ := hf
    obtain ⟨m', κ, h2⟩ := hg
    exact ⟨m + m', Fin.append ι κ, by rw [tupleExponent_append, h1, h2]⟩
  | single a b => exact ⟨b, fun _ => a, by simp [tupleExponent, Finsupp.smul_single]⟩

/-- The parabolic weight as an additive map. -/
def monomialParabolicWeightHom : (Option (Fin d) →₀ ℕ) →+ ℕ where
  toFun := monomialParabolicWeight
  map_zero' := by simp [monomialParabolicWeight]
  map_add' a b := by
    simp only [monomialParabolicWeight]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.add_apply]
    ring

theorem parabolicWeight_eq_monomialParabolicWeight {m : ℕ} (ι : Fin m → Option (Fin d)) :
    parabolicWeight ι = monomialParabolicWeight (tupleExponent ι) := by
  have h := map_sum (monomialParabolicWeightHom (d := d)) (fun l => Finsupp.single (ι l) 1)
    Finset.univ
  change monomialParabolicWeight (tupleExponent ι) = _ at h
  rw [h, parabolicWeight]
  refine Finset.sum_congr rfl fun l _ => ?_
  change _ = monomialParabolicWeight _
  rcases ι l with _ | i <;> simp [monomialParabolicWeight]

theorem monomialParabolicWeight_eq_sum (n : Option (Fin d) →₀ ℕ) :
    monomialParabolicWeight n = ∑ o, o.elim 2 (fun _ => 1) * n o := by
  rw [monomialParabolicWeight, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Fintype.sum_option]
  simp only [Option.elim, one_mul]
  ring

/-- A coefficient of `P` is at most the value at `0` of a derivative of `P`. -/
theorem abs_coeff_le_abs_iteratedFDeriv (P : MvPolynomial (Option (Fin d)) ℝ)
    (n : Option (Fin d) →₀ ℕ) :
    ∃ m : ℕ, ∃ ι : Fin m → Option (Fin d), parabolicWeight ι = monomialParabolicWeight n ∧
      |P.coeff n| ≤ |iteratedFDeriv ℝ m (evalSpaceTime P) 0 (fun l => spaceTimeBasis (ι l))| := by
  obtain ⟨m, ι, hι⟩ := exists_tupleExponent_eq n
  refine ⟨m, ι, by rw [parabolicWeight_eq_monomialParabolicWeight, hι], ?_⟩
  obtain ⟨c, hc, h⟩ := coeff_pderivTuple m ι P 0
  rw [zero_add, hι] at h
  rw [iteratedFDeriv_evalSpaceTime_basis]
  have h0 : evalSpaceTime (pderivTuple ι P) 0 = (pderivTuple ι P).coeff 0 := by
    have hz : (fun o : Option (Fin d) => o.elim ((0 : Vec d × ℝ).2) (0 : Vec d × ℝ).1) =
        (0 : Option (Fin d) → ℝ) := funext fun o => by cases o <;> rfl
    rw [evalSpaceTime, hz, MvPolynomial.eval_zero]
    rfl
  rw [h0, h, abs_mul]
  have hc' : (1 : ℝ) ≤ |(c : ℝ)| := by
    rw [Nat.abs_cast]; exact_mod_cast hc
  nlinarith [abs_nonneg (P.coeff n)]

/-- On `Q_r`, a monomial of parabolic weight `w` is at most `r^w`. -/
theorem abs_spaceTimeMonomial_le {r : ℝ} (n : Option (Fin d) →₀ ℕ)
    {z : Vec d × ℝ} (hz : z ∈ parabolicCylinder d r) :
    |spaceTimeMonomial n z| ≤ r ^ monomialParabolicWeight n := by
  obtain ⟨hx, ht⟩ := hz
  have hx' : euclideanNorm (z.1 - 0) < r := hx
  rw [sub_zero] at hx'
  have hb : ∀ o : Option (Fin d), |(o.elim z.2 z.1 : ℝ)| ≤ r ^ o.elim 2 (fun _ => 1) := by
    intro o
    cases o with
    | none =>
      simp only [Option.elim]
      rw [abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    | some i =>
      simp only [Option.elim, pow_one]
      exact (abs_coord_le_euclideanNorm z.1 i).trans hx'.le
  rw [spaceTimeMonomial, Finset.abs_prod, monomialParabolicWeight_eq_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun o _ => by positivity) fun o _ => ?_
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb o) _

/-- The number of exponents of parabolic weight `i` is at most `(i + 1)^(d + 1)`. -/
theorem card_filter_monomialParabolicWeight_le (s : Finset (Option (Fin d) →₀ ℕ)) (i : ℕ) :
    (s.filter fun n => monomialParabolicWeight n = i).card ≤ (i + 1) ^ (d + 1) := by
  have hle : ∀ n : Option (Fin d) →₀ ℕ, ∀ o, n o ≤ monomialParabolicWeight n := by
    intro n o
    rw [monomialParabolicWeight_eq_sum]
    calc n o ≤ o.elim 2 (fun _ => 1) * n o := by
          rcases o with _ | j
          · show n none ≤ 2 * n none
            omega
          · show n (some j) ≤ 1 * n (some j)
            omega
      _ ≤ _ := Finset.single_le_sum (f := fun o => o.elim 2 (fun _ => 1) * n o)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have h := Finset.card_le_card_of_injOn
    (s := s.filter fun n => monomialParabolicWeight n = i)
    (f := fun n : Option (Fin d) →₀ ℕ => fun o =>
      (⟨n o % (i + 1), Nat.mod_lt _ (Nat.succ_pos i)⟩ : Fin (i + 1)))
    (t := (Finset.univ : Finset (Option (Fin d) → Fin (i + 1))))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_option] using h
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    ext o
    have := congrFun hab o
    simp only at this
    have h1 : a o < i + 1 := Nat.lt_succ_of_le (ha' ▸ hle a o)
    have h2 : b o < i + 1 := Nat.lt_succ_of_le (hb' ▸ hle b o)
    have := congrArg Fin.val this
    simp only at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this

theorem scalarRms_le_of_abs_le_cyl {S : Set (Vec d × ℝ)} {f : Vec d × ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ z ∈ S, |f z| ≤ M) : scalarRms volume S f ≤ M := by
  unfold scalarRms
  rw [Real.sqrt_le_left hM]
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (volume S) ⊤ with hS | hS
  · simp [measureReal_def, hS, sq_nonneg]
  rcases eq_or_ne (volume S) 0 with hS0 | hS0
  · simp [measureReal_def, hS0, sq_nonneg]
  have hpos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS
  have hI : ‖∫ z in S, f z ^ 2‖ ≤ M ^ 2 * volume.real S :=
    norm_setIntegral_le_of_norm_le_const hS.lt_top fun z hz => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h z hz) 2
  rw [Real.norm_eq_abs] at hI
  rw [inv_mul_le_iff₀ hpos]
  linarith [le_abs_self (∫ z in S, f z ^ 2)]

/-! ### (3.27) -/

/-- **The second inequality of (3.27)** for the parts, from the parabolic (3.7) (AKM 5607-5616):
for an `A`-caloric polynomial `p = evalSpaceTime P`, the part of parabolic weight `i` satisfies
`‖parabolicPart P i‖_{L̲²(Q_r)} ≤ C ‖p‖_{L̲²(Q_r)}`, through `r^i |∇^i p(0)|`. -/
theorem scalarRms_parabolicPart_le_of_caloric (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (k : ℕ) (P : MvPolynomial (Option (Fin d)) ℝ), evalSpaceTime P ∈ caloricPolys A k →
      ∀ r : ℝ, 0 < r →
        scalarRms volume (parabolicCylinder d r) (parabolicPart P i) ≤
          C * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := by
  obtain ⟨C7, hC7, h37⟩ := caloricPoly_pointwise_bound d hΛ
  set K : ℝ := ∑ j ∈ Finset.range (i + 1), C7 j with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => (hC7 j).le
  refine ⟨((i + 1) ^ (d + 1) : ℕ) * K, by positivity, ?_⟩
  intro A hAs hb k P hP r hr
  set N := scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have h0 : ((0 : Vec d × ℝ)) ∈ parabolicCylinder d (r / 2) :=
    ⟨show euclideanNorm ((0 : Vec d) - 0) < r / 2 by
        simpa [euclideanNorm_eq_euclideanSpace_norm] using half_pos hr,
      ⟨by simp only [Prod.snd_zero]; nlinarith, le_rfl⟩⟩
  -- each coefficient of weight `i`, times `r^i`
  have hcoeff : ∀ n : Option (Fin d) →₀ ℕ, monomialParabolicWeight n = i →
      |P.coeff n| * r ^ i ≤ K * N := by
    intro n hn
    obtain ⟨m, ι, hw, hle⟩ := abs_coeff_le_abs_iteratedFDeriv P n
    have hb7 := h37 A hAs hb k _ hP r hr m ι 0 h0
    rw [hw, hn] at hb7
    have hm : m ≤ i := by have := le_parabolicWeight ι; omega
    have hCK : C7 m ≤ K :=
      Finset.single_le_sum (f := C7) (fun j _ => (hC7 j).le) (Finset.mem_range.2 (by omega))
    have hri : 0 < r ^ i := pow_pos hr i
    calc |P.coeff n| * r ^ i ≤ C7 m / r ^ i * N * r ^ i :=
          mul_le_mul_of_nonneg_right (hle.trans hb7) hri.le
      _ = C7 m * N := by field_simp
      _ ≤ K * N := mul_le_mul_of_nonneg_right hCK hN0
  refine scalarRms_le_of_abs_le_cyl (by positivity) fun z hz => ?_
  unfold parabolicPart
  set S := P.support.filter fun n => monomialParabolicWeight n = i with hS
  calc |∑ n ∈ S, P.coeff n * spaceTimeMonomial n z|
      ≤ ∑ n ∈ S, |P.coeff n| * |spaceTimeMonomial n z| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp_rw [abs_mul]
    _ ≤ ∑ _n ∈ S, K * N := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := (Finset.mem_filter.1 hn).2
        calc |P.coeff n| * |spaceTimeMonomial n z| ≤ |P.coeff n| * r ^ i :=
              mul_le_mul_of_nonneg_left (hn' ▸ abs_spaceTimeMonomial_le n hz) (abs_nonneg _)
          _ ≤ K * N := hcoeff n hn'
    _ = S.card * (K * N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((i + 1) ^ (d + 1) : ℕ) * (K * N) := by
        gcongr
        exact_mod_cast card_filter_monomialParabolicWeight_le P.support i
    _ = _ := by ring

/-- **The first inequality of (3.27)**: `‖p‖_{L̲²(Q_r)} ≤ ∑_{m ≤ k} ‖parabolicPart P m‖_{L̲²(Q_r)}`
for a polynomial of parabolic degree at most `k` (triangle inequality). -/
theorem scalarRms_le_sum_parabolicPart_cyl {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) (r : ℝ) :
    scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) ≤
      ∑ m ∈ Finset.range (k + 1), scalarRms volume (parabolicCylinder d r) (parabolicPart P m) := by
  have e : evalSpaceTime P = fun z => ∑ m ∈ Finset.range (k + 1), (1 : ℝ) * parabolicPart P m z :=
    funext fun z => by simp only [one_mul]; exact evalSpaceTime_eq_sum_parabolicPart hP z
  rw [e]
  refine (scalarRms_finset_sum_le_gen (Finset.range (k + 1))
    (fun m => memLp_parabolicPart P m r) (fun _ => 1)).trans (le_of_eq ?_)
  simp

/-- **(3.27) for `Ā_k`, with cylinders** (AKM 5612-5616): for an `A`-caloric polynomial `p` of
parabolic degree at most `k`,
`‖p‖_{L̲²(Q_r)} ≤ ∑_{m ≤ k} ‖parabolicPart P m‖_{L̲²(Q_r)} ≤ C_k ‖p‖_{L̲²(Q_r)}`. -/
theorem caloric_equation_3_27 (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k →
      evalSpaceTime P ∈ caloricPolys A k → ∀ r : ℝ, 0 < r →
        scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) ≤
          ∑ m ∈ Finset.range (k + 1),
            scalarRms volume (parabolicCylinder d r) (parabolicPart P m) ∧
        ∑ m ∈ Finset.range (k + 1),
            scalarRms volume (parabolicCylinder d r) (parabolicPart P m) ≤
          C * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := by
  choose C hC h using fun m => scalarRms_parabolicPart_le_of_caloric d hΛ m
  refine ⟨∑ m ∈ Finset.range (k + 1), C m, Finset.sum_nonneg fun m _ => hC m, ?_⟩
  intro A hAs hb P hdeg hP r hr
  refine ⟨scalarRms_le_sum_parabolicPart_cyl hdeg r, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ => h m A hAs hb k P hP r hr

end QSH
