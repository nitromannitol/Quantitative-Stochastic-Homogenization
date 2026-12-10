import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallIteration
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus

/-!
# Lemma 3.30, fourth step: the normal derivatives from the equation

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30 (AKM 7491-7505): "By the equation,
we deduce the existence of a bounded matrix `A_m` such that `∂_d² u_{m−1}(x) = A_m ∇u_m(x)`.
Indeed, this follows from the positivity of `a_dd` [...]. Using this formula repeatedly it is easy
to see that there exists a bounded matrix `B_m` such that `∇^m u = B_m ∇u_{m−1}`." Here the
normal direction is `e_i` and `ā_{ii} ≥ 1`: `∂_i² u = -ā_{ii}⁻¹ ∑_{(l,m) ≠ (i,i)} ā_{lm} ∂_l ∂_m u`,
and differentiating this identity reduces any derivative containing `∂_i` at least twice to
derivatives containing it fewer times (between (3.123) and the bound on `‖∇^m u‖_{L²(E_{R/2})}`).

* `coordinateDerivative_congr_of_eqOn`, `tangentialDeriv_congr_of_eqOn`: locality of derivatives
  on open sets.
* `tangentialDeriv_perm`: on an open set where `v` is smooth, `∂_L v` only depends on `L` up to
  permutation (symmetry of second derivatives).
* `tangentialDeriv_finset_sum`: `∂_L` of a finite linear combination of smooth functions.
* `HasWeakDivergence.classical_of_contDiffOn`: a smooth weak solution of `-∇ · A∇w = 0` solves it
  classically, `∑_{l,m} A_{lm} ∂_l ∂_m w = 0`; `tangentialDeriv_equation`: so does every `∂_L w`.
* `scalarRms_tangentialDeriv_le_of_tangential` (the normal derivatives): if all derivatives of
  order `n` with at most one `∂_i` are in `L²(V)` with norm at most `S`, then so is every
  derivative `∂_L w` of order `n`, with norm at most `(d² Λ)^{#\{∂_i \in L\}} S`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Locality, symmetry and linearity of derivatives on open sets -/

theorem coordinateDerivative_congr_of_eqOn {U : Set (Vec d)} (hU : IsOpen U) {f g : Vec d → ℝ}
    (hfg : EqOn f g U) (k : Fin d) : EqOn (coordinateDerivative k f) (coordinateDerivative k g) U :=
  fun x hx => by
    unfold coordinateDerivative
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg).fderiv_eq]

theorem tangentialDeriv_congr_of_eqOn {U : Set (Vec d)} (hU : IsOpen U) {f g : Vec d → ℝ}
    (hfg : EqOn f g U) : ∀ L : List (Fin d), EqOn (tangentialDeriv L f) (tangentialDeriv L g) U
  | [] => hfg
  | k :: L => by
    simp only [tangentialDeriv_cons]
    exact coordinateDerivative_congr_of_eqOn hU (tangentialDeriv_congr_of_eqOn hU hfg L) k

theorem tangentialDeriv_zero : ∀ L : List (Fin d),
    tangentialDeriv L (fun _ : Vec d => (0 : ℝ)) = fun _ => 0
  | [] => rfl
  | k :: L => by
    rw [tangentialDeriv_cons, tangentialDeriv_zero L]
    funext x
    simp [coordinateDerivative]

theorem tangentialDeriv_append (L M : List (Fin d)) (v : Vec d → ℝ) :
    tangentialDeriv (L ++ M) v = tangentialDeriv L (tangentialDeriv M v) := by
  unfold tangentialDeriv
  rw [List.foldr_append]

/-- On an open set where `v` is smooth, `∂_L v` only depends on the list `L` up to permutation. -/
theorem tangentialDeriv_perm {U : Set (Vec d)} (hU : IsOpen U) {v : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) {L L' : List (Fin d)} (h : L.Perm L') :
    EqOn (tangentialDeriv L v) (tangentialDeriv L' v) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons k _ ih =>
    simp only [tangentialDeriv_cons]
    exact coordinateDerivative_congr_of_eqOn hU ih k
  | swap a b L =>
    intro x hx
    simp only [tangentialDeriv_cons]
    exact coordinateDerivative_comm_of_contDiffOn hU (contDiffOn_tangentialDeriv hU hv L) hx b a
  | trans _ _ ih₁ ih₂ => exact fun x hx => (ih₁ hx).trans (ih₂ hx)

theorem coordinateDerivative_finset_sum {ι : Type*} (s : Finset ι) {U : Set (Vec d)}
    (hU : IsOpen U) {f : ι → Vec d → ℝ} (hf : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (f p) U) (c : ι → ℝ)
    (k : Fin d) {x : Vec d} (hx : x ∈ U) :
    coordinateDerivative k (fun y => ∑ p ∈ s, c p * f p y) x =
      ∑ p ∈ s, c p * coordinateDerivative k (f p) x := by
  have hd : ∀ p ∈ s, HasFDerivAt (fun y => c p * f p y) (c p • fderiv ℝ (f p) x) x :=
    fun p _ => (((hf p).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.const_mul (c p)
  unfold coordinateDerivative
  rw [(HasFDerivAt.fun_sum hd).fderiv]
  simp

theorem tangentialDeriv_finset_sum {ι : Type*} (s : Finset ι) {U : Set (Vec d)} (hU : IsOpen U)
    {f : ι → Vec d → ℝ} (hf : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (f p) U) (c : ι → ℝ) :
    ∀ L : List (Fin d), EqOn (tangentialDeriv L fun y => ∑ p ∈ s, c p * f p y)
      (fun y => ∑ p ∈ s, c p * tangentialDeriv L (f p) y) U
  | [] => fun _ _ => rfl
  | k :: L => fun x hx => by
    simp only [tangentialDeriv_cons]
    rw [coordinateDerivative_congr_of_eqOn hU (tangentialDeriv_finset_sum s hU hf c L) k hx]
    exact coordinateDerivative_finset_sum s hU (fun p => contDiffOn_tangentialDeriv hU (hf p) L) c
      k hx

/-! ## The equation in classical form -/

/-- **A smooth weak solution is a classical solution**: if `w` is smooth on the open set `U` and
`-∇ · A∇w = 0` weakly in `U`, then `∑_{l,m} A_{lm} ∂_l ∂_m w = 0` on `U`. -/
theorem HasWeakDivergence.classical_of_contDiffOn {U : Set (Vec d)} (hU : IsOpen U) {A : Mat d}
    {w : Vec d → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
    (hdiv : HasWeakDivergence U (fun x => A.mulVec (gradient w x)) (fun _ => 0)) :
    ∀ x ∈ U, ∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv [p.1, p.2] w x = 0 := by
  set h : Vec d → ℝ := fun x => ∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv [p.1, p.2] w x
    with hhdef
  have hwm : ∀ m, ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivative m w) U :=
    contDiffOn_coordinateDerivative hU hw
  have hpc : ∀ p : Fin d × Fin d, ContinuousOn (tangentialDeriv [p.1, p.2] w) U :=
    fun p => (contDiffOn_tangentialDeriv hU hw [p.1, p.2]).continuousOn
  have hhc : ContinuousOn h U :=
    continuousOn_finsetSum _ fun p _ => continuousOn_const.mul (hpc p)
  have hloc : ∀ p : Fin d × Fin d, LocallyIntegrableOn (tangentialDeriv [p.1, p.2] w) U volume :=
    fun p => (hpc p).locallyIntegrableOn hU.measurableSet
  have hlocm : ∀ m, LocallyIntegrableOn (coordinateDerivative m w) U volume :=
    fun m => (hwm m).continuousOn.locallyIntegrableOn hU.measurableSet
  -- `∫ h φ = 0` for every test function
  have htest : ∀ φ : Vec d → ℝ, IsSpatialTest U φ → (∫ x in U, h x * φ x) = 0 := by
    intro φ hφ
    have hI : ∀ p : Fin d × Fin d,
        IntegrableOn (fun x => tangentialDeriv [p.1, p.2] w x * φ x) U :=
      fun p => integrableOn_mul_spatialTest (hloc p) hφ
    have hJ : ∀ p : Fin d × Fin d,
        IntegrableOn (fun x => coordinateDerivative p.2 w x * coordinateDerivative p.1 φ x) U :=
      fun p => integrableOn_mul_spatialTest (hlocm p.2) (isSpatialTest_coordinateDerivative hφ p.1)
    have hweak : ∀ p : Fin d × Fin d,
        (∫ x in U, coordinateDerivative p.2 w x * coordinateDerivative p.1 φ x) =
          -∫ x in U, tangentialDeriv [p.1, p.2] w x * φ x :=
      fun p => (hasWeakGradient_gradient_of_contDiffOn hU (hwm p.2) p.1).2.2 φ hφ
    have heq := hdiv.2.2 φ hφ
    simp only [zero_mul, integral_zero, neg_zero] at heq
    have hpt : ∀ x, dot (A.mulVec (gradient w x)) (gradient φ x) =
        ∑ p : Fin d × Fin d, A p.1 p.2 *
          (coordinateDerivative p.2 w x * coordinateDerivative p.1 φ x) := by
      intro x
      simp only [dot, Matrix.mulVec, dotProduct, gradient, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    simp only [hpt] at heq
    rw [integral_finsetSum _ fun p _ => (hJ p).const_mul _] at heq
    simp only [integral_const_mul, hweak] at heq
    have e : (fun x => h x * φ x) =
        fun x => ∑ p : Fin d × Fin d, A p.1 p.2 * (tangentialDeriv [p.1, p.2] w x * φ x) := by
      funext x
      simp only [hhdef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [e, integral_finsetSum _ fun p _ => (hI p).const_mul _]
    simp only [integral_const_mul]
    have : ∑ p : Fin d × Fin d, A p.1 p.2 * -∫ x in U, tangentialDeriv [p.1, p.2] w x * φ x =
        -∑ p : Fin d × Fin d, A p.1 p.2 * ∫ x in U, tangentialDeriv [p.1, p.2] w x * φ x := by
      simp [mul_neg, Finset.sum_neg_distrib]
    linarith
  -- the fundamental lemma, then continuity
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hhc.locallyIntegrableOn hU.measurableSet) fun φ hφ hφc hφU => by
      have := htest φ ⟨hφ, hφc, hφU⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hφU h'), zero_smul]]
      simp only [smul_eq_mul]
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [mul_comm]
  have hae' : h =ᵐ[volume.restrict U] fun _ => 0 :=
    (ae_restrict_iff' hU.measurableSet).2 hae
  exact fun x hx => Measure.eqOn_open_of_ae_eq hae' hU hhc continuousOn_const hx

/-- Every derivative `∂_L w` of a smooth solution solves the equation classically. -/
theorem tangentialDeriv_equation {U : Set (Vec d)} (hU : IsOpen U) {A : Mat d}
    {w : Vec d → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
    (heq : ∀ x ∈ U, ∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv [p.1, p.2] w x = 0)
    (L : List (Fin d)) :
    ∀ x ∈ U, ∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv (p.1 :: p.2 :: L) w x = 0 := by
  intro x hx
  have h0 := tangentialDeriv_congr_of_eqOn hU (g := fun _ => 0) heq L hx
  rw [tangentialDeriv_zero] at h0
  have h1 := tangentialDeriv_finset_sum Finset.univ hU
    (f := fun p : Fin d × Fin d => tangentialDeriv [p.1, p.2] w)
    (fun p => contDiffOn_tangentialDeriv hU hw [p.1, p.2]) (fun p => A p.1 p.2) L hx
  have h2 : (∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv L (tangentialDeriv [p.1, p.2] w) x)
      = 0 := h1.symm.trans h0
  rw [← h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← tangentialDeriv_append]
  exact congrArg _ (tangentialDeriv_perm hU hw (List.perm_append_comm (l₁ := L)
    (l₂ := [p.1, p.2])) hx).symm

/-- **The normal derivative from the equation**: `∂_i² ∂_L w = -A_{ii}⁻¹ ∑_{(l,m) ≠ (i,i)}
A_{lm} ∂_l ∂_m ∂_L w`. -/
theorem tangentialDeriv_normal_eq {U : Set (Vec d)} {A : Mat d} {i : Fin d} (hAii : A i i ≠ 0)
    {w : Vec d → ℝ} {L : List (Fin d)}
    (heq : ∀ x ∈ U, ∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv (p.1 :: p.2 :: L) w x = 0) :
    ∀ x ∈ U, tangentialDeriv (i :: i :: L) w x =
      ∑ p ∈ Finset.univ.erase (i, i), -(A i i)⁻¹ * A p.1 p.2 *
        tangentialDeriv (p.1 :: p.2 :: L) w x := by
  intro x hx
  have h := heq x hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, i))] at h
  simp only [mul_assoc, ← Finset.mul_sum]
  field_simp
  linarith

/-! ## The `L²` bounds for all derivatives -/

/-- **The normal derivatives** ((3.124)): let `w` be smooth on the open set `U` and solve
`∑_{l,m} A_{lm} ∂_l ∂_m w = 0` there, with `A_{ii} ≥ 1` and `|A_{lm}| ≤ Λ`, and let `V ⊆ U` be
measurable. If every derivative `∂_K w`, `∂_j ∂_K w` of order `n` with `K` tangential (`i ∉ K`)
is in `L²(V)` with `‖·‖_{L̲²(V)} ≤ S`, then so is every derivative `∂_L w` of order `n`, with
`‖∂_L w‖_{L̲²(V)} ≤ (d² Λ)^{c} S`, `c` the number of `∂_i` in `L`. -/
theorem scalarRms_tangentialDeriv_le_of_tangential {U V : Set (Vec d)} (hU : IsOpen U)
    (hVU : V ⊆ U) (hV : MeasurableSet V) {A : Mat d} {Λ : ℝ} (hΛ : 1 ≤ Λ) {i : Fin d}
    (hAii : 1 ≤ A i i) (hA : ∀ l m, |A l m| ≤ Λ) {w : Vec d → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
    (heq : ∀ x ∈ U, ∑ p : Fin d × Fin d, A p.1 p.2 * tangentialDeriv [p.1, p.2] w x = 0)
    {n : ℕ} {S : ℝ} (hS : 0 ≤ S)
    (htan : ∀ K : List (Fin d), i ∉ K → K.length = n →
      MemLp (tangentialDeriv K w) 2 (volume.restrict V) ∧
        scalarRms volume V (tangentialDeriv K w) ≤ S)
    (htan' : ∀ K : List (Fin d), i ∉ K → K.length + 1 = n → ∀ j,
      MemLp (tangentialDeriv (j :: K) w) 2 (volume.restrict V) ∧
        scalarRms volume V (tangentialDeriv (j :: K) w) ≤ S) :
    ∀ L : List (Fin d), L.length = n →
      MemLp (tangentialDeriv L w) 2 (volume.restrict V) ∧
        scalarRms volume V (tangentialDeriv L w) ≤ ((d : ℝ) ^ 2 * Λ) ^ L.count i * S := by
  classical
  set c : ℝ := (d : ℝ) ^ 2 * Λ with hcdef
  have hd : 1 ≤ (d : ℝ) := by
    have : 0 < d := Fin.pos i
    exact_mod_cast this
  have hc1 : 1 ≤ c := by
    rw [hcdef]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  -- transfer along a pointwise identity on `U`
  have htrans : ∀ {f g : Vec d → ℝ}, EqOn f g U → MemLp g 2 (volume.restrict V) →
      MemLp f 2 (volume.restrict V) ∧ scalarRms volume V f = scalarRms volume V g := by
    intro f g hfg hg
    have hae : ∀ᵐ x ∂(volume.restrict V), f x = g x :=
      (ae_restrict_iff' hV).2 (Eventually.of_forall fun x hx => hfg (hVU hx))
    exact ⟨hg.ae_eq (hae.mono fun x hx => hx.symm), scalarRms_congr_ae hae⟩
  intro L
  induction hm : L.count i using Nat.strong_induction_on generalizing L with
  | _ m ih =>
    intro hlen
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · -- tangential
        have hiL : i ∉ L := List.count_eq_zero.1 hm
        obtain ⟨h1, h2⟩ := htan L hiL hlen
        exact ⟨h1, by simpa using h2⟩
      · -- one normal derivative
        set K := L.erase i with hK
        have hiL : i ∈ L := List.count_pos_iff.1 (by omega)
        have hperm : L.Perm (i :: K) := List.perm_cons_erase hiL
        have hiK : i ∉ K := by
          refine List.count_eq_zero.1 ?_
          rw [hK, List.count_erase_self]
          omega
        have hKlen : K.length + 1 = n := by
          rw [← hlen, hperm.length_eq, List.length_cons]
        obtain ⟨h1, h2⟩ := htan' K hiK hKlen i
        obtain ⟨h3, h4⟩ := htrans (tangentialDeriv_perm hU hw hperm) h1
        refine ⟨h3, ?_⟩
        rw [h4, pow_one]
        nlinarith
    · -- at least two normal derivatives: the equation
      set K := (L.erase i).erase i with hK
      have hiL : i ∈ L := List.count_pos_iff.1 (by omega)
      have hcount1 : (L.erase i).count i = m - 1 := by
        rw [List.count_erase_self, hm]
      have hiL' : i ∈ L.erase i := List.count_pos_iff.1 (by omega)
      have hperm : L.Perm (i :: i :: K) :=
        (List.perm_cons_erase hiL).trans (List.Perm.cons i (List.perm_cons_erase hiL'))
      have hcountK : K.count i = m - 2 := by
        rw [hK, List.count_erase_self, hcount1]
        omega
      have hKlen : K.length + 2 = n := by
        rw [← hlen, hperm.length_eq]
        simp
      have hAii0 : A i i ≠ 0 := by linarith
      have hnorm := tangentialDeriv_normal_eq hAii0 (tangentialDeriv_equation hU hw heq K)
      -- the bounds for the terms `∂_l ∂_m ∂_K w`, `(l, m) ≠ (i, i)`
      have hterm : ∀ p ∈ Finset.univ.erase (i, i),
          MemLp (tangentialDeriv (p.1 :: p.2 :: K) w) 2 (volume.restrict V) ∧
            scalarRms volume V (tangentialDeriv (p.1 :: p.2 :: K) w) ≤ c ^ (m - 1) * S := by
        intro p hp
        have hpne : p ≠ (i, i) := Finset.ne_of_mem_erase hp
        have hcnt : (p.1 :: p.2 :: K).count i ≤ m - 1 := by
          simp only [List.count_cons, hcountK, beq_iff_eq]
          by_cases h1 : p.1 = i <;> by_cases h2 : p.2 = i
          · exact absurd (Prod.ext h1 h2) hpne
          all_goals simp [h1, h2]; omega
        obtain ⟨h1, h2⟩ := ih _ (by omega) (p.1 :: p.2 :: K) rfl (by simp; omega)
        exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hc1 hcnt) hS)⟩
      set F : Fin d × Fin d → Vec d → ℝ := fun p =>
        if p = (i, i) then fun _ => 0 else tangentialDeriv (p.1 :: p.2 :: K) w with hFdef
      have hF : ∀ p, MemLp (F p) 2 (volume.restrict V) := by
        intro p
        by_cases hp : p = (i, i)
        · simp only [hFdef, hp, ite_true]; exact MemLp.zero'
        · simp only [hFdef, hp, ite_false]
          exact (hterm p (Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩)).1
      have hFeq : ∀ p ∈ Finset.univ.erase (i, i), F p = tangentialDeriv (p.1 :: p.2 :: K) w :=
        fun p hp => by simp [hFdef, Finset.ne_of_mem_erase hp]
      have hsum : EqOn (tangentialDeriv L w)
          (fun x => ∑ p ∈ Finset.univ.erase (i, i), -(A i i)⁻¹ * A p.1 p.2 * F p x) U := by
        intro x hx
        rw [tangentialDeriv_perm hU hw hperm hx, hnorm x hx]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hFeq p hp]
      have hmemsum : MemLp (fun x => ∑ p ∈ Finset.univ.erase (i, i),
          -(A i i)⁻¹ * A p.1 p.2 * F p x) 2 (volume.restrict V) :=
        memLp_finsetSum _ fun p _ => (hF p).const_mul _
      obtain ⟨h1, h2⟩ := htrans hsum hmemsum
      refine ⟨h1, ?_⟩
      rw [h2]
      have hAinv : |-(A i i)⁻¹| ≤ 1 := by
        rw [abs_neg, abs_inv, abs_of_pos (by linarith)]
        exact inv_le_one_of_one_le₀ hAii
      calc scalarRms volume V (fun x => ∑ p ∈ Finset.univ.erase (i, i),
            -(A i i)⁻¹ * A p.1 p.2 * F p x)
          ≤ ∑ p ∈ Finset.univ.erase (i, i), |-(A i i)⁻¹ * A p.1 p.2| *
              scalarRms volume V (F p) := scalarRms_finset_sum_le _ hF _
        _ ≤ ∑ p ∈ Finset.univ.erase (i, i), Λ * (c ^ (m - 1) * S) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [hFeq p hp, abs_mul]
            refine mul_le_mul ?_ (hterm p hp).2 (scalarRms_nonneg _ _) (by linarith)
            calc |-(A i i)⁻¹| * |A p.1 p.2| ≤ 1 * Λ :=
                  mul_le_mul hAinv (hA _ _) (abs_nonneg _) zero_le_one
              _ = Λ := one_mul _
        _ ≤ ∑ _p : Fin d × Fin d, Λ * (c ^ (m - 1) * S) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => by positivity
        _ = c ^ m * S := by
            have hpow : c ^ m = c ^ (m - 1) * c := by
              rw [← pow_succ]; congr 1; omega
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, hpow, hcdef]
            push_cast
            ring

end QSH
