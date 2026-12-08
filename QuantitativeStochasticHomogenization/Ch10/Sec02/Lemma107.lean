import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010

/-!
# Lemma 10.7: `J(U, X, X*) = μ(U, X) + μ*(U, X*) - X·X*`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, on a bounded open convex domain `D`.

* `doubleMu_eq_half_coarseMatrix`: `μ(D, X) = ½ X·A(D)X`.
* `exists_isResponseField_add`: every `(V, g) ∈ L²_pot(D) × L²_sol(D)` is `S - T` with `S ∈ S(D)` and
  `T ∈ L²_pot,0(D) × L²_sol,0(D)`; `S` is the `A`-orthogonal correction of `(V, g)` obtained from
  the Hilbert-space minimization of the coarse-graining library (`affineMinimizerMap`) for the
  coercive symmetric form `∫_D T·A S` on the closed correction space.
* `average_le_responseValue`: the value of `(V, g)` in (10.16) is at most the value of `S` in (10.20)
  at `X = 0`, since the averages of `L²_pot,0` and `L²_sol,0` fields vanish.
* `doubleMuStar_eq_doubleJ` (10.23): `μ*(D, X*) = sup_{S ∈ S(D)} ⨍_D (X*·S - ½ S·AS)`.
* `doubleMuStar_eq_half_coarseStarInv`: `μ*(D, X*) = ½ X*·A*(D)⁻¹X*`.
* `lemma_10_7` (10.22).
* `lemma_10_7_maximizer`: the second statement; if `S*` maximizes (10.16) (`IsMuStarMaximizer`, which
  exists by `exists_isMuStarMaximizer`) and `S₀` minimizes (10.15) (`IsMuMinimizer`), then `S* - S₀` is
  the maximizer of (10.20).
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem toHilbertBlockL2OfBlockField_blockField {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g) :
    _root_.Homogenization.toHilbertBlockL2OfBlockField
        (_root_.Homogenization.memBlockL2_blockField hf hg) =
      _root_.Homogenization.toHilbertBlockL2OfComponents hf hg := by
  apply MeasureTheory.Lp.ext
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfBlockField
      (_root_.Homogenization.memBlockL2_blockField hf hg),
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg] with x h1 h2
  rw [h1, h2]
  rfl

theorem toHilbertBlockL2OfComponents_add {U : Set (Vec d)} {f g f' g' : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g)
    (hf' : _root_.Homogenization.MemVectorL2 U f') (hg' : _root_.Homogenization.MemVectorL2 U g') :
    _root_.Homogenization.toHilbertBlockL2OfComponents (hf.add hf') (hg.add hg') =
      _root_.Homogenization.toHilbertBlockL2OfComponents hf hg +
        _root_.Homogenization.toHilbertBlockL2OfComponents hf' hg' := by
  apply MeasureTheory.Lp.ext
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfComponents (hf.add hf') (hg.add hg'),
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg,
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf' hg',
    MeasureTheory.Lp.coeFn_add (_root_.Homogenization.toHilbertBlockL2OfComponents hf hg)
      (_root_.Homogenization.toHilbertBlockL2OfComponents hf' hg')] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  apply _root_.Homogenization.HilbertBlockVec.ext
  · ext i
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField]
  · ext i
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField]

private theorem dot_sub_right_aux (x u v : Vec d) : dot x (u - v) = dot x u - dot x v := by
  unfold dot
  simp [mul_sub, Finset.sum_sub_distrib]

private theorem representativePairing_zero_left_aux (m : Mat d) (p q : Vec d) :
    representativePairing m 0 0 p q = 0 := by
  simp [representativePairing, dot]

private theorem integrable_dot_const_of_memLp {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (qs : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict U)) :
    Integrable (fun x => dot qs (T x)) (volume.restrict U) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)

private theorem integral_dot_eq_zero_of_integral_coord_eq_zero {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (qs : Vec d)
    {T : Vec d → Vec d} (hT : MemLp T 2 (volume.restrict U))
    (h0 : ∀ i, ∫ x in U, T x i = 0) : ∫ x in U, dot qs (T x) = 0 := by
  unfold dot
  rw [integral_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)]
  simp [integral_const_mul, h0]

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

theorem exists_isResponseField_add_of_neZero [NeZero d] (V g : Vec d → Vec d)
    (hV : IsL2PotOn D V) (hg : IsL2SolOn D g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  classical
  let U : Set (Vec d) := (D : Set (Vec d))
  have hU : _root_.Homogenization.IsOpenBoundedConvexDomain U := D.isDomain
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    hU.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume U).toReal :=
    _root_.Homogenization.Internal.Ch02.BookCh02.domain_volume_pos D
  let a' := a.toCGCoeffOn D
  let b := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn D a'
  have hEll := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn_isEllipticFieldOn D a'
  have hab := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn_ae_eq D a'
  let M := (_root_.Homogenization.MuCoeffOperatorData.ofIsEllipticFieldOn
    hEll).toMuOperatorRealizationOfIsEllipticFieldOn hEll hvol
  let R := _root_.Homogenization.potentialSolenoidalL2RecoveryData_ofSubmoduleClosures_of_potentialZeroTraceClosureRealization
    (_root_.Homogenization.PotentialSolenoidalL2Data.hasPotentialZeroTraceClosureRealization_of_isOpenBoundedConvexDomain hU)
  let Rc := R.toMuCorrectionSpaceRecoveryData
  let K := Rc.correctionSpace
  let B := _root_.Homogenization.energyBilinOfOperator M.operator
  let x₀ := _root_.Homogenization.toHilbertBlockL2OfComponents hV.1 hg.1
  let S := _root_.Homogenization.affineMinimizerMap K B M.operatorCoercive x₀
  have hk : S - x₀ ∈ K := _root_.Homogenization.sub_affineMinimizerMap_apply_mem K B _ x₀
  let Z := Rc.repr ⟨S - x₀, hk⟩
  have hZ : Z.toHilbertBlockL2 = S - x₀ := Rc.repr_eq _
  have hS1 : _root_.Homogenization.MemVectorL2 U (fun x => V x + Z.potential x) :=
    hV.1.add Z.potential_memL2
  have hS2 : _root_.Homogenization.MemVectorL2 U (fun x => g x + Z.flux x) :=
    hg.1.add Z.flux_memL2
  have hSeq : S = _root_.Homogenization.toHilbertBlockL2OfComponents hS1 hS2 := by
    have h1 : _root_.Homogenization.toHilbertBlockL2OfComponents hS1 hS2 = x₀ + Z.toHilbertBlockL2 :=
      toHilbertBlockL2OfComponents_add hV.1 hg.1 Z.potential_memL2 Z.flux_memL2
    rw [h1, hZ]
    abel
  have hP0 : IsL2Pot0On D Z.potential := by
    rcases Z.isPotentialZeroTrace with ⟨φ, hφ⟩
    exact ⟨Z.potential_memL2, φ, by rw [hφ]⟩
  have hS0 : IsL2Sol0On D Z.flux := ⟨Z.flux_memL2, Z.isSolenoidalZeroNormalTrace⟩
  refine ⟨Z.potential, Z.flux, hP0, hS0, ?_, ?_, ?_⟩
  · refine _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
      (_root_.Homogenization.isPotentialOn_add
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hV)
        (_root_.Homogenization.IsPotentialZeroTraceOn.isPotentialOn Z.isPotentialZeroTrace))
  · exact _root_.Homogenization.Internal.Ch02.BookCh02.solenoidalFieldOn_of_isSolenoidalOn hS2
      (_root_.Homogenization.isSolenoidalOn_add_of_memVectorL2 hg.1 Z.flux_memL2 hg.2
        (_root_.Homogenization.IsSolenoidalZeroNormalTraceOn.isSolenoidalOn
          Z.isSolenoidalZeroNormalTrace))
  · intro T₁ T₂ hT₁ hT₂
    have hw : _root_.Homogenization.toHilbertBlockL2OfComponents hT₁.1 hT₂.1 ∈ K :=
      Rc.mem_correctionSpace hT₁.1 hT₂.1
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn hT₁)
        hT₂.2
    have h0 : B S (_root_.Homogenization.toHilbertBlockL2OfComponents hT₁.1 hT₂.1) = 0 :=
      _root_.Homogenization.affineMinimizerMap_firstVariation K B M.operatorCoercive x₀ ⟨_, hw⟩
    rw [hSeq, ← toHilbertBlockL2OfBlockField_blockField hS1 hS2,
      ← toHilbertBlockL2OfBlockField_blockField hT₁.1 hT₂.1,
      M.energyBilin_eq_volumeAverage_swap_of_memBlockL2] at h0
    have h1 : ∫ x in U, _root_.Homogenization.blockVecDot (_root_.Homogenization.blockField T₁ T₂ x)
        (_root_.Homogenization.blockMatVecMul (_root_.Homogenization.blockCoeffField b.toCoeffField x)
          (_root_.Homogenization.blockField (fun x => V x + Z.potential x)
            (fun x => g x + Z.flux x) x)) = 0 := by
      unfold _root_.Homogenization.volumeAverage at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (inv_ne_zero hvol.ne')
      · exact h
    rw [← h1]
    refine integral_congr_ae ?_
    have hab' : ∀ᵐ x ∂(volume.restrict U), b.toCoeffField x = a'.toCoeffField x := hab
    filter_upwards [hab'] with x hx
    have hcoef : _root_.Homogenization.blockCoeffField b.toCoeffField x =
        _root_.Homogenization.Book.Ch02.blockMatrixField a' x := by
      change _root_.Homogenization.blockMatrixOfCoeff (b.toCoeffField x) =
        _root_.Homogenization.blockMatrixOfCoeff (a'.toCoeffField x)
      rw [hx]
    rw [hcoef]
    exact (blockVecDot_blockMatrixField a x _ _ _ _).symm


/-- The fields of `L²_pot,0(D) × L²_sol,0(D)` have vanishing average. -/
theorem integral_coord_eq_zero_of_isL2Pot0On {T : Vec d → Vec d} (hT : IsL2Pot0On D T) (i : Fin d) :
    ∫ x in (D : Set (Vec d)), T x i = 0 := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  exact congrFun (_root_.Homogenization.IsPotentialZeroTraceOn.integral_eq_zero
    (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn
      hT)) i

theorem integral_coord_eq_zero_of_isL2Sol0On {T : Vec d → Vec d} (hT : IsL2Sol0On D T) (i : Fin d) :
    ∫ x in (D : Set (Vec d)), T x i = 0 :=
  congrFun (_root_.Homogenization.IsSolenoidalZeroNormalTraceOn.integral_eq_zero
    D.isDomain.isSobolevRegularDomain hT.2) i

/-- Core inequality of (10.23): if `S = U + T` lies in `S(D)` with `T ∈ L²_pot,0 × L²_sol,0`, the
value of `U ∈ L²_pot × L²_sol` in (10.16) is at most the value of `S` in (10.20) at `X = 0`. -/
theorem average_le_responseValue (qs ps : Vec d) {V g T₁ T₂ : Vec d → Vec d}
    (hT₁ : IsL2Pot0On D T₁) (hT₂ : IsL2Sol0On D T₂)
    (hS : a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x)) :
    ⨍ x in (D : Set (Vec d)),
        (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x)) ≤
      a.responseValue D 0 0 qs ps (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  classical
  let U : Set (Vec d) := (D : Set (Vec d))
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hS1 : MemLp (fun x => V x + T₁ x) 2 (volume.restrict U) := hS.1.1
  have hS2 : MemLp (fun x => g x + T₂ x) 2 (volume.restrict U) := hS.2.1.1
  have hT1 : MemLp T₁ 2 (volume.restrict U) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict U) := hT₂.1
  have iSS := a.integrable_representativePairing hS1 hS2 hS1 hS2
  have iTS := a.integrable_representativePairing hT1 hT2 hS1 hS2
  have iTT := a.integrable_representativePairing hT1 hT2 hT1 hT2
  have lS : Integrable (fun x => dot qs (V x + T₁ x) + dot ps (g x + T₂ x)) (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hS1).add (integrable_dot_const_of_memLp ps hS2)
  have lT : Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x)) (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hT1).add (integrable_dot_const_of_memLp ps hT2)
  have hTS : ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x) = 0 :=
    hS.2.2 T₁ T₂ hT₁ hT₂
  have hlT : ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x)) = 0 := by
    rw [integral_add (integrable_dot_const_of_memLp qs hT1) (integrable_dot_const_of_memLp ps hT2),
      integral_dot_eq_zero_of_integral_coord_eq_zero qs hT1
        (integral_coord_eq_zero_of_isL2Pot0On D hT₁),
      integral_dot_eq_zero_of_integral_coord_eq_zero ps hT2
        (integral_coord_eq_zero_of_isL2Sol0On D hT₂), add_zero]
  have hTT : 0 ≤ ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) :=
    integral_nonneg fun x => a.representativePairing_self_nonneg x _ _
  have hpt : ∀ x, dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x) =
      ((-(1 / 2 : ℝ) * representativePairing (a x) (V x + T₁ x) (g x + T₂ x)
          (V x + T₁ x) (g x + T₂ x) -
        representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
          (dot qs (V x + T₁ x) + dot ps (g x + T₂ x))) +
        (representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x) -
          (dot qs (T₁ x) + dot ps (T₂ x)))) -
        (1 / 2 : ℝ) * representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
    intro x
    have hV : V x = (V x + T₁ x) - T₁ x := by abel
    have hg : g x = (g x + T₂ x) - T₂ x := by abel
    rw [representativePairing_zero_left_aux, linearRepresentative_eq_half_representativePairing]
    conv_lhs => rw [hV, hg]
    rw [representativePairing_sub_self, dot_sub_right_aux, dot_sub_right_aux,
      representativePairing_comm (a x) (V x + T₁ x) (g x + T₂ x) (T₁ x) (T₂ x)]
    ring
  have iP0 : Integrable (fun x => representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x))
      (volume.restrict U) :=
    a.integrable_representativePairing (memLp_const 0) (memLp_const 0) hS1 hS2
  have iH : Integrable (fun x => -(1 / 2 : ℝ) *
      representativePairing (a x) (V x + T₁ x) (g x + T₂ x) (V x + T₁ x) (g x + T₂ x) -
        representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
          (dot qs (V x + T₁ x) + dot ps (g x + T₂ x))) (volume.restrict U) :=
    ((iSS.const_mul _).sub iP0).add lS
  have hint : ∫ x in U, (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x)) =
      (∫ x in U, (-(1 / 2 : ℝ) *
        representativePairing (a x) (V x + T₁ x) (g x + T₂ x) (V x + T₁ x) (g x + T₂ x) -
          representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
            (dot qs (V x + T₁ x) + dot ps (g x + T₂ x)))) +
        ((∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x)) -
          ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x))) - (1 / 2 : ℝ) *
          ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
    have iR : Integrable (fun x => representativePairing (a x) (T₁ x) (T₂ x)
        (V x + T₁ x) (g x + T₂ x) - (dot qs (T₁ x) + dot ps (T₂ x))) (volume.restrict U) :=
      iTS.sub lT
    have iHR : Integrable (fun x => -(1 / 2 : ℝ) *
        representativePairing (a x) (V x + T₁ x) (g x + T₂ x) (V x + T₁ x) (g x + T₂ x) -
          representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
            (dot qs (V x + T₁ x) + dot ps (g x + T₂ x)) +
          (representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x) -
            (dot qs (T₁ x) + dot ps (T₂ x)))) (volume.restrict U) := iH.add iR
    have iQ : Integrable (fun x => (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) (volume.restrict U) :=
      iTT.const_mul _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iHR iQ,
      integral_add iH iR, integral_sub iTS lT, integral_const_mul]
  unfold responseValue
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  rw [hint, hTS, hlT]
  linarith

theorem representativePairing_eq_zero_of_dim_zero (m : Mat 0) (p' q' p q : Vec 0) :
    representativePairing m p' q' p q = 0 := by
  simp [representativePairing, dot]

theorem exists_isResponseField_add (V g : Vec d → Vec d)
    (hV : IsL2PotOn D V) (hg : IsL2SolOn D g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ f : Vec 0 → Vec 0, f = 0 := fun f => funext fun x => Subsingleton.elim _ _
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · have h := _root_.Homogenization.Book.Ch01.potentialZeroTraceFieldOn_of_h10
        (U := (D : Set (Vec 0))) 0
      convert h using 1
    · exact ⟨MeasureTheory.MemLp.zero, fun φ => by simp [_root_.Homogenization.vecDot]⟩
    · have e1 : (fun x => V x + (0 : Vec 0 → Vec 0) x) = V := Subsingleton.elim _ _
      have e2 : (fun x => g x + (0 : Vec 0 → Vec 0) x) = g := Subsingleton.elim _ _
      rw [e1, e2]
      exact ⟨hV, hg, fun T₁ T₂ _ _ => by
        simp [representativePairing_eq_zero_of_dim_zero]⟩
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.exists_isResponseField_add_of_neZero D V g hV hg


/-- **(10.23)**: `μ*(D, X*) = sup_{S ∈ S(D)} ⨍_D (X*·S - ½ S·AS)`, that is, `J(D, 0, X*)`. -/
theorem doubleMuStar_eq_doubleJ (qs ps : Vec d) :
    a.doubleMuStar D qs ps = a.doubleJ D 0 0 qs ps := by
  obtain ⟨S₁, S₂, hmax⟩ := a.exists_isResponseMaximizer D 0 0 qs ps
  have hBdd : BddAbove {E : ℝ | ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseField D S₁ S₂ ∧
      E = a.responseValue D 0 0 qs ps S₁ S₂} :=
    ⟨a.responseValue D 0 0 qs ps S₁ S₂, by
      rintro _ ⟨T₁, T₂, hT, rfl⟩
      exact hmax.2 T₁ T₂ hT⟩
  have hsub : {E : ℝ | ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseField D S₁ S₂ ∧
      E = a.responseValue D 0 0 qs ps S₁ S₂} ⊆
      {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn D V ∧ IsL2SolOn D g ∧
        E = ⨍ x in (D : Set (Vec d)),
          (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x))} := by
    rintro _ ⟨T₁, T₂, hT, rfl⟩
    refine ⟨T₁, T₂, hT.1, hT.2.1, ?_⟩
    unfold responseValue
    congr 1
    funext x
    rw [representativePairing_zero_left_aux, linearRepresentative_eq_half_representativePairing]
    ring
  have hle : ∀ E ∈ {E : ℝ | ∃ V g : Vec d → Vec d, IsL2PotOn D V ∧ IsL2SolOn D g ∧
        E = ⨍ x in (D : Set (Vec d)),
          (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x))},
      E ≤ a.doubleJ D 0 0 qs ps := by
    rintro _ ⟨V, g, hV, hg, rfl⟩
    obtain ⟨T₁, T₂, hT₁, hT₂, hS⟩ := a.exists_isResponseField_add D V g hV hg
    exact (a.average_le_responseValue D qs ps hT₁ hT₂ hS).trans (le_csSup hBdd ⟨_, _, hS, rfl⟩)
  apply le_antisymm
  · exact csSup_le ⟨_, hsub ⟨S₁, S₂, hmax.1, rfl⟩⟩ hle
  · exact csSup_le_csSup ⟨_, hle⟩ ⟨_, ⟨S₁, S₂, hmax.1, rfl⟩⟩ hsub

/-- **`μ(D, X) = ½ X·A(D)X`.** -/
theorem doubleMu_eq_half_coarseMatrix (p q : Vec d) :
    a.doubleMu D p q =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) := by
  rw [a.doubleMu_eq D]
  exact (_root_.Homogenization.Book.Ch02.doubledMuTheory D (a.toCGCoeffOn D)).doubledMu_eq_coarseBlockMatrix
    (p, q)

/-- **`μ*(D, X*) = ½ X*·A*(D)⁻¹X*`.** -/
theorem doubleMuStar_eq_half_coarseStarInv (qs ps : Vec d) :
    a.doubleMuStar D qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) := by
  rw [a.doubleMuStar_eq_doubleJ D, a.lemma_10_10_quadratic D 0 0 qs ps]
  simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.blockMatVecMul,
    _root_.Homogenization.vecDot, dot]

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the maximizer `S*` of (10.24) with its first variation and (10.25) for (10.23), then `S₀` and the identity (10.27) for (10.22) (AKM 24729-24770) replaced by the `A`-orthogonal correction into `S(U)` (`exists_isResponseField_add`) for (10.23) and Lemma 10.10 (`lemma_10_10_quadratic`) for (10.22); the printed step is correct.

**Lemma 10.7, (10.22)**: `J(D, X, X*) = μ(D, X) + μ*(D, X*) - X·X*`. -/
theorem lemma_10_7 (p q qs ps : Vec d) :
    a.doubleJ D p q qs ps =
      a.doubleMu D p q + a.doubleMuStar D qs ps - (dot p qs + dot q ps) := by
  rw [a.lemma_10_10_quadratic D p q qs ps, a.doubleMu_eq_half_coarseMatrix D p q,
    a.doubleMuStar_eq_half_coarseStarInv D qs ps]

/-! ## The second statement of Lemma 10.7 -/

/-- `S* = (S₁, S₂)` is a maximizer of (10.16): an element of `L²_pot(U) × L²_sol(U)` whose value
`⨍_U (q*·S₁ + p*·S₂ - ½ S·AS)` dominates that of every element. -/
def IsMuStarMaximizer (U : Set (Vec d)) (qs ps : Vec d) (S₁ S₂ : Vec d → Vec d) : Prop :=
  IsL2PotOn U S₁ ∧ IsL2SolOn U S₂ ∧
    ∀ V g : Vec d → Vec d, IsL2PotOn U V → IsL2SolOn U g →
      ⨍ x in U, (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x)) ≤
        ⨍ x in U, (dot qs (S₁ x) + dot ps (S₂ x) - linearRepresentative (a x) (S₁ x) (S₂ x))

/-- `S₀ = (S₁, S₂)` is a minimizer of (10.15): an element of `(p, q) + L²_pot,0(U) × L²_sol,0(U)`
whose energy `⨍_U ½ S·AS` is at most that of every element of this affine space. -/
def IsMuMinimizer (U : Set (Vec d)) (p q : Vec d) (S₁ S₂ : Vec d → Vec d) : Prop :=
  IsL2Pot0On U (fun x => S₁ x - p) ∧ IsL2Sol0On U (fun x => S₂ x - q) ∧
    ∀ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) → IsL2Sol0On U (fun x => h x - q) →
      ⨍ x in U, linearRepresentative (a x) (S₁ x) (S₂ x) ≤
        ⨍ x in U, linearRepresentative (a x) (V x) (h x)

private theorem scalar_eq_zero_of_quadratic_le (c q : ℝ) (hq : 0 ≤ q)
    (h : ∀ t : ℝ, t * c - t ^ 2 / 2 * q ≤ 0) : c = 0 := by
  by_contra hc
  have hc' : c ≠ 0 := hc
  have hq1 : 0 < q + 1 := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have h' := h (c / (q + 1))
  have e : c / (q + 1) * c - (c / (q + 1)) ^ 2 / 2 * q =
      c ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by
    field_simp
    ring
  rw [e] at h'
  have : 0 < c ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by positivity
  linarith

private theorem integral_affine_quadratic {μ : Measure (Vec d)} {A B C : Vec d → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (t : ℝ) :
    ∫ x, (A x + t * B x - t ^ 2 / 2 * C x) ∂μ =
      ∫ x, A x ∂μ + t * ∫ x, B x ∂μ - t ^ 2 / 2 * ∫ x, C x ∂μ := by
  have h1 : Integrable (fun x => A x + t * B x) μ := hA.add (hB.const_mul t)
  have h2 : Integrable (fun x => t ^ 2 / 2 * C x) μ := hC.const_mul _
  rw [integral_sub h1 h2, integral_add hA (hB.const_mul t), integral_const_mul,
    integral_const_mul]

private theorem integral_le_of_setAverage_le {U : Set (Vec d)} (hvol : 0 < (volume U).toReal)
    {f g : Vec d → ℝ} (h : ⨍ x in U, f x ≤ ⨍ x in U, g x) : ∫ x in U, f x ≤ ∫ x in U, g x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (inv_pos.2 (by rwa [measureReal_def]))

private theorem dot_add_smul_right_aux (x u v : Vec d) (t : ℝ) :
    dot x (u + t • v) = dot x u + t * dot x v := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem representativePairing_sub_right (m : Mat d) (p' q' p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m p' q' (p₁ - p₂) (q₁ - q₂) =
      representativePairing m p' q' p₁ q₁ - representativePairing m p' q' p₂ q₂ := by
  unfold representativePairing
  have h : (q₁ - q₂) - (antisymmetricPart m).mulVec (p₁ - p₂) =
      (q₁ - (antisymmetricPart m).mulVec p₁) - (q₂ - (antisymmetricPart m).mulVec p₂) := by
    rw [Matrix.mulVec_sub]
    abel
  rw [h, Matrix.mulVec_sub, Matrix.mulVec_sub, dot_sub_right_aux, dot_sub_right_aux]
  ring

theorem isL2PotOn_add_smul {V T : Vec d → Vec d} (hV : IsL2PotOn D V) (hT : IsL2PotOn D T)
    (t : ℝ) : IsL2PotOn D (fun x => V x + t • T x) :=
  _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    (_root_.Homogenization.isPotentialOn_add
      (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hV)
      (_root_.Homogenization.isPotentialOn_smul
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hT) t))

theorem isL2SolOn_add_smul {V T : Vec d → Vec d} (hV : IsL2SolOn D V) (hT : IsL2SolOn D T)
    (t : ℝ) : IsL2SolOn D (fun x => V x + t • T x) :=
  _root_.Homogenization.Internal.Ch02.BookCh02.solenoidalFieldOn_of_isSolenoidalOn
    (hV.1.add (hT.1.const_smul t))
    (_root_.Homogenization.isSolenoidalOn_add_of_memVectorL2 hV.1 (hT.1.const_smul t) hV.2
      (_root_.Homogenization.isSolenoidalOn_smul hT.2 t))

theorem isL2PotOn_of_isL2Pot0On {f : Vec d → Vec d} (h : IsL2Pot0On D f) : IsL2PotOn D f :=
  _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    (_root_.Homogenization.IsPotentialZeroTraceOn.isPotentialOn
      (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn
        h))

theorem isL2SolOn_of_isL2Sol0On {f : Vec d → Vec d} (h : IsL2Sol0On D f) : IsL2SolOn D f :=
  ⟨h.1, fun φ => h.2 φ.toH1Function⟩

theorem isL2PotOn_const (p : Vec d) : IsL2PotOn D (fun _ => p) :=
  _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    ⟨_root_.Homogenization.H1Function.affineOnIsSobolevRegularDomain
        D.isDomain.isSobolevRegularDomain p,
      funext fun x => _root_.Homogenization.H1Function.affineOnIsSobolevRegularDomain_grad
        D.isDomain.isSobolevRegularDomain p x⟩

theorem isL2SolOn_const (q : Vec d) : IsL2SolOn D (fun _ => q) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume (D : Set (Vec d))).toReal :=
    _root_.Homogenization.Internal.Ch02.BookCh02.domain_volume_pos D
  exact ⟨memLp_const q,
    _root_.Homogenization.IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
      D.isDomain.isSobolevRegularDomain hvol.ne' q⟩

private theorem integral_linear_eq_zero_of_pot0_sol0 (qs ps : Vec d) {T₁ T₂ : Vec d → Vec d}
    (hT₁ : IsL2Pot0On D T₁) (hT₂ : IsL2Sol0On D T₂) :
    ∫ x in (D : Set (Vec d)), (dot qs (T₁ x) + dot ps (T₂ x)) = 0 := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hT1 : MemLp T₁ 2 (volume.restrict (D : Set (Vec d))) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict (D : Set (Vec d))) := hT₂.1
  rw [integral_add (integrable_dot_const_of_memLp qs hT1) (integrable_dot_const_of_memLp ps hT2),
    integral_dot_eq_zero_of_integral_coord_eq_zero qs hT1
      (integral_coord_eq_zero_of_isL2Pot0On D hT₁),
    integral_dot_eq_zero_of_integral_coord_eq_zero ps hT2
      (integral_coord_eq_zero_of_isL2Sol0On D hT₂), add_zero]

/-- First variation of a maximizer of (10.16): for every `T ∈ L²_pot × L²_sol`,
`⨍_D T·AS* = ⨍_D X*·T`. -/
theorem integral_pairing_eq_of_isMuStarMaximizer {qs ps : Vec d} {M₁ M₂ T₁ T₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer (D : Set (Vec d)) qs ps M₁ M₂)
    (hT₁ : IsL2PotOn D T₁) (hT₂ : IsL2SolOn D T₂) :
    ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x) =
      ∫ x in (D : Set (Vec d)), (dot qs (T₁ x) + dot ps (T₂ x)) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume (D : Set (Vec d))).toReal :=
    _root_.Homogenization.Internal.Ch02.BookCh02.domain_volume_pos D
  have hM1 : MemLp M₁ 2 (volume.restrict (D : Set (Vec d))) := hM.1.1
  have hM2 : MemLp M₂ 2 (volume.restrict (D : Set (Vec d))) := hM.2.1.1
  have hT1 : MemLp T₁ 2 (volume.restrict (D : Set (Vec d))) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict (D : Set (Vec d))) := hT₂.1
  have iMM := a.integrable_representativePairing hM1 hM2 hM1 hM2
  have iTM := a.integrable_representativePairing hT1 hT2 hM1 hM2
  have iTT := a.integrable_representativePairing hT1 hT2 hT1 hT2
  have lM : Integrable (fun x => dot qs (M₁ x) + dot ps (M₂ x))
      (volume.restrict (D : Set (Vec d))) :=
    (integrable_dot_const_of_memLp qs hM1).add (integrable_dot_const_of_memLp ps hM2)
  have lT : Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x))
      (volume.restrict (D : Set (Vec d))) :=
    (integrable_dot_const_of_memLp qs hT1).add (integrable_dot_const_of_memLp ps hT2)
  have iG : Integrable (fun x => dot qs (M₁ x) + dot ps (M₂ x) -
      linearRepresentative (a x) (M₁ x) (M₂ x)) (volume.restrict (D : Set (Vec d))) := by
    have e : (fun x => dot qs (M₁ x) + dot ps (M₂ x) - linearRepresentative (a x) (M₁ x) (M₂ x)) =
        fun x => (dot qs (M₁ x) + dot ps (M₂ x)) -
          (1 / 2 : ℝ) * representativePairing (a x) (M₁ x) (M₂ x) (M₁ x) (M₂ x) := by
      funext x
      rw [linearRepresentative_eq_half_representativePairing]
    rw [e]
    exact lM.sub (iMM.const_mul _)
  have iB : Integrable (fun x => (dot qs (T₁ x) + dot ps (T₂ x)) -
      representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x))
      (volume.restrict (D : Set (Vec d))) := lT.sub iTM
  have key : ∀ t : ℝ, t * (∫ x in (D : Set (Vec d)), ((dot qs (T₁ x) + dot ps (T₂ x)) -
        representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x))) -
      t ^ 2 / 2 * (∫ x in (D : Set (Vec d)),
        representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) ≤ 0 := by
    intro t
    have hU1 : IsL2PotOn D (fun x => M₁ x + t • T₁ x) := isL2PotOn_add_smul D hM.1 hT₁ t
    have hU2 : IsL2SolOn D (fun x => M₂ x + t • T₂ x) := isL2SolOn_add_smul D hM.2.1 hT₂ t
    have hle : ∫ x in (D : Set (Vec d)), (dot qs (M₁ x + t • T₁ x) + dot ps (M₂ x + t • T₂ x) -
        linearRepresentative (a x) (M₁ x + t • T₁ x) (M₂ x + t • T₂ x)) ≤
        ∫ x in (D : Set (Vec d)), (dot qs (M₁ x) + dot ps (M₂ x) -
          linearRepresentative (a x) (M₁ x) (M₂ x)) :=
      integral_le_of_setAverage_le hvol (hM.2.2 _ _ hU1 hU2)
    have hpt : ∀ x, (dot qs (M₁ x + t • T₁ x) + dot ps (M₂ x + t • T₂ x) -
        linearRepresentative (a x) (M₁ x + t • T₁ x) (M₂ x + t • T₂ x)) =
        (dot qs (M₁ x) + dot ps (M₂ x) - linearRepresentative (a x) (M₁ x) (M₂ x)) +
          t * ((dot qs (T₁ x) + dot ps (T₂ x)) -
            representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x)) -
          t ^ 2 / 2 * representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
      intro x
      simp only [dot_add_smul_right_aux, linearRepresentative_eq_half_representativePairing,
        representativePairing_add_smul]
      rw [representativePairing_comm (a x) (M₁ x) (M₂ x) (T₁ x) (T₂ x)]
      ring
    have hint : ∫ x in (D : Set (Vec d)), (dot qs (M₁ x + t • T₁ x) + dot ps (M₂ x + t • T₂ x) -
        linearRepresentative (a x) (M₁ x + t • T₁ x) (M₂ x + t • T₂ x)) =
        (∫ x in (D : Set (Vec d)), (dot qs (M₁ x) + dot ps (M₂ x) -
          linearRepresentative (a x) (M₁ x) (M₂ x))) +
        t * (∫ x in (D : Set (Vec d)), ((dot qs (T₁ x) + dot ps (T₂ x)) -
          representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x))) -
        t ^ 2 / 2 * (∫ x in (D : Set (Vec d)),
          representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) :=
      (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
        (integral_affine_quadratic iG iB iTT t)
    linarith
  have hc := scalar_eq_zero_of_quadratic_le _ _
    (integral_nonneg fun x => a.representativePairing_self_nonneg x _ _) key
  rw [integral_sub lT iTM] at hc
  linarith

/-- First variation of a minimizer of (10.15), from the coarse-graining library: for every
`T ∈ L²_pot,0 × L²_sol,0`, `∫_D T·AS₀ = 0`. -/
theorem integral_pairing_eq_zero_of_isMuMinimizer {p q : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂)
    (hT₁ : IsL2Pot0On D T₁) (hT₂ : IsL2Sol0On D T₂) :
    ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) = 0 := by
  have hX : _root_.Homogenization.Book.Ch02.IsDoubledMuMinimizer D (a.toCGCoeffOn D) (p, q)
      ⟨S₁, S₂⟩ := by
    refine ⟨⟨hS.1, hS.2.1⟩, fun Y hY => ?_⟩
    have h := hS.2.2 Y.potential Y.flux hY.1 hY.2
    simpa only [_root_.Homogenization.Book.Ch02.doubledMuValue, cgAverage_eq_setAverage,
      _root_.Homogenization.Book.Ch02.DoubledField.eval, a.blockEnergyDensityAt_eq D] using h
  have h := (_root_.Homogenization.Book.Ch02.doubledMuTheory D
    (a.toCGCoeffOn D)).minimizer_first_variation (p, q) ⟨S₁, S₂⟩ hX ⟨T₁, T₂⟩ ⟨hT₁, hT₂⟩
  simpa only [a.doubledBlockPairingIntegrand_eq D] using h

/-- **Lemma 10.7, second statement**: if `S*` is a maximizer of `μ*(D, X*)` in (10.16) and `S₀` a
minimizer of `μ(D, X)` in (10.15), then `S* - S₀` is the maximizer `S(·, D, X, X*)` of (10.20). -/
theorem lemma_10_7_maximizer (p q qs ps : Vec d) {M₁ M₂ S₁ S₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer (D : Set (Vec d)) qs ps M₁ M₂)
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂) :
    a.IsResponseMaximizer D p q qs ps (fun x => M₁ x - S₁ x) (fun x => M₂ x - S₂ x) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hS1 : IsL2PotOn D S₁ := by
    have h : IsL2PotOn D (fun x => (S₁ x - p) + (1 : ℝ) • (fun _ : Vec d => p) x) :=
      isL2PotOn_add_smul D (isL2PotOn_of_isL2Pot0On D hS.1) (isL2PotOn_const D p) 1
    have e : (fun x => (S₁ x - p) + (1 : ℝ) • (fun _ : Vec d => p) x) = S₁ := by
      funext x
      simp
    exact e ▸ h
  have hS2 : IsL2SolOn D S₂ := by
    have h : IsL2SolOn D (fun x => (S₂ x - q) + (1 : ℝ) • (fun _ : Vec d => q) x) :=
      isL2SolOn_add_smul D (isL2SolOn_of_isL2Sol0On D hS.2.1) (isL2SolOn_const D q) 1
    have e : (fun x => (S₂ x - q) + (1 : ℝ) • (fun _ : Vec d => q) x) = S₂ := by
      funext x
      simp
    exact e ▸ h
  have hd1 : IsL2PotOn D (fun x => M₁ x - S₁ x) := by
    have h : IsL2PotOn D (fun x => M₁ x + (-1 : ℝ) • S₁ x) := isL2PotOn_add_smul D hM.1 hS1 (-1)
    have e : (fun x => M₁ x + (-1 : ℝ) • S₁ x) = fun x => M₁ x - S₁ x := by
      funext x
      simp [sub_eq_add_neg]
    exact e ▸ h
  have hd2 : IsL2SolOn D (fun x => M₂ x - S₂ x) := by
    have h : IsL2SolOn D (fun x => M₂ x + (-1 : ℝ) • S₂ x) :=
      isL2SolOn_add_smul D hM.2.1 hS2 (-1)
    have e : (fun x => M₂ x + (-1 : ℝ) • S₂ x) = fun x => M₂ x - S₂ x := by
      funext x
      simp [sub_eq_add_neg]
    exact e ▸ h
  have hM1 : MemLp M₁ 2 (volume.restrict (D : Set (Vec d))) := hM.1.1
  have hM2 : MemLp M₂ 2 (volume.restrict (D : Set (Vec d))) := hM.2.1.1
  have hS1' : MemLp S₁ 2 (volume.restrict (D : Set (Vec d))) := hS1.1
  have hS2' : MemLp S₂ 2 (volume.restrict (D : Set (Vec d))) := hS2.1
  have hresp : a.IsResponseField D (fun x => M₁ x - S₁ x) (fun x => M₂ x - S₂ x) := by
    refine ⟨hd1, hd2, fun T₁ T₂ hT₁ hT₂ => ?_⟩
    have hT1 : MemLp T₁ 2 (volume.restrict (D : Set (Vec d))) := hT₁.1
    have hT2 : MemLp T₂ 2 (volume.restrict (D : Set (Vec d))) := hT₂.1
    have iTM := a.integrable_representativePairing hT1 hT2 hM1 hM2
    have iTS := a.integrable_representativePairing hT1 hT2 hS1' hS2'
    have h1 := a.integral_pairing_eq_of_isMuStarMaximizer D hM (isL2PotOn_of_isL2Pot0On D hT₁)
      (isL2SolOn_of_isL2Sol0On D hT₂)
    have h2 := a.integral_pairing_eq_zero_of_isMuMinimizer D hS hT₁ hT₂
    have h3 := integral_linear_eq_zero_of_pot0_sol0 D qs ps hT₁ hT₂
    have e : ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x)
          (M₁ x - S₁ x) (M₂ x - S₂ x) =
        (∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x)) -
          ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) := by
      rw [← integral_sub iTM iTS]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        representativePairing_sub_right _ _ _ _ _ _ _)
    show ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x)
          (M₁ x - S₁ x) (M₂ x - S₂ x) = 0
    linarith
  refine a.isResponseMaximizer_of_firstVariation D hresp (fun T₁ T₂ hT => ?_)
  have hT1 : MemLp T₁ 2 (volume.restrict (D : Set (Vec d))) := hT.1.1
  have hT2 : MemLp T₂ 2 (volume.restrict (D : Set (Vec d))) := hT.2.1.1
  have iTM := a.integrable_representativePairing hT1 hT2 hM1 hM2
  have iTS := a.integrable_representativePairing hT1 hT2 hS1' hS2'
  have iTc := a.integrable_representativePairing hT1 hT2 (memLp_const p) (memLp_const q)
  have iPc := a.integrable_representativePairing (memLp_const p) (memLp_const q) hT1 hT2
  have lT : Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x))
      (volume.restrict (D : Set (Vec d))) :=
    (integrable_dot_const_of_memLp qs hT1).add (integrable_dot_const_of_memLp ps hT2)
  have iNeg : Integrable (fun x => -representativePairing (a x) p q (T₁ x) (T₂ x))
      (volume.restrict (D : Set (Vec d))) := iPc.neg
  have h1 := a.integral_pairing_eq_of_isMuStarMaximizer D hM hT.1 hT.2.1
  have hW := hT.2.2 (fun x => S₁ x - p) (fun x => S₂ x - q) hS.1 hS.2.1
  have e1 : ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x)
        (S₁ x - p) (S₂ x - q) =
      ∫ x in (D : Set (Vec d)), representativePairing (a x) (S₁ x - p) (S₂ x - q)
        (T₁ x) (T₂ x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => representativePairing_comm _ _ _ _ _)
  have e2 : ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x)
        (S₁ x - p) (S₂ x - q) =
      (∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) -
        ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) p q := by
    rw [← integral_sub iTS iTc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      representativePairing_sub_right _ _ _ _ _ _ _)
  have e3 : ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) p q =
      ∫ x in (D : Set (Vec d)), representativePairing (a x) p q (T₁ x) (T₂ x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => representativePairing_comm _ _ _ _ _)
  have e4 : ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x)
        (M₁ x - S₁ x) (M₂ x - S₂ x) =
      (∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x)) -
        ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) := by
    rw [← integral_sub iTM iTS]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      representativePairing_sub_right _ _ _ _ _ _ _)
  have e5 : ∫ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))) =
      -(∫ x in (D : Set (Vec d)), representativePairing (a x) p q (T₁ x) (T₂ x)) +
        ∫ x in (D : Set (Vec d)), (dot qs (T₁ x) + dot ps (T₂ x)) := by
    rw [integral_add iNeg lT, integral_neg]
  show ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x)
      (M₁ x - S₁ x) (M₂ x - S₂ x) =
    ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
      (dot qs (T₁ x) + dot ps (T₂ x)))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [e4, e5]
  linarith

/-- A maximizer of (10.16) exists: the maximizer of `J(D, 0, X*)`. -/
theorem exists_isMuStarMaximizer (qs ps : Vec d) :
    ∃ M₁ M₂ : Vec d → Vec d, a.IsMuStarMaximizer (D : Set (Vec d)) qs ps M₁ M₂ := by
  obtain ⟨S₁, S₂, hmax⟩ := a.exists_isResponseMaximizer D 0 0 qs ps
  have hval : ∀ T₁ T₂ : Vec d → Vec d, a.responseValue D 0 0 qs ps T₁ T₂ =
      ⨍ x in (D : Set (Vec d)),
        (dot qs (T₁ x) + dot ps (T₂ x) - linearRepresentative (a x) (T₁ x) (T₂ x)) := by
    intro T₁ T₂
    unfold responseValue
    congr 1
    funext x
    rw [representativePairing_zero_left_aux, linearRepresentative_eq_half_representativePairing]
    ring
  refine ⟨S₁, S₂, hmax.1.1, hmax.1.2.1, fun V g hV hg => ?_⟩
  obtain ⟨T₁, T₂, hT₁, hT₂, hS⟩ := a.exists_isResponseField_add D V g hV hg
  have h := (a.average_le_responseValue D qs ps hT₁ hT₂ hS).trans (hmax.2 _ _ hS)
  rwa [hval S₁ S₂] at h

end GeneralCoefficientField

end QSH
