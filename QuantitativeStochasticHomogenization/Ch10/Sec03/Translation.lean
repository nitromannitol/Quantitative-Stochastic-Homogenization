import QuantitativeStochasticHomogenization.Ch10.Sec03.DoubleMuMeasurability

/-!
# Section 10.3: translation covariance and stationarity

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3: the variational problems of Section 10.2 for the translated field
`T_y a = a(y + ·)` on a set `U` are those of the field `a` on the translated set `y + U`.

## Covariance (deterministic)

* The spaces `L²_pot`, `L²_sol`, `L²_pot,0`, `L²_sol,0` are transported by `x ↦ x - y`
  (`isL2PotOn_translateSet_iff` and its analogues).
* `GeneralCoefficientField.doubleMu_translate`, `doubleMuStar_translate`, `doubleJ_translate`:
  `μ`, `μ*` and `J` of `T_y a` on `U` are those of `a` on `y + U` (`translateSet y U`).
* `GeneralCoefficientField.isResponseField_translate_iff`,
  `isResponseMaximizer_translate_iff`: the space `S(U)` and the maximizers are transported.
* `GeneralCoefficientField.blockJ_translate`, `coarseMatrix_translate`, `coarseStarInv_translate`:
  `J(U, X, X*)`, `A(D)` and `A*(D)⁻¹` of `T_y a` on a domain `D` are those of `a` on `y + D`
  (`shiftDomain D y`).

## Stationarity in law

Under `GeneralLawHypotheses P`, the translates by lattice vectors do not change the law of
`J(U, X, X*)`, nor of the entries of `A(D)` and `A*(D)⁻¹`: `identDistrib_blockJ_cube` is the form
of the hypothesis `hstat` of Lemma A.7, `integral_blockJ_shiftDomain` and
`expectedBlockMat_coarseMatrix_shiftDomain` are the equalities of expectations.
-/

open MeasureTheory ProbabilityTheory
open _root_.Homogenization (translateSet mem_translateSet_iff_sub_mem translateSet_translateSet
  translateSet_zero measurePreserving_subRight_restrict_translateSet
  setIntegral_comp_subRight_translateSet volume_translateSet_eq)

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Transport of the function spaces -/

section Spaces

theorem setAverage_comp_translateSet (U : Set (Vec d)) (y : Vec d) (F : Vec d → ℝ) :
    ⨍ x in translateSet y U, F (x - y) = ⨍ u in U, F u := by
  have hv : volume.real (translateSet y U) = volume.real U := by
    simp [Measure.real, volume_translateSet_eq]
  rw [setAverage_eq, setAverage_eq, setIntegral_comp_subRight_translateSet, hv]

theorem memVectorL2_translateSet {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (y : Vec d) :
    MemLp (fun x => f (x - y)) 2 (volume.restrict (translateSet y U)) :=
  hf.comp_measurePreserving (measurePreserving_subRight_restrict_translateSet y U)

/-- A predicate on vector fields which is transported by `x ↦ x - y` is transported both ways. -/
theorem iff_of_forall_translateSet {P : Set (Vec d) → (Vec d → Vec d) → Prop}
    (hP : ∀ U y f, P U f → P (translateSet y U) (fun x => f (x - y))) (U : Set (Vec d))
    (y : Vec d) (f : Vec d → Vec d) :
    P (translateSet y U) (fun x => f (x - y)) ↔ P U f := by
  refine ⟨fun h => ?_, hP U y f⟩
  have h2 := hP _ (-y) _ h
  rw [translateSet_translateSet, add_neg_cancel, translateSet_zero] at h2
  simpa using h2

theorem isL2PotOn_translateSet {U : Set (Vec d)} {f : Vec d → Vec d} (h : IsL2PotOn U f)
    (y : Vec d) : IsL2PotOn (translateSet y U) (fun x => f (x - y)) := by
  obtain ⟨hm, u, hu⟩ := h
  exact ⟨memVectorL2_translateSet hm y, u.translate y,
    (measurePreserving_subRight_restrict_translateSet y U).quasiMeasurePreserving.ae_eq_comp hu⟩

theorem isL2Pot0On_translateSet {U : Set (Vec d)} {f : Vec d → Vec d} (h : IsL2Pot0On U f)
    (y : Vec d) : IsL2Pot0On (translateSet y U) (fun x => f (x - y)) := by
  obtain ⟨hm, u, hu⟩ := h
  exact ⟨memVectorL2_translateSet hm y, u.translate y,
    (measurePreserving_subRight_restrict_translateSet y U).quasiMeasurePreserving.ae_eq_comp hu⟩

theorem isL2SolOn_translateSet {U : Set (Vec d)} {g : Vec d → Vec d} (h : IsL2SolOn U g)
    (y : Vec d) : IsL2SolOn (translateSet y U) (fun x => g (x - y)) :=
  ⟨memVectorL2_translateSet h.1 y, _root_.Homogenization.isSolenoidalOn_translateSet h.2 y⟩

theorem isL2Sol0On_translateSet {U : Set (Vec d)} {g : Vec d → Vec d} (h : IsL2Sol0On U g)
    (y : Vec d) : IsL2Sol0On (translateSet y U) (fun x => g (x - y)) :=
  ⟨memVectorL2_translateSet h.1 y,
    _root_.Homogenization.isSolenoidalZeroNormalTraceOn_translateSet h.2 y⟩

/-- `L²_pot(y + U)` consists of the translates of the fields of `L²_pot(U)`. -/
theorem isL2PotOn_translateSet_iff (U : Set (Vec d)) (y : Vec d) (f : Vec d → Vec d) :
    IsL2PotOn (translateSet y U) (fun x => f (x - y)) ↔ IsL2PotOn U f :=
  iff_of_forall_translateSet (P := fun U f => IsL2PotOn U f)
    (fun _ y _ h => isL2PotOn_translateSet h y) U y f

/-- `L²_pot,0(y + U)` consists of the translates of the fields of `L²_pot,0(U)`. -/
theorem isL2Pot0On_translateSet_iff (U : Set (Vec d)) (y : Vec d) (f : Vec d → Vec d) :
    IsL2Pot0On (translateSet y U) (fun x => f (x - y)) ↔ IsL2Pot0On U f :=
  iff_of_forall_translateSet (P := fun U f => IsL2Pot0On U f)
    (fun _ y _ h => isL2Pot0On_translateSet h y) U y f

/-- `L²_sol(y + U)` consists of the translates of the fields of `L²_sol(U)`. -/
theorem isL2SolOn_translateSet_iff (U : Set (Vec d)) (y : Vec d) (f : Vec d → Vec d) :
    IsL2SolOn (translateSet y U) (fun x => f (x - y)) ↔ IsL2SolOn U f :=
  iff_of_forall_translateSet (P := fun U f => IsL2SolOn U f)
    (fun _ y _ h => isL2SolOn_translateSet h y) U y f

/-- `L²_sol,0(y + U)` consists of the translates of the fields of `L²_sol,0(U)`. -/
theorem isL2Sol0On_translateSet_iff (U : Set (Vec d)) (y : Vec d) (f : Vec d → Vec d) :
    IsL2Sol0On (translateSet y U) (fun x => f (x - y)) ↔ IsL2Sol0On U f :=
  iff_of_forall_translateSet (P := fun U f => IsL2Sol0On U f)
    (fun _ y _ h => isL2Sol0On_translateSet h y) U y f

end Spaces

/-! ## Covariance of `μ`, `μ*` and `J` -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

theorem translate_apply_sub (y x : Vec d) : (a.translate y) (x - y) = a x := by
  change a.field (y + (x - y)) = a.field x
  rw [add_sub_cancel]

/-- **Translation covariance of `μ`**: `μ(U, p, q)` for `T_y a` is `μ(y + U, p, q)` for `a`. -/
theorem doubleMu_translate (U : Set (Vec d)) (y p q : Vec d) :
    (a.translate y).doubleMu U p q = a.doubleMu (translateSet y U) p q := by
  unfold doubleMu
  congr 1
  ext E
  constructor
  · rintro ⟨V, h, hV, hh, rfl⟩
    refine ⟨fun x => V (x - y), fun x => h (x - y), ?_, ?_, ?_⟩
    · exact isL2Pot0On_translateSet hV y
    · exact isL2Sol0On_translateSet hh y
    · rw [← setAverage_comp_translateSet U y
        (fun u => linearRepresentative ((a.translate y) u) (V u) (h u))]
      congr 1
      funext x
      simp only [translate_apply_sub]
  · rintro ⟨V, h, hV, hh, rfl⟩
    refine ⟨fun x => V (x + y), fun x => h (x + y), ?_, ?_, ?_⟩
    · have := (isL2Pot0On_translateSet_iff U y (fun x => V (x + y) - p)).1
      simpa using this (by simpa using hV)
    · have := (isL2Sol0On_translateSet_iff U y (fun x => h (x + y) - q)).1
      simpa using this (by simpa using hh)
    · rw [← setAverage_comp_translateSet U y
        (fun u => linearRepresentative ((a.translate y) u) (V (u + y)) (h (u + y)))]
      congr 1
      funext x
      simp only [translate_apply_sub, sub_add_cancel]

/-- **Translation covariance of `μ*`**: `μ*(U, q*, p*)` for `T_y a` is `μ*(y + U, q*, p*)` for `a`. -/
theorem doubleMuStar_translate (U : Set (Vec d)) (y qs ps : Vec d) :
    (a.translate y).doubleMuStar U qs ps = a.doubleMuStar (translateSet y U) qs ps := by
  unfold doubleMuStar
  congr 1
  ext E
  constructor
  · rintro ⟨V, g, hV, hg, rfl⟩
    refine ⟨fun x => V (x - y), fun x => g (x - y), ?_, ?_, ?_⟩
    · exact isL2PotOn_translateSet hV y
    · exact isL2SolOn_translateSet hg y
    · rw [← setAverage_comp_translateSet U y
        (fun u => dot qs (V u) + dot ps (g u) -
          linearRepresentative ((a.translate y) u) (V u) (g u))]
      congr 1
      funext x
      simp only [translate_apply_sub]
  · rintro ⟨V, g, hV, hg, rfl⟩
    refine ⟨fun x => V (x + y), fun x => g (x + y), ?_, ?_, ?_⟩
    · have := (isL2PotOn_translateSet_iff U y (fun x => V (x + y))).1
      simpa using this (by simpa using hV)
    · have := (isL2SolOn_translateSet_iff U y (fun x => g (x + y))).1
      simpa using this (by simpa using hg)
    · rw [← setAverage_comp_translateSet U y
        (fun u => dot qs (V (u + y)) + dot ps (g (u + y)) -
          linearRepresentative ((a.translate y) u) (V (u + y)) (g (u + y)))]
      congr 1
      funext x
      simp only [translate_apply_sub, sub_add_cancel]

theorem setIntegral_representativePairing_translateSet (U : Set (Vec d)) (y : Vec d)
    (T₁ T₂ S₁ S₂ : Vec d → Vec d) :
    ∫ x in translateSet y U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ (x - y)) (S₂ (x - y)) =
      ∫ u in U, representativePairing ((a.translate y) u) (T₁ (u + y)) (T₂ (u + y)) (S₁ u)
        (S₂ u) := by
  rw [← setIntegral_comp_subRight_translateSet y U
    (fun u => representativePairing ((a.translate y) u) (T₁ (u + y)) (T₂ (u + y)) (S₁ u)
      (S₂ u))]
  congr 1
  funext x
  simp only [translate_apply_sub, sub_add_cancel]

/-- **The space `S(U)` is transported**: `S ∈ S(U)` for `T_y a` iff the translate of `S` belongs to
`S(y + U)` for `a`. -/
theorem isResponseField_translate_iff (U : Set (Vec d)) (y : Vec d) (S₁ S₂ : Vec d → Vec d) :
    (a.translate y).IsResponseField U S₁ S₂ ↔
      a.IsResponseField (translateSet y U) (fun x => S₁ (x - y)) (fun x => S₂ (x - y)) := by
  unfold IsResponseField
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨isL2PotOn_translateSet h1 y, isL2SolOn_translateSet h2 y, fun T₁ T₂ hT₁ hT₂ => ?_⟩
    rw [setIntegral_representativePairing_translateSet a U y T₁ T₂ S₁ S₂]
    refine h3 _ _ ?_ ?_
    · have := (isL2Pot0On_translateSet_iff U y (fun x => T₁ (x + y))).1
      simpa using this (by simpa using hT₁)
    · have := (isL2Sol0On_translateSet_iff U y (fun x => T₂ (x + y))).1
      simpa using this (by simpa using hT₂)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(isL2PotOn_translateSet_iff U y S₁).1 h1, (isL2SolOn_translateSet_iff U y S₂).1 h2,
      fun T₁ T₂ hT₁ hT₂ => ?_⟩
    have h := h3 (fun x => T₁ (x - y)) (fun x => T₂ (x - y))
      ((isL2Pot0On_translateSet_iff U y T₁).2 hT₁) ((isL2Sol0On_translateSet_iff U y T₂).2 hT₂)
    rw [setIntegral_representativePairing_translateSet a U y (fun x => T₁ (x - y))
      (fun x => T₂ (x - y)) S₁ S₂] at h
    simpa using h

/-- The value of (10.20) is transported. -/
theorem responseValue_translate (U : Set (Vec d)) (y p q qs ps : Vec d) (S₁ S₂ : Vec d → Vec d) :
    (a.translate y).responseValue U p q qs ps S₁ S₂ =
      a.responseValue (translateSet y U) p q qs ps (fun x => S₁ (x - y)) (fun x => S₂ (x - y)) := by
  unfold responseValue
  rw [← setAverage_comp_translateSet U y
    (fun u => -(1 / 2 : ℝ) * representativePairing ((a.translate y) u) (S₁ u) (S₂ u) (S₁ u) (S₂ u) -
      representativePairing ((a.translate y) u) p q (S₁ u) (S₂ u) +
        (dot qs (S₁ u) + dot ps (S₂ u)))]
  congr 1
  funext x
  simp only [translate_apply_sub]

/-- **Translation covariance of `J`**: `J(U, X, X*)` for `T_y a` is `J(y + U, X, X*)` for `a`, for
every set `U`. -/
theorem doubleJ_translate (U : Set (Vec d)) (y p q qs ps : Vec d) :
    (a.translate y).doubleJ U p q qs ps = a.doubleJ (translateSet y U) p q qs ps := by
  unfold doubleJ
  congr 1
  ext E
  constructor
  · rintro ⟨S₁, S₂, hS, rfl⟩
    exact ⟨fun x => S₁ (x - y), fun x => S₂ (x - y),
      (isResponseField_translate_iff a U y S₁ S₂).1 hS,
      responseValue_translate a U y p q qs ps S₁ S₂⟩
  · rintro ⟨S₁, S₂, hS, rfl⟩
    refine ⟨fun x => S₁ (x + y), fun x => S₂ (x + y), ?_, ?_⟩
    · rw [isResponseField_translate_iff]
      simpa using hS
    · rw [responseValue_translate]
      simp

/-- **The maximizers of (10.20) are transported.** -/
theorem isResponseMaximizer_translate_iff (U : Set (Vec d)) (y p q qs ps : Vec d)
    (S₁ S₂ : Vec d → Vec d) :
    (a.translate y).IsResponseMaximizer U p q qs ps S₁ S₂ ↔
      a.IsResponseMaximizer (translateSet y U) p q qs ps (fun x => S₁ (x - y))
        (fun x => S₂ (x - y)) := by
  unfold IsResponseMaximizer
  rw [isResponseField_translate_iff]
  refine and_congr_right fun _ => ⟨fun h T₁ T₂ hT => ?_, fun h T₁ T₂ hT => ?_⟩
  · have hT' : (a.translate y).IsResponseField U (fun x => T₁ (x + y)) (fun x => T₂ (x + y)) := by
      rw [isResponseField_translate_iff]
      simpa using hT
    have := h _ _ hT'
    rw [responseValue_translate, responseValue_translate] at this
    simpa using this
  · rw [responseValue_translate, responseValue_translate]
    exact h _ _ ((isResponseField_translate_iff a U y T₁ T₂).1 hT)

/-- **Translation covariance of `J(U, X, X*)`** (10.20) for `X, X* ∈ ℝ^{2d}`. -/
theorem blockJ_translate (U : Set (Vec d)) (y : Vec d) (X Xs : _root_.Homogenization.BlockVec d) :
    (a.translate y).blockJ U X Xs = a.blockJ (translateSet y U) X Xs :=
  a.doubleJ_translate U y X.1 X.2 Xs.1 Xs.2

end GeneralCoefficientField

/-! ## Covariance of the matrices `A(D)` and `A*(D)⁻¹` -/

/-- The translate `y + D` of a domain. -/
def shiftDomain (D : _root_.Homogenization.Book.Ch02.Domain d) (y : Vec d) :
    _root_.Homogenization.Book.Ch02.Domain d where
  carrier := translateSet y (D : Set (Vec d))
  isDomain := D.isDomain.translateSet y
  nonempty := by
    obtain ⟨x, hx⟩ := D.nonempty
    exact ⟨x + y, x, hx, rfl⟩

@[simp]
theorem coe_shiftDomain (D : _root_.Homogenization.Book.Ch02.Domain d) (y : Vec d) :
    ((shiftDomain D y : _root_.Homogenization.Book.Ch02.Domain d) : Set (Vec d)) =
      translateSet y (D : Set (Vec d)) :=
  rfl

/-- Two block matrices with the same entries are equal. -/
theorem blockMat_eq_of_entries {A B : _root_.Homogenization.BlockMat d}
    (h : ∀ α β, _root_.Homogenization.blockMatEntry A α β =
      _root_.Homogenization.blockMatEntry B α β) : A = B :=
  _root_.Homogenization.blockMat_ext
    (funext fun i => funext fun j => h (Sum.inl i) (Sum.inl j))
    (funext fun i => funext fun j => h (Sum.inl i) (Sum.inr j))
    (funext fun i => funext fun j => h (Sum.inr i) (Sum.inl j))
    (funext fun i => funext fun j => h (Sum.inr i) (Sum.inr j))

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- **Translation covariance of `A(D)`**: `A(D)` of `T_y a` is `A(y + D)` of `a`. -/
theorem coarseMatrix_translate (y : Vec d) :
    (a.translate y).coarseMatrix D = a.coarseMatrix (shiftDomain D y) := by
  refine blockMat_eq_of_entries fun α β => ?_
  rw [blockMatEntry_coarseMatrix_eq D (a.translate y) α β,
    blockMatEntry_coarseMatrix_eq (shiftDomain D y) a α β]
  simp only [coe_shiftDomain, doubleMu_translate]

/-- **Translation covariance of `A*(D)⁻¹`**: `A*(D)⁻¹` of `T_y a` is `A*(y + D)⁻¹` of `a`. -/
theorem coarseStarInv_translate (y : Vec d) :
    (a.translate y).coarseStarInv D = a.coarseStarInv (shiftDomain D y) := by
  refine blockMat_eq_of_entries fun α β => ?_
  rw [blockMatEntry_coarseStarInv_eq D (a.translate y) α β,
    blockMatEntry_coarseStarInv_eq (shiftDomain D y) a α β, coarseMatrix_translate]

end GeneralCoefficientField

/-! ## Cubes -/

theorem isBounded_cube (c : Vec d) (R : ℝ) : Bornology.IsBounded (cube c R) := by
  refine (Metric.isBounded_closedBall (x := c) (r := max (R / 2) 0)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [Real.norm_eq_abs]
  exact (show |x i - c i| < R / 2 from hx i).le.trans (le_max_left _ _)

theorem convex_cube (c : Vec d) (R : ℝ) : Convex ℝ (cube c R) := by
  have e : cube c R =
      ⋂ i, (LinearMap.proj i : (Vec d) →ₗ[ℝ] ℝ) ⁻¹' Metric.ball (c i) (R / 2) := by
    ext x
    simp [cube, Real.dist_eq]
  rw [e]
  exact convex_iInter fun i => (convex_ball _ _).linear_preimage _

/-- The translate of the cube `□_R(c)` by `y` is `□_R(c + y)`. -/
theorem translateSet_cube (c y : Vec d) (R : ℝ) : translateSet y (cube c R) = cube (c + y) R := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  simp only [cube, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply]
  refine forall_congr' fun i => ?_
  rw [show x i - y i - c i = x i - (c i + y i) by ring]

/-- The translate of `□_n` by `y` is the cube of side `3^n` centered at `y`. -/
theorem translateSet_triadicCube (n : ℕ) (y : Vec d) :
    translateSet y (triadicCube d n) = cube y ((3 : ℝ) ^ n) := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  simp only [triadicCube, cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    Set.mem_ofPred_eq, Pi.sub_apply, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The vector `3^n z` of `3^n ℤ^d` is a lattice shift. -/
theorem three_pow_smul_latticeShift (n : ℕ) (w : LatticeIndex d) :
    (3 : ℝ) ^ n • latticeShift w = latticeShift (fun i => 3 ^ n * w i) := by
  funext i
  simp [latticeShift]

/-- The open cube of side `R > 0` as a domain. -/
def centeredCubeDomain (c : Vec d) (R : ℝ) (hR : 0 < R) :
    _root_.Homogenization.Book.Ch02.Domain d :=
  toCGDomain (isOpen_cube c R) (isBounded_cube c R) (convex_cube c R)
    ⟨c, fun i => by simpa using half_pos hR⟩

theorem coe_centeredCubeDomain (c : Vec d) (R : ℝ) (hR : 0 < R) :
    ((centeredCubeDomain c R hR : _root_.Homogenization.Book.Ch02.Domain d) : Set (Vec d)) =
      cube c R :=
  rfl

/-! ## The empty set and measurability on cubes -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

theorem doubleJ_empty (p q qs ps : Vec d) : a.doubleJ ∅ p q qs ps = 0 := by
  have hsub : {E : ℝ | ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseField ∅ S₁ S₂ ∧
      E = a.responseValue ∅ p q qs ps S₁ S₂} ⊆ {0} := by
    rintro E ⟨S₁, S₂, -, rfl⟩
    simp [responseValue]
  unfold doubleJ
  rcases Set.subset_singleton_iff_eq.1 hsub with h | h
  · rw [h, Real.sSup_empty]
  · rw [h, csSup_singleton]

theorem blockJ_empty (X Xs : _root_.Homogenization.BlockVec d) : a.blockJ ∅ X Xs = 0 :=
  a.doubleJ_empty X.1 X.2 Xs.1 Xs.2

end GeneralCoefficientField

/-- **`J(□_R(c), X, X*)` is measurable** for every cube, including the degenerate ones. -/
theorem measurable_blockJ_cube (c : Vec d) (R : ℝ) (X Xs : _root_.Homogenization.BlockVec d) :
    Measurable fun a : GeneralCoefficientField d Λ => a.blockJ (cube c R) X Xs := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have := subsingleton_generalCoefficientField_of_eq_zero (Λ := Λ) hd
    exact Subsingleton.measurable
  · by_cases hR : 0 < R
    · exact measurable_blockJ_general (centeredCubeDomain c R hR) X Xs
    · have hcube : cube c R = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have h := hx ⟨0, hd⟩
        have := abs_nonneg (x ⟨0, hd⟩ - c ⟨0, hd⟩)
        linarith [not_lt.1 hR]
      simp only [hcube, GeneralCoefficientField.blockJ_empty]
      exact measurable_const

/-! ## Stationarity in law -/

section Stationarity

variable {P : Measure (GeneralCoefficientField d Λ)}

/-- Under (0.10), a measurable function of the field has the same law after a translation by a
lattice vector. -/
theorem identDistrib_comp_translate (hP : GeneralLawHypotheses P)
    {g : GeneralCoefficientField d Λ → ℝ} (hg : Measurable g) (z : LatticeIndex d) :
    IdentDistrib (fun a => g (a.translate (latticeShift z))) g P P :=
  ⟨(hg.comp (measurable_translate_general _)).aemeasurable, hg.aemeasurable, by
    change Measure.map (g ∘ GeneralCoefficientField.translate (latticeShift z)) P =
      Measure.map g P
    rw [← Measure.map_map hg (measurable_translate_general _), hP.2.1 z]⟩

/-- **The hypothesis `hstat` of Lemma A.7 for `J`**: `J(□_R(c + z), X, X*)` and `J(□_R(c), X, X*)`
are identically distributed, for `z ∈ ℤ^d`. -/
theorem identDistrib_blockJ_cube (hP : GeneralLawHypotheses P) (z : LatticeIndex d) (c : Vec d)
    (R : ℝ) (X Xs : _root_.Homogenization.BlockVec d) :
    IdentDistrib (fun a : GeneralCoefficientField d Λ => a.blockJ (cube (c + latticeShift z) R) X Xs)
      (fun a => a.blockJ (cube c R) X Xs) P P := by
  have e : (fun a : GeneralCoefficientField d Λ => a.blockJ (cube (c + latticeShift z) R) X Xs) =
      fun a => (fun a' : GeneralCoefficientField d Λ => a'.blockJ (cube c R) X Xs)
        (a.translate (latticeShift z)) := by
    funext a
    simp only [GeneralCoefficientField.blockJ_translate, translateSet_cube]
  rw [e]
  exact identDistrib_comp_translate hP (measurable_blockJ_cube c R X Xs) z

/-- The expectation of `J(□_R(c), X, X*)` is invariant under the translations of `ℤ^d`. -/
theorem integral_blockJ_cube (hP : GeneralLawHypotheses P) (z : LatticeIndex d) (c : Vec d)
    (R : ℝ) (X Xs : _root_.Homogenization.BlockVec d) :
    ∫ a, a.blockJ (cube (c + latticeShift z) R) X Xs ∂P = ∫ a, a.blockJ (cube c R) X Xs ∂P :=
  (identDistrib_blockJ_cube hP z c R X Xs).integral_eq

variable (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- `J(y + D, X, X*)` and `J(D, X, X*)` are identically distributed for a domain `D` and a lattice
vector `y = z ∈ ℤ^d` (in particular for `y ∈ 3^n ℤ^d`, `D = □_n`). -/
theorem identDistrib_blockJ_shiftDomain (hP : GeneralLawHypotheses P) (z : LatticeIndex d)
    (X Xs : _root_.Homogenization.BlockVec d) :
    IdentDistrib (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (shiftDomain D (latticeShift z) : Set (Vec d)) X Xs)
      (fun a => a.blockJ (D : Set (Vec d)) X Xs) P P := by
  have e : (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (shiftDomain D (latticeShift z) : Set (Vec d)) X Xs) =
      fun a => (fun a' : GeneralCoefficientField d Λ => a'.blockJ (D : Set (Vec d)) X Xs)
        (a.translate (latticeShift z)) := by
    funext a
    exact (a.blockJ_translate (D : Set (Vec d)) (latticeShift z) X Xs).symm
  rw [e]
  exact identDistrib_comp_translate hP (measurable_blockJ_general D X Xs) z

/-- **Stationarity of `E[J(U, X, X*)]`**: `E[J(y + D, X, X*)] = E[J(D, X, X*)]` for `y ∈ ℤ^d`. -/
theorem integral_blockJ_shiftDomain (hP : GeneralLawHypotheses P) (z : LatticeIndex d)
    (X Xs : _root_.Homogenization.BlockVec d) :
    ∫ a, a.blockJ (shiftDomain D (latticeShift z) : Set (Vec d)) X Xs ∂P =
      ∫ a, a.blockJ (D : Set (Vec d)) X Xs ∂P :=
  (identDistrib_blockJ_shiftDomain D hP z X Xs).integral_eq

/-- **Stationarity of the entries of `A(D)`** in law. -/
theorem identDistrib_blockMatEntry_coarseMatrix_shiftDomain (hP : GeneralLawHypotheses P)
    (z : LatticeIndex d) (α β : _root_.Homogenization.BlockCoord d) :
    IdentDistrib (fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseMatrix (shiftDomain D (latticeShift z))) α β)
      (fun a => _root_.Homogenization.blockMatEntry (a.coarseMatrix D) α β) P P := by
  have e : (fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseMatrix (shiftDomain D (latticeShift z))) α β) =
      fun a => (fun a' : GeneralCoefficientField d Λ =>
        _root_.Homogenization.blockMatEntry (a'.coarseMatrix D) α β)
        (a.translate (latticeShift z)) := by
    funext a
    simp only [GeneralCoefficientField.coarseMatrix_translate]
  rw [e]
  exact identDistrib_comp_translate hP (measurable_blockMatEntry_coarseMatrix_general D α β) z

/-- **Stationarity of the entries of `A*(D)⁻¹`** in law. -/
theorem identDistrib_blockMatEntry_coarseStarInv_shiftDomain (hP : GeneralLawHypotheses P)
    (z : LatticeIndex d) (α β : _root_.Homogenization.BlockCoord d) :
    IdentDistrib (fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseStarInv (shiftDomain D (latticeShift z))) α β)
      (fun a => _root_.Homogenization.blockMatEntry (a.coarseStarInv D) α β) P P := by
  have e : (fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseStarInv (shiftDomain D (latticeShift z))) α β) =
      fun a => (fun a' : GeneralCoefficientField d Λ =>
        _root_.Homogenization.blockMatEntry (a'.coarseStarInv D) α β)
        (a.translate (latticeShift z)) := by
    funext a
    simp only [GeneralCoefficientField.coarseStarInv_translate]
  rw [e]
  exact identDistrib_comp_translate hP (measurable_blockMatEntry_coarseStarInv_general D α β) z

/-- **Stationarity of `E[A(D)]`**: `E[A(y + D)] = E[A(D)]` entrywise, for `y ∈ ℤ^d`. -/
theorem expectedBlockMat_coarseMatrix_shiftDomain (hP : GeneralLawHypotheses P)
    (z : LatticeIndex d) :
    expectedBlockMat P (fun a => a.coarseMatrix (shiftDomain D (latticeShift z))) =
      expectedBlockMat P (fun a => a.coarseMatrix D) := by
  unfold expectedBlockMat
  congr 2
  ext α β
  exact (identDistrib_blockMatEntry_coarseMatrix_shiftDomain D hP z α β).integral_eq

/-- **Stationarity of `E[A*(D)⁻¹]`**: `E[A*(y + D)⁻¹] = E[A*(D)⁻¹]` entrywise, for `y ∈ ℤ^d`. -/
theorem expectedBlockMat_coarseStarInv_shiftDomain (hP : GeneralLawHypotheses P)
    (z : LatticeIndex d) :
    expectedBlockMat P (fun a => a.coarseStarInv (shiftDomain D (latticeShift z))) =
      expectedBlockMat P (fun a => a.coarseStarInv D) := by
  unfold expectedBlockMat
  congr 2
  ext α β
  exact (identDistrib_blockMatEntry_coarseStarInv_shiftDomain D hP z α β).integral_eq

end Stationarity

end QSH
