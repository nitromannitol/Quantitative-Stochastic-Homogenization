import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallCore
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz
import QuantitativeStochasticHomogenization.Ch10.Sec04.SymmetricPart

/-!
# Lemma 3.30

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.5, Lemma 3.30: for every `k ∈ ℕ` there is `C(k, d, Λ)` such that, for every `R > 0`,
unit vector `e` and solution `u ∈ H¹(E_R)` of `-∇ · ā∇u = 0` in `E_R = B_R ∩ {x · e > 0}` with
`u = 0` on the flat part `E⁰_R`, `‖∇^k u‖_{L^∞(E_{R/2})} ≤ C R^{-k} ‖u‖_{L̲²(E_R)}` (3.121)–(3.122).

The proof (AKM 7474): "After rotation we may assume that e = e_d." Here the coordinate direction
is `e_i`, `i` the first coordinate, and the rotation is the Householder reflection `Q`,
`Q e = e_i`; the function `u(Q ·)` solves the equation with `Q ā Q` in `B_R ∩ {x_i > 0}`; the
antisymmetric part of `ā` does not contribute to the equation. The bound for `e = e_i` and
symmetric `ā` is `halfBall_derivative_bound`. The derivatives of `v(Q ·)` in the coordinate
directions are combinations of those of `v` with coefficients `|Q_{ab}| ≤ 1`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-! ## Symmetric orthogonal matrices -/

section Orthogonal

variable {Q : Mat d} (hQt : Q.transpose = Q) (hQQ : Q * Q = 1)
include hQt hQQ

omit hQt in
theorem mulVec_mulVec_self_of_orth (w : Vec d) : Q.mulVec (Q.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]

omit hQt in
theorem det_ne_zero_of_mul_self : Q.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det hQQ
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

omit hQt in
theorem abs_det_of_mul_self : |Q.det| = 1 := by
  have h := congrArg Matrix.det hQQ
  rw [Matrix.det_mul, Matrix.det_one] at h
  have : |Q.det| * |Q.det| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg Q.det, sq_nonneg (|Q.det| - 1)]

omit hQQ in
theorem dot_mulVec_left_of_orth (x y : Vec d) : dot (Q.mulVec x) y = dot x (Q.mulVec y) := by
  change dotProduct (Q.mulVec x) y = dotProduct x (Q.mulVec y)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, dotProduct_comm]

theorem euclideanNorm_mulVec_of_orth (w : Vec d) :
    euclideanNorm (Q.mulVec w) = euclideanNorm w := by
  unfold euclideanNorm euclideanSq
  rw [dot_mulVec_left_of_orth hQt, mulVec_mulVec_self_of_orth hQQ]

theorem abs_entry_le_one_of_orth (a b : Fin d) : |Q a b| ≤ 1 := by
  have h1 := abs_apply_le_euclideanNorm (Q.mulVec (unitVector b)) a
  rw [euclideanNorm_mulVec_of_orth hQt hQQ, euclideanNorm_unitVector] at h1
  have e : Q.mulVec (unitVector b) a = Q a b := by
    simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
  rwa [e] at h1

theorem toLin'_image_ball_of_orth (R : ℝ) :
    Matrix.toLin' Q '' ball (0 : Vec d) R = ball 0 R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show euclideanNorm (Matrix.toLin' Q y - 0) < R
    rw [Matrix.toLin'_apply, sub_zero, euclideanNorm_mulVec_of_orth hQt hQQ]
    simpa using (show euclideanNorm (y - 0) < R from hy)
  · intro hx
    refine ⟨Q.mulVec x, ?_, ?_⟩
    · show euclideanNorm (Q.mulVec x - 0) < R
      rw [sub_zero, euclideanNorm_mulVec_of_orth hQt hQQ]
      simpa using (show euclideanNorm (x - 0) < R from hx)
    · rw [Matrix.toLin'_apply, mulVec_mulVec_self_of_orth hQQ]

/-- The equation under `x = Q y`: if `∇ · B g = 0` weakly in `Q S`, then
`∇ · Q B g(Q ·) = 0` weakly in `S`. -/
theorem HasWeakDivergence.comp_orth {S : Set (Vec d)} (hS : IsOpen S) {B : Mat d}
    {g : Vec d → Vec d}
    (hg : ∀ k, LocallyIntegrableOn (fun x => g x k) (Matrix.toLin' Q '' S) volume)
    (hdiv : HasWeakDivergence (Matrix.toLin' Q '' S) (fun x => B.mulVec (g x)) (fun _ => 0)) :
    HasWeakDivergence S (fun y => Q.mulVec (B.mulVec (g (Q.mulVec y)))) (fun _ => 0) := by
  have hdet := det_ne_zero_of_mul_self hQQ
  refine ⟨fun l => ?_, locallyIntegrableOn_zero, fun ψ hψ => ?_⟩
  · have e : (fun y => (Q.mulVec (B.mulVec (g (Q.mulVec y)))) l) =
        fun y => ∑ k, (Q * B) l k * g (Q.mulVec y) k := by
      funext y
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact locallyIntegrableOn_sum_mul_linearImage hdet hS hg _
  · have hφ := isSpatialTest_comp_symm_linearImage hdet hψ
    have hsymm : ∀ x, (matrixCLE Q hdet).symm x = Q.mulVec x := by
      intro x
      rw [ContinuousLinearEquiv.symm_apply_eq, matrixCLE_apply,
        mulVec_mulVec_self_of_orth hQQ]
    have hφe : (ψ ∘ (matrixCLE Q hdet).symm) = fun x => ψ (Q.mulVec x) := by
      funext x; simp [hsymm]
    rw [hφe] at hφ
    have h := hdiv.2.2 _ hφ
    simp only [zero_mul, integral_zero, neg_zero] at h ⊢
    rw [setIntegral_linearImage hdet S] at h
    have hgrad : ∀ y, gradient (fun x => ψ (Q.mulVec x)) (Q.mulVec y) =
        Q.mulVec (gradient ψ y) := by
      intro y
      rw [gradient_comp_mulVec hdet, hQt, mulVec_mulVec_self_of_orth hQQ]
    simp only [hgrad] at h
    have e : ∀ y, dot (B.mulVec (g (Q.mulVec y))) (Q.mulVec (gradient ψ y)) =
        dot (Q.mulVec (B.mulVec (g (Q.mulVec y)))) (gradient ψ y) := fun y =>
      (dot_mulVec_left_of_orth hQt _ _).symm
    simp only [e] at h
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd (abs_eq_zero.1 h0) hdet
    · exact h0

/-- The derivatives of `v(Q ·)` in coordinate directions: `∇^k (v ∘ Q)(x)(e_ι) =
∑_ρ ∏_l Q_{ρ_l ι_l} ∂_ρ v(Q x)`. -/
theorem abs_iteratedFDeriv_comp_orth_le {U : Set (Vec d)} (hU : IsOpen U) {v : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) {k : ℕ} {x : Vec d} (hx : Q.mulVec x ∈ U) {M : ℝ}
    (hM : ∀ L : List (Fin d), L.length = k → |tangentialDeriv L v (Q.mulVec x)| ≤ M)
    (ι : Fin k → Fin d) :
    |iteratedFDeriv ℝ k (fun x => v (Q.mulVec x)) x (fun l => Pi.single (ι l) 1)| ≤
      (d : ℝ) ^ k * M := by
  classical
  have hdet := det_ne_zero_of_mul_self hQQ
  set G := matrixCLE Q hdet with hG
  have hUo : IsOpen (G ⁻¹' U) := hU.preimage G.continuous
  have hxU : x ∈ G ⁻¹' U := by simpa [hG, matrixCLE_apply] using hx
  have hcomp := G.iteratedFDerivWithin_comp_right v hU.uniqueDiffOn (x := x) hxU k
  rw [iteratedFDerivWithin_of_isOpen k hUo hxU,
    iteratedFDerivWithin_of_isOpen k hU hxU] at hcomp
  have hfun : (v ∘ G) = fun x => v (Q.mulVec x) := by
    funext y; simp [hG, matrixCLE_apply]
  rw [hfun] at hcomp
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hcol : ∀ m : Fin d, G (Pi.single m 1) = ∑ r, Q r m • (Pi.single r 1 : Vec d) := by
    intro m
    funext a
    simp [hG, matrixCLE_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  simp only [ContinuousLinearEquiv.coe_coe, hcol]
  rw [ContinuousMultilinearMap.map_sum]
  have hGx : G x = Q.mulVec x := by simp [hG, matrixCLE_apply]
  rw [hGx]
  calc |∑ r : Fin k → Fin d, (iteratedFDeriv ℝ k v (Q.mulVec x))
          (fun l => Q (r l) (ι l) • (Pi.single (r l) 1 : Vec d))|
      ≤ ∑ r : Fin k → Fin d, |(iteratedFDeriv ℝ k v (Q.mulVec x))
          (fun l => Q (r l) (ι l) • (Pi.single (r l) 1 : Vec d))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin k → Fin d, M := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul,
          iteratedFDeriv_single_eq_tangentialDeriv hU hv k r _ hx]
        have hprod : |∏ l, Q (r l) (ι l)| ≤ 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
            fun l _ => abs_entry_le_one_of_orth hQt hQQ _ _
        calc |∏ l, Q (r l) (ι l)| * |tangentialDeriv (List.ofFn r) v (Q.mulVec x)|
            ≤ 1 * M := mul_le_mul hprod (hM _ (List.length_ofFn))
              (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = (d : ℝ) ^ k * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end Orthogonal

/-- **The rotation of Lemma 3.30**: for a unit vector `e` and a direction `i`, the Householder
reflection `Q` of `-e + e_i` is symmetric, orthogonal and maps `e` to `e_i`, so `Qy·e = y_i`. -/
theorem exists_householder_of_unit {e : Vec d} (he : euclideanNorm e = 1) (i : Fin d) :
    ∃ Q : Mat d, Q.transpose = Q ∧ Q * Q = 1 ∧ ∀ y : Vec d, dot (Q.mulVec y) e = y i := by
  have hee : dot e e = 1 := by
    have h := he
    unfold euclideanNorm at h
    rw [Real.sqrt_eq_one] at h
    exact h
  set Q : Mat d := BallChart.householder (-e + unitVector i) with hQdef
  have hQt : Q.transpose = Q := by
    rw [hQdef, BallChart.householder, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hQQ : Q * Q = 1 := by
    have h := ConvexChart.householder_mem_orthogonalGroup (-e + unitVector i)
    rw [Matrix.mem_orthogonalGroup_iff] at h
    rw [← hQdef] at h
    rwa [hQt] at h
  have hQe : Q.mulVec e = unitVector i := by
    have h := BallChart.householder_mulVec_unit i (u := -e) (by
      change dotProduct (-e) (-e) = 1
      rw [neg_dotProduct, dotProduct_neg, neg_neg]; exact hee)
    rw [← hQdef, Matrix.mulVec_neg] at h
    exact neg_inj.1 h
  refine ⟨Q, hQt, hQQ, fun y => ?_⟩
  rw [dot_mulVec_left_of_orth hQt, hQe, dot_unitVector_right_apply]

section HalfBall

variable {Q : Mat d} (hQt : Q.transpose = Q) (hQQ : Q * Q = 1) {e : Vec d} {i : Fin d}
  (hdotQ : ∀ y : Vec d, dot (Q.mulVec y) e = y i)
include hQt hQQ hdotQ

/-- `Q` maps the half ball `E_r` in the direction `e` into the half ball in the direction `e_i`. -/
theorem mulVec_mem_halfBall_of_orth {r : ℝ} {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) r ∩ {x | 0 < dot x e}) :
    Q.mulVec x ∈ ball (0 : Vec d) r ∩ {y | 0 < y i} := by
  refine ⟨?_, ?_⟩
  · show euclideanNorm (Q.mulVec x - 0) < r
    rw [sub_zero, euclideanNorm_mulVec_of_orth hQt hQQ]
    simpa using (show euclideanNorm (x - 0) < r from hx.1)
  · show 0 < (Q.mulVec x) i
    rw [← hdotQ (Q.mulVec x), mulVec_mulVec_self_of_orth hQQ]; exact hx.2

/-- The image under `Q` of the half ball in the direction `e_i` is the half ball in the
direction `e`. -/
theorem toLin'_image_halfBall_of_orth (R : ℝ) :
    Matrix.toLin' Q '' (ball (0 : Vec d) R ∩ {y | 0 < y i}) =
      ball (0 : Vec d) R ∩ {x | 0 < dot x e} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Matrix.toLin'_apply]
    refine ⟨?_, ?_⟩
    · show euclideanNorm (Q.mulVec y - 0) < R
      rw [sub_zero, euclideanNorm_mulVec_of_orth hQt hQQ]
      simpa using (show euclideanNorm (y - 0) < R from hy.1)
    · show 0 < dot (Q.mulVec y) e
      rw [hdotQ]; exact hy.2
  · intro hx
    refine ⟨Q.mulVec x, ?_, by rw [Matrix.toLin'_apply, mulVec_mulVec_self_of_orth hQQ]⟩
    have hQx := hdotQ (Q.mulVec x)
    rw [mulVec_mulVec_self_of_orth hQQ] at hQx
    refine ⟨?_, ?_⟩
    · show euclideanNorm (Q.mulVec x - 0) < R
      rw [sub_zero, euclideanNorm_mulVec_of_orth hQt hQQ]
      simpa using (show euclideanNorm (x - 0) < R from hx.1)
    · show 0 < (Q.mulVec x) i
      rw [← hQx]; exact hx.2

end HalfBall

/-! ## Lemma 3.30 -/

/-- **Lemma 3.30.** -/
theorem lemma_3_30 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d), HomogenizedMatrixBounds A Λ →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (R : ℝ), 0 < R →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp u 2 (volume.restrict (ball 0 R ∩ {x | 0 < dot x e})) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R ∩ {x | 0 < dot x e}))) →
        HasWeakGradient (ball 0 R ∩ {x | 0 < dot x e}) u g →
        HasWeakDivergence (ball 0 R ∩ {x | 0 < dot x e}) (fun x => A.mulVec (g x)) (fun _ => 0) →
        HasWeakGradient (ball 0 R) ({x | 0 < dot x e}.indicator u)
          ({x | 0 < dot x e}.indicator g) →
        ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 R ∩ {x | 0 < dot x e}) ∧
          (∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < dot x e})), v x = u x) ∧
          ∀ x ∈ ball 0 (R / 2) ∩ {x | 0 < dot x e},
            Real.sqrt (∑ ι : Fin k → Fin d,
                (iteratedFDeriv ℝ k v x (fun l => Pi.single (ι l) 1)) ^ 2) ≤
              C * R ^ (-(k : ℤ)) * scalarRms volume (ball 0 R ∩ {x | 0 < dot x e}) u := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨C₁, hC₁, hcore⟩ := halfBall_derivative_bound (d := d) hd0 hΛ k
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hd0)
  refine ⟨(d : ℝ) ^ k * ((d : ℝ) ^ k * C₁), by positivity,
    fun A hA e he R hR u g hu hg hw hdiv hext => ?_⟩
  set i : Fin d := ⟨0, hd0⟩ with hidef
  -- the symmetric part of `ā`
  set As := symmetricPart A with hAsdef
  have hAst : As.transpose = As := symmetricPart_transpose A
  have hdivs := (hasWeakDivergence_mulVec_iff_symmetricPart hw A).1 hdiv
  -- the Householder reflection `Q`, `Q e = e_i`
  obtain ⟨Q, hQt, hQQ, hdotQ⟩ := exists_householder_of_unit he i
  have hdet := det_ne_zero_of_mul_self hQQ
  have hQQw := mulVec_mulVec_self_of_orth hQQ
  -- the half balls
  set E := ball (0 : Vec d) R ∩ {x | 0 < dot x e} with hEdef
  set E' := ball (0 : Vec d) R ∩ {y | 0 < y i} with hE'def
  have hE'o : IsOpen E' := isOpen_halfBall R i
  have hmapsto : ∀ {r : ℝ} {x : Vec d}, x ∈ ball (0 : Vec d) r ∩ {x | 0 < dot x e} →
      Q.mulVec x ∈ ball (0 : Vec d) r ∩ {y | 0 < y i} :=
    fun hx => mulVec_mem_halfBall_of_orth hQt hQQ hdotQ hx
  have himage : Matrix.toLin' Q '' E' = E := toLin'_image_halfBall_of_orth hQt hQQ hdotQ R
  have himageB := toLin'_image_ball_of_orth hQt hQQ R
  -- the transformed solution
  set u' : Vec d → ℝ := fun y => u (Q.mulVec y) with hu'def
  set g' : Vec d → Vec d := fun y => Q.transpose.mulVec (g (Q.mulVec y)) with hg'def
  set A' : Mat d := Q * As * Q with hA'def
  have hA't : A'.transpose = A' := by
    rw [hA'def, Matrix.transpose_mul, Matrix.transpose_mul, hQt, hAst, Matrix.mul_assoc]
  have hA'b : HomogenizedMatrixBounds A' Λ := by
    intro ξ
    have e1 : dot ξ (A'.mulVec ξ) = dot (Q.mulVec ξ) (A.mulVec (Q.mulVec ξ)) := by
      rw [hA'def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← dot_mulVec_left_of_orth hQt, dot_symmetricPart_mulVec]
    have e2 : euclideanSq (Q.mulVec ξ) = euclideanSq ξ := by
      unfold euclideanSq
      rw [dot_mulVec_left_of_orth hQt, hQQw]
    rw [e1, ← e2]
    exact hA (Q.mulVec ξ)
  have hsol : HalfBallZeroSolution A' i R u' g' := by
    refine ⟨?_, fun j => ?_, ?_, ?_, ?_⟩
    · exact MemLp.comp_matrixEllipsoid hdet (h := u)
        (by rw [← linearImage_eq_image, himage]; exact hu)
    · have h : MemLp (fun y => ∑ m, Q m j * g (Q.mulVec y) m) 2 (volume.restrict E') :=
        memLp_finsetSum _ fun m _ => (MemLp.comp_matrixEllipsoid hdet (h := fun x => g x m)
          (by rw [← linearImage_eq_image, himage]; exact hg m)).const_mul (Q m j)
      refine h.ae_eq (Eventually.of_forall fun y => ?_)
      simp only [hg'def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    · exact HasWeakGradient.comp_linearImage hdet hE'o (h := u) (g := g)
        (by rw [himage]; exact hw)
    · have h := HasWeakDivergence.comp_orth hQt hQQ hE'o (B := As) (g := g)
        (by rw [himage]; exact fun m => (hw m).2.1) (by rw [himage]; exact hdivs)
      have e : (fun y => A'.mulVec (g' y)) = fun y => Q.mulVec (As.mulVec (g (Q.mulVec y))) := by
        funext y
        rw [hg'def, hA'def, hQt, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQQ,
          Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [e]; exact h
    · have h := HasWeakGradient.comp_linearImage hdet (isOpen_ball_vitali 0 R)
        (h := {x | 0 < dot x e}.indicator u) (g := {x | 0 < dot x e}.indicator g)
        (by rw [himageB]; exact hext)
      have e1 : (fun y => {x | 0 < dot x e}.indicator u (Q.mulVec y)) =
          {y : Vec d | 0 < y i}.indicator u' := by
        funext y
        by_cases hy : 0 < y i
        · rw [Set.indicator_of_mem (show Q.mulVec y ∈ {x | 0 < dot x e} by
            show 0 < dot (Q.mulVec y) e; rw [hdotQ]; exact hy),
            Set.indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hy)]
        · rw [Set.indicator_of_notMem (show Q.mulVec y ∉ {x | 0 < dot x e} by
            show ¬ 0 < dot (Q.mulVec y) e; rw [hdotQ]; exact hy),
            Set.indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hy)]
      have e2 : (fun y => Q.transpose.mulVec ({x | 0 < dot x e}.indicator g (Q.mulVec y))) =
          {y : Vec d | 0 < y i}.indicator g' := by
        funext y
        by_cases hy : 0 < y i
        · rw [Set.indicator_of_mem (show Q.mulVec y ∈ {x | 0 < dot x e} by
            show 0 < dot (Q.mulVec y) e; rw [hdotQ]; exact hy),
            Set.indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hy)]
        · rw [Set.indicator_of_notMem (show Q.mulVec y ∉ {x | 0 < dot x e} by
            show ¬ 0 < dot (Q.mulVec y) e; rw [hdotQ]; exact hy),
            Set.indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hy),
            Matrix.mulVec_zero]
      rw [e1, e2] at h
      exact h
  obtain ⟨v', hv's, hv'u, hbd⟩ := hcore A' hA't hA'b i R hR u' g' hsol
  -- the norm of `u` is preserved
  have hnorm : scalarRms volume E' u' = scalarRms volume E u := by
    unfold scalarRms
    congr 1
    rw [setAverage_eq, setAverage_eq, ← himage, setIntegral_linearImage hdet E',
      abs_det_of_mul_self hQQ, one_mul]
    congr 1
    simp only [Measure.real]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin',
      abs_det_of_mul_self hQQ, ENNReal.ofReal_one, one_mul]
  refine ⟨fun x => v' (Q.mulVec x), ?_, ?_, ?_⟩
  · exact hv's.comp (matrixCLE Q hdet).contDiff.contDiffOn fun x hx => hmapsto hx
  · -- transport the almost everywhere equality
    have hmap := map_restrict_matrixMeasurableEquiv hdet E'
    have himage' : matrixMeasurableEquiv Q hdet '' E' = E := by
      rw [← linearImage_eq_image]; exact himage
    rw [himage'] at hmap
    have hc : ENNReal.ofReal |(Q.det)⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero hdet)
    have h1 : ∀ᵐ x ∂(Measure.map (matrixMeasurableEquiv Q hdet) (volume.restrict E')),
        v' (Q.mulVec x) = u x := by
      rw [(matrixMeasurableEquiv Q hdet).measurableEmbedding.ae_map_iff]
      filter_upwards [hv'u] with y hy
      rw [matrixMeasurableEquiv_apply, hQQw]
      exact hy
    rw [hmap] at h1
    exact (Measure.ae_ennreal_smul_measure_iff hc).1 h1
  · intro x hx
    have hy := hmapsto hx
    set X := C₁ * (R ^ k)⁻¹ * scalarRms volume E u with hXdef
    have hX : 0 ≤ X := mul_nonneg (mul_nonneg hC₁ (inv_nonneg.2 (pow_nonneg hR.le k)))
      (scalarRms_nonneg _ _)
    have hT : ∀ ι : Fin k → Fin d,
        |iteratedFDeriv ℝ k (fun x => v' (Q.mulVec x)) x (fun l => Pi.single (ι l) 1)| ≤
          (d : ℝ) ^ k * X := by
      intro ι
      refine abs_iteratedFDeriv_comp_orth_le hQt hQQ hE'o hv's
        (hmapsto (r := R) ⟨show euclideanNorm (x - 0) < R from lt_of_lt_of_le hx.1 (by linarith),
          hx.2⟩) (fun L hL => ?_) ι
      have := hbd (Q.mulVec x) hy L hL
      rwa [hnorm] at this
    have hsum : ∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k (fun x => v' (Q.mulVec x)) x (fun l => Pi.single (ι l) 1)) ^ 2 ≤
          (d : ℝ) ^ k * ((d : ℝ) ^ k * X) ^ 2 := by
      calc _ ≤ ∑ _ι : Fin k → Fin d, ((d : ℝ) ^ k * X) ^ 2 :=
            Finset.sum_le_sum fun ι _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hT ι) 2
        _ = (d : ℝ) ^ k * ((d : ℝ) ^ k * X) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hzpow : R ^ (-(k : ℤ)) = (R ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hzpow]
    calc Real.sqrt (∑ ι : Fin k → Fin d,
          (iteratedFDeriv ℝ k (fun x => v' (Q.mulVec x)) x (fun l => Pi.single (ι l) 1)) ^ 2)
        ≤ Real.sqrt ((d : ℝ) ^ k * ((d : ℝ) ^ k * X) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt ((d : ℝ) ^ k) * ((d : ℝ) ^ k * X) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ (d : ℝ) ^ k * ((d : ℝ) ^ k * X) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
      _ = (d : ℝ) ^ k * ((d : ℝ) ^ k * C₁) * (R ^ k)⁻¹ * scalarRms volume E u := by
          rw [hXdef]; ring

end QSH
