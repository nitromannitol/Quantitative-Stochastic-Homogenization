import QuantitativeStochasticHomogenization.Ch06.Sec03.BoundaryLayerSolution
import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryFlattening
import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent

/-!
# The comparison problems of Lemma 3.29, Step 3

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Step 3 (AKM 7566-7600): "Solve
`−∇·(b(·)∇ṽ) = 0` in `E_{r/2}`, `ṽ = ũ − g̃` on `∂B_r ∩ E_r`, `ṽ = 0` on `E⁰_r`, (3.128) so that,
by (3.127), `⨍_{E_r} |∇ũ − ∇ṽ|² ⩽ C ‖∇g̃‖²_{L^∞(E_r)}` (3.129). On the other hand, solving
`−∇·(a∇w̃) = 0` in `E_{r/2}`, `w̃ = ṽ` on `∂E_r`, (3.130) leads to
`⨍_{E_r} |∇w̃ − ∇ṽ|² ⩽ C [ψ]_{C^{0,γ}} ⨍_{E_r} |∇ṽ|²` (3.131)."

The two Dirichlet problems are solved on a bounded open set `O` (in the proof, the flattened
half ball `E_r = Φ(B_r ∩ U)`) for a measurable field `b` that is symmetric with
`λ|ξ|² ≤ ξ·b ξ ≤ Λ|ξ|²` on `O`: the flattened coefficient `b` is elliptic with `λ = 1 − C r^γ`
for small `r` by (3.126) ("for `r₀` small enough, the ellipticity of `b` is dictated by `a`").

* `exists_fieldDirichlet_solution`: `v ∈ f + H¹₀(O)` with `−∇·(b∇v) = 0` in `O` (the existence
  theorem of the boundary layer solution, `exists_boundaryLayerSolution`, applied to the
  coefficient field `λ⁻¹ b` on `O`, `Id` outside).
* `integral_euclideanSq_le_of_H01`: the energy estimate behind (3.129) and (3.131): for
  `z ∈ H¹₀(O)` with `−∇·(b∇z + F) = 0` in `O`, `∫_O |∇z|² ⩽ λ⁻² ∫_O |F|²` (test the equation with
  `z` and use Young's inequality). For (3.129), `z = ũ − ṽ − g̃` and `F = b∇g̃`; for (3.131),
  `z = w̃ − ṽ` and `F = (a − b)∇ṽ`.
* `flattenedCoefficient_elliptic_of_chartBall`: "for `r₀` small enough, the ellipticity of `b` is
  dictated by `a`" (AKM 7563): `(1 − dδ)|ξ|² ⩽ ξ·b(y)ξ ⩽ (Λ + dδ)|ξ|²` with `δ` the bound (3.126)
  on the entries of `b − Q a Qᵀ` (`abs_dot_mulVec_le_of_abs_entry_le`,
  `dot_mul_mul_transpose_mulVec`).
-/

open MeasureTheory Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem dot_smul_right' (c : ℝ) (x y : Vec d) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Young's inequality `−F·Z ⩽ (2λ)⁻¹ |F|² + (λ/2) |Z|²` for `λ > 0`. -/
private theorem neg_dot_le_young {lam : ℝ} (hlam : 0 < lam) (F Z : Vec d) :
    -dot F Z ≤ (2 * lam)⁻¹ * euclideanSq F + lam / 2 * euclideanSq Z := by
  have h0 : 0 ≤ dot (F + lam • Z) (F + lam • Z) := by
    simp only [dot]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have e : dot (F + lam • Z) (F + lam • Z) =
      euclideanSq F + 2 * lam * dot F Z + lam ^ 2 * euclideanSq Z := by
    simp only [dot, euclideanSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h0
  have h2 : 0 < 2 * lam := by linarith
  rw [← sub_nonneg]
  have : (2 * lam)⁻¹ * euclideanSq F + lam / 2 * euclideanSq Z - -dot F Z =
      (2 * lam)⁻¹ * (euclideanSq F + 2 * lam * dot F Z + lam ^ 2 * euclideanSq Z) := by
    field_simp
    ring
  rw [this]
  exact mul_nonneg (inv_nonneg.2 h2.le) h0

/-- The entries of a symmetric matrix with `|ξ|² ⩽ ξ·Mξ ⩽ K|ξ|²` are at most `K`. -/
private theorem abs_entry_le_of_elliptic {M : Mat d} (hM : M.transpose = M) {K : ℝ}
    (hK : 0 ≤ K) (hell : ∀ ξ, euclideanSq ξ ≤ dot ξ (M *ᵥ ξ) ∧ dot ξ (M *ᵥ ξ) ≤ K * euclideanSq ξ)
    (i j : Fin d) : |M i j| ≤ K := by
  classical
  have hb := euclideanNorm_mulVec_le_of_abs_dot_le hM hK (fun u => by
    rw [abs_of_nonneg ((euclideanSq_nonneg u).trans (hell u).1)]
    exact (hell u).2) (Pi.single j 1)
  have e1 : (M *ᵥ Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec_single]
  have e2 : euclideanNorm (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    have e : dot (Pi.single j (1 : ℝ) : Vec d) (Pi.single j 1) = 1 := by
      simp [dot, Pi.single_apply]
    unfold euclideanNorm euclideanSq
    rw [e, Real.sqrt_one]
  calc |M i j| = |(M *ᵥ Pi.single j 1) i| := by rw [e1]
    _ ≤ euclideanNorm (M *ᵥ Pi.single j 1) := BoundaryChartNormal.abs_apply_le' _ i
    _ ≤ K * euclideanNorm (Pi.single j (1 : ℝ) : Vec d) := hb
    _ = K := by rw [e2, mul_one]

/-- **The Dirichlet problems (3.128) and (3.130)** on a bounded open set `O`: for a field `b`
with measurable entries, symmetric with `λ|ξ|² ⩽ ξ·b(x)ξ ⩽ Λ|ξ|²` for `x ∈ O` (`0 < λ ⩽ Λ`), and
boundary data `f ∈ H¹(O)` with gradient `F`, there is `v ∈ H¹(O)` with gradient `gv`,
`v − f ∈ H¹₀(O)`, solving `−∇·(b∇v) = 0` weakly in `O`. -/
theorem exists_fieldDirichlet_solution {O : Set (Vec d)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) {b : Vec d → Mat d} {lam Λ : ℝ} (hlam : 0 < lam)
    (hlamΛ : lam ≤ Λ) (hbm : ∀ i j, AEStronglyMeasurable (fun x => b x i j) volume)
    (hbs : ∀ x ∈ O, (b x).transpose = b x)
    (hbe : ∀ x ∈ O, ∀ ξ, lam * euclideanSq ξ ≤ dot ξ (b x *ᵥ ξ) ∧
      dot ξ (b x *ᵥ ξ) ≤ Λ * euclideanSq ξ)
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hf : H1 O f F) :
    ∃ (v : Vec d → ℝ) (gv : Vec d → Vec d),
      H01 O (fun x => v x - f x) (fun x => gv x - F x) ∧ H1 O v gv ∧
        HasWeakDivergence O (fun x => b x *ᵥ gv x) (fun _ => 0) := by
  classical
  set K := Λ / lam with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef, le_div_iff₀ hlam]; linarith
  have hK0 : 0 ≤ K := by linarith
  set c : Vec d → Mat d := fun x => if x ∈ O then lam⁻¹ • b x else 1 with hcdef
  have hcs : ∀ x, (c x).transpose = c x := fun x => by
    by_cases hx : x ∈ O
    · simp only [hcdef, hx, ↓reduceIte, Matrix.transpose_smul, hbs x hx]
    · simp only [hcdef, hx, ↓reduceIte, Matrix.transpose_one]
  have hce : ∀ x ξ, euclideanSq ξ ≤ dot ξ (c x *ᵥ ξ) ∧ dot ξ (c x *ᵥ ξ) ≤ K * euclideanSq ξ :=
    fun x ξ => by
      by_cases hx : x ∈ O
      · simp only [hcdef, hx, ↓reduceIte, Matrix.smul_mulVec, dot_smul_right']
        obtain ⟨h1, h2⟩ := hbe x hx ξ
        constructor
        · rw [← div_eq_inv_mul, le_div_iff₀ hlam]; linarith
        · rw [← div_eq_inv_mul, div_le_iff₀ hlam, hKdef]
          calc dot ξ (b x *ᵥ ξ) ≤ Λ * euclideanSq ξ := h2
            _ = Λ / lam * euclideanSq ξ * lam := by field_simp
      · simp only [hcdef, hx, ↓reduceIte, Matrix.one_mulVec]
        have e : dot ξ ξ = euclideanSq ξ := rfl
        rw [e]
        exact ⟨le_rfl, by nlinarith [euclideanSq_nonneg ξ]⟩
  have hcm : ∀ i j, AEStronglyMeasurable (fun x => c x i j) volume := fun i j => by
    have e : (fun x => c x i j) =
        O.piecewise (fun x => lam⁻¹ * b x i j) (fun _ => (1 : Mat d) i j) := funext fun x => by
      by_cases hx : x ∈ O
      · simp [hcdef, hx, Set.piecewise, Matrix.smul_apply]
      · simp [hcdef, hx, Set.piecewise]
    rw [e]
    exact AEStronglyMeasurable.piecewise hOo.measurableSet
      (((hbm i j).const_mul lam⁻¹).mono_measure Measure.restrict_le_self)
      aestronglyMeasurable_const
  have hcl : ∀ i j, LocallyIntegrable (fun x => c x i j) volume := fun i j =>
    (memLp_top_of_bound (hcm i j) K (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_entry_le_of_elliptic (hcs x) hK0 (hce x) i j)).locallyIntegrable le_top
  let a : CoefficientField d K := ⟨c, hcl, hcs, hce⟩
  obtain ⟨v, gv, hH0, hH1, hdiv⟩ := exists_boundaryLayerSolution hK1 a one_pos hOo hOb hf
  refine ⟨v, gv, hH0, hH1, ?_⟩
  have hdiv' : HasWeakDivergence O (fun x => lam⁻¹ • (b x *ᵥ gv x)) (fun _ => 0) := by
    refine hdiv.congr_ae_restrict hOo ?_
    filter_upwards [ae_restrict_mem hOo.measurableSet] with x hx
    show c (1⁻¹ • x) *ᵥ gv x = lam⁻¹ • (b x *ᵥ gv x)
    rw [inv_one, one_smul]
    simp only [hcdef, hx, ↓reduceIte, Matrix.smul_mulVec]
  have h := hdiv'.const_smul' lam
  have e : (fun x => lam • lam⁻¹ • (b x *ᵥ gv x)) = fun x => b x *ᵥ gv x := funext fun x => by
    rw [smul_inv_smul₀ hlam.ne']
  rwa [e] at h

/-- **The energy estimate behind (3.129) and (3.131)**: for `z ∈ H¹₀(O)` with gradient `Z`, a
field `b` with `λ|ξ|² ⩽ ξ·b(x)ξ` on `O` (`λ > 0`) and `F ∈ L²(O)` such that
`−∇·(b∇z + F) = 0` weakly in `O`, `∫_O |∇z|² ⩽ λ⁻² ∫_O |F|²`. The proof tests the equation with
`z`: `∫ b∇z·∇z = −∫ F·∇z`, and Young's inequality. -/
theorem integral_euclideanSq_le_of_H01 {O : Set (Vec d)} (hOm : MeasurableSet O)
    {b : Vec d → Mat d} {lam : ℝ} (hlam : 0 < lam)
    (hbe : ∀ x ∈ O, ∀ ξ, lam * euclideanSq ξ ≤ dot ξ (b x *ᵥ ξ))
    {z : Vec d → ℝ} {Z F : Vec d → Vec d} (hz : H01 O z Z)
    (hbZ : MemLp (fun x => b x *ᵥ Z x) 2 (volume.restrict O))
    (hF : MemLp F 2 (volume.restrict O))
    (hdiv : HasWeakDivergence O (fun x => b x *ᵥ Z x + F x) (fun _ => 0)) :
    ∫ x in O, euclideanSq (Z x) ≤ (lam ^ 2)⁻¹ * ∫ x in O, euclideanSq (F x) := by
  have hZ : MemLp Z 2 (volume.restrict O) := hz.2.1
  have p : ∫ x in O, dot (b x *ᵥ Z x + F x) (Z x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 (hbZ.add hF) hdiv hz
  have iA := integrable_dot_of_memLp_two hbZ hZ
  have iF := integrable_dot_of_memLp_two hF hZ
  have iFF : Integrable (fun x => euclideanSq (F x)) (volume.restrict O) :=
    integrable_dot_of_memLp_two hF hF
  have iZZ : Integrable (fun x => euclideanSq (Z x)) (volume.restrict O) :=
    integrable_dot_of_memLp_two hZ hZ
  have hsplit : ∫ x in O, dot (b x *ᵥ Z x + F x) (Z x) =
      (∫ x in O, dot (b x *ᵥ Z x) (Z x)) + ∫ x in O, dot (F x) (Z x) := by
    rw [← integral_add iA iF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hsplit] at p
  have hlow : lam * ∫ x in O, euclideanSq (Z x) ≤ ∫ x in O, dot (b x *ᵥ Z x) (Z x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (iZZ.const_mul lam) iA hOm fun x hx => ?_
    rw [dot_comm']
    exact hbe x hx (Z x)
  have hyoung : -∫ x in O, dot (F x) (Z x) ≤
      (2 * lam)⁻¹ * (∫ x in O, euclideanSq (F x)) + lam / 2 * ∫ x in O, euclideanSq (Z x) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iFF.const_mul _) (iZZ.const_mul _)]
    exact integral_mono iF.neg ((iFF.const_mul _).add (iZZ.const_mul _))
      fun x => neg_dot_le_young hlam (F x) (Z x)
  have hkey : lam / 2 * ∫ x in O, euclideanSq (Z x) ≤
      (2 * lam)⁻¹ * ∫ x in O, euclideanSq (F x) := by linarith
  have hl2 : 0 < lam ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hl2]
  have e : (2 * lam)⁻¹ * ∫ x in O, euclideanSq (F x) =
      (∫ x in O, euclideanSq (F x)) / (2 * lam) := by rw [inv_mul_eq_div]
  rw [e, le_div_iff₀ (by linarith)] at hkey
  nlinarith [hkey]

/-- A matrix with entries at most `δ` satisfies `|ξ·Mξ| ⩽ d δ |ξ|²`. -/
theorem abs_dot_mulVec_le_of_abs_entry_le {M : Mat d} {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ a c, |M a c| ≤ δ) (ξ : Vec d) : |dot ξ (M *ᵥ ξ)| ≤ d * δ * euclideanSq ξ := by
  have e : dot ξ (M *ᵥ ξ) = ∑ a, ∑ c, ξ a * M a c * ξ c := by
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun a => |ξ a|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  have hsq : euclideanSq ξ = ∑ a, ξ a ^ 2 := by
    simp only [euclideanSq, dot, sq]
  rw [e, hsq]
  calc |∑ a, ∑ c, ξ a * M a c * ξ c| ≤ ∑ a, ∑ c, |ξ a * M a c * ξ c| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a, ∑ c, δ * (|ξ a| * |ξ c|) := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun c _ => by
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM a c) (abs_nonneg (ξ a)))
            (abs_nonneg (ξ c))
          linarith
    _ = δ * (∑ a, |ξ a|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    _ ≤ δ * (d * ∑ a, ξ a ^ 2) := mul_le_mul_of_nonneg_left hcs hδ
    _ = d * δ * ∑ a, ξ a ^ 2 := by ring

/-- Conjugation by an orthogonal matrix keeps the quadratic form: `ξ·(Q A Qᵀ)ξ = η·Aη`, `η = Qᵀξ`,
and `|Qᵀξ|² = |ξ|²`. -/
theorem dot_mul_mul_transpose_mulVec {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (A : Mat d) (ξ : Vec d) :
    dot ξ ((Q * A * Qᵀ) *ᵥ ξ) = dot (Qᵀ *ᵥ ξ) (A *ᵥ (Qᵀ *ᵥ ξ)) ∧
      euclideanSq (Qᵀ *ᵥ ξ) = euclideanSq ξ := by
  have hQQ : Q * Qᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ∀ w, dot ξ (Q *ᵥ w) = dot (Qᵀ *ᵥ ξ) w := fun w => by
    show ξ ⬝ᵥ (Q *ᵥ w) = (Qᵀ *ᵥ ξ) ⬝ᵥ w
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, key]
  · show dot (Qᵀ *ᵥ ξ) (Qᵀ *ᵥ ξ) = dot ξ ξ
    rw [← key, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]

/-- **The ellipticity of `b` is dictated by `a`** (AKM 7563, after (3.126)): for a constant
symmetric `A` with `|ξ|² ⩽ ξ·Aξ ⩽ Λ|ξ|²`, a chart ball centred at `0 ∈ ∂U` with `∇ψ(0) = 0`,
`r ⩽ ρ` and `Ψ(y) ∈ B_r`, the flattened coefficient `b = flattenedCoefficient Q i ψ A` satisfies
`(1 − dδ)|ξ|² ⩽ ξ·b(y)ξ ⩽ (Λ + dδ)|ξ|²`, where `δ` bounds the entries of `b(y) − Q A Qᵀ` as in
(3.126). -/
theorem flattenedCoefficient_elliptic_of_chartBall {U : Set (Vec d)} {α : ℝ≥0} {H ρ ε : ℝ}
    {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0)
    {A : Mat d} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hAs : Aᵀ = A) (hA : HomogenizedMatrixBounds A Λ)
    {r δ : ℝ} (hr : r ≤ ρ) (hδ0 : 0 ≤ δ)
    (hδ : 2 * d ^ 2 * Λ * (1 + d * (H * r ^ (α : ℝ))) * (d * (H * r ^ (α : ℝ))) ≤ δ)
    {y : Vec d} (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) r) (ξ : Vec d) :
    (1 - d * δ) * euclideanSq ξ ≤ dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ∧
      dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ≤ (Λ + d * δ) * euclideanSq ξ := by
  have hAe : ∀ a c, |A a c| ≤ Λ := abs_entry_le_of_elliptic hAs (by linarith) hA
  set M := flattenedCoefficient Q i ψ (fun _ => A) y - Q * A * Qᵀ with hMdef
  have hMent : ∀ a c, |M a c| ≤ δ := fun a c => by
    have := abs_flattenedCoefficient_sub_le_of_chartBall h hH0 hD (A := fun _ => A)
      (fun _ => hAe) hr hy a c
    rw [hMdef, Matrix.sub_apply]
    exact this.trans hδ
  have hpert := abs_dot_mulVec_le_of_abs_entry_le hδ0 hMent ξ
  have hb : flattenedCoefficient Q i ψ (fun _ => A) y = Q * A * Qᵀ + M := by
    rw [hMdef]; abel
  obtain ⟨e1, e2⟩ := dot_mul_mul_transpose_mulVec h.2.1 A ξ
  have hsplit : dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) =
      dot ξ ((Q * A * Qᵀ) *ᵥ ξ) + dot ξ (M *ᵥ ξ) := by
    rw [hb, Matrix.add_mulVec]
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hA' := hA (Qᵀ *ᵥ ξ)
  rw [e2] at hA'
  rw [hsplit, e1]
  obtain ⟨hl, hu⟩ := abs_le.1 hpert
  constructor <;> nlinarith [hA'.1, hA'.2]

end QSH
