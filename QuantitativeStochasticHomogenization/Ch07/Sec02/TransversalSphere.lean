import QuantitativeStochasticHomogenization.Front.Notation

/-!
# A sphere transversal to a `C^1` hypersurface, without Sard's theorem

Armstrong–Kuusi–Mourrat, proof of Lemma 7.15, the choice of the domain `Ũ` (AKM 18109-18113):
"we select `Ũ` to be a `C^{1,γ}` domain satisfying `B_{3/4} ∩ U ⊆ Ũ ⊆ B_1 ∩ U` and
`B_{3/4} ∩ ∂Ũ = B_{3/4} ∩ ∂U`". Filled gap: the book gives no construction. This is the step
"the cut: a transversal sphere without Sard" (row U5) of the construction.

The surface is a general piece `S` given by hypotheses: `S` is compact and Lebesgue-null, and
`n` is a unit normal field, differentiable on `S`. The normal maps are
`Θ₊(x) = x - r n(x)` and `Θ₋(x) = x + r n(x)`.
* The sphere `∂B_r(c)` is tangent to `S` at `p` (that is, `p - c = ± r n(p)`) exactly when
  `c = Θ₊(p)` or `c = Θ₋(p)`.
* `Θ±(S)` is null, since the image of a null set by a map differentiable on it is null
  (`volume_image_normalMapPlus_eq_zero`, `volume_image_normalMapMinus_eq_zero`).
* So a centre `c` of the small ball `B_{1/64}` avoids both images
  (`exists_mem_diff_normalMap_images`). At every `p ∈ S ∩ ∂B_r(c)`,
  `abs(n(p) · (p - c)) < r` (`abs_dot_lt_of_not_mem_normalMap_images`).
* The angle: by compactness, there is `θ₀ > 0` with `abs(n(p) · (p - c)) ≤ (1 - 2θ₀) r` on
  `S ∩ ∂B_r(c)` (`exists_transversal_sphere`). The thickening lemma
  `exists_thickening_forall_lt_of_isCompact` carries a strict lower bound from a compact set to a
  neighbourhood; the smooth maximum step uses its Euclidean form
  `exists_euclidean_nhds_forall_lt_of_isCompact`. (`Metric.thickening` and `Metric.ball` on
  `Vec d` are in the sup metric, that is, cubes.)

Spheres and the scalar product are Euclidean (`dot`, `euclideanSq`, `euclideanNorm`,
`originBall`). The norm of `Vec d` is the sup norm; it enters only through the topology.
-/

open MeasureTheory Set Metric

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Euclidean algebra -/

/-- `abs(b - t a)² = abs(b)² - 2t (a · b) + t² abs(a)²`. -/
theorem euclideanSq_sub_smul_ts (a b : Vec d) (t : ℝ) :
    euclideanSq (b - t • a) = euclideanSq b - 2 * t * dot a b + t ^ 2 * euclideanSq a := by
  unfold euclideanSq dot
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `abs(v)² ≥ 0`. -/
theorem euclideanSq_nonneg_ts (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `abs(v)² = 0` only for `v = 0`. -/
theorem eq_zero_of_euclideanSq_eq_zero_ts {v : Vec d} (h : euclideanSq v = 0) : v = 0 := by
  unfold euclideanSq dot at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 h
  funext i
  exact mul_self_eq_zero.1 (h' i (Finset.mem_univ i))

/-- The Euclidean norm is continuous. -/
theorem continuous_euclideanNorm_ts : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))

/-- The Euclidean ball `B_R` is open. -/
theorem isOpen_originBall_ts (R : ℝ) : IsOpen (originBall d R) :=
  isOpen_lt continuous_euclideanNorm_ts continuous_const

/-- The Euclidean ball `B_R`, `R > 0`, contains the origin. -/
theorem zero_mem_originBall_ts {R : ℝ} (hR : 0 < R) : (0 : Vec d) ∈ originBall d R := by
  show euclideanNorm (0 : Vec d) < R
  simp [euclideanNorm, euclideanSq, dot, hR]

/-! ## The normal maps and their null images -/

/-- The normal map `Θ₊(x) = x - r n(x)`: the sphere `∂B_r(c)` touches `S` at `p` from the side
of `-n` exactly when `c = Θ₊(p)`. -/
def normalMapPlus (n : Vec d → Vec d) (r : ℝ) (x : Vec d) : Vec d := x - r • n x

/-- The normal map `Θ₋(x) = x + r n(x)`. -/
def normalMapMinus (n : Vec d → Vec d) (r : ℝ) (x : Vec d) : Vec d := x + r • n x

/-- **`Θ₊(S)` is null** when `S` is null and `n` is differentiable on `S`. Filled gap
(AKM 18109-18113): the image of a null set by a map differentiable on it is null. -/
theorem volume_image_normalMapPlus_eq_zero {S : Set (Vec d)} {n : Vec d → Vec d} (r : ℝ)
    (hS : volume S = 0) (hn : DifferentiableOn ℝ n S) :
    volume (normalMapPlus n r '' S) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (differentiableOn_id.sub (hn.const_smul r)) hS

/-- **`Θ₋(S)` is null** when `S` is null and `n` is differentiable on `S`. -/
theorem volume_image_normalMapMinus_eq_zero {S : Set (Vec d)} {n : Vec d → Vec d} (r : ℝ)
    (hS : volume S = 0) (hn : DifferentiableOn ℝ n S) :
    volume (normalMapMinus n r '' S) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (differentiableOn_id.add (hn.const_smul r)) hS

/-- **The choice of the centre.** Every nonempty open set `V` contains a point `c` outside
`Θ₊(S) ∪ Θ₋(S)`, when `S` is null and `n` is differentiable on `S`. -/
theorem exists_mem_diff_normalMap_images {S V : Set (Vec d)} {n : Vec d → Vec d} (r : ℝ)
    (hS : volume S = 0) (hn : DifferentiableOn ℝ n S) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ c ∈ V, c ∉ normalMapPlus n r '' S ∧ c ∉ normalMapMinus n r '' S := by
  by_contra hcon
  push Not at hcon
  have hsub : V ⊆ normalMapPlus n r '' S ∪ normalMapMinus n r '' S := fun c hc => by
    by_cases h : c ∈ normalMapPlus n r '' S
    · exact Or.inl h
    · exact Or.inr (hcon c hc h)
  have h0 : volume V = 0 := by
    refine le_antisymm ?_ (by simp)
    calc volume V ≤ volume (normalMapPlus n r '' S ∪ normalMapMinus n r '' S) :=
          measure_mono hsub
      _ ≤ volume (normalMapPlus n r '' S) + volume (normalMapMinus n r '' S) :=
          measure_union_le _ _
      _ = 0 := by
          rw [volume_image_normalMapPlus_eq_zero r hS hn,
            volume_image_normalMapMinus_eq_zero r hS hn, add_zero]
  exact (hV.measure_pos volume hVne).ne' h0

/-! ## Transversality -/

/-- **Tangency forces the centre into a normal image.** Let `abs(n(p))² = 1` and
`abs(p - c)² = r²` with `r > 0`. If `c ∉ Θ₊(S) ∪ Θ₋(S)` and `p ∈ S`, then
`abs(n(p) · (p - c)) < r`: the sphere `∂B_r(c)` is not tangent to `S` at `p`. With
`t = n(p) · (p - c)`, `abs(p - c - t n(p))² = r² - t²`, so `t² ≤ r²`, and `t = ± r` gives
`p - c = ± r n(p)`, that is `c = Θ±(p)`. -/
theorem abs_dot_lt_of_not_mem_normalMap_images {S : Set (Vec d)} {n : Vec d → Vec d}
    {r : ℝ} (hr : 0 < r) {c p : Vec d} (hcp : c ∉ normalMapPlus n r '' S)
    (hcm : c ∉ normalMapMinus n r '' S) (hp : p ∈ S) (hn1 : euclideanSq (n p) = 1)
    (hpr : euclideanSq (p - c) = r ^ 2) :
    |dot (n p) (p - c)| < r := by
  obtain ⟨t, ht⟩ : ∃ t, t = dot (n p) (p - c) := ⟨_, rfl⟩
  rw [← ht]
  have hid : euclideanSq (p - c - t • n p) = r ^ 2 - t ^ 2 := by
    rw [euclideanSq_sub_smul_ts, hpr, hn1, ← ht]
    ring
  have hle : t ^ 2 ≤ r ^ 2 := by
    have := euclideanSq_nonneg_ts (p - c - t • n p)
    linarith
  have habs : |t| ≤ r := by nlinarith [abs_nonneg t, sq_abs t]
  refine lt_of_le_of_ne habs fun heq => ?_
  have ht2 : t ^ 2 = r ^ 2 := by rw [← sq_abs, heq]
  have hzero : p - c - t • n p = 0 :=
    eq_zero_of_euclideanSq_eq_zero_ts (by rw [hid, ht2, sub_self])
  have hpc : p - c = t • n p := sub_eq_zero.1 hzero
  rcases (abs_eq hr.le).1 heq with h | h
  · apply hcp
    refine ⟨p, hp, ?_⟩
    show p - r • n p = c
    rw [← h, ← hpc]
    abel
  · apply hcm
    refine ⟨p, hp, ?_⟩
    show p + r • n p = c
    have : r = -t := by linarith
    rw [this, neg_smul, ← hpc]
    abel

/-! ## Compactness: the angle and its neighbourhood -/

/-- A continuous positive function on a compact set is at least `2θ₀` for some `θ₀ > 0`. -/
theorem exists_two_mul_le_of_isCompact {T : Set (Vec d)} {f : Vec d → ℝ} (hT : IsCompact T)
    (hf : ContinuousOn f T) (hpos : ∀ p ∈ T, 0 < f p) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ p ∈ T, 2 * θ₀ ≤ f p := by
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · exact ⟨1, one_pos, fun p hp => by simp [hT0] at hp⟩
  obtain ⟨x, hx, hmin⟩ := hT.exists_isMinOn hTne hf
  refine ⟨f x / 2, by linarith [hpos x hx], fun p hp => ?_⟩
  have := isMinOn_iff.1 hmin p hp
  linarith

/-- **A strict lower bound on a compact set holds on a neighbourhood.** If `F` is continuous on
an open `W ⊇ T`, `T` compact, and `θ < F` on `T`, then for some `η₀ > 0` the thickening of `T` of
radius `η₀` lies in `W` and `θ < F` there. -/
theorem exists_thickening_forall_lt_of_isCompact {T W : Set (Vec d)} {F : Vec d → ℝ} {θ : ℝ}
    (hT : IsCompact T) (hW : IsOpen W) (hTW : T ⊆ W) (hF : ContinuousOn F W)
    (hθ : ∀ p ∈ T, θ < F p) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ thickening η₀ T ⊆ W ∧ ∀ x ∈ thickening η₀ T, θ < F x := by
  have hO : IsOpen (W ∩ F ⁻¹' Ioi θ) := hF.isOpen_inter_preimage hW isOpen_Ioi
  have hTO : T ⊆ W ∩ F ⁻¹' Ioi θ := fun p hp => ⟨hTW hp, hθ p hp⟩
  obtain ⟨η₀, hη₀, hsub⟩ := hT.exists_thickening_subset_open hO hTO
  exact ⟨η₀, hη₀, fun x hx => (hsub hx).1, fun x hx => (hsub hx).2⟩

/-- The sup norm of `Vec d` is at most the Euclidean norm. -/
theorem norm_le_euclideanNorm_ts (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  have h := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)
  exact Real.abs_le_sqrt (by rw [sq]; exact h)

/-- **The neighbourhood `η₀` with Euclidean balls.** Under the hypotheses of
`exists_thickening_forall_lt_of_isCompact`, there is `η₀ > 0` such that every `x` with
`abs(x - p) < η₀` (Euclidean) for some `p ∈ T` lies in `W` and satisfies `θ < F x`. The
thickening of `Vec d` is in the sup metric (cubes); a Euclidean ball lies in the cube of the same
radius, so the conclusion holds for Euclidean balls. -/
theorem exists_euclidean_nhds_forall_lt_of_isCompact {T W : Set (Vec d)} {F : Vec d → ℝ}
    {θ : ℝ} (hT : IsCompact T) (hW : IsOpen W) (hTW : T ⊆ W) (hF : ContinuousOn F W)
    (hθ : ∀ p ∈ T, θ < F p) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ x p, p ∈ T → euclideanNorm (x - p) < η₀ → x ∈ W ∧ θ < F x := by
  obtain ⟨η₀, hη₀, hW', hF'⟩ := exists_thickening_forall_lt_of_isCompact hT hW hTW hF hθ
  have hmem : ∀ x p, p ∈ T → euclideanNorm (x - p) < η₀ → x ∈ thickening η₀ T :=
    fun x p hp h => mem_thickening_iff.2
      ⟨p, hp, by rw [dist_eq_norm]; exact (norm_le_euclideanNorm_ts _).trans_lt h⟩
  exact ⟨η₀, hη₀, fun x p hp h => ⟨hW' (hmem x p hp h), hF' x (hmem x p hp h)⟩⟩

/-- The contact set `S ∩ ∂B_r(c)` of a compact `S` is compact. -/
theorem isCompact_inter_sphere_ts {S : Set (Vec d)} (hS : IsCompact S) (c : Vec d) (r : ℝ) :
    IsCompact (S ∩ {p | euclideanSq (p - c) = r ^ 2}) := by
  refine hS.inter_right (isClosed_eq ?_ continuous_const)
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).mul ((continuous_apply i).sub continuous_const)

/-- **The transversal sphere (row U5).** Let `S` be compact and null, `n` a unit field,
differentiable on `S`, and `r > 0`. Then there are a centre `c ∈ B_{1/64}` and an angle `θ₀ > 0`
such that at every `p ∈ S ∩ ∂B_r(c)`, `abs(n(p) · (p - c)) ≤ (1 - 2θ₀) r`. In particular
`∂B_r(c)` is nowhere tangent to `S`. Filled gap (AKM 18109-18113): the choice of `c` avoids
the null set `Θ₊(S) ∪ Θ₋(S)` (no Sard theorem), and `θ₀` comes from compactness. -/
theorem exists_transversal_sphere {S : Set (Vec d)} {n : Vec d → Vec d} {r : ℝ} (hr : 0 < r)
    (hSc : IsCompact S) (hS0 : volume S = 0) (hn : DifferentiableOn ℝ n S)
    (hn1 : ∀ p ∈ S, euclideanSq (n p) = 1) :
    ∃ c : Vec d, euclideanNorm c < 1 / 64 ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧
      ∀ p ∈ S, euclideanSq (p - c) = r ^ 2 → |dot (n p) (p - c)| ≤ (1 - 2 * θ₀) * r := by
  obtain ⟨c, hc, hcp, hcm⟩ := exists_mem_diff_normalMap_images r hS0 hn
    (isOpen_originBall_ts (1 / 64)) ⟨0, zero_mem_originBall_ts (by norm_num)⟩
  refine ⟨c, hc, ?_⟩
  set T := S ∩ {p | euclideanSq (p - c) = r ^ 2}
  have hTc : IsCompact T := isCompact_inter_sphere_ts hSc c r
  have hdot : ContinuousOn (fun p => dot (n p) (p - c)) T := by
    have hnc : ContinuousOn n T := hn.continuousOn.mono inter_subset_left
    unfold dot
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hnc).mul
        (((continuous_apply i).sub continuous_const).continuousOn)
  have hf : ContinuousOn (fun p => 1 - |dot (n p) (p - c)| / r) T :=
    continuousOn_const.sub (hdot.abs.div_const r)
  have hpos : ∀ p ∈ T, 0 < 1 - |dot (n p) (p - c)| / r := fun p hp => by
    have h := abs_dot_lt_of_not_mem_normalMap_images hr hcp hcm hp.1 (hn1 p hp.1) hp.2
    rw [sub_pos, div_lt_one hr]
    exact h
  obtain ⟨θ₀, hθ₀, hle⟩ := exists_two_mul_le_of_isCompact hTc hf hpos
  refine ⟨θ₀, hθ₀, fun p hp hpr => ?_⟩
  have h := hle p ⟨hp, hpr⟩
  have h' : |dot (n p) (p - c)| / r ≤ 1 - 2 * θ₀ := by linarith
  calc |dot (n p) (p - c)| = |dot (n p) (p - c)| / r * r := (div_mul_cancel₀ _ hr.ne').symm
    _ ≤ (1 - 2 * θ₀) * r := mul_le_mul_of_nonneg_right h' hr.le

end QSH
