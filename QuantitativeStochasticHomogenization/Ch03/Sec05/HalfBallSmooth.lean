import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallIteration
import QuantitativeStochasticHomogenization.Ch01.Sec05.HomogenizedInterior
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity

/-!
# Lemma 3.30: the smooth representative

Armstrong–Kuusi–Mourrat, Section 3.5, Lemma 3.30 asserts bounds on the derivatives of `u`, and
its proof differentiates `u` freely in `E_R`: a weak solution of `-∇ · ā∇u = 0` (`ā` constant,
symmetric, `Id ≤ ā`) on an open set `S` has a representative smooth in `S` (filled gap: interior
regularity for constant coefficients, used without comment in the book).

* `exists_contDiffOn_of_harmonic`: Weyl's lemma on an open set, by gluing the smooth functions of
  `exists_smooth_harmonic_interior_bound` for the radii `δ = 1/(n+1)`: two of them agree where
  both agree almost everywhere with `u` on an open set, since they are continuous.
* `exists_contDiffOn_of_constant`: the case of `ā`, by the change of variables `x = M y`,
  `M Mᵀ = ā` (`HasWeakDivergence.comp_linearImage`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

private theorem exists_ball_subset_of_isOpen {S : Set (Vec d)} (hS : IsOpen S) {y : Vec d}
    (hy : y ∈ S) : ∃ ε > 0, ball y ε ⊆ S := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS y hy
  refine ⟨ε, hε, fun z hz => hεS ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_) hz
  rw [Real.norm_eq_abs]
  exact abs_apply_le_euclideanNorm (z - y) j

/-- **Weyl's lemma on open sets**: a weakly harmonic `u ∈ H¹(S)` has a representative smooth
in `S`. -/
theorem exists_contDiffOn_of_harmonic (hd : 0 < d) {S : Set (Vec d)} (hS : IsOpen S)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict S))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict S)) (hw : HasWeakGradient S u g)
    (hdiv : HasWeakDivergence S (fun x => (1 : Mat d).mulVec (g x)) (fun _ => 0)) :
    ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v S ∧ ∀ᵐ x ∂(volume.restrict S), v x = u x := by
  classical
  obtain ⟨C, -, hC⟩ := exists_smooth_harmonic_interior_bound (d := d) hd
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hex := fun n => hC S hS u g hu hg hw hdiv (δ n) (hδ n)
  choose V hVs hV using hex
  -- the good centers and the regions where `V n` is a representative
  set G : ℕ → Set (Vec d) := fun n => {y₀ | PDE.euclideanBall y₀ (4 * δ n) ⊆ S} with hGdef
  set O : ℕ → Set (Vec d) := fun n => ⋃ y₀ ∈ G n, ball y₀ (δ n) with hOdef
  have hOo : ∀ n, IsOpen (O n) := fun n =>
    isOpen_biUnion fun y₀ _ => isOpen_ball_vitali y₀ (δ n)
  have hVae : ∀ n, ∀ y₀ ∈ G n, ∀ᵐ x ∂(volume.restrict (ball y₀ (δ n))), V n x = u x := by
    intro n y₀ hy₀
    have := (hV n y₀ hy₀).1
    rwa [← ball_eq_euclideanBall y₀ (hδ n)] at this
  -- every point of `S` lies in some `O n`
  have hcover : ∀ y ∈ S, ∃ n, y ∈ O n := by
    intro y hy
    obtain ⟨ε, hε, hεS⟩ := exists_ball_subset_of_isOpen hS hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    refine ⟨n, mem_iUnion₂.2 ⟨y, ?_, ?_⟩⟩
    · show PDE.euclideanBall y (4 * δ n) ⊆ S
      rw [← ball_eq_euclideanBall y (by positivity)]
      refine fun z hz => hεS (show euclideanNorm (z - y) < ε from
        lt_of_lt_of_le (show euclideanNorm (z - y) < 4 * δ n from hz) ?_)
      simp only [hδdef]
      linarith
    · show euclideanNorm (y - y) < δ n
      simpa [euclideanNorm, euclideanSq, dot] using hδ n
  have hOS : ∀ n, O n ⊆ S := by
    intro n y hy
    obtain ⟨y₀, hy₀, hyb⟩ := mem_iUnion₂.1 hy
    have hG : PDE.euclideanBall y₀ (4 * δ n) ⊆ S := hy₀
    rw [← ball_eq_euclideanBall y₀ (by linarith [hδ n])] at hG
    exact hG (show euclideanNorm (y - y₀) < 4 * δ n from
      lt_of_lt_of_le (show euclideanNorm (y - y₀) < δ n from hyb) (by linarith [hδ n]))
  -- two representatives agree on the overlap
  have hagree : ∀ n m, ∀ y ∈ O n ∩ O m, V n y = V m y := by
    intro n m y ⟨hyn, hym⟩
    obtain ⟨y₀, hy₀, hyb₀⟩ := mem_iUnion₂.1 hyn
    obtain ⟨y₁, hy₁, hyb₁⟩ := mem_iUnion₂.1 hym
    set W := ball y₀ (δ n) ∩ ball y₁ (δ m) with hW
    have hWo : IsOpen W := (isOpen_ball_vitali _ _).inter (isOpen_ball_vitali _ _)
    have h1 := ae_restrict_of_ae_restrict_of_subset (s := W) inter_subset_left (hVae n y₀ hy₀)
    have h2 := ae_restrict_of_ae_restrict_of_subset (s := W) inter_subset_right (hVae m y₁ hy₁)
    have h12 : V n =ᵐ[volume.restrict W] V m := by
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2]
    exact Measure.eqOn_open_of_ae_eq h12 hWo (hVs n).continuous.continuousOn
      (hVs m).continuous.continuousOn ⟨hyb₀, hyb₁⟩
  -- the glued representative
  set v : Vec d → ℝ := fun y => if h : ∃ n, y ∈ O n then V (Nat.find h) y else 0 with hvdef
  have hvO : ∀ n, ∀ y ∈ O n, v y = V n y := by
    intro n y hy
    have h : ∃ n, y ∈ O n := ⟨n, hy⟩
    simp only [hvdef, h, ↓reduceDIte]
    exact hagree _ _ y ⟨Nat.find_spec h, hy⟩
  refine ⟨v, fun y hy => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hcover y hy
    have hev : V n =ᶠ[𝓝 y] v :=
      Filter.eventuallyEq_of_mem ((hOo n).mem_nhds hn) fun z hz => (hvO n z hz).symm
    exact ((hVs n).contDiffAt.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  · -- almost everywhere: countably many balls cover `S`
    have hcount : ∀ n, ∃ T ⊆ G n, T.Countable ∧ ⋃ y₀ ∈ T, ball y₀ (δ n) = O n := fun n =>
      TopologicalSpace.isOpen_biUnion_countable (G n) (fun y₀ => ball y₀ (δ n))
        fun y₀ _ => isOpen_ball_vitali y₀ (δ n)
    choose T hTG hTc hTU using hcount
    have hSsub : S ⊆ ⋃ n, ⋃ y₀ ∈ T n, ball y₀ (δ n) := by
      intro y hy
      obtain ⟨n, hn⟩ := hcover y hy
      exact mem_iUnion.2 ⟨n, by rw [hTU n]; exact hn⟩
    refine ae_restrict_of_ae_restrict_of_subset hSsub ?_
    rw [ae_restrict_iUnion_iff]
    intro n
    rw [ae_restrict_biUnion_iff _ (hTc n)]
    intro y₀ hy₀
    have hb : ball y₀ (δ n) ⊆ O n := fun z hz => mem_iUnion₂.2 ⟨y₀, hTG n hy₀, hz⟩
    filter_upwards [hVae n y₀ (hTG n hy₀),
      ae_restrict_mem (isOpen_ball_vitali y₀ (δ n)).measurableSet] with x hx hxb
    rw [hvO n x (hb hxb), hx]

/-- **The smooth representative for constant coefficients**: if `ā` is constant, symmetric
and `Id ≤ ā`, a weak solution `u ∈ H¹(U)` of `-∇ · ā∇u = 0` on an open set `U` has a
representative smooth in `U`. -/
theorem exists_contDiffOn_of_constant (hd : 0 < d) {A : Mat d} (hAt : A.transpose = A)
    (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) {U : Set (Vec d)} (hUo : IsOpen U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict U))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) (hw : HasWeakGradient U u g)
    (hdiv : HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0)) :
    ∃ v : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ ∀ᵐ x ∂(volume.restrict U), v x = u x := by
  obtain ⟨M, hdet, hMt, hMM⟩ := exists_sqrt_of_elliptic hAt hA0
  set N : Mat d := M⁻¹ with hN
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet)
  have hNM : N * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet)
  have hNdet : N.det ≠ 0 := (Matrix.isUnit_nonsing_inv_det M (isUnit_iff_ne_zero.2 hdet)).ne_zero
  have hMNw : ∀ w, M.mulVec (N.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  have hNMw : ∀ w, N.mulVec (M.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  set S : Set (Vec d) := Matrix.toLin' M ⁻¹' U with hS
  have hSo : IsOpen S := hUo.preimage (Matrix.toLin' M).continuous_of_finiteDimensional
  have himage : Matrix.toLin' M '' S = U := by
    refine Set.image_preimage_eq U fun x => ⟨N.mulVec x, ?_⟩
    rw [Matrix.toLin'_apply, hMNw]
  have hu' : MemLp (fun y => u (M.mulVec y)) 2 (volume.restrict S) :=
    MemLp.comp_matrixEllipsoid hdet (h := u) (by rw [← linearImage_eq_image, himage]; exact hu)
  have hg' : ∀ i, MemLp (fun y => (M.transpose.mulVec (g (M.mulVec y))) i) 2
      (volume.restrict S) := by
    intro i
    have h : MemLp (fun y => ∑ k, M k i * g (M.mulVec y) k) 2 (volume.restrict S) :=
      memLp_finsetSum _ fun k _ => (MemLp.comp_matrixEllipsoid hdet (h := fun x => g x k)
        (by rw [← linearImage_eq_image, himage]; exact hg k)).const_mul (M k i)
    refine h.ae_eq (Eventually.of_forall fun y => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hw' := HasWeakGradient.comp_linearImage hdet hSo (h := u) (g := g)
    (by rw [himage]; exact hw)
  have hdiv' := HasWeakDivergence.comp_linearImage hdet hSo (g := g)
    (by rw [himage]; exact fun k => (hw k).2.1)
    (by rw [himage, hMt, hMM]; exact hdiv)
  obtain ⟨v, hvs, hvae⟩ := exists_contDiffOn_of_harmonic hd hSo hu' hg' hw' hdiv'
  refine ⟨fun x => v (N.mulVec x), ?_, ?_⟩
  · refine hvs.comp (matrixCLE N hNdet).contDiff.contDiffOn fun x hx => ?_
    show M.mulVec (N.mulVec x) ∈ U
    rw [hMNw]; exact hx
  · -- transport the almost everywhere equality by `x = M y`
    set e := matrixMeasurableEquiv M hdet with he
    have hmap := map_restrict_matrixMeasurableEquiv hdet S
    have himage' : e '' S = U := by rw [← linearImage_eq_image]; exact himage
    rw [himage'] at hmap
    have hc : ENNReal.ofReal |(M.det)⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero hdet)
    have h1 : ∀ᵐ x ∂(Measure.map e (volume.restrict S)), v (N.mulVec x) = u x := by
      rw [(matrixMeasurableEquiv M hdet).measurableEmbedding.ae_map_iff]
      filter_upwards [hvae] with y hy
      rw [matrixMeasurableEquiv_apply, hNMw]
      exact hy
    rw [hmap] at h1
    exact (Measure.ae_ennreal_smul_measure_iff hc).1 h1

end QSH
