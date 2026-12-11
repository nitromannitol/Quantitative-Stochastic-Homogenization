import QuantitativeStochasticHomogenization.Ch08.Sec02.CaloricInteriorBounds
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitHigherDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowthLiouville

/-!
# (8.30) at every order on a cylinder `Q_ρ(x₀, t₀)`, for a constant matrix

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, (8.30) (AKM 19612-19619): for a constant symmetric matrix `1 ≤ A ≤ Λ`, an `A`-caloric
function has a smooth representative whose derivatives `∇ᵏ∂ₜˡ` are bounded on the half cylinder by
`C R^{-(k+2l)}` times the normalized `L¹` norm. The book cites the classical estimates
([53, Sect. 2.3.3.c]).

Here, on the backward cylinder `B_{√Λ ρ}(x₀) × (t₀ - ρ², t₀]`
(`exists_caloric_cylinder_representative_smooth`): the representative `W` of a weak solution `w`
is `C^∞` on `B_{9ρ/16}(x₀) × (t₀ - 5ρ²/16, t₀ + ρ²/16)`, equal to `w` almost everywhere on
`Q_{ρ/2}(x₀, t₀)`, and every derivative of order `m` in the
directions `eᵢ = (eᵢ, 0)`, `e_t = (0, 1)` (`spaceTimeBasis`) is bounded by
`C_m ρ^{-(d + 2 + w)} ∫ |w|`, `w` the parabolic weight of the directions (`parabolicWeight`).

The construction is the one of `exists_caloric_cylinder_representative` (Section 8.2, orders at most
two): the linear change of variables `A = M Mᵀ`, the parabolic rescaling to the unit cylinder, the
unit commutator integral `V = caloricUnitCommutatorIntegral` (equal to the solution almost
everywhere on `Q_{1/2}`), and `W = V ∘ Ψ` with `Ψ` affine. At every order the input is the unit
estimate `‖Dᵐ V‖ ≤ C_m ∫_{Q_1} |v|`
(`exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le`, row T4). Composition with the
affine map `Ψ`, whose linear part sends a spatial direction to a vector of norm at most `ρ⁻¹` and
the time direction to one of norm at most `ρ⁻²`, multiplies the bound by `ρ^{-w}`
(`abs_iteratedFDeriv_comp_affine_le`). The full norm of `Dᵐ V` is bounded, so no symmetry of the
iterated derivative is used.

Filled gap (AKM 19612-19619): the book cites (8.30) from [53, Sect. 2.3.3.c]; the proof is the
cited one (Evans, Theorems 8-9, heat equation) after the change of variables `A = M Mᵀ`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Iterated derivatives of a composition with an affine map -/

/-- The iterated derivative of `q ↦ V (L q - c)`, for `V` smooth on an open set containing
`L q - c`, is that of `V` composed with `L` in each argument. -/
theorem iteratedFDeriv_comp_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E → F} {s : Set E} (hs : IsOpen s)
    (hV : ContDiffOn ℝ ∞ V s) (L : E →L[ℝ] E) (c : E) {q : E} (hq : L q - c ∈ s) (m : ℕ) :
    iteratedFDeriv ℝ m (fun q => V (L q - c)) q =
      (iteratedFDeriv ℝ m V (L q - c)).compContinuousLinearMap fun _ => L := by
  set s' : Set E := (fun p => p - c) ⁻¹' s with hs'
  have hs'o : IsOpen s' := hs.preimage (continuous_id.sub continuous_const)
  have hV' : ContDiffOn ℝ ∞ (fun p => V (p - c)) s' :=
    hV.comp (contDiffOn_id.sub contDiffOn_const) (fun _ hp => hp)
  have hLo : IsOpen (L ⁻¹' s') := hs'o.preimage L.continuous
  have hLq : L q ∈ s' := hq
  have h1 := L.iteratedFDerivWithin_comp_right hV' hs'o.uniqueDiffOn hLo.uniqueDiffOn hLq
    (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hLo hLq,
    iteratedFDerivWithin_of_isOpen m hs'o hLq] at h1
  rw [show (fun q => V (L q - c)) = (fun p => V (p - c)) ∘ L from rfl, h1,
    iteratedFDeriv_comp_sub]

/-- **The parabolic scaling of the derivatives.** If the linear part `L` of an affine map sends
`eᵢ = (eᵢ, 0)` to a vector of norm at most `ρ⁻¹` and `e_t = (0, 1)` to one of norm at most `ρ⁻²`,
then a derivative of `q ↦ V (L q - c)` in the directions `ι` is at most `‖Dᵐ V‖ ρ^{-w(ι)}`, with
`w(ι)` the parabolic weight. -/
theorem abs_iteratedFDeriv_comp_affine_le {V : Vec d × ℝ → ℝ} {s : Set (Vec d × ℝ)}
    (hs : IsOpen s) (hV : ContDiffOn ℝ ∞ V s) (L : (Vec d × ℝ) →L[ℝ] (Vec d × ℝ))
    (c : Vec d × ℝ) {ρ : ℝ}
    (hL : ∀ o : Option (Fin d), ‖L (spaceTimeBasis o)‖ ≤ (ρ⁻¹) ^ o.elim 2 (fun _ => 1))
    {q : Vec d × ℝ} (hq : L q - c ∈ s) (m : ℕ) (ι : Fin m → Option (Fin d)) :
    |iteratedFDeriv ℝ m (fun q => V (L q - c)) q (fun l => spaceTimeBasis (ι l))| ≤
      ‖iteratedFDeriv ℝ m V (L q - c)‖ * (ρ⁻¹) ^ parabolicWeight ι := by
  rw [iteratedFDeriv_comp_affine hs hV L c hq m]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ m V (L q - c)).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold parabolicWeight
  rw [← Finset.prod_pow_eq_pow_sum]
  gcongr with l
  exact hL (ι l)

/-! ### The representative on a cylinder, at every order -/

/-- **(8.30) at every order on `Q_ρ(x₀, t₀)`.** For a constant symmetric `A` with `1 ≤ A ≤ Λ` and
a weak solution `w` of `∂ₜw - ∇·(A∇w) = 0` on `U × I ⊇ B_{√Λ ρ}(x₀) × (t₀ - ρ², t₀]`, there is `W`,
equal to `w` almost everywhere on `Q_{ρ/2}(x₀, t₀)`, `C^∞` on
`B_{9ρ/16}(x₀) × (t₀ - 5ρ²/16, t₀ + ρ²/16)`, with
`|Dᵐ W(q)(e_{ι₁}, …, e_{ι_m})| ≤ C_m ρ^{-(d + 2 + w(ι))} ∫_{B_{√Λ ρ}(x₀) × (t₀ - ρ², t₀]} |w|`
there, `w(ι)` the parabolic weight. The constants depend only on `d` and the order. -/
theorem exists_caloric_cylinder_representative_smooth (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
    ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ (U : Set (Vec d)) (I : Set ℝ), MeasurableSet U → MeasurableSet I →
    ∀ w : PDE.ParH1Function U I, PDE.IsParabolicWeakSolution (fun _ => A) U I w →
    ∀ (x₀ : Vec d) (t₀ ρ : ℝ), 0 < ρ → ball x₀ (Real.sqrt Λ * ρ) ⊆ U →
      Ioc (t₀ - ρ ^ 2) t₀ ⊆ I →
    ∃ W : Vec d × ℝ → ℝ,
      (∀ᵐ z ∂(volume.restrict (ball x₀ (ρ / 2) ×ˢ Ioc (t₀ - (ρ / 2) ^ 2) t₀)),
        W z = w.toFun z) ∧
      ContDiffOn ℝ ∞ W (ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16)) ∧
      ∀ (m : ℕ) (ι : Fin m → Option (Fin d)),
        ∀ q ∈ ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16),
          |iteratedFDeriv ℝ m W q (fun l => spaceTimeBasis (ι l))| ≤
            C m / ρ ^ (d + 2 + parabolicWeight ι) *
              ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z| := by
  choose C hC hT4 using exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le d
  refine ⟨C, hC, ?_⟩
  intro A hAs hb U I hU hI w hw x₀ t₀ ρ hρ hball hIoc
  have hD : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A.mulVec ξ) := fun ξ hξ =>
    lt_of_lt_of_le (euclideanSq_pos_of_vec_ne_zero hξ) (hb ξ).1
  obtain ⟨M, hdet, hMA'⟩ := exists_mul_transpose_eq_symmPart hD
  have hMA : M * M.transpose = A := by
    rw [hMA', hAs, ← two_smul ℝ A, smul_smul]; norm_num
  set E := matrixCLE M hdet with hE
  set c : Vec d := E.symm x₀ with hc
  have hEsymm : ∀ h : Vec d, euclideanNorm (E.symm h) ≤ euclideanNorm h := by
    intro h
    have := euclideanNorm_le_mulVec hdet hMA hb (E.symm h)
    rwa [show M.mulVec (E.symm h) = h from E.apply_symm_apply h] at this
  have hΛ0 : 0 ≤ Λ := by linarith
  -- the matrix change on `B_ρ(c) × (t₀ - ρ², t₀]` and the rescaling to the unit cylinder
  have hMV' : E '' PDE.euclideanBall c ρ ⊆ ball x₀ (Real.sqrt Λ * ρ) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : euclideanNorm (y - c) < ρ :=
      (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hρ).1 hy
    show euclideanNorm (E y - x₀) < Real.sqrt Λ * ρ
    have he : E y - x₀ = M.mulVec (y - c) := by
      rw [Matrix.mulVec_sub, show M.mulVec c = x₀ from E.apply_symm_apply x₀]; rfl
    rw [he]
    calc _ ≤ Real.sqrt Λ * euclideanNorm (y - c) :=
          euclideanNorm_mulVec_le_sqrt hΛ0 hMA hb _
      _ < _ := mul_lt_mul_of_pos_left hy' (Real.sqrt_pos.2 (by linarith))
  have hMV : E '' PDE.euclideanBall c ρ ⊆ U := hMV'.trans hball
  set v₁ := matrixParH1 M hdet hU hMV hIoc w with hv₁def
  have hv₁ := isParabolicWeakSolution_matrixParH1 M A hdet hMA hU hI hMV hIoc w hw
  set v₂ := PDE.Parabolic.Rescale.rescaleParH1 c hρ t₀ subset_rfl v₁ with hv₂def
  have hv₂ : PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d))
      (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v₂ :=
    PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale (fun _ => (1 : Mat d)) c hρ t₀
      measurableSet_Ioc subset_rfl v₁ hv₁
  have hB1 : PDE.euclideanBall (0 : Vec d) 1 = ball (0 : Vec d) 1 := by
    ext x; exact PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos
  obtain ⟨v₃, hv₃fun, hv₃⟩ : ∃ v₃ : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0),
      v₃.toFun = v₂.toFun ∧ PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d))
        (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v₃ := by
    rw [← hB1]; exact ⟨v₂, rfl, hv₂⟩
  have hv₂fun : ∀ z : Vec d × ℝ, v₂.toFun z = w.toFun (E (c + ρ • z.1), t₀ + ρ ^ 2 * z.2) :=
    fun z => rfl
  have hint3 : IntegrableOn v₃.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) v₃
    rwa [inter_eq_left.mpr (Ioc_subset_Icc_self : Ioc (-1 : ℝ) 0 ⊆ Icc (-1) 0)] at h
  set V := caloricUnitCommutatorIntegral v₃.toFun with hVdef
  -- the `L¹` norm on the unit cylinder
  set Jw := ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z| with hJw
  have hIv : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |v₃.toFun z| ≤ Jw / ρ ^ (d + 2) := by
    have h1 : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |v₃.toFun z| =
        (ρ ^ (d + 2))⁻¹ * ∫ y in PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |v₁.toFun y| := by
      rw [hv₃fun, ← hB1]
      have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul
        (PDE.Parabolic.Rescale.cylMap_measurableEmbedding c hρ t₀)
        (PDE.Parabolic.Rescale.map_restrict_unitCylinder c hρ t₀) (fun y => |v₁.toFun y|)
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hρ.le _)), smul_eq_mul] at this
      exact this
    have h2 : ∫ y in PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |v₁.toFun y| ≤ Jw := by
      have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul
        (matrixCylCLE_measurableEmbedding M hdet)
        (map_restrict_matrixCylCLE M hdet (PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀))
        (fun y => |w.toFun y|)
      rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at this
      change ∫ y in PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀,
        |w.toFun (matrixCylCLE M hdet y)| ≤ Jw
      rw [this]
      have hsub : matrixCylCLE M hdet '' (PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) ⊆
          ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀ := by
        rw [matrixCylCLE_image_prod]; exact prod_mono hMV' subset_rfl
      have hfin : volume (ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
        exact ENNReal.mul_ne_top (volume_ball_lt_top x₀ _).ne ENNReal.ofReal_ne_top
      have hwint : IntegrableOn w.toFun (ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀) := by
        have : Fact (volume (ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀) < ⊤) :=
          ⟨lt_top_iff_ne_top.2 hfin⟩
        exact (w.memL2.mono_measure (Measure.restrict_mono (prod_mono hball hIoc)
          le_rfl)).integrable one_le_two
      have hmono := setIntegral_mono_set hwint.abs (ae_of_all _ fun z => abs_nonneg (w.toFun z))
        (ae_of_all _ hsub)
      have hdet1 := one_le_abs_det_of_mul_transpose hdet hMA hb
      have hinv : |(M.det)⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hdet1
      have hnn : 0 ≤ ∫ y in matrixCylCLE M hdet '' (PDE.euclideanBall c ρ ×ˢ
          Ioc (t₀ - ρ ^ 2) t₀), |w.toFun y| := integral_nonneg fun _ => abs_nonneg _
      calc _ ≤ 1 * ∫ y in matrixCylCLE M hdet '' (PDE.euclideanBall c ρ ×ˢ
              Ioc (t₀ - ρ ^ 2) t₀), |w.toFun y| := mul_le_mul_of_nonneg_right hinv hnn
        _ ≤ Jw := by rw [one_mul]; exact hmono
    rw [h1, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hρ.le _))
  -- the inverse chart `Ψ q = Linv q - Linv (x₀, t₀)`
  set Linv : (Vec d × ℝ) →L[ℝ] (Vec d × ℝ) :=
    (ρ⁻¹ • (E.symm : Vec d →L[ℝ] Vec d)).prodMap ((ρ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    with hLinvdef
  have hLinv : ∀ h : Vec d × ℝ, Linv h = (ρ⁻¹ • E.symm h.1, (ρ ^ 2)⁻¹ * h.2) := fun h => rfl
  set Ψ : Vec d × ℝ → Vec d × ℝ := fun q => Linv q - Linv (x₀, t₀) with hΨdef
  have hΨ : ∀ q : Vec d × ℝ, Ψ q = (ρ⁻¹ • E.symm (q.1 - x₀), (ρ ^ 2)⁻¹ * (q.2 - t₀)) := by
    intro q
    show Linv q - Linv (x₀, t₀) = _
    rw [← map_sub]
    exact hLinv _
  have hΦΨ : ∀ q : Vec d × ℝ, (E (c + ρ • (Ψ q).1), t₀ + ρ ^ 2 * (Ψ q).2) = q := by
    intro q
    rw [hΨ q]
    refine Prod.ext ?_ ?_
    · show E (E.symm x₀ + ρ • ρ⁻¹ • E.symm (q.1 - x₀)) = q.1
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← map_add, add_sub_cancel,
        E.apply_symm_apply]
    · show t₀ + ρ ^ 2 * ((ρ ^ 2)⁻¹ * (q.2 - t₀)) = q.2
      field_simp
      ring
  have hΨcd : ContDiff ℝ ∞ Ψ := Linv.contDiff.sub contDiff_const
  have hΨspace : ∀ q : Vec d × ℝ, ∀ s : ℝ, euclideanNorm (q.1 - x₀) < s * ρ →
      (Ψ q).1 ∈ ball (0 : Vec d) s := by
    intro q s hq
    rw [hΨ q]
    show euclideanNorm (ρ⁻¹ • E.symm (q.1 - x₀) - 0) < s
    rw [sub_zero, euclideanNorm_smul_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]
    linarith [hEsymm (q.1 - x₀)]
  have hΨtime : ∀ q : Vec d × ℝ, (Ψ q).2 = (q.2 - t₀) / ρ ^ 2 := by
    intro q; rw [hΨ q]; ring
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  set O := ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16) with hOdef
  have hΨO : ∀ q ∈ O, Ψ q ∈ caloricUnitCutoffNeighborhood d := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · exact hΨspace q (9 / 16) (by
        have h : euclideanNorm (q.1 - x₀) < 9 / 16 * ρ := hq.1
        linarith)
    · rw [hΨtime, lt_div_iff₀ hρ2]; linarith [hq.2.1]
    · rw [hΨtime, div_lt_iff₀ hρ2]; linarith [hq.2.2]
  -- the linear part of `Ψ` on the space-time directions
  set y : Fin d → Vec d := fun i => ρ⁻¹ • E.symm (PDE.basisVec i) with hydef
  have hLe : ∀ i : Fin d, Linv (PDE.basisVec i, 0) = (y i, 0) := fun i => by
    rw [hLinv]; simp [hydef]
  have hy : ∀ i k : Fin d, |y i k| ≤ ρ⁻¹ := by
    intro i k
    have h1 : |y i k| ≤ ‖y i‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y i) k
    refine h1.trans ((norm_le_euclideanNorm _).trans ?_)
    rw [hydef]; dsimp only
    rw [euclideanNorm_smul_abs, abs_inv, abs_of_pos hρ]
    calc ρ⁻¹ * euclideanNorm (E.symm (PDE.basisVec i)) ≤ ρ⁻¹ * 1 := by
          gcongr; exact (hEsymm _).trans (euclideanNorm_basisVec i).le
      _ = ρ⁻¹ := mul_one _
  have hyn : ∀ i, ‖((y i, 0) : Vec d × ℝ)‖ ≤ ρ⁻¹ := fun i =>
    norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (inv_nonneg.2 hρ.le)).2 fun k => by
      rw [Real.norm_eq_abs]; exact hy i k, by simpa using inv_nonneg.2 hρ.le⟩
  have hLt : ‖Linv ((0 : Vec d), (1 : ℝ))‖ ≤ (ρ ^ 2)⁻¹ := by
    rw [hLinv]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · simp only [map_zero, smul_zero, norm_zero]; positivity
    · rw [mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ2)]
  have hLb : ∀ o : Option (Fin d),
      ‖Linv (spaceTimeBasis o)‖ ≤ (ρ⁻¹) ^ o.elim 2 (fun _ => 1) := by
    rintro (_ | i)
    · show ‖Linv ((0 : Vec d), (1 : ℝ))‖ ≤ (ρ⁻¹) ^ 2
      rw [inv_pow]; exact hLt
    · show ‖Linv (PDE.basisVec i, 0)‖ ≤ (ρ⁻¹) ^ 1
      rw [pow_one, hLe]; exact hyn i
  -- almost everywhere identification
  have hrep := ae_eq_caloricUnitCommutatorIntegral_cylinder v₃ hv₃
  have hT : MeasurableSet (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0) :=
    (measurableSet_ball' 0 _).prod measurableSet_Ioc
  have hnull : volume {p : Vec d × ℝ | p ∈ ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0 ∧
      v₃.toFun p ≠ V p} = 0 := by
    have h := (ae_restrict_iff' hT).1 hrep
    rw [ae_iff] at h
    simpa only [not_imp] using h
  have hΦdiff : Differentiable ℝ (fun z : Vec d × ℝ => (E (c + ρ • z.1), t₀ + ρ ^ 2 * z.2)) :=
    ((E : Vec d →L[ℝ] Vec d).differentiable.comp
      ((differentiable_const c).add (differentiable_fst.const_smul ρ))).prodMk
      ((differentiable_const t₀).add (differentiable_snd.const_mul _))
  have : (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have himg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hΦdiff.differentiableOn hnull
  refine ⟨fun q => V (Ψ q), ?_, ?_, ?_⟩
  · have hS₁ : MeasurableSet (ball x₀ (ρ / 2) ×ˢ Ioc (t₀ - (ρ / 2) ^ 2) t₀) :=
      (measurableSet_ball' x₀ _).prod measurableSet_Ioc
    refine (ae_restrict_iff' hS₁).2 (ae_iff.2 (measure_mono_null ?_ himg))
    intro q hq
    simp only [mem_ofPred_eq, not_imp] at hq
    obtain ⟨hqS, hqne⟩ := hq
    refine ⟨Ψ q, ⟨⟨hΨspace q (1 / 2) ?_, ?_, ?_⟩, ?_⟩, hΦΨ q⟩
    · have h : euclideanNorm (q.1 - x₀) < ρ / 2 := hqS.1
      linarith
    · rw [hΨtime, lt_div_iff₀ hρ2]; linarith [hqS.2.1]
    · rw [hΨtime]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hqS.2.2]) hρ2.le
    · intro heq
      apply hqne
      show V (Ψ q) = w.toFun q
      rw [← heq, hv₃fun, hv₂fun, hΦΨ q]
  · exact (contDiffOn_infty_caloricUnitCommutatorIntegral hint3).comp hΨcd.contDiffOn
      (fun q hq => hΨO q hq)
  · intro m ι q hq
    have hΨq := hΨO q hq
    have h1 := abs_iteratedFDeriv_comp_affine_le (isOpen_caloricUnitCutoffNeighborhood d)
      (contDiffOn_infty_caloricUnitCommutatorIntegral hint3) Linv (Linv (x₀, t₀)) hLb hΨq m ι
    have h2 := hT4 m v₃.toFun hint3 (Ψ q) hΨq
    calc _ ≤ ‖iteratedFDeriv ℝ m V (Ψ q)‖ * (ρ⁻¹) ^ parabolicWeight ι := h1
      _ ≤ (C m * (Jw / ρ ^ (d + 2))) * (ρ⁻¹) ^ parabolicWeight ι :=
          mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left hIv (hC m).le))
            (by positivity)
      _ = C m / ρ ^ (d + 2 + parabolicWeight ι) * Jw := by
          simp only [div_eq_mul_inv, pow_add, mul_inv, inv_pow]
          ring

end QSH
