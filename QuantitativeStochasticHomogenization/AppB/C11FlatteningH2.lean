import QuantitativeStochasticHomogenization.AppB.C11FlatteningH01
import QuantitativeStochasticHomogenization.AppB.LipschitzProduct
import QuantitativeStochasticHomogenization.AppB.W2p

/-!
# Flattening a `C^{1,1}` chart: transport of `W^{2,2}`

Armstrong–Kuusi–Mourrat, Appendix B (the boundary regularity of Proposition B.18 and the extension
of Proposition B.14 on `C^{1,1}` domains: flatten the boundary by `Φ(x) = Qx - γ((Qx)')e_i`, work
in the half space, and come back by `Ψ = Φ⁻¹`).

* `IsW2p.comp_of_jacobian`: if `F` maps `O` onto `V` preserving the measure, transports weak
  gradients with the matrix `J` (`∇(w ∘ F) = Jᵀ (∇w ∘ F)`), and the entries of `J` are bounded by
  `K` and `L'`-Lipschitz on `O`, then `u ∈ W^{2,p}(V)` gives `u ∘ F ∈ W^{2,p}(O)` with
  `‖u ∘ F‖ ≤ (1 + dK + d²K² + d²L') ‖u‖`. The second derivatives come from the product rule with
  the Lipschitz entries of `J`.
* `IsW2p.comp_chartUnflatten`: `u ∈ W^{2,2}(V)` gives `u ∘ Ψ ∈ W^{2,2}(Φ(V))`.
* `HasWeakGradient.comp_chartFlatten`, `IsW2p.comp_chartFlatten`: `w ∈ W^{2,2}(O)` on the flat side
  gives `w ∘ Φ ∈ W^{2,2}(Φ⁻¹(O))`.
* `abs_shearSlope_le_of_norm_fderiv_le`, `lipschitzOnWith_shearSlope`: the hypotheses on the slopes
  `∂_k γ` from the bounds `‖∇γ‖ ≤ M` and `∇γ` `L`-Lipschitz on `W`.
-/

open MeasureTheory Set Filter Metric
open scoped Matrix NNReal ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Entries of products of matrices -/

private theorem abs_mul_apply_le {X Y : Mat d} {Kx Ky : ℝ} (hX : ∀ a b, |X a b| ≤ Kx)
    (hY : ∀ a b, |Y a b| ≤ Ky) (a b : Fin d) : |(X * Y) a b| ≤ d * (Kx * Ky) := by
  rw [Matrix.mul_apply]
  calc |∑ c, X a c * Y c b| ≤ ∑ c, |X a c * Y c b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin d, Kx * Ky := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]
        exact mul_le_mul (hX a c) (hY c b) (abs_nonneg _) ((abs_nonneg _).trans (hX a c))
    _ = d * (Kx * Ky) := by simp

private theorem abs_mul_apply_sub_left_le {X Y Y' : Mat d} {Kx δ : ℝ}
    (hX : ∀ a b, |X a b| ≤ Kx) (hY : ∀ a b, |Y a b - Y' a b| ≤ δ) (a b : Fin d) :
    |(X * Y) a b - (X * Y') a b| ≤ d * (Kx * δ) := by
  have e : (X * Y) a b - (X * Y') a b = (X * (Y - Y')) a b := by
    rw [Matrix.mul_sub, Matrix.sub_apply]
  rw [e]
  exact abs_mul_apply_le hX (fun a b => by rw [Matrix.sub_apply]; exact hY a b) a b

private theorem abs_mul_apply_sub_right_le {X X' Y : Mat d} {δ Ky : ℝ}
    (hX : ∀ a b, |X a b - X' a b| ≤ δ) (hY : ∀ a b, |Y a b| ≤ Ky) (a b : Fin d) :
    |(X * Y) a b - (X' * Y) a b| ≤ d * (δ * Ky) := by
  have e : (X * Y) a b - (X' * Y) a b = ((X - X') * Y) a b := by
    rw [Matrix.sub_mul, Matrix.sub_apply]
  rw [e]
  exact abs_mul_apply_le (fun a b => by rw [Matrix.sub_apply]; exact hX a b) hY a b

private theorem abs_one_apply_le (a b : Fin d) : |(1 : Mat d) a b| ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-! ## The shear Jacobian -/

private theorem abs_shearMatrix_apply_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {y : Vec d} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k, |shearSlope i γ k (coordsExcept i y)| ≤ M)
    (a b : Fin d) : |shearMatrix i γ y a b| ≤ 1 + M := by
  rw [shearMatrix_apply]
  refine (abs_add_le _ _).trans (add_le_add (abs_one_apply_le a b) ?_)
  split_ifs
  · exact hM b
  · simpa using hM0

private theorem abs_shearMatrix_apply_sub_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {y z : Vec d} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k, |shearSlope i γ k (coordsExcept i y) - shearSlope i γ k (coordsExcept i z)| ≤ δ)
    (a b : Fin d) : |shearMatrix i γ y a b - shearMatrix i γ z a b| ≤ δ := by
  rw [shearMatrix_apply, shearMatrix_apply]
  split_ifs
  · rw [add_sub_add_left_eq_sub]
    exact h b
  · simpa using hδ

private theorem dist_coordsExcept_le (i : Fin d) (y z : Vec d) :
    dist (coordsExcept i y) (coordsExcept i z) ≤ ‖y - z‖ := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (y - z) j.1

private theorem norm_coordsExcept_single_le (i k : Fin d) :
    ‖coordsExcept i (Pi.single k (1 : ℝ))‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [coordsExcept, Pi.single_apply]
    split_ifs <;> simp

private theorem norm_mulVec_le {Q : Mat d} (hQ : ∀ a b, |Q a b| ≤ 1) (v : Vec d) :
    ‖Q *ᵥ v‖ ≤ d * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => by
    rw [Real.norm_eq_abs]
    calc |(Q *ᵥ v) a| = |∑ b, Q a b * v b| := rfl
      _ ≤ ∑ b, |Q a b * v b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin d, ‖v‖ := Finset.sum_le_sum fun b _ => by
          rw [abs_mul, ← one_mul ‖v‖]
          exact mul_le_mul (hQ a b) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v b)
            (abs_nonneg _) zero_le_one
      _ = d * ‖v‖ := by simp

/-- **The slopes are bounded by `‖∇γ‖`**: `‖fderiv ℝ γ q‖ ≤ M` on `W` gives `|∂_k γ| ≤ M` on `W`. -/
theorem abs_shearSlope_le_of_norm_fderiv_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} {M : ℝ} (h : ∀ q ∈ W, ‖fderiv ℝ γ q‖ ≤ M) (k : Fin d) :
    ∀ p ∈ W, |shearSlope i γ k p| ≤ M := fun p hp => by
  have h1 := (fderiv ℝ γ p).le_opNorm (coordsExcept i (Pi.single k 1))
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_coordsExcept_single_le i k)).trans
    (h p hp))

/-- **The slopes are Lipschitz** when `∇γ` is: `LipschitzOnWith L (fderiv ℝ γ) W` gives
`LipschitzOnWith L (∂_k γ) W`. -/
theorem lipschitzOnWith_shearSlope {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} {L : ℝ≥0} (h : LipschitzOnWith L (fderiv ℝ γ) W)
    (k : Fin d) : LipschitzOnWith L (shearSlope i γ k) W :=
  LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
    have h1 := (fderiv ℝ γ p - fderiv ℝ γ q).le_opNorm (coordsExcept i (Pi.single k 1))
    rw [← dist_eq_norm] at h1
    refine le_trans (le_of_eq ?_) (h1.trans ?_)
    · rw [dist_eq_norm]
      rfl
    exact ((mul_le_of_le_one_right dist_nonneg (norm_coordsExcept_single_le i k)).trans
      (h.dist_le_mul p hp q hq))

private theorem abs_shearSlope_sub_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} {k : Fin d} {L : ℝ≥0}
    (hL : LipschitzOnWith L (shearSlope i γ k) W) {y z : Vec d} (hy : coordsExcept i y ∈ W)
    (hz : coordsExcept i z ∈ W) :
    |shearSlope i γ k (coordsExcept i y) - shearSlope i γ k (coordsExcept i z)| ≤ L * ‖y - z‖ := by
  rw [← Real.dist_eq]
  exact (hL.dist_le_mul _ hy _ hz).trans
    (mul_le_mul_of_nonneg_left (dist_coordsExcept_le i y z) L.coe_nonneg)

/-! ## `W^{2,p}` under a map with a Lipschitz Jacobian -/

private theorem memLp_mul_and_eLpNorm_le {O : Set (Vec d)} (hO : MeasurableSet O) {p : ℝ≥0∞}
    {c f : Vec d → ℝ} (hf : MemLp f p (volume.restrict O))
    (hc : AEStronglyMeasurable c (volume.restrict O)) {K : ℝ} (hK : ∀ y ∈ O, |c y| ≤ K) :
    MemLp (fun y => c y * f y) p (volume.restrict O) ∧
      eLpNorm (fun y => c y * f y) p (volume.restrict O) ≤
        ENNReal.ofReal K * eLpNorm f p (volume.restrict O) := by
  have hb : ∀ᵐ y ∂(volume.restrict O), ‖c y * f y‖ ≤ K * ‖f y‖ :=
    ae_restrict_of_forall_mem hO fun y hy => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK y hy) (norm_nonneg _)
  exact ⟨hf.of_le_mul (hc.mul hf.aestronglyMeasurable) hb,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hc.mul hf.aestronglyMeasurable) hb p⟩

private theorem eLpNorm_fun_sum_le {μ : Measure (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : Type*}
    (s : Finset ι) (f : ι → Vec d → ℝ) :
    eLpNorm (fun y => ∑ i ∈ s, f i y) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have e : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    ext y
    simp [Finset.sum_apply]
  rw [e]
  exact eLpNorm_sum_le hp

private theorem isW1p_finsetSum {U : Set (Vec d)} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι)
    {f : ι → Vec d → ℝ} {g : ι → Vec d → Vec d} (h : ∀ i ∈ s, IsW1p U p (f i) (g i)) :
    IsW1p U p (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨MemLp.zero, MemLp.zero, fun j => ⟨?_, ?_, fun φ _ => by simp⟩⟩ <;>
      exact locallyIntegrableOn_zero
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private theorem w2pNorm_bound_aux (n : ℕ) (a b A : ℝ≥0∞) (B : Fin n → ℝ≥0∞)
    (C : Fin n → Fin n → ℝ≥0∞) :
    A + ∑ _k : Fin n, ∑ m, a * B m +
        ∑ _k : Fin n, ∑ _j : Fin n, ∑ m, (a * (∑ l, a * C m l) + b * B m) ≤
      (1 + n * a + n ^ 2 * a ^ 2 + n ^ 2 * b) * (A + ∑ m, B m + ∑ m, ∑ l, C m l) := by
  set SB := ∑ m, B m
  set SC := ∑ m, ∑ l, C m l
  calc A + ∑ _k : Fin n, ∑ m, a * B m +
        ∑ _k : Fin n, ∑ _j : Fin n, ∑ m, (a * (∑ l, a * C m l) + b * B m) =
        A + n * a * SB + n ^ 2 * b * SB + n ^ 2 * a ^ 2 * SC := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, SB, SC]
        ring
    _ ≤ (A + n * a * SB + n ^ 2 * b * SB + n ^ 2 * a ^ 2 * SC) +
        (SB + SC + n * a * A + n * a * SC + n ^ 2 * a ^ 2 * A + n ^ 2 * a ^ 2 * SB +
          n ^ 2 * b * A + n ^ 2 * b * SC) := le_self_add
    _ = (1 + n * a + n ^ 2 * a ^ 2 + n ^ 2 * b) * (A + SB + SC) := by ring

/-- **`W^{2,p}` under a map with a bounded Lipschitz Jacobian.** Let `F` map `O` (open) onto `V`
preserving the measure, and transport weak gradients with the matrix field `J`:
`∇(w ∘ F) = Jᵀ (∇w ∘ F)` in `O` whenever `∇w = g` in `V`. If the entries of `J` are bounded by `K`
and `L'`-Lipschitz on `O`, then `u ∈ W^{2,p}(V)` (`p ≥ 1`) gives `u ∘ F ∈ W^{2,p}(O)`, with
`‖u ∘ F‖_{W^{2,p}(O)} ≤ (1 + dK + d²K² + d²L') ‖u‖_{W^{2,p}(V)}`. -/
theorem IsW2p.comp_of_jacobian {p : ℝ≥0∞} (hp : 1 ≤ p) {O V : Set (Vec d)} (hO : IsOpen O)
    {F : Vec d → Vec d} {J : Vec d → Mat d}
    (hmap : Measure.map F (volume.restrict O) = volume.restrict V)
    (hF : AEMeasurable F (volume.restrict O))
    (htr : ∀ {w : Vec d → ℝ} {g : Vec d → Vec d}, HasWeakGradient V w g →
      HasWeakGradient O (fun y => w (F y)) (fun y => (J y)ᵀ *ᵥ g (F y)))
    {K L' : ℝ} (hK : 0 ≤ K) (hL' : 0 ≤ L') (hJ : ∀ y ∈ O, ∀ a b, |J y a b| ≤ K)
    (hJL : ∀ y ∈ O, ∀ z ∈ O, ∀ a b, |J y a b - J z a b| ≤ L' * ‖y - z‖)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p V p u Du D2u) :
    ∃ D2v : Fin d → Vec d → Vec d,
      IsW2p O p (fun y => u (F y)) (fun y => (J y)ᵀ *ᵥ Du (F y)) D2v ∧
      w2pNorm O p (fun y => u (F y)) (fun y => (J y)ᵀ *ᵥ Du (F y)) D2v ≤
        ENNReal.ofReal (1 + d * K + d ^ 2 * K ^ 2 + d ^ 2 * L') * w2pNorm V p u Du D2u := by
  obtain ⟨⟨hu0, -, hgu⟩, hD2⟩ := hu
  have hOm : MeasurableSet O := hO.measurableSet
  have hcomp : ∀ {f : Vec d → ℝ}, MemLp f p (volume.restrict V) →
      MemLp (fun y => f (F y)) p (volume.restrict O) := fun {f} h => by
    rw [← hmap] at h
    exact h.comp_of_map hF
  have hnorm : ∀ {f : Vec d → ℝ}, MemLp f p (volume.restrict V) →
      eLpNorm (fun y => f (F y)) p (volume.restrict O) = eLpNorm f p (volume.restrict V) :=
    fun {f} h => by
      rw [← hmap] at h ⊢
      exact (eLpNorm_map_measure h.aestronglyMeasurable hF).symm
  -- the entries of `J`: measurable, Lipschitz, with bounded weak gradients
  have hJlip : ∀ a b, LipschitzOnWith (Real.toNNReal L') (fun y => J y a b) O := fun a b =>
    LipschitzOnWith.of_dist_le' fun y hy z hz => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hJL y hy z hz a b
  have hJm : ∀ a b, AEStronglyMeasurable (fun y => J y a b) (volume.restrict O) := fun a b =>
    (hJlip a b).continuousOn.aestronglyMeasurable hOm
  choose DJ hDJ hDJm hDJb using fun a b => LipschitzOnWith.exists_hasWeakGradient hO (hJlip a b)
  have hDJb' : ∀ a b y j, |DJ a b y j| ≤ L' := fun a b y j => by
    have := hDJb a b y j
    rwa [Real.coe_toNNReal _ hL'] at this
  have hDJjm : ∀ a b j, AEStronglyMeasurable (fun y => DJ a b y j) (volume.restrict O) :=
    fun a b j => ((measurable_pi_apply j).comp (hDJm a b)).aestronglyMeasurable
  -- the derivatives of `u` composed with `F`
  have hDuF : ∀ m, MemLp (fun y => Du (F y) m) p (volume.restrict O) := fun m =>
    hcomp (hD2 m).1
  have hDuFn : ∀ m, eLpNorm (fun y => Du (F y) m) p (volume.restrict O) =
      eLpNorm (fun x => Du x m) p (volume.restrict V) := fun m => hnorm (hD2 m).1
  have hX : ∀ m l, MemLp (fun y => D2u m (F y) l) p (volume.restrict O) := fun m l =>
    hcomp ((hD2 m).2.1.eval l)
  have hXn : ∀ m l, eLpNorm (fun y => D2u m (F y) l) p (volume.restrict O) =
      eLpNorm (fun x => D2u m x l) p (volume.restrict V) := fun m l =>
    hnorm ((hD2 m).2.1.eval l)
  -- first derivatives `∂_k (u ∘ F) = ∑_m J_{mk} (∂_m u ∘ F)`
  have hT : ∀ m k, MemLp (fun y => J y m k * Du (F y) m) p (volume.restrict O) ∧
      eLpNorm (fun y => J y m k * Du (F y) m) p (volume.restrict O) ≤
        ENNReal.ofReal K * eLpNorm (fun x => Du x m) p (volume.restrict V) := fun m k => by
    obtain ⟨h1, h2⟩ := memLp_mul_and_eLpNorm_le hOm (hDuF m) (hJm m k) fun y hy => hJ y hy m k
    exact ⟨h1, h2.trans_eq (by rw [hDuFn m])⟩
  have hvk : ∀ k, (fun y => ((J y)ᵀ *ᵥ Du (F y)) k) = fun y => ∑ m, J y m k * Du (F y) m :=
    fun k => funext fun y => by simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  -- second derivatives
  have hP : ∀ m j, MemLp (fun y => ∑ l, J y l j * D2u m (F y) l) p (volume.restrict O) ∧
      eLpNorm (fun y => ∑ l, J y l j * D2u m (F y) l) p (volume.restrict O) ≤
        ∑ l, ENNReal.ofReal K * eLpNorm (fun x => D2u m x l) p (volume.restrict V) :=
    fun m j => by
      have h := fun l => memLp_mul_and_eLpNorm_le hOm (hX m l) (hJm l j) fun y hy => hJ y hy l j
      exact ⟨memLp_finsetSum _ fun l _ => (h l).1, (eLpNorm_fun_sum_le hp _ _).trans
        (Finset.sum_le_sum fun l _ => (h l).2.trans_eq (by rw [hXn m l]))⟩
  have hG : ∀ m k j, MemLp (fun y => J y m k * (∑ l, J y l j * D2u m (F y) l) +
        DJ m k y j * Du (F y) m) p (volume.restrict O) ∧
      eLpNorm (fun y => J y m k * (∑ l, J y l j * D2u m (F y) l) + DJ m k y j * Du (F y) m) p
          (volume.restrict O) ≤
        ENNReal.ofReal K * (∑ l, ENNReal.ofReal K * eLpNorm (fun x => D2u m x l) p
          (volume.restrict V)) + ENNReal.ofReal L' * eLpNorm (fun x => Du x m) p
            (volume.restrict V) := fun m k j => by
    obtain ⟨h1, h2⟩ := memLp_mul_and_eLpNorm_le hOm (hP m j).1 (hJm m k) fun y hy => hJ y hy m k
    obtain ⟨h3, h4⟩ := memLp_mul_and_eLpNorm_le hOm (hDuF m) (hDJjm m k j)
      fun y _ => hDJb' m k y j
    refine ⟨h1.add h3, (eLpNorm_add_le (μ := volume.restrict O)
      (f := fun y => J y m k * (∑ l, J y l j * D2u m (F y) l))
      (g := fun y => DJ m k y j * Du (F y) m) hp).trans
      (add_le_add (h2.trans (mul_le_mul_of_nonneg_left (hP m j).2 (by positivity)))
        (h4.trans_eq ?_))⟩
    rw [hDuFn m]
  have hGT : ∀ m k, HasWeakGradient O (fun y => J y m k * Du (F y) m)
      (fun y => J y m k • ((J y)ᵀ *ᵥ D2u m (F y)) + Du (F y) m • DJ m k y) := fun m k =>
    (htr (hD2 m).2.2).mul_of_lipschitzOnWith hO (hJlip m k) (hDJ m k)
  have hGTj : ∀ m k j,
      (fun y => (J y m k • ((J y)ᵀ *ᵥ D2u m (F y)) + Du (F y) m • DJ m k y) j) =
        fun y => J y m k * (∑ l, J y l j * D2u m (F y) l) + DJ m k y j * Du (F y) m :=
    fun m k j => funext fun y => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      ring
  have hTw : ∀ m k, IsW1p O p (fun y => J y m k * Du (F y) m)
      (fun y => J y m k • ((J y)ᵀ *ᵥ D2u m (F y)) + Du (F y) m • DJ m k y) := fun m k => by
    refine ⟨(hT m k).1, memLp_pi_iff.2 fun j => ?_, hGT m k⟩
    have h := (hG m k j).1
    rw [← hGTj m k j] at h
    exact h
  refine ⟨fun k y => ∑ m, (J y m k • ((J y)ᵀ *ᵥ D2u m (F y)) + Du (F y) m • DJ m k y),
    ⟨⟨hcomp hu0, memLp_pi_iff.2 fun k => ?_, htr hgu⟩, fun k => ?_⟩, ?_⟩
  · have h := memLp_finsetSum Finset.univ fun m _ => (hT m k).1
    rw [← hvk k] at h
    exact h
  · have h := isW1p_finsetSum Finset.univ fun m _ => hTw m k
    rw [← hvk k] at h
    exact h
  -- the norm
  have hv : ∀ k, eLpNorm (fun y => ((J y)ᵀ *ᵥ Du (F y)) k) p (volume.restrict O) ≤
      ∑ m, ENNReal.ofReal K * eLpNorm (fun x => Du x m) p (volume.restrict V) := fun k => by
    rw [hvk k]
    exact (eLpNorm_fun_sum_le hp _ _).trans (Finset.sum_le_sum fun m _ => (hT m k).2)
  have hw : ∀ k j, eLpNorm (fun y => (∑ m, (J y m k • ((J y)ᵀ *ᵥ D2u m (F y)) +
        Du (F y) m • DJ m k y)) j) p (volume.restrict O) ≤
      ∑ m, (ENNReal.ofReal K * (∑ l, ENNReal.ofReal K * eLpNorm (fun x => D2u m x l) p
        (volume.restrict V)) + ENNReal.ofReal L' * eLpNorm (fun x => Du x m) p
          (volume.restrict V)) := fun k j => by
    have e : (fun y => (∑ m, (J y m k • ((J y)ᵀ *ᵥ D2u m (F y)) + Du (F y) m • DJ m k y)) j) =
        fun y => ∑ m, (J y m k * (∑ l, J y l j * D2u m (F y) l) + DJ m k y j * Du (F y) m) :=
      funext fun y => by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun m _ => congrFun (hGTj m k j) y
    rw [e]
    exact (eLpNorm_fun_sum_le hp _ _).trans (Finset.sum_le_sum fun m _ => (hG m k j).2)
  have h1 : 0 ≤ (d : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
  have h2 : 0 ≤ (d : ℝ) ^ 2 * K ^ 2 := by positivity
  have h3 : 0 ≤ (d : ℝ) ^ 2 * L' := mul_nonneg (by positivity) hL'
  have hC : ENNReal.ofReal (1 + d * K + d ^ 2 * K ^ 2 + d ^ 2 * L') =
      1 + d * ENNReal.ofReal K + d ^ 2 * ENNReal.ofReal K ^ 2 + d ^ 2 * ENNReal.ofReal L' := by
    rw [ENNReal.ofReal_add (by linarith) h3, ENNReal.ofReal_add (by linarith) h2,
      ENNReal.ofReal_add zero_le_one h1, ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow hK, ENNReal.ofReal_natCast]
  rw [hC]
  simp only [w2pNorm]
  calc _ ≤ eLpNorm u p (volume.restrict V) +
        ∑ _k : Fin d, ∑ m, ENNReal.ofReal K * eLpNorm (fun x => Du x m) p (volume.restrict V) +
        ∑ _k : Fin d, ∑ _j : Fin d, ∑ m, (ENNReal.ofReal K * (∑ l, ENNReal.ofReal K *
          eLpNorm (fun x => D2u m x l) p (volume.restrict V)) + ENNReal.ofReal L' *
            eLpNorm (fun x => Du x m) p (volume.restrict V)) :=
        add_le_add (add_le_add (hnorm hu0).le (Finset.sum_le_sum fun k _ => hv k))
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hw k j)
    _ ≤ _ := w2pNorm_bound_aux d (ENNReal.ofReal K) (ENNReal.ofReal L') _
        (fun m => eLpNorm (fun x => Du x m) p (volume.restrict V))
        (fun m l => eLpNorm (fun x => D2u m x l) p (volume.restrict V))

/-! ## `W^{2,2}` under `Ψ` -/

/-- **Transport of `W^{2,2}` by `Ψ = Φ⁻¹`** (H5c): if `u ∈ W^{2,2}(V)` for an open
`V ⊆ {(Qx)' ∈ W}`, the slopes of `γ` are bounded by `M` and `L`-Lipschitz on `W`, then
`u ∘ Ψ ∈ W^{2,2}(Φ(V))` with gradient `DΨᵀ (∇u ∘ Ψ)` and
`‖u ∘ Ψ‖ ≤ (1 + d²(1+M) + d⁴(1+M)² + d³L) ‖u‖`. -/
theorem IsW2p.comp_chartUnflatten {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW : IsOpen W) (hγ : ContDiffOn ℝ 1 γ W) {M L : ℝ≥0}
    (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M)
    (hL : ∀ k, LipschitzOnWith L (shearSlope i γ k) W) {V : Set (Vec d)} (hV : IsOpen V)
    (hVW : V ⊆ chartDomain Q i W) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hu : IsW2p V 2 u Du D2u) :
    ∃ D2v : Fin d → Vec d → Vec d,
      IsW2p (chartUnflatten Q i γ ⁻¹' V) 2 (fun y => u (chartUnflatten Q i γ y))
        (fun y => (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ Du (chartUnflatten Q i γ y)) D2v ∧
      w2pNorm (chartUnflatten Q i γ ⁻¹' V) 2 (fun y => u (chartUnflatten Q i γ y))
        (fun y => (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ Du (chartUnflatten Q i γ y)) D2v ≤
        ENNReal.ofReal (1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 3 * L) *
          w2pNorm V 2 u Du D2u := by
  have hγd : DifferentiableOn ℝ γ W := hγ.differentiableOn one_ne_zero
  have hOflat := preimage_chartUnflatten_subset (γ := γ) hQ hVW
  have hQt : ∀ a b, |Qᵀ a b| ≤ 1 := fun a b => abs_entry_le_one_of_mem_orthogonalGroup hQ b a
  obtain ⟨D2v, h1, h2⟩ := IsW2p.comp_of_jacobian (F := chartUnflatten Q i γ)
    (J := chartUnflattenJacobian Q i γ) one_le_two
    (isOpen_preimage_chartUnflatten hQ hW hγ.continuousOn hV hVW)
    (map_restrict_preimage_chartUnflatten hQ hW hγd hV.measurableSet hVW)
    (aemeasurable_chartUnflatten hQ hW hγd hV.measurableSet hVW)
    (fun hw => HasWeakGradient.comp_chartUnflatten hQ hW hγ hV hVW hw)
    (K := d * (1 + M)) (L' := d * L) (by positivity) (by positivity)
    (fun y hy a b => (abs_mul_apply_le hQt
      (abs_shearMatrix_apply_le M.coe_nonneg fun k => hM k _ (hOflat hy)) a b).trans_eq
        (by ring))
    (fun y hy z hz a b => (abs_mul_apply_sub_left_le hQt
      (abs_shearMatrix_apply_sub_le (by positivity) fun k =>
        abs_shearSlope_sub_le (hL k) (hOflat hy) (hOflat hz)) a b).trans_eq (by ring)) hu
  refine ⟨D2v, h1, h2.trans_eq ?_⟩
  congr 2
  ring

/-! ## `W^{2,2}` under `Φ` -/

theorem preimage_chartFlatten_subset {Q : Mat d} {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    {O : Set (Vec d)} (hOW : O ⊆ chartFlatDomain i W) :
    chartFlatten Q i γ ⁻¹' O ⊆ chartDomain Q i W := fun x hx => by
  have : coordsExcept i (chartFlatten Q i γ x) ∈ W := hOW hx
  rwa [coordsExcept_chartFlatten] at this

theorem isOpen_preimage_chartFlatten {Q : Mat d} {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContinuousOn γ W) {O : Set (Vec d)} (hO : IsOpen O) (hOW : O ⊆ chartFlatDomain i W) :
    IsOpen (chartFlatten Q i γ ⁻¹' O) := by
  have := (continuousOn_chartFlatten Q hγ).isOpen_inter_preimage (isOpen_chartDomain Q i hW) hO
  rwa [inter_eq_right.2 (preimage_chartFlatten_subset hOW)] at this

/-- **`Φ` is measure preserving** from `Φ⁻¹(O)` onto `O`. -/
theorem map_restrict_preimage_chartFlatten {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : DifferentiableOn ℝ γ W) {O : Set (Vec d)} (hO : IsOpen O)
    (hOW : O ⊆ chartFlatDomain i W) :
    Measure.map (chartFlatten Q i γ) (volume.restrict (chartFlatten Q i γ ⁻¹' O)) =
      volume.restrict O := by
  have hsub := preimage_chartFlatten_subset (Q := Q) (γ := γ) hOW
  have h := map_restrict_of_abs_det_eq_one
    (isOpen_preimage_chartFlatten hW hγ.continuousOn hO hOW).measurableSet
    (fun x hx => hasFDerivAt_chartFlatten Q
      ((hγ _ (hsub hx)).differentiableAt (hW.mem_nhds (hsub hx))))
    (chartFlatten_injective hQ).injOn
    (fun x _ => by rw [Matrix.det_mul, det_shearMatrix, one_mul, abs_det_of_mem_orthogonalGroup hQ])
  rwa [image_preimage_eq_of_subset fun y _ =>
    ⟨chartUnflatten Q i γ y, chartFlatten_chartUnflatten hQ i γ y⟩] at h

/-- **Transport of weak gradients by the flattening** `Φ`: if `∇w = Dw` weakly on an open
`O ⊆ {y' ∈ W}`, then `w ∘ Φ` has weak gradient `DΦᵀ (Dw ∘ Φ)` on `Φ⁻¹(O)`, with
`DΦ(x) = S_{-γ}'(Φ x) Q` (`chartFlattenJacobian` at `Φ x`). -/
theorem HasWeakGradient.comp_chartFlatten {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContDiffOn ℝ 1 γ W) {O : Set (Vec d)} (hO : IsOpen O) (hOW : O ⊆ chartFlatDomain i W)
    {w : Vec d → ℝ} {Dw : Vec d → Vec d} (hw : HasWeakGradient O w Dw) :
    HasWeakGradient (chartFlatten Q i γ ⁻¹' O) (fun x => w (chartFlatten Q i γ x))
      (fun x => (chartFlattenJacobian Q i γ (chartFlatten Q i γ x))ᵀ *ᵥ
        Dw (chartFlatten Q i γ x)) := by
  have h1 := hw.comp_chartShear hW hγ.neg hO hOW
  have himg : Matrix.toLin' Q '' (chartFlatten Q i γ ⁻¹' O) =
      chartShear i (fun z => -γ z) ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Matrix.toLin'_apply]
      exact hx
    · intro hz
      refine ⟨Qᵀ *ᵥ z, ?_, ?_⟩
      · show chartShear i (fun z => -γ z) (Q *ᵥ (Qᵀ *ᵥ z)) ∈ O
        rw [mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
        exact hz
      · rw [Matrix.toLin'_apply, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]
  have h2 := TwoScale.HasWeakGradient.comp_linearImage (M := Q)
    (det_ne_zero_of_mem_orthogonalGroup hQ)
    (isOpen_preimage_chartFlatten hW hγ.continuousOn hO hOW) (by rw [himg]; exact h1)
  have e : (fun x => (chartFlattenJacobian Q i γ (chartFlatten Q i γ x))ᵀ *ᵥ
      Dw (chartFlatten Q i γ x)) = fun x => Qᵀ *ᵥ ((shearMatrix i (fun z => -γ z) (Q *ᵥ x))ᵀ *ᵥ
        Dw (chartShear i (fun z => -γ z) (Q *ᵥ x))) := funext fun x => by
    rw [chartFlattenJacobian, chartFlatten, shearMatrix_chartShear, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec]
  rw [e]
  exact h2

/-- **Transport of `W^{2,2}` by the flattening `Φ`** (H5c): if `w ∈ W^{2,2}(O)` for an open
`O ⊆ {y' ∈ W}`, the slopes of `γ` are bounded by `M` and `L`-Lipschitz on `W`, then
`w ∘ Φ ∈ W^{2,2}(Φ⁻¹(O))` with gradient `DΦᵀ (∇w ∘ Φ)` and
`‖w ∘ Φ‖ ≤ (1 + d²(1+M) + d⁴(1+M)² + d⁴L) ‖w‖`. -/
theorem IsW2p.comp_chartFlatten {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW : IsOpen W) (hγ : ContDiffOn ℝ 1 γ W) {M L : ℝ≥0}
    (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M)
    (hL : ∀ k, LipschitzOnWith L (shearSlope i γ k) W) {O : Set (Vec d)} (hO : IsOpen O)
    (hOW : O ⊆ chartFlatDomain i W) {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    {D2w : Fin d → Vec d → Vec d} (hw : IsW2p O 2 w Dw D2w) :
    ∃ D2u : Fin d → Vec d → Vec d,
      IsW2p (chartFlatten Q i γ ⁻¹' O) 2 (fun x => w (chartFlatten Q i γ x))
        (fun x => (chartFlattenJacobian Q i γ (chartFlatten Q i γ x))ᵀ *ᵥ
          Dw (chartFlatten Q i γ x)) D2u ∧
      w2pNorm (chartFlatten Q i γ ⁻¹' O) 2 (fun x => w (chartFlatten Q i γ x))
        (fun x => (chartFlattenJacobian Q i γ (chartFlatten Q i γ x))ᵀ *ᵥ
          Dw (chartFlatten Q i γ x)) D2u ≤
        ENNReal.ofReal (1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 4 * L) *
          w2pNorm O 2 w Dw D2w := by
  have hγd : DifferentiableOn ℝ γ W := hγ.differentiableOn one_ne_zero
  have hsub := preimage_chartFlatten_subset (Q := Q) (γ := γ) hOW
  have hU := isOpen_preimage_chartFlatten (Q := Q) hW hγ.continuousOn hO hOW
  have hQb : ∀ a b, |Q a b| ≤ 1 := abs_entry_le_one_of_mem_orthogonalGroup hQ
  have hJx : ∀ x, chartFlattenJacobian Q i γ (chartFlatten Q i γ x) =
      shearMatrix i (fun z => -γ z) (Q *ᵥ x) * Q := fun x => by
    rw [chartFlattenJacobian, chartFlatten, shearMatrix_chartShear]
  have hS : ∀ x ∈ chartFlatten Q i γ ⁻¹' O, ∀ a b,
      |shearMatrix i (fun z => -γ z) (Q *ᵥ x) a b| ≤ 1 + M := fun x hx =>
    abs_shearMatrix_apply_le M.coe_nonneg fun k => by
      rw [shearSlope_neg, abs_neg]
      exact hM k _ (hsub hx)
  have hSL : ∀ x ∈ chartFlatten Q i γ ⁻¹' O, ∀ z ∈ chartFlatten Q i γ ⁻¹' O, ∀ a b,
      |shearMatrix i (fun z => -γ z) (Q *ᵥ x) a b - shearMatrix i (fun z => -γ z) (Q *ᵥ z) a b|
        ≤ L * (d * ‖x - z‖) := fun x hx z hz =>
    abs_shearMatrix_apply_sub_le (by positivity) fun k => by
      rw [shearSlope_neg, shearSlope_neg, neg_sub_neg, abs_sub_comm]
      refine (abs_shearSlope_sub_le (hL k) (hsub hx) (hsub hz)).trans
        (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      rw [← Matrix.mulVec_sub]
      exact norm_mulVec_le hQb _
  obtain ⟨D2u, h1, h2⟩ := IsW2p.comp_of_jacobian (F := chartFlatten Q i γ)
    (J := fun x => chartFlattenJacobian Q i γ (chartFlatten Q i γ x)) one_le_two hU
    (map_restrict_preimage_chartFlatten hQ hW hγd hO hOW)
    (((continuousOn_chartFlatten Q hγ.continuousOn).mono hsub).aemeasurable hU.measurableSet)
    (fun hw' => HasWeakGradient.comp_chartFlatten hQ hW hγ hO hOW hw')
    (K := d * (1 + M)) (L' := d ^ 2 * L) (by positivity) (by positivity)
    (fun x hx a b => by
      show |chartFlattenJacobian Q i γ (chartFlatten Q i γ x) a b| ≤ _
      rw [hJx]
      exact (abs_mul_apply_le (hS x hx) hQb a b).trans_eq (by ring))
    (fun x hx z hz a b => by
      show |chartFlattenJacobian Q i γ (chartFlatten Q i γ x) a b -
        chartFlattenJacobian Q i γ (chartFlatten Q i γ z) a b| ≤ _
      rw [hJx, hJx]
      exact (abs_mul_apply_sub_right_le (hSL x hx z hz) hQb a b).trans_eq (by ring)) hw
  refine ⟨D2u, h1, h2.trans_eq ?_⟩
  congr 2
  ring

end QSH
