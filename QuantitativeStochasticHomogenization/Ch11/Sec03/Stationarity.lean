import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch01.Sec03.TriadicPartition

/-!
# Stationarity and subadditivity behind (11.42)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3: the deterministic facts used to show that `μ(□ₙ, p)` and `μ*(□ₙ, q)` are
subadditive stationary sequences, as in Section 1.3.

* `Lagrangian.mu_translate` and `Lagrangian.muStar_translate`: `μ` and `μ*` are covariant under
  translations, `μ(U, p)` for `T_y L` being `μ(y + U, p)` for `L`. The functions of `H¹₀(U)` and
  `H¹(U)` are translated by `u ↦ u(· - y)`.
* `Lagrangian.mu_triadicCube_succ_le` and `Lagrangian.muStar_triadicCube_succ_le`: the
  subadditivity (11.21) on the partition of `□ₙ₊₁` into the `3ᵈ` subcubes `z + □ₙ`.
* `Lagrangian.muStar_nonneg` and `Lagrangian.mu_le_growth`: the bounds `μ*(U, q) ≥ 0` and
  `μ(U, p) ≤ (Λ/2)|p|² + K|p|`, from the competitor `u = 0`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-! ## Translation of `H¹₀` and `H¹` -/

private theorem measurePreserving_sub_right_restrict_aux (U : Set (Vec d)) (y : Vec d) :
    MeasurePreserving (fun x : Vec d => x - y) (volume.restrict {x | x - y ∈ U})
      (volume.restrict U) :=
  (measurePreserving_sub_right volume y).restrict_preimage_emb
    (MeasurableEquiv.subRight y).measurableEmbedding U

private theorem memLp_comp_sub_aux {U : Set (Vec d)} (y : Vec d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => f (x - y)) 2 (volume.restrict {x | x - y ∈ U}) :=
  hf.comp_measurePreserving (measurePreserving_sub_right_restrict_aux U y)

private theorem memLp_vec_comp_sub_aux {U : Set (Vec d)} (y : Vec d) {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun x => g (x - y)) 2 (volume.restrict {x | x - y ∈ U}) :=
  hg.comp_measurePreserving (measurePreserving_sub_right_restrict_aux U y)

private theorem setIntegral_comp_sub_aux (U : Set (Vec d)) (y : Vec d) (F : Vec d → ℝ) :
    ∫ x in {x | x - y ∈ U}, F (x - y) = ∫ u in U, F u :=
  (measurePreserving_sub_right volume y).setIntegral_preimage_emb
    (MeasurableEquiv.subRight y).measurableEmbedding F U

private theorem setAverage_comp_sub_aux (U : Set (Vec d)) (y : Vec d) (F : Vec d → ℝ) :
    ⨍ x in {x | x - y ∈ U}, F (x - y) = ⨍ u in U, F u := by
  have hvol : volume.real {x | x - y ∈ U} = volume.real U := by
    simp only [Measure.real]
    rw [show {x | x - y ∈ U} = (fun x : Vec d => x - y) ⁻¹' U from rfl,
      (measurePreserving_sub_right volume y).measure_preimage_emb
        (MeasurableEquiv.subRight y).measurableEmbedding]
  rw [setAverage_eq, setAverage_eq, hvol, setIntegral_comp_sub_aux]

private theorem locallyIntegrableOn_comp_sub_aux {U : Set (Vec d)} (y : Vec d) {f : Vec d → ℝ}
    (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => f (x - y)) {x | x - y ∈ U} volume := by
  intro x hx
  obtain ⟨t, ht, hft⟩ := hf (x - y) hx
  have hlim : Tendsto (fun z : Vec d => z - y) (𝓝[{x | x - y ∈ U}] x) (𝓝[U] (x - y)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right y).tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => hz⟩
  exact ⟨(fun z : Vec d => z - y) ⁻¹' t, hlim ht,
    ((measurePreserving_sub_right volume y).integrableOn_comp_preimage
      (MeasurableEquiv.subRight y).measurableEmbedding).mpr hft⟩

private theorem hasWeakGradient_comp_sub_aux {U : Set (Vec d)} (y : Vec d) {f : Vec d → ℝ}
    {g : Vec d → Vec d} (h : HasWeakGradient U f g) :
    HasWeakGradient {x | x - y ∈ U} (fun x => f (x - y)) (fun x => g (x - y)) := by
  intro i
  obtain ⟨hf, hg, hibp⟩ := h i
  refine ⟨locallyIntegrableOn_comp_sub_aux y hf, locallyIntegrableOn_comp_sub_aux y hg,
    fun ψ hψ => ?_⟩
  have hset : {x : Vec d | x - -y ∈ {x | x - y ∈ U}} = U := by
    ext x
    simp
  have hψ' : IsSpatialTest U (fun u => ψ (u - -y)) := by
    have h := hψ.comp_sub (-y)
    rwa [hset] at h
  have h1 := hibp _ hψ'
  have hd : ∀ x, coordinateDerivative i (fun u => ψ (u - -y)) x =
      coordinateDerivative i ψ (x - -y) := fun x =>
    congrFun (IsSpatialTest.gradient_comp_sub ψ (-y) x) i
  simp only [hd] at h1
  have e1 := setIntegral_comp_sub_aux U y (fun u => f u * coordinateDerivative i ψ (u - -y))
  have e2 := setIntegral_comp_sub_aux U y (fun u => g u i * ψ (u - -y))
  simp only [sub_neg_eq_add, sub_add_cancel] at e1 e2
  rw [e1, e2]
  simpa only [sub_neg_eq_add] using h1

private theorem H1.comp_sub_aux {U : Set (Vec d)} (y : Vec d) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H1 U u g) :
    H1 {x | x - y ∈ U} (fun x => u (x - y)) (fun x => g (x - y)) :=
  ⟨memLp_comp_sub_aux y h.1, memLp_vec_comp_sub_aux y h.2.1,
    hasWeakGradient_comp_sub_aux y h.2.2⟩

private theorem H01.comp_sub_aux {U : Set (Vec d)} (y : Vec d) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H01 U u g) :
    H01 {x | x - y ∈ U} (fun x => u (x - y)) (fun x => g (x - y)) := by
  obtain ⟨hu, hg, hw, v, hv, hvu, hvg⟩ := h
  refine ⟨memLp_comp_sub_aux y hu, memLp_vec_comp_sub_aux y hg,
    hasWeakGradient_comp_sub_aux y hw, fun n x => v n (x - y), fun n => (hv n).comp_sub y,
    ?_, ?_⟩
  · refine hvu.congr fun n => ?_
    exact (setIntegral_comp_sub_aux U y (fun x => (v n x - u x) ^ 2)).symm
  · refine hvg.congr fun n => ?_
    have := setIntegral_comp_sub_aux U y (fun x => euclideanSq (gradient (v n) x - g x))
    simp only [IsSpatialTest.gradient_comp_sub]
    exact this.symm

private theorem preimage_sub_neg_aux (U : Set (Vec d)) (y : Vec d) :
    {x : Vec d | x - -y ∈ {x | x - y ∈ U}} = U := by
  ext x
  simp

namespace Lagrangian

variable (L : Lagrangian d Λ K)

/-- **Translation covariance of `μ`**: `μ(U, p)` for `T_y L` is `μ(y + U, p)` for `L`. -/
theorem mu_translate (y : Vec d) (U : Set (Vec d)) (p : Vec d) :
    (L.translate y).mu U p = L.mu {x | x - y ∈ U} p := by
  unfold mu
  congr 1
  ext E
  constructor
  · rintro ⟨u, g, h, rfl⟩
    refine ⟨fun x => u (x - y), fun x => g (x - y), h.comp_sub_aux y, ?_⟩
    have := setAverage_comp_sub_aux U y (fun x => L.toFun (p + g x) (x + y))
    simp only [sub_add_cancel] at this
    exact this.symm
  · rintro ⟨u, g, h, rfl⟩
    have h' : H01 U (fun x => u (x + y)) (fun x => g (x + y)) := by
      have := h.comp_sub_aux (-y)
      rw [preimage_sub_neg_aux] at this
      simpa only [sub_neg_eq_add] using this
    refine ⟨fun x => u (x + y), fun x => g (x + y), h', ?_⟩
    have := setAverage_comp_sub_aux {x | x - y ∈ U} (-y) (fun x => L.toFun (p + g x) x)
    rw [preimage_sub_neg_aux] at this
    simp only [sub_neg_eq_add] at this
    exact this.symm

/-- **Translation covariance of `μ*`**: `μ*(U, q)` for `T_y L` is `μ*(y + U, q)` for `L`. -/
theorem muStar_translate (y : Vec d) (U : Set (Vec d)) (q : Vec d) :
    (L.translate y).muStar U q = L.muStar {x | x - y ∈ U} q := by
  unfold muStar
  congr 1
  ext E
  constructor
  · rintro ⟨u, g, h, rfl⟩
    refine ⟨fun x => u (x - y), fun x => g (x - y), h.comp_sub_aux y, ?_⟩
    have := setAverage_comp_sub_aux U y
      (fun x => -L.toFun (g x) (x + y) + dot q (g x))
    simp only [sub_add_cancel] at this
    exact this.symm
  · rintro ⟨u, g, h, rfl⟩
    have h' : H1 U (fun x => u (x + y)) (fun x => g (x + y)) := by
      have := h.comp_sub_aux (-y)
      rw [preimage_sub_neg_aux] at this
      simpa only [sub_neg_eq_add] using this
    refine ⟨fun x => u (x + y), fun x => g (x + y), h', ?_⟩
    have := setAverage_comp_sub_aux {x | x - y ∈ U} (-y)
      (fun x => -L.toFun (g x) x + dot q (g x))
    rw [preimage_sub_neg_aux] at this
    simp only [sub_neg_eq_add] at this
    exact this.symm

/-! ## Subadditivity on the triadic partition -/

private theorem isBounded_triadicCube_aux (m : ℕ) : Bornology.IsBounded (triadicCube d m) := by
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := (3 : ℝ) ^ m)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have := mem_triadicCube_iff.mp hx i
  rw [Real.norm_eq_abs]
  have h0 : (0 : ℝ) < 3 ^ m := by positivity
  linarith

private theorem triadicCube_nonempty_aux (m : ℕ) : (triadicCube d m).Nonempty :=
  ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩

private theorem volumeReal_partitionCube_succ_div (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    volume.real (partitionCube n 1 k) / volume.real (triadicCube d (n + 1)) =
      ((3 : ℝ) ^ d)⁻¹ := by
  rw [volumeReal_partitionCube_div, pow_one, one_div]

/-- **Subadditivity (11.21)** on the partition of `□_{n+1}` into the `3^d` subcubes `z + □_n`. -/
theorem mu_triadicCube_succ_le (n : ℕ) (p : Vec d) :
    L.mu (triadicCube d (n + 1)) p ≤
      ((3 : ℝ) ^ d)⁻¹ * ∑ k : Fin d → Fin (3 ^ 1), L.mu (partitionCube n 1 k) p := by
  have h := L.mu_le_sum_of_partition (isOpen_triadicCube (n + 1))
    (isBounded_triadicCube_aux (n + 1)) (triadicCube_nonempty_aux (n + 1)) (partitionCube n 1)
    (isOpen_partitionCube n 1) (pairwise_disjoint_partitionCube n 1) (partitionCube_subset n 1)
    (volume_triadicCube_diff_partitionCube n 1) p
  rw [Finset.mul_sum]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [volumeReal_partitionCube_succ_div]

/-- **Subadditivity (11.21)** for `μ*` on the partition of `□_{n+1}` into the `3^d` subcubes
`z + □_n`. -/
theorem muStar_triadicCube_succ_le (n : ℕ) (q : Vec d) :
    L.muStar (triadicCube d (n + 1)) q ≤
      ((3 : ℝ) ^ d)⁻¹ * ∑ k : Fin d → Fin (3 ^ 1), L.muStar (partitionCube n 1 k) q := by
  have h := L.muStar_le_sum_of_partition (isOpen_triadicCube (n + 1))
    (isBounded_triadicCube_aux (n + 1)) (triadicCube_nonempty_aux (n + 1)) (partitionCube n 1)
    (isOpen_partitionCube n 1) (pairwise_disjoint_partitionCube n 1) (partitionCube_subset n 1)
    (volume_triadicCube_diff_partitionCube n 1) q
  rw [Finset.mul_sum]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [volumeReal_partitionCube_succ_div]

/-! ## Bounds from the competitor `u = 0` -/

private theorem toFun_zero (x : Vec d) : L.toFun 0 x = 0 := by
  have h1 := L.growth_lower 0 x
  have h2 := L.growth_upper 0 x
  have hs : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  have hn : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, hs]
  rw [hs, hn] at h1 h2
  linarith

/-- **`μ*(U, q) ≥ 0`**, from the competitor `u = 0` and `L(0, ·) = 0`. -/
theorem muStar_nonneg {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (_hU0 : volume U ≠ 0)
    (q : Vec d) : 0 ≤ L.muStar U q := by
  have h := L.le_muStar_of_H1 hUb.measure_lt_top.ne
    (u := fun _ => 0) (g := fun _ => 0)
    ⟨(H01_zero U).1, (H01_zero U).2.1, (H01_zero U).2.2.1⟩ q
  simpa [toFun_zero, dot] using h

/-- **`μ(U, p) ≤ (Λ/2)|p|² + K|p|`**, from the competitor `u = 0` and (11.11). -/
theorem mu_le_growth {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0)
    (p : Vec d) : L.mu U p ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  refine (L.mu_le_of_H01 hU (H01_zero U) p).trans ?_
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hint := L.integrable_toFun_comp hU (G := fun _ => p) (memLp_const p)
  have hle := integral_mono hint (integrable_const (Λ / 2 * euclideanSq p + K * euclideanNorm p))
    (fun x => L.growth_upper p x)
  have hpos : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  simp only [add_zero]
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
  rw [setIntegral_const, smul_eq_mul] at hle
  linarith

end Lagrangian

end QSH
