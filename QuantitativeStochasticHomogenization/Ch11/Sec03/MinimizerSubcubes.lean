import QuantitativeStochasticHomogenization.Ch11.Sec02.Minimizer
import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch01.Sec04.SubcubeAverages

/-!
# The mean gradient of the minimizer on the subcubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.6, ingredient of (11.50): for the minimizer `v = v(·, □ₙ₊ᵣ, p)` of (11.16)
with gradient `g`, the averages of `g` on the subcubes `z + □ₙ` are close to `p`
(`Lagrangian.IsMinimizer.sum_euclideanSq_vectorAverage_sub_le`):
`3^{-dr} Σ_z |(g)_{z+□ₙ} - p|² ≤ 2 (3^{-dr} Σ_z μ(z + □ₙ, p) - μ(□ₙ₊ᵣ, p))`.

The minimizers `v_z` of `μ(z + □ₙ, p)` glue to a competitor of `μ(□ₙ₊ᵣ, p)` with gradient `h`
(`H01.sum_indicator_of_subset`); the quadratic response (11.25) bounds `⨍ |h - g|²` by twice the
subadditivity defect. By (11.47) the gradient of `v_z` has mean `p` on `z + □ₙ`, so Jensen's
inequality gives `|(g)_{z+□ₙ} - p|² ≤ ⨍_{z+□ₙ} |g - h|²`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The average over `□ₙ₊ᵣ` is the mean over the subcubes of the averages over the subcubes. -/
private theorem setAverage_triadicCube_eq_subcubeMean (n r : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (triadicCube d (n + r))) :
    ⨍ x in triadicCube d (n + r), f x =
      subcubeMean r fun z => ⨍ x in partitionCube n r z, f x := by
  rw [subcubeMean, setAverage_eq, smul_eq_mul, setIntegral_triadicCube_eq_sum n r hf,
    Finset.mul_sum, Finset.mul_sum, volumeReal_triadicCube_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [setAverage_eq, smul_eq_mul, volumeReal_partitionCube]
  have h1 : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  have h2 : (0 : ℝ) < ((3 : ℝ) ^ r) ^ d := by positivity
  field_simp

namespace Lagrangian

/-- The average of the gradient of the minimizer of `μ(U, p)` over `U` is `p`, by (11.47):
`⨍_U (g i - p i) = 0` for the gradient `g - p` of a function of `H¹₀(U)`, componentwise. -/
theorem IsMinimizer.setAverage_sub_eq {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer U p v g) (G : Vec d → Vec d) (hG : MemLp G 2 (volume.restrict U))
    (i : Fin d) :
    ⨍ x in U, (G x i - g x i) = (⨍ x in U, G x i) - p i := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hgp : MemLp (fun x => g x - p) 2 (volume.restrict U) := hv.1.2.1
  have hg : MemLp g 2 (volume.restrict U) := by
    convert hgp.add (memLp_const p) using 1
    funext x
    simp
  have hgi : Integrable (fun x => g x i) (volume.restrict U) :=
    (hg.eval i).integrable one_le_two
  have hGi : Integrable (fun x => G x i) (volume.restrict U) :=
    (hG.eval i).integrable one_le_two
  have h0 := setIntegral_eq_zero_of_H01 hU hv.1 i
  simp only [Pi.sub_apply] at h0
  rw [integral_sub hgi (integrable_const _), setIntegral_const, smul_eq_mul] at h0
  simp only [setAverage_eq, smul_eq_mul, integral_sub hGi hgi, mul_sub]
  have : ∫ x in U, g x i = volume.real U * p i := by linarith
  rw [this]
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  field_simp

/-- **Gluing the minimizers of the subcubes**: if `(v' z, g' z)` is a minimizer of `μ(z + □ₙ, p)`
for every `z`, then they glue to a gradient `h` on `□ₙ₊ᵣ` with `h = g' z` on `z + □ₙ`, and the
quadratic response (11.25) bounds `⨍_{□ₙ₊ᵣ} |h - g|²` by twice the subadditivity defect, for the
minimizer `(v, g)` of `μ(□ₙ₊ᵣ, p)`. -/
theorem IsMinimizer.exists_gradient_glue {L : Lagrangian d Λ K} (n r : ℕ)
    {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer (triadicCube d (n + r)) p v g)
    {v' : (Fin d → Fin (3 ^ r)) → Vec d → ℝ} {g' : (Fin d → Fin (3 ^ r)) → Vec d → Vec d}
    (hm : ∀ z, L.IsMinimizer (partitionCube n r z) p (v' z) (g' z)) :
    ∃ h : Vec d → Vec d, MemLp h 2 (volume.restrict (triadicCube d (n + r))) ∧
      (∀ z, ∀ x ∈ partitionCube n r z, h x = g' z x) ∧
      ⨍ x in triadicCube d (n + r), euclideanSq (h x - g x) ≤
        2 * (subcubeMean r (fun z => L.mu (partitionCube n r z) p) -
          L.mu (triadicCube d (n + r)) p) := by
  classical
  have hWt : volume (triadicCube d (n + r)) ≠ ⊤ := volume_triadicCube_ne_top d (n + r)
  have hWb : Bornology.IsBounded (triadicCube d (n + r)) := isBounded_triadicCube (n + r)
  have hW0 : volume (triadicCube d (n + r)) ≠ 0 := by
    have hpos : 0 < volume.real (triadicCube d (n + r)) := by
      rw [volumeReal_triadicCube_add]; positivity
    exact fun h => hpos.ne' (by simp [measureReal_def, h])
  have hQt := volume_partitionCube_ne_top (d := d) n r
  have hQ0 := volume_partitionCube_ne_zero (d := d) n r
  have hQW := partitionCube_subset (d := d) n r
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + r))) :=
    isFiniteMeasure_restrict.mpr hWt
  have hH := H01.sum_indicator_of_subset (fun z => isOpen_partitionCube (d := d) n r z) hQW hWt
    (u := fun z x => v' z x - dot p x) (g := fun z x => g' z x - p) fun z => (hm z).1
  have hHW : H01 (triadicCube d (n + r))
      (fun x => (∑ z, (partitionCube n r z).indicator (fun x => v' z x - dot p x) x + dot p x) -
        dot p x)
      (fun x => (∑ z, (partitionCube n r z).indicator (fun x => g' z x - p) x + p) - p) :=
    hH.congr (fun x => by simp) (fun x => by simp)
  set h : Vec d → Vec d :=
    fun x => ∑ z, (partitionCube n r z).indicator (fun x => g' z x - p) x + p with hh_def
  have hh : ∀ z, ∀ x ∈ partitionCube n r z, h x = g' z x := by
    intro z x hx
    simp only [hh_def]
    rw [Finset.sum_eq_single z]
    · rw [Set.indicator_of_mem hx]; abel
    · intro j _ hjz
      rw [Set.indicator_of_notMem]
      exact fun hxj => Set.disjoint_left.mp (pairwise_disjoint_partitionCube n r hjz) hxj hx
    · exact fun h => absurd (Finset.mem_univ z) h
  have hhL : MemLp h 2 (volume.restrict (triadicCube d (n + r))) := hH.2.1.add (memLp_const p)
  have hqr := (hv.quadraticResponse hWb hW0 hHW).1
  have hLint : IntegrableOn (fun x => L.toFun (h x) x) (triadicCube d (n + r)) :=
    L.integrable_toFun_comp hWt hhL
  have hE : ⨍ x in triadicCube d (n + r), L.toFun (h x) x =
      subcubeMean r fun z => L.mu (partitionCube n r z) p := by
    rw [setAverage_triadicCube_eq_subcubeMean n r hLint]
    congr 1
    funext z
    rw [← (hm z).2, setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun (isOpen_partitionCube n r z).measurableSet fun x hx => by
      simp only [hh z x hx]
  refine ⟨h, hhL, hh, ?_⟩
  rw [hE] at hqr
  linarith

/-- **The averages of the gradient of the minimizer on the subcubes** (Lemma 11.6): for the
minimizer `(v, g)` of `μ(□_{n+r}, p)`, the averages of `g` on the subcubes `z + □ₙ` are close to
`p`, in terms of the subadditivity defect of `μ`. -/
theorem IsMinimizer.sum_euclideanSq_vectorAverage_sub_le {L : Lagrangian d Λ K} (n r : ℕ)
    {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer (triadicCube d (n + r)) p v g) :
    (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
        euclideanSq (vectorAverage (partitionCube n r z) g - p) ≤
      2 * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r), L.mu (partitionCube n r z) p -
        L.mu (triadicCube d (n + r)) p) := by
  classical
  have hWb : Bornology.IsBounded (triadicCube d (n + r)) := isBounded_triadicCube (n + r)
  have hQt := volume_partitionCube_ne_top (d := d) n r
  have hQ0 := volume_partitionCube_ne_zero (d := d) n r
  have hQW := partitionCube_subset (d := d) n r
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + r))) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d (n + r))
  choose v' g' hm using fun z : Fin d → Fin (3 ^ r) =>
    L.exists_isMinimizer ((hWb.subset (hQW z))) (hQ0 z) p
  obtain ⟨h, hhL, hh, hqr⟩ := hv.exists_gradient_glue n r hm
  have hgL : MemLp g 2 (volume.restrict (triadicCube d (n + r))) := by
    convert hv.1.2.1.add (memLp_const p) using 1
    funext x
    simp
  have hSint : IntegrableOn (fun x => euclideanSq (h x - g x)) (triadicCube d (n + r)) :=
    integrable_euclideanSq_of_memLp (hhL.sub hgL)
  have hS : ∀ z, euclideanSq (vectorAverage (partitionCube n r z) g - p) ≤
      ⨍ x in partitionCube n r z, euclideanSq (h x - g x) := by
    intro z
    have := isFiniteMeasure_restrict.mpr (hQt z)
    have hgz : MemLp g 2 (volume.restrict (partitionCube n r z)) :=
      hgL.mono_measure (Measure.restrict_mono (hQW z) le_rfl)
    have hg'z : MemLp (g' z) 2 (volume.restrict (partitionCube n r z)) := by
      convert (hm z).1.2.1.add (memLp_const p) using 1
      funext x
      simp
    have hvA : vectorAverage (partitionCube n r z) g - p =
        vectorAverage (partitionCube n r z) fun x => g x - g' z x := by
      funext i
      exact ((hm z).setAverage_sub_eq (hQ0 z) (hQt z) g hgz i).symm
    rw [hvA]
    refine (euclideanSq_vectorAverage_le (hQ0 z) (hQt z) (hgz.sub hg'z)).trans_eq ?_
    rw [setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun (isOpen_partitionCube n r z).measurableSet fun x hx => by
      simp only [Pi.sub_apply, hh z x hx]
      exact euclideanSq_sub_comm _ _
  have key : subcubeMean r (fun z => euclideanSq (vectorAverage (partitionCube n r z) g - p)) ≤
      2 * (subcubeMean r (fun z => L.mu (partitionCube n r z) p) -
        L.mu (triadicCube d (n + r)) p) := by
    have h1 := subcubeMean_le r hS
    rw [← setAverage_triadicCube_eq_subcubeMean n r hSint] at h1
    linarith
  simpa only [subcubeMean, one_div] using key

end Lagrangian

end QSH
