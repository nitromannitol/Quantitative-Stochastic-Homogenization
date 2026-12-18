import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.Ch07.Sec02.DefiningFunction
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Inward translations in a Lipschitz chart

Translate in the distinguished coordinate of the orthogonal frame. If the
backward translate of x lies in the domain then a whole ball about x
does too. This gives both the admissible difference test and the interior
radius off the exceptional set in Proposition B.16.
-/

open Set MeasureTheory
open scoped NNReal Matrix
namespace QSH.Dirichlet

open DefiningFunction LipschitzChart

variable {d : ℕ} {U N : Set (Vec d)} {L : ℝ} {e : Vec d}

/-- A single direction works for every positive shift staying inside the chart. -/
def Inward (U N : Set (Vec d)) (L : ℝ) (e : Vec d) : Prop :=
  ∀ x ∈ N, ∀ t : ℝ, 0 < t → x - t • e ∈ U ∩ N →
    ∀ y ∈ N, L * euclideanNorm (y - x) ≤ t → y ∈ U

private theorem chart_increment {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d)
    (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (x : Vec d) (t : ℝ) :
    chartDefining Q i γ (x - t • chartNormal Q i) = chartDefining Q i γ x + t := by
  change γ (chartCoords Q i (x - t • chartNormal Q i)) -
    chartHeight Q i (x - t • chartNormal Q i) = γ (chartCoords Q i x) - chartHeight Q i x + t
  rw [map_sub, map_smul, chartCoords_chartNormal hQ, smul_zero, sub_zero,
    map_sub, map_smul, chartHeight_chartNormal hQ, smul_eq_mul, mul_one]
  ring

private theorem chart_dist {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {K : ℝ≥0}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : LipschitzOnWith K γ W)
    (hNW : MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W)
    {x y : Vec d} (hx : x ∈ N) (hy : y ∈ N) :
    chartDefining Q i γ y ≤ chartDefining Q i γ x +
      ((K : ℝ) + 1) * euclideanNorm (y - x) := by
  have hcoord (j : Fin d) : |(Q *ᵥ y) j - (Q *ᵥ x) j| ≤ euclideanNorm (y - x) := by
    rw [← euclideanNorm_mulVec_of_mem_orthogonalGroup hQ, Matrix.mulVec_sub]
    exact abs_apply_le_euclideanNorm (Q *ᵥ y - Q *ᵥ x) j
  have hdist : ‖coordsExcept i (Q *ᵥ y) - coordsExcept i (Q *ᵥ x)‖ ≤ euclideanNorm (y-x) := by
    refine (pi_norm_le_iff_of_nonneg (zero_le_euclideanNorm _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact hcoord j.1
  have h := hγ.dist_le_mul _ (hNW hy) _ (hNW hx)
  rw [Real.dist_eq, dist_eq_norm] at h
  have h' := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hdist K.2))
  unfold chartDefining
  linarith [(abs_le.mp (hcoord i)).1]

theorem exists_inward (hU : IsLipschitzDomain U) {z : Vec d} (hz : z ∈ frontier U) :
    ∃ N : Set (Vec d), IsOpen N ∧ z ∈ N ∧ ∃ L : ℝ, 1 ≤ L ∧
      ∃ e : Vec d, euclideanNorm e = 1 ∧ Inward U N L e := by
  obtain ⟨N, ho, hn, Q, hQ, i, γ, W, _, hNW, hc, hchart⟩ := hU.2.2 z hz
  obtain ⟨K, hK⟩ := isCkAlphaOn_zero_one_iff.mp hc
  refine ⟨N, ho, hn, K + 1, le_add_of_nonneg_left K.2, chartNormal Q i,
    euclideanNorm_chartNormal hQ, ?_⟩
  intro x hx t _ ht y hy hdist
  have hneg : chartDefining Q i γ (x - t • chartNormal Q i) < 0 := by
    rw [hchart] at ht
    exact sub_neg.mpr ht.2
  rw [chart_increment hQ] at hneg
  have h : y ∈ U ∩ N := by
    rw [hchart]
    exact ⟨hy, sub_neg.mp ((chart_dist hQ hK hNW hx hy).trans_lt
      ((add_le_add le_rfl hdist).trans_lt hneg))⟩
  exact h.1

/-- On a ball whose enlargement lies in the chart, discard the points
whose translate is exterior. Every remaining point has an interior ball. -/
theorem Inward.interior_ball (h : Inward U N L e) (hL : 1 ≤ L) (he : euclideanNorm e = 1)
    {z x : Vec d} {r t : ℝ} (hn : ball z (3*r) ⊆ N) (hx : x ∈ ball z (2*r))
    (ht : 0 < t) (htr : t ≤ r) (hin : x - t • e ∈ U) :
    ball x (t / L) ⊆ U := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hx' : euclideanNorm (x-z) < 2*r := hx
  have hxN : x ∈ N := hn (show euclideanNorm (x-z) < 3*r by linarith)
  have hv : x - t • e ∈ N := by
    apply hn
    have h1 := euclideanNorm_sub_le_sub_add (x - t • e) z x
    rw [euclideanNorm_sub_comm (x - t • e) x, sub_sub_cancel, euclideanNorm_smul_abs,
      abs_of_pos ht, he] at h1
    change euclideanNorm (x - t • e - z) < 3*r
    linarith
  intro y hy
  have hy' : euclideanNorm (y-x) < t / L := hy
  have hyN : y ∈ N := by
    apply hn
    change euclideanNorm (y-z) < 3*r
    linarith [euclideanNorm_sub_le_sub_add y z x, div_le_self ht.le hL]
  exact h x hxN t ht ⟨hin,hv⟩ y hyN (by rw [mul_comm]; exact ((lt_div_iff₀ hLp).mp hy').le)

end QSH.Dirichlet
