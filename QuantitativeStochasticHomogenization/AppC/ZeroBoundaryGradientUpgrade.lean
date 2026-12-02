import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.H1.GradientLpUpgrade

/-!
# Higher integrability for zero-boundary functions

A zero-boundary Sobolev function with an integrable gradient has an integrable
function component at the same finite exponent.
-/

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- Higher integrability of the gradient upgrades the function component of an
`H¹₀` representative on any open subset of a positive-radius ball. -/
theorem H01.memLp_of_gradMemLp {d : ℕ} (hd : 0 < d) {U : Set (Vec d)}
    (hU : IsOpen U) {y : Vec d} {R : ℝ} (hR : 0 < R) (hUB : U ⊆ ball y R)
    {v : Vec d → ℝ} {G : Vec d → Vec d} (hv : H01 U v G) {s : ℝ} (hs : 2 ≤ s)
    (hG : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal s) (volume.restrict U)) :
    MemLp v (ENNReal.ofReal s) (volume.restrict U) := by
  let B := ball y R
  have hBe : B = PDE.euclideanBall y R := ball_eq_euclideanBall y hR
  have hB : PDE.IsOpenBoundedConvexDomain B := by
    rw [hBe]
    exact PDE.isOpenBoundedConvexDomain_euclideanBall y hR
  have hBpos : 0 < volume B := by
    rw [hBe]
    exact PDE.volume_euclideanBall_pos y hR
  let w : PDE.H1Function B := hv.toH10Function.zeroExtendToH1 hB.isOpen hU hUB
  have hwgrad : PDE.GradMemLpOn B (ENNReal.ofReal s) w.grad := by
    intro i
    have heq : (fun x => w.grad x i) = U.indicator (fun x => G x i) := by
      funext x
      by_cases hx : x ∈ U
      · change (U.indicator G x) i = _
        simp only [indicator_of_mem hx]
      · change (U.indicator G x) i = _
        simp only [indicator_of_notMem hx, Pi.zero_apply]
    have haux : MemLp (U.indicator (fun x => G x i)) (ENNReal.ofReal s)
        (volume.restrict B) := by
      rw [memLp_indicator_iff_restrict hU.measurableSet,
        Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUB]
      exact hG i
    rw [heq]
    exact haux.eLpNorm_lt_top
  have hw := (w.toW1pOfGradMemLp hd hB hBpos s hs hwgrad).memLp
  have hwU := hw.mono_measure (Measure.restrict_mono hUB le_rfl)
  have heq : U.indicator v =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact indicator_of_mem hx _
  change eLpNorm (U.indicator v) (ENNReal.ofReal s) (volume.restrict U) < ⊤ at hwU
  change eLpNorm v (ENNReal.ofReal s) (volume.restrict U) < ⊤
  rw [← eLpNorm_congr_ae heq]
  exact hwU

end QSH
