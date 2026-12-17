import Lengths.TriangleMetric
import Lengths.TriangleSections
import Lengths.WordsChart
import Lengths.MotionChange
import Lengths.CalibPotential

/-!
# The two local models and the global small-perturbation theorem

These interfaces specify the geometric data used by the assembly theorem.
Both correction tensors exclude the background metric.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology

namespace Lengths.Hyp.Triangle
open scoped Curv.Cached

structure CentralInput (ε L : ℝ) (m : Motion) (φ : V → V) (β : Segment)
    (k : Fin 3 → Curv.Field) : Prop where
  chart : MotionChart m φ
  model : CentralModel (fun u v s => φ (β u v s)) L
  zero : ∀ s, β 0 0 s = axis s
  cont : Continuous (fun p : ℝ × ℝ × ℝ => β p.2.1 p.2.2 p.1)
  smooth : ∀ u v, ContDiff ℝ ∞ (β u v)
  velocity : ∀ u v s, deriv (β u v) s = m.W (β u v s)
  k_smooth : ∀ i, ContDiff ℝ ∞ (k i)
  k_symm : ∀ i, Curv.Symmetric (k i)
  k_small : ∀ i, Small ε (k i)
  k_off : ∀ i x, x ∉ coreLocal i (L + a) → k i =ᶠ[𝓝 x] 0
  k_exact : ∀ i t, |t| ≤ L →
    Curv.pullback (k i) φ =ᶠ[𝓝 (axis t)] m.changeMetric (Curv.pullback base φ)

structure SeamInput (ε A : ℝ) (m : Motion) (ψ : V → V) (h : Curv.Field) : Prop where
  chart : MotionChart m ψ
  model : SeamModel ψ A
  velocity : ∀ p, m.W p = vec 1 (-p 1) (p 2)
  tail : ∀ p, p 0 < -A → m.changeMetric (Curv.pullback base ψ) p = 0
  h_smooth : ContDiff ℝ ∞ h
  h_symm : Curv.Symmetric h
  h_small : Small ε h
  h_off : ∀ x, x ∉ seamLocal A → h =ᶠ[𝓝 x] 0
  h_swap : Curv.pullback h swap.act = h
  h_exact : ∀ t, |t| ≤ A →
    Curv.pullback h ψ =ᶠ[𝓝 (axis t)] m.changeMetric (Curv.pullback base ψ)

def CentralSupply : Prop := ∀ ε : ℝ, 0 < ε → ∀ L₀ : ℝ,
  ∃ L m φ β k, L₀ < L ∧ CentralInput ε L m φ β k

def SeamSupply : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ A m ψ h, 2 < A ∧ SeamInput ε A m ψ h

def AmbientSupply : Prop := ∃ ε : ℝ, 0 < ε ∧
  ∀ g : Curv.Field, ContDiff ℝ ∞ g → Curv.Symmetric g → Small ε (g - base) →
    Curv.SmoothMetric g ∧ ∃ M : ChartMetric 3, (∀ x u v, M.g x u v = g x u v) ∧
      Pinched M.Point ∧ ∀ γ, Calib.UnitGeodesic g γ → Isometry (fun t => M.point (γ t))

end Lengths.Hyp.Triangle
