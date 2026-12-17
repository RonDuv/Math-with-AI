import Boundary.Bridge
import Boundary.Schedule

/-!
# From contrasting record pivots to the Liouville counterexample

The hypotheses concern only the tensor labels of the given excursions.
The two walks use a common finite alphabet of involutions. They act on the
same group of affine permutations and each has a positive holding mass.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open RankTest Tensor Ray

theorem records_counterexample {C : ℕ → Alphabet} {U : Type} [AddCommGroup U] [Module F U]
    (d : Tensor.Geometry C) (g : Letter C → Tensor.Aut U) (v : U)
    (hg : ∀ a, g (Tensor.reverse a) = (g a)⁻¹)
    (hL : smallLabels d g)
    (hp : (⨅ s : {s : ℝ // 0 < s}, (d.ray.records (Charge.first d.ε d.ε_pos)).pivot
      (readProd d g) v s) = 0)
    (hq : 0 < ⨅ s : {s : ℝ // 0 < s}, (d.ray.records (Charge.second d.ε d.ε_pos)).pivot
      (readProd d g) v s) : ¬ Stability := by
  let P := Charge.first d.ε d.ε_pos
  let Q := Charge.second d.ε d.ε_pos
  exact private_counterexample P.law Q.law
    (colors d g hg) (atOrigin v)
    P.law_pos Q.law_pos (color_sq d.ray (Ray.mark g) (Ray.rev g hg)) (schedule_entropy d g hg hL P)
    (escape_zero d g hg v P hp) (escape_pos d g hg v Q hq)

end LiouvilleProblem.Boundary
