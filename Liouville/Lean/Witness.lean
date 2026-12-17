import Witness.Group
import Schedule
import Tensor
import Boundary

/-! An explicit existential form of the answer with rational weights,
support size, holding, and the nonconstant harmonic function. -/

set_option autoImplicit false
namespace LiouvilleProblem
open RankTest Ray Boundary Witness

theorem counterexample : EightElementExample := by
  obtain ⟨p, hr⟩ := Tensor.rational_plan
  obtain ⟨T,hg,hL,hp,hq⟩ := p.labels (TraceCalc.first p.d) (TraceCalc.second p.d)
  let g := p.label T
  let G := colors p.d g hg
  let v := atOrigin (J:=Tensor.Cycle p.C) p.star
  let P := Charge.first p.d.ε p.d.ε_pos
  let Q := Charge.second p.d.ε p.d.ε_pos
  exact example_of_invariance G v (joint P.law fair) (joint Q.law fair)
    (joint_pos _ _ P.law_pos fair_pos) (joint_pos _ _ Q.law_pos fair_pos)
    (fair_joint (Witness.first p.d.ε_pos hr)) (fair_joint (Witness.second p.d.ε_pos hr))
    (distinct p.d.ray (Ray.mark g) (Ray.rev g hg) (both_kinds p.d) p.star_ne)
    (color_sq p.d.ray (Ray.mark g) (Ray.rev g hg))
    (invariant_private G v P.law P.law_pos (schedule_entropy p.d g hg hL P)
      (escape_zero p.d g hg p.star P hp))
    (noninvariant_private G v Q.law Q.law_pos (escape_pos p.d g hg p.star Q hq))

end LiouvilleProblem
