import Problem
import Schedule
import Tensor
import Boundary

/-! # Liouville stability fails for symmetric finitely supported generating laws

The two laws use the same eight physical symbols. First choose the geometric
parameters independently of the table entries. Then use the two record laws
of that one graph to choose the entries. Finally pass to the generated group.
-/

set_option autoImplicit false

namespace LiouvilleProblem

theorem solution : ¬ Stability := by
  obtain ⟨p⟩ := Tensor.has_plan
  obtain ⟨T,hg,hL,hp,hq⟩ := p.labels (Ray.TraceCalc.first p.d) (Ray.TraceCalc.second p.d)
  exact Boundary.records_counterexample p.d (p.label T) p.star hg hL hp hq

end LiouvilleProblem
