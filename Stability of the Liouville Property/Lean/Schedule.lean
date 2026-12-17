import Schedule.Advance
import Schedule.Chain
import RankTest
import Exterior.Torus

/-! All parameter choices, including the whole sparse graph, independent
of the subsequent assignment of changes of basis. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Schedule

theorem choose_plan (sep : RankTest.Separated) (tor : HasTori) :
    ∃ u : Plan, RatReal u.d.ε := by
  obtain ⟨ε,he,hr,x,hs,hd,hc⟩ := initial tor
  obtain ⟨a⟩ := chain x hs hd hc (fun z => advance sep tor he hr z)
  exact ⟨a.plan he, hr⟩

theorem rational_plan : ∃ u : Plan, RatReal u.d.ε :=
  choose_plan RankTest.separated hasTori

theorem has_plan : Nonempty Plan :=
  ⟨rational_plan.choose⟩

end LiouvilleProblem.Tensor
