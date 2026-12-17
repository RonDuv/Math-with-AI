import IET35.Improve
import IET35.Sparse

set_option autoImplicit false
namespace IET35

/-- No pair of ordinary interval exchange transformations of [0,1)
generates a free group of rank two on those generators. -/
theorem solution : ¬ IET35.Question := by
  rintro ⟨p, hp, hinj⟩
  obtain ⟨B⟩ := book_exists p hp
  obtain ⟨μ, hi, hg⟩ := gap_of_faithful (evaluate p) B.poly pickComm hinj
  exact no_gap B hi hg

end IET35
