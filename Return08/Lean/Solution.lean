import Return08.Bridge

/-! The universal 3/2 bound for the marked groups of Problem.lean. -/

set_option autoImplicit false
namespace Return08

/-- Every admitted walk satisfies the requested bound at its exact rate. -/
theorem solution : Question := by
  intro G inst S hm hr
  have hd := degree_pos hm
  have hg := sub_pos.mpr hr
  exact return_from_green hm hr (128 * (S.card : ℝ)^3 / (1 - spectralRadius S)^3)
    (by positivity) (discounted_bound hm hr)

end Return08
