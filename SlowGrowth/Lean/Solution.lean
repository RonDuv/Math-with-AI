import SlowGrowth.Layout
import SlowGrowth.Lower
import SlowGrowth.Upper

/-! An affirmative solution of the strict upper growth exponent question. -/

set_option autoImplicit false
namespace SlowGrowth

theorem solution : Question := by
  obtain ⟨P, θ, C, hθ, hs, ht⟩ := Path.good_track
  exact ⟨P.G, inferInstance, P.S, P.generates, P.nonPolynomial, P.below θ C hθ hs ht⟩

end SlowGrowth
