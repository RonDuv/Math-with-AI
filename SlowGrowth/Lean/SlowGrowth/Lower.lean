import SlowGrowth.Balls
import SlowGrowth.Branch
import SlowGrowth.Isolation

/-! The ordinary word balls of every track group escape every polynomial
bound. The estimates on the lengths of conjugates and the distinctness
of the independent copies are handled by the abstract branch lemma. -/

set_option autoImplicit false
namespace SlowGrowth.Path.Track

theorem nonPolynomial (P : Track) : NonPolynomial (volume P.S) :=
  nonPolynomial_of_branch P.ev P.ev_nil P.ev_app P.ev_rev P.cover
    P.ins P.ins_mul P.ins_inj P.K P.K_ne P.showK P.isolated P.lifts

end SlowGrowth.Path.Track
