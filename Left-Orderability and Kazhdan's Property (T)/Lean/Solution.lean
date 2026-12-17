import Problem
import OrderT.Index
import OrderT.Weights
import OrderT.Localize
import OrderT.Assembly

/-! The affirmative answer to Problem 34. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

theorem solution : Question := by
  obtain ⟨A,inst,e,a,b,W,R,ma,mb,mW,mR,ab,Wa,Wb,Ra,Rb,ha⟩ := index_exists
  let s : Fin 4 → Equiv.Perm A := ![a,b,W,R]
  have hs : ∀ i, StrictMono (s i) := by
    intro i
    fin_cases i
    · exact ma
    · exact mb
    · exact mW
    · exact mR
  have hr : Relations s := ⟨ab,Wa,Wb,Ra,Rb⟩
  obtain ⟨D⟩ := slots_nonempty e s hs ha
  have hl : D.l e ≤ 1 := by linarith [D.x_nonneg e,D.right_le e]
  choose k c hk hc h using fun i =>
    localize (x := D.x e) D.l_base hl (frag_span i).1 (frag_span i).2
  exact D.witness hr k c hk hc h

end OrderT
