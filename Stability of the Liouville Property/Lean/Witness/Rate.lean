import Witness.Slope
import Ray.Law

/-! Changing the write rate changes the law by mixing in writes. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Frequency
open Bank Ray Tensor RankTest

variable {A : Type} [Fintype A] {P Q : Law (Option A)} {q : ℝ}

theorem mix_of_motion (h : ∀ c, Q.val (some c) = q * P.val (some c))
    (hp : 0 < q) (hq : q ≤ 1) : Mix P Q q := by
  have hP := P.norm
  have hQ := Q.norm
  rw [Fintype.sum_option] at hP hQ
  simp only [h, ← Finset.mul_sum] at hQ
  have he : Q.val none = q * P.val none + (1-q) := by
    linarith only [hQ, congrArg (fun z => q*z) hP]
  refine ⟨hp,hq,?_⟩
  intro f
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [h, he, mul_assoc, ← Finset.mul_sum]
  ring

theorem mix_charges {U W : Charge} (ha : U.w = W.w) (hm : U.M ≤ W.M) :
    Mix U.law W.law (U.M / W.M) := by
  refine mix_of_motion (fun c => ?_) (div_pos U.total_pos W.total_pos)
    ((div_le_one W.total_pos).mpr hm)
  have he : rate U.ε U.w (some c) = rate W.ε W.w (some c) := by
    rcases c with ⟨_|b,t⟩ <;> simp [rate,ha]
  change rate W.ε W.w (some c) / W.M = _ * (rate U.ε U.w (some c) / U.M)
  rw [he]
  have hu := U.total_pos
  have hw := W.total_pos
  field_simp

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V)

/-- Positivity of the infimum of the physical survival probabilities is
    independent of the positive write rate, with all six motion rates fixed. -/
theorem charge_iff (U W : Charge) (ha : U.w = W.w) :
    Positive g v U.law ↔ Positive g v W.law := by
  rcases le_total U.M W.M with le|ge
  · exact positive_iff g v (mix_charges ha le) (U.law_pos _) (W.law_pos _)
  · exact (positive_iff g v (mix_charges ha.symm ge) (W.law_pos _) (U.law_pos _)).symm

end LiouvilleProblem.Frequency
