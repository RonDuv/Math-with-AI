import Schedule.Basics
import Ray.Law
import Boundary.Writes

/-! Rationality is preserved under normalization, the independent bit and pushforward. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem
open Classical RankTest Tensor.Schedule Bank Boundary Ray

theorem Tensor.Schedule.RatReal.sum {A : Type} [Fintype A] {f : A → ℝ}
    (h : ∀ a, RatReal (f a)) : RatReal (∑ a, f a) := by
  unfold RatReal at *
  choose q hq using h
  exact ⟨∑ a, q a, by simp only [Rat.cast_sum,hq]⟩

namespace Witness

def RationalLaw {A : Type} [Fintype A] (P : Law A) := ∀ a, RatReal (P.val a)

theorem fair_joint {A : Type} [Fintype A] {P : Law A}
    (hp : RationalLaw P) : RationalLaw (joint P fair) :=
  fun a => RatReal.mul (hp a.1) ⟨1/2, by norm_num [fair]⟩

theorem charge (W : Charge) (h : RatReal W.ε) (hw : ∀ b, RatReal (W.w b)) :
    RationalLaw W.law := by
  have hs (s : Option Color) : RatReal (rate W.ε W.w s) := by
    rcases s with _|⟨_|b,t⟩
    · exact h
    · exact ⟨1,by simp [rate]⟩
    · exact hw _
  exact fun s => (hs s).div (RatReal.sum hs)

theorem first {ε : ℝ} (he : 0 < ε) (hr : RatReal ε) :
    RationalLaw (Charge.first ε he).law :=
  charge _ hr fun _ => ⟨1,by simp [Charge.first,chargeP]⟩

theorem second {ε : ℝ} (he : 0 < ε) (hr : RatReal ε) :
    RationalLaw (Charge.second ε he).law := by
  apply charge _ hr
  intro b
  cases b
  · exact ⟨1/8,by norm_num [Charge.second,chargeQ]⟩
  · exact ⟨8,by norm_num [Charge.second,chargeQ]⟩

theorem one_event {A : Type} [Fintype A] {P : Law A} (h : RationalLaw P)
    (p : List A → Prop) : RatReal (P.prob 1 p) := by
  rw [Law.prob, show 1 = 0+1 by rfl, Law.cons]
  refine RatReal.sum (fun a => (h a).mul ?_)
  rw [Law.zero]
  by_cases hp : p [a]
  · exact ⟨1,by simp [bit,hp]⟩
  · exact ⟨0,by simp [bit,hp]⟩

end Witness
end LiouvilleProblem
