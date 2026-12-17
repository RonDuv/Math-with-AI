import Problem
import OrderT.Admissible
import Mathlib.Order.PiLex
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Left ordering and survival for the subgroup of line maps. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

theorem agree_rationals (f g : Lift) (h : ∀ q : ℚ, f q = g q) (t : ℝ) : f t ≤ g t := by
  by_contra! e
  have lt : t < g⁻¹ (f t) := by
    apply g.sm.lt_iff_lt.mp
    rw [Lift.apply_inv]
    exact e
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn lt
  have b := g.sm hq'
  rw [Lift.apply_inv,← h q] at b
  exact (f.sm hq).not_ge b.le

theorem lift_order (K : Subgroup Lift) : LeftOrderable K := by
  obtain ⟨enum, hens⟩ := exists_surjective_nat ℚ
  let code : K → Lex (ℕ → ℝ) := fun f => toLex (fun n => f.val (enum n))
  have hi : Function.Injective code := by
    intro f g h
    have he (q : ℚ) : f.val q = g.val q := by
      obtain ⟨n,rfl⟩ := hens q
      exact congrArg (fun a : Lex (ℕ → ℝ) => a n) h
    apply Subtype.ext
    apply Lift.ext
    intro x
    exact le_antisymm (agree_rationals _ _ he x) (agree_rationals _ _ (fun q => (he q).symm) x)
  refine ⟨fun f g => code f < code g, fun _ => lt_irrefl _,
    fun _ _ _ => lt_trans, fun f g h => lt_or_gt_of_ne (hi.ne h),?_⟩
  intro k f g h
  change Pi.Lex (· < ·) (· < ·) (fun n : ℕ => f.val (enum n))
    (fun n : ℕ => g.val (enum n)) at h
  obtain ⟨i,he,hl⟩ := h
  exact ⟨i,fun j hj => congrArg k.val (he j hj),k.val.sm hl⟩

def eighth : Lift := Lift.rot (1/8)

theorem eighth_central (g : Lift) : g * eighth^8 = eighth^8 * g := by
  have h : eighth^8 = Lift.rot 1 := by
    have a := Lift.rot_zpow (1/8) (8 : ℤ)
    norm_num at a
    exact a
  rw [h]
  ext x
  simp

theorem eighth_infinite (K : Subgroup Lift) (h : eighth ∈ K) : Infinite K := by
  let r : K := ⟨eighth,h⟩
  apply Infinite.of_injective (fun n : ℕ => r^n)
  intro m n hmn
  have he : eighth ^ m = eighth ^ n := by
    simpa only [Subgroup.coe_pow] using congrArg (fun x : K => x.val) hmn
  have pw (a : ℕ) : eighth ^ a = Lift.rot (a*(1/8)) := by
    simpa only [eighth,zpow_natCast,Int.cast_natCast] using Lift.rot_zpow (1/8) (a : ℤ)
  rw [pw,pw] at he
  have a := congrArg (fun f : Lift => f 0) he
  simp only [Lift.rot_apply,zero_add] at a
  exact_mod_cast (show (m : ℝ) = n by linarith)

end OrderT
