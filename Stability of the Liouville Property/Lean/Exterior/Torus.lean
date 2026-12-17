import Exterior.TorusWalk

/-! # Arbitrarily small cumulative excess in the return probabilities on all tori

One letter adds P independent triples of differences of fair bits. A final
orientation bit ensures the inverse-letter identity in the tensor interface.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor

namespace CycleEnergy

theorem uniform_orientation {U : Type} [Fintype U] [Nonempty U] (f : U × Bool → ℝ) :
    (Law.uniform (U × Bool)).E f = ((Law.uniform U).E (fun a => f (a,true)) +
      (Law.uniform U).E (fun a => f (a,false))) / 2 := by
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [Law.E_eq_sum, Law.E_eq_sum, Law.E_eq_sum, Fintype.sum_prod_type]
  simp only [Law.uniform, Nat.card_prod, hb, Fintype.sum_bool, Nat.cast_mul, Nat.cast_ofNat]
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_inv_rev]
  ring

variable (m : ℕ) [NeZero m]

theorem unsigned_law (P j : ℕ) (x : TorusGroup m) :
    (Law.uniform (Packet P)).E (fun a => kernel m j (x - reduce m (unsigned a))) =
      kernel m (j+P) x := by
  have he (a : Packet P) : reduce m (unsigned a) = ∑ i, reduce m (delta (a i)) := by
    funext t
    simp only [reduce, unsigned, Finset.sum_apply, Int.cast_sum]
  simp_rw [he]
  rw [uniform_iid]
  simpa only [Nat.mul_one] using iterate (Law.uniform Roll) (fun a => reduce m (delta a))
    (kernel m) 1 (delta_law m) P j x

theorem jump_law (P j : ℕ) (x : TorusGroup m) :
    (Law.uniform (Packet P × Bool)).E (fun z => kernel m j (x - reduce m (jump z))) =
      kernel m (j+P) x := by
  rw [uniform_orientation]
  have he (a : Packet P) : x - reduce m (jump (a,false)) = -(-x - reduce m (unsigned a)) := by
    funext t
    simp [jump,reduce,sub_eq_add_neg,add_comm]
  simp only [he, kernel_neg]
  change ((Law.uniform (Packet P)).E (fun a => kernel m j (x - reduce m (unsigned a))) +
    (Law.uniform (Packet P)).E (fun a => kernel m j (-x - reduce m (unsigned a)))) / 2 = _
  rw [unsigned_law, unsigned_law, kernel_neg]
  ring

theorem jump_probability (P n : ℕ) (x : TorusGroup m) :
    ((Law.uniform (Packet P × Bool)).iid n).E
      (fun z => flag ((∑ i, reduce m (jump (z i))) = x)) = kernel m (n*P) x := by
  have h := iterate (Law.uniform (Packet P × Bool)) (fun z => reduce m (jump z))
    (kernel m) P (jump_law m P) n 0 x
  simp only [kernel_zero, sub_eq_zero, Nat.zero_add] at h
  simpa only [eq_comm] using h

end CycleEnergy

open CycleEnergy

/-- The alphabet and integer increments depend on the tolerance alone. -/
theorem hasTori : HasTori := by
  intro δ hδ
  obtain ⟨P,hP⟩ := exists_nat_gt (64/δ)
  have hp' : 0 < P := by exact_mod_cast (show (0:ℝ) < P from (by positivity : 0 < 64/δ).trans hP)
  have hd : 64 ≤ (P : ℝ)*δ := ((div_lt_iff₀ hδ).mp hP).le
  refine ⟨{
    A := Packet P
    P := P
    jump := jump
    inverse := jump_flip
    bounded := jump_le
    estimate := ?_
  }⟩
  intro m hm
  refine ⟨fun k => (peak m ((k+1)*P))^3,peak_sum m hp' hd,?_⟩
  intro k t
  rw [jump_probability]
  exact kernel_bound _ _ _

end LiouvilleProblem.Tensor
