import Witness.Group

/-! A bounded harmonic function must distinguish the identity and the write
after a suitable left translation if the projected entropy vanishes and
the original walk fails generator invariance. -/

open scoped BigOperators
open Equiv Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Posterior
open Classical Bank RankTest Boundary Ray Witness

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V) (P : Law (Option Color))

theorem gap_write (hP : ∀ i, 0 < P.val i) (hh : Sublinear P (Tensor.motion g))
    (hn : ¬ Invariant (joint P fair) (symbol g v)) :
    ∃ h : generated (symbol g v) → ℝ, (∃ C : ℝ, ∀ y, |h y| ≤ C) ∧
      Harmonic (joint P fair) (generator (symbol g v)) h ∧
      h 1 ≠ h (generator (symbol g v) (none,true)) := by
  by_contra h
  apply hn
  rintro f ⟨C,hC⟩ hf x a
  have hi (z : Perm V) : f (z * shift v) = f z := by
    let k (y : generated (symbol g v)) := f (z * (y : Perm V))
    have hk : Harmonic (joint P fair) (generator (symbol g v)) k := by
      intro y
      simpa only [k,step,Subgroup.coe_mul,generator_val,mul_assoc] using hf (z * (y : Perm V))
    have he : k 1 = k (generator (symbol g v) (none,true)) :=
      by_contra fun hne => h ⟨k,⟨C,fun _ => hC _⟩,hk,hne⟩
    simpa only [k,generator_val,Subgroup.coe_one,mul_one,symbol] using he.symm
  rcases a with ⟨_|a,b⟩
  · cases b
    · simp [symbol]
    · exact hi _
  · have he : endpoint (projection g) = Tensor.motion g := funext (endpoint_projection g)
    rw [← he] at hh
    have hk := invariant_of_sublinear P (projection g) hP hh _
      ⟨C, fun B => hC (x * linear B)⟩ (projected_harmonic g v P hi hf x) 1 (some a)
    simpa only [symbol,one_mul,projection,linear_one,mul_one] using hk

private theorem write_fiber (hi : Function.Injective (fun t => symbol g v (expand t)))
    (b : Bool) (a : Option Color × Bool)
    (he : generator (symbol g v) a = generator (symbol g v) (none,b)) : a = (none,b) := by
  have h := congrArg Subtype.val he
  rcases a with ⟨_|c,d⟩
  · cases b <;> cases d
    · rfl
    · exact absurd (hi (a₁ := none) (a₂ := some none) h) (by simp)
    · exact absurd (hi (a₁ := some none) (a₂ := none) h) (by simp)
    · rfl
  · cases b
    · exact absurd (hi (a₁ := some (some c)) (a₂ := some none) h) (by simp)
    · exact absurd (hi (a₁ := some (some c)) (a₂ := none) h) (by simp)

theorem write_mass (hi : Function.Injective (fun t => symbol g v (expand t))) (b : Bool) :
    pushed (generator (symbol g v)) (joint P fair) (generator (symbol g v) (none,b)) =
      P.val none * (1/2) := by
  rw [pushed_apply, mass, Law.prob, Law.cons _ 0]
  simp only [Law.zero,endpoint_cons,endpoint_nil,mul_one]
  rw [sum_eq_single_of_mem (none,b) (mem_univ _)]
  · simp [bit,joint,fair]
  · intro a _ hne
    have hn : generator (symbol g v) a ≠ generator (symbol g v) (none,b) :=
      fun he => hne (write_fiber g v hi b a he)
    simp [bit,hn]

end LiouvilleProblem.Posterior

