import Boundary.Generated
import Boundary.Private
import Problem

/-!
# Bridge from private writes to the stability question

The two measures are pushed forward from strictly positive laws on exactly
the same alphabet, into the same subgroup of affine permutations. Each
letter is an involution. Coincident letters are automatically combined.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank

variable {A G : Type} [Fintype A] [Group G] (s : A → G) (P : Law A)

def pushed : G →₀ ℝ :=
  Finsupp.onFinset (outcomes (endpoint s) 1) (mass P (endpoint s) 1) fun x hx =>
    by_contra fun hn => hx (mass_eq_zero P (endpoint s) 1 x hn)

theorem pushed_apply (x : G) : pushed s P x = mass P (endpoint s) 1 x := rfl

theorem pushed_support (hP : ∀ a, 0 < P.val a) :
    (pushed s P).support = outcomes (endpoint s) 1 := by
  ext x
  rw [Finsupp.mem_support_iff, pushed_apply]
  constructor
  · exact fun hx => by_contra fun hn => hx (mass_eq_zero P _ _ _ hn)
  · exact fun hx => (mass_pos P hP _ _ x hx).ne'

theorem pushed_range (hP : ∀ a, 0 < P.val a) :
    (↑(pushed s P).support : Set G) = Set.range s := by
  rw [pushed_support _ _ hP]
  ext x
  constructor
  · intro hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    exact ⟨l 0, by simp [List.ofFn_succ]⟩
  · rintro ⟨a,rfl⟩
    exact mem_image.mpr ⟨fun _ => a,mem_univ _,by simp [List.ofFn_succ]⟩

theorem pushed_sum (hP : ∀ a, 0 < P.val a) (f : G → ℝ) :
    (∑ x ∈ (pushed s P).support, pushed s P x * f x) = ∑ a, P.val a * f (s a) := by
  rw [pushed_support _ _ hP]
  simp_rw [pushed_apply]
  rw [sum_mass_eq _ _ _ (Subset.refl _)]
  rw [P.cons 0]
  simp [Law.zero]

theorem pushed_admissible (hP : ∀ a, 0 < P.val a) (hs : ∀ a, s a * s a = 1)
    (ht : Subgroup.closure (Set.range s) = ⊤) : Admissible (pushed s P) := by
  have he (x : G) (hx : pushed s P x ≠ 0) : x⁻¹ = x := by
    have h : x ∈ (↑(pushed s P).support : Set G) := Finsupp.mem_support_iff.2 hx
    rw [pushed_range _ _ hP] at h
    obtain ⟨a,rfl⟩ := h
    exact inv_eq_of_mul_eq_one_left (hs a)
  refine ⟨mass_nonneg _ _ _, ?_, ?_, ?_⟩
  · simpa [P.norm] using pushed_sum s P hP (fun _ => 1)
  · intro x
    by_cases hx : pushed s P x = 0
    · by_cases hy : pushed s P x⁻¹ = 0
      · rw [hx,hy]
      · have ht := he _ hy
        rw [inv_inv] at ht
        exact congrArg (pushed s P) ht.symm
    · rw [he x hx]
  · rw [pushed_range _ _ hP, ht]

theorem harmonic_pushed_iff (hP : ∀ a, 0 < P.val a) (f : G → ℝ) :
    (∀ x, f x = ∑ y ∈ (pushed s P).support, pushed s P y * f (x * y)) ↔ Harmonic P s f := by
  unfold Harmonic step
  exact forall_congr' fun x => by rw [pushed_sum s P hP (fun y => f (x * y))]

theorem liouville_iff_invariant (hP : ∀ a, 0 < P.val a) :
    Liouville (pushed (generator s) P) ↔ Invariant P s := by
  constructor
  · intro h
    apply invariant_ambient
    exact fun f hb hf x a =>
      h f hb ((harmonic_pushed_iff _ _ hP _).2 hf) (x * generator s a) x
  · intro h f hb hf
    exact constant_of_invariant _ _ (invariant_generated _ _ h) (generator_closure s)
      hb ((harmonic_pushed_iff _ _ hP _).1 hf)

theorem not_stability (Q : Law A) (hP : ∀ a, 0 < P.val a) (hQ : ∀ a, 0 < Q.val a)
    (hs : ∀ a, s a * s a = 1) (hi : Invariant P s) (hn : ¬ Invariant Q s) :
    ¬ Stability := by
  intro h
  apply hn
  apply (liouville_iff_invariant s Q hQ).mp
  exact h (generated s) (pushed (generator s) P) (pushed (generator s) Q)
    (pushed_admissible _ _ hP (generator_sq s hs) (generator_closure s))
    (pushed_admissible _ _ hQ (generator_sq s hs) (generator_closure s))
    ((liouville_iff_invariant s P hP).mpr hi)

open RankTest Tensor

theorem private_counterexample {V : Type} [AddCommGroup V] [Module F V]
    (P Q : Law (Option A)) (g : A → Tensor.Aut V) (v : V)
    (hP : ∀ a, 0 < P.val a) (hQ : ∀ a, 0 < Q.val a)
    (hs : ∀ a, g a * g a = 1) (hh : Sublinear P (motion g))
    (hp : ∀ ε : ℝ, 0 < ε → ∃ n, P.E n (survives g v) < ε)
    (hq : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ Q.E n (survives g v)) : ¬ Stability :=
  not_stability (symbol g v) (joint P fair) (joint Q fair)
    (joint_pos _ _ hP fair_pos) (joint_pos _ _ hQ fair_pos) (symbol_sq _ _ hs)
    (invariant_private g v P hP hh hp) (noninvariant_private g v Q hQ hq)

end LiouvilleProblem.Boundary
