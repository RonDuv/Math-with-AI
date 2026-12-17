import RankTest.Probability
import Boundary.Information

/-!
# Entropy of finite observations

An observation is any function of a finite word. Values need not lie in
a finite or countable type. All sums over values can be taken over any
finite set containing the possible observations.
-/

open scoped BigOperators
open Finset Real
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank

variable {A X Y : Type} [Fintype A] (P : Law A) (Z : List A → X) (n : ℕ)

def mass (x : X) : ℝ := P.prob n fun l => Z l = x

def outcomes : Finset X := univ.image fun l : Fin n → A => Z (List.ofFn l)

def entropy : ℝ := P.E n fun l => -log (mass P Z n (Z l))

/-- Arbitrarily small average entropy along finite words. -/
def Sublinear : Prop := ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, entropy P Z m < ε * m

theorem mass_nonneg (x : X) : 0 ≤ mass P Z n x := by
  unfold mass Law.prob
  rw [← P.const n 0]
  exact P.mono _ fun _ _ => bit_nonneg _

theorem mem_outcomes (l : List A) (h : l.length = n) : Z l ∈ outcomes Z n := by
  subst n
  exact mem_image.mpr ⟨l.get, mem_univ _, by simp⟩

theorem sum_mass_eq {s : Finset X} (h : outcomes Z n ⊆ s) (f : X → ℝ) :
    ∑ x ∈ s, mass P Z n x * f x = P.E n (fun l => f (Z l)) := by
  have he (x : X) : mass P Z n x * f x = P.E n (fun l => f x * bit (Z l = x)) := by
    rw [P.mul, mul_comm]
    rfl
  simp_rw [he]
  rw [← P.sum n s (fun x l => f x * bit (Z l = x))]
  apply P.congr
  intro l hl
  simp [bit, mul_ite, h (mem_outcomes Z n l hl)]

theorem sum_mass {s : Finset X} (h : outcomes Z n ⊆ s) :
    ∑ x ∈ s, mass P Z n x = 1 := by
  simpa [P.const] using sum_mass_eq P Z n h fun _ => 1

theorem entropy_sum {s : Finset X} (h : outcomes Z n ⊆ s) :
    ∑ x ∈ s, mass P Z n x * -log (mass P Z n x) = entropy P Z n :=
  sum_mass_eq P Z n h fun x => -log (mass P Z n x)

theorem entropy_zero : entropy P Z 0 = 0 := by
  simp [entropy, mass, Law.prob, P.zero, bit]

theorem mass_injective {i : X → Y} (hi : Function.Injective i) (x : X) :
    mass P (i ∘ Z) n (i x) = mass P Z n x := by
  simp [mass, hi.eq_iff]

theorem entropy_injective {i : X → Y} (hi : Function.Injective i) :
    entropy P (i ∘ Z) n = entropy P Z n := by
  unfold entropy
  apply P.congr
  intro l _
  rw [Function.comp_apply, mass_injective P Z n hi]

theorem mass_cons (x : X) :
    mass P Z (n+1) x = ∑ a, P.val a * mass P (fun l => Z (a::l)) n x := by
  simp [mass, Law.prob, P.cons]

theorem mass_cond_le (a : A) (x : X) :
    P.val a * mass P (fun l => Z (a::l)) n x ≤ mass P Z (n+1) x := by
  rw [mass_cons]
  exact single_le_sum (f := fun b => P.val b * mass P (fun l => Z (b::l)) n x)
    (fun b _ => mul_nonneg (P.nonneg b) (mass_nonneg P _ _ _))
    (mem_univ a)

theorem mass_cond_pos (hP : ∀ a, 0 < P.val a) (a : A) (x : X)
    (h : 0 < mass P (fun l => Z (a::l)) n x) : 0 < mass P Z (n+1) x :=
  lt_of_lt_of_le (mul_pos (hP a) h) (mass_cond_le P Z n a x)

theorem outcomes_cons (a : A) :
    outcomes (fun l => Z (a::l)) n ⊆ outcomes Z (n+1) := by
  intro x hx
  obtain ⟨l, _, rfl⟩ := mem_image.mp hx
  exact mem_outcomes Z _ _ (by simp)

def gain (a : A) : ℝ :=
  divergence (outcomes Z (n+1)) (mass P (fun l => Z (a::l)) n) (mass P Z (n+1))

theorem gain_nonneg (hP : ∀ a, 0 < P.val a) (a : A) : 0 ≤ gain P Z n a :=
  divergence_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _) (mass_cond_pos P Z n hP a)
    (sum_mass _ _ _ (outcomes_cons _ _ _)) (sum_mass _ _ _ (Subset.refl _))

theorem gain_lower (hP : ∀ a, 0 < P.val a) (a : A)
    {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    (P.E n (fun l => f (Z (a::l))) - P.E (n+1) (fun l => f (Z l)))^2 ≤
      gain P Z n a * (4 * C^2) := by
  have h := divergence_lower (mass_nonneg _ _ _) (mass_nonneg _ _ _)
    (mass_cond_pos P Z n hP a) (sum_mass _ _ _ (outcomes_cons _ _ _))
    (sum_mass _ _ _ (Subset.refl _)) hf
  rwa [sum_mass_eq _ _ _ (outcomes_cons _ _ _), sum_mass_eq _ _ _ (Subset.refl _)] at h

theorem gain_upper (hP : ∀ a, 0 < P.val a) (a : A) :
    ∃ f : X → ℝ, (∀ x, |f x| ≤ 1) ∧ P.val a * gain P Z n a ≤
      P.E n (fun l => f (Z (a::l))) - P.E (n+1) (fun l => f (Z l)) := by
  obtain ⟨f, hf, h⟩ := divergence_upper (mass_nonneg _ _ _) (hP a)
    (mass_cond_le P Z n a) (outcomes Z (n+1))
  rw [sum_mass_eq _ _ _ (outcomes_cons _ _ _), sum_mass_eq _ _ _ (Subset.refl _)] at h
  exact ⟨f,hf,h⟩

theorem gain_identity (a : A) :
    gain P Z n a = P.E n (fun l => -log (mass P Z (n+1) (Z (a::l)))) -
      entropy P (fun l => Z (a::l)) n := by
  rw [← sum_mass_eq P (fun l => Z (a::l)) n (outcomes_cons _ _ _)
    (fun x => -log (mass P Z (n+1) x)), ← entropy_sum _ _ _ (outcomes_cons _ _ _),
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem entropy_increments :
    entropy P Z (n+1) = ∑ a, P.val a *
      (gain P Z n a + entropy P (fun l => Z (a::l)) n) := by
  simp_rw [gain_identity, sub_add_cancel]
  exact P.cons _ _

end LiouvilleProblem.Boundary
