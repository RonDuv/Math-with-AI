import Boundary.Bridge
import Witness.Support
import Witness.Weights

/-! Retain the simultaneous support, cardinality, and the harmonic witness in the conclusion. -/
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem
open Classical Bank Boundary Ray RankTest Tensor.Schedule

/-- A strengthened form of the counterexample, recording a witness to failure
of the Liouville property for the second law. -/
def EightElementExample : Prop :=
  ∃ (G : Type) (_ : Group G) (μ ν : G →₀ ℝ),
    Admissible μ ∧ Admissible ν ∧
    μ.support = ν.support ∧ μ.support.card = 8 ∧ (1 : G) ∈ μ.support ∧
    (∀ s ∈ μ.support, s * s = 1) ∧
    (∀ s, ∃ q : ℚ, (q:ℝ) = μ s) ∧ (∀ s, ∃ q : ℚ, (q:ℝ) = ν s) ∧
    Liouville μ ∧
    ∃ f : G → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧
      (∀ x, f x = ∑ s ∈ ν.support, ν s * f (x * s)) ∧
      ∃ x y, f x ≠ f y

namespace Witness

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V)
variable (P Q : Law (Option Color × Bool))

theorem eight (hp : ∀ a, 0 < P.val a)
    (hi : Function.Injective (fun t => symbol g v (expand t))) :
    (pushed (generator (symbol g v)) P).support.card = 8 := by
  let f : Token → generated (symbol g v) := fun t => generator (symbol g v) (expand t)
  have hf : Function.Injective f := fun _ _ he => hi (congrArg Subtype.val he)
  have he : (pushed (generator (symbol g v)) P).support = Finset.univ.image f := by
    apply Finset.coe_injective
    rw [pushed_range _ _ hp, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨t,ht⟩ := all_letters g v a
      exact ⟨t,Subtype.ext ht⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨expand t,rfl⟩
  rw [he, Finset.card_image_of_injective _ hf, Finset.card_univ]
  norm_num [Token, Color, Fintype.card_prod]

theorem example_of_invariance (hp : ∀ a, 0 < P.val a) (hq : ∀ a, 0 < Q.val a)
    (rp : RationalLaw P) (rq : RationalLaw Q)
    (hi : Function.Injective (fun t => symbol g v (expand t)))
    (hs : ∀ c, g c * g c = 1)
    (hμ : Invariant P (symbol g v)) (hν : ¬ Invariant Q (symbol g v)) :
    EightElementExample := by
  let s := symbol g v
  let μ := pushed (generator s) P
  let ν := pushed (generator s) Q
  have sq := generator_sq s (symbol_sq _ _ hs)
  refine ⟨generated s,_,μ,ν,
    pushed_admissible _ _ hp sq (generator_closure _),
    pushed_admissible _ _ hq sq (generator_closure _),
    (pushed_support _ _ hp).trans (pushed_support _ _ hq).symm,
    eight g v P hp hi, ?_, ?_, ?_, ?_, (liouville_iff_invariant _ _ hp).mpr hμ, ?_⟩
  · change 1 ∈ (↑μ.support : Set (generated s))
    rw [show (↑μ.support : Set (generated s)) = Set.range (generator s) from pushed_range _ _ hp]
    exact ⟨(none,false),Subtype.ext rfl⟩
  · intro x hx
    have hm : x ∈ (↑μ.support : Set (generated s)) := hx
    rw [show (↑μ.support : Set (generated s)) = Set.range (generator s) from pushed_range _ _ hp] at hm
    obtain ⟨a,rfl⟩ := hm
    exact sq _
  · exact fun x => one_event rp (fun l => endpoint (generator s) l = x)
  · exact fun x => one_event rq (fun l => endpoint (generator s) l = x)
  · by_contra hn
    apply hν
    apply (liouville_iff_invariant _ _ hq).mp
    intro f hb hf x y
    exact by_contra fun hxy => hn ⟨f,hb,hf,x,y,hxy⟩

end Witness

theorem EightElementExample.not_stable (h : EightElementExample) : ¬ Stability := by
  intro H
  obtain ⟨G,I,μ,ν,hμ,hν,_,_,_,_,_,_,hl,f,hb,hf,x,y,hxy⟩ := h
  exact hxy (H G μ ν hμ hν hl f hb hf x y)

end LiouvilleProblem
