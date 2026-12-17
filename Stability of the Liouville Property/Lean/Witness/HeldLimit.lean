import Witness.Holding
import Witness.Observation
import Witness.WriteGap

/-! The estimator uses the auxiliary law with a hold. Its limit is
    harmonic also for the original walk with zero holding probability. -/
open scoped BigOperators Topology
open Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Seven
open Bank Boundary Ray RankTest Posterior

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V)

def law (W : Charge) := pushed (letter g v) W.law

theorem limit (W : Charge) (hi : Function.Injective (letter g v))
    (hs : ∀ c, g c * g c = 1) :
    ∃ f : generated (symbol g v) → ℝ,
      (∀ x, Tendsto (fun n => test (held (law g v W) (letter g v none)) (letter g v none) n x)
        atTop (𝓝 (f x))) ∧
      (∀ x, |f x| ≤ 1) ∧
      (∀ x, f x = ∑ y ∈ (law g v W).support, law g v W y * f (x*y)) ∧
      (∀ x, f (letter g v none * x) = -f x) ∧
      (Sublinear (twice W).law (Tensor.motion g) →
        ¬ Invariant (joint (twice W).law fair) (symbol g v) → 0 < f 1) := by
  let s := generator (symbol g v)
  have hp := joint_pos _ _ (twice W).law_pos fair_pos
  have sq := generator_sq _ (symbol_sq g v hs)
  have h₁ : s (none,false) = 1 := rfl
  have hm (c : Color) : s (some c,false) = s (some c,true) := rfl
  have h : held (law g v W) (letter g v none) = pushed s (joint (twice W).law fair) :=
    held_eq W s h₁ hm hi
  obtain ⟨f,ht,hb,hh,ho,hf⟩ :=
    test_limit _ s hp (generator_closure _) sq h₁ (sq (none,true))
  refine ⟨f,?_,hb,?_,ho,fun hg hn => hf (gap_write g v _ (twice W).law_pos hg hn)⟩
  · rw [h]
    exact ht
  · exact (harmonic_pushed_iff _ _ W.law_pos _).mpr
      ((harmonic_drop W s h₁ hm f).mpr ((harmonic_pushed_iff _ _ hp _).mp hh))

theorem limit_zero (W : Charge) (hi : Function.Injective (letter g v))
    (hs : ∀ c, g c * g c = 1)
    (hp : Invariant (joint (twice W).law fair) (symbol g v)) (x : generated (symbol g v)) :
    Tendsto (fun n => test (held (law g v W) (letter g v none)) (letter g v none) n x)
      atTop (𝓝 0) := by
  obtain ⟨f,ht,hb,hh,ho,_⟩ := limit g v W hi hs
  have hl := (liouville_drop g v W).mpr hp f ⟨1,hb⟩ hh (letter g v none * x) x
  have he : f x = 0 := by linarith only [hl,ho x]
  rw [← he]
  exact ht _

end LiouvilleProblem.Seven
