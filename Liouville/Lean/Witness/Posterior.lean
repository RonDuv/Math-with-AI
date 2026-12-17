import Witness
import Witness.Observation
import Witness.WriteGap

/-! A bounded nonconstant harmonic function specified by finite endpoint probabilities. -/

open scoped BigOperators Topology
open Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem
open Classical RankTest Ray Boundary Witness

/-- The same finite-time prescription converges to zero for the first law
and separates two specified starting points for the second. -/
def PosteriorExample : Prop :=
  ∃ (G : Type) (_ : Group G) (μ ν : G →₀ ℝ) (w : G),
    Admissible μ ∧ Admissible ν ∧
    μ.support = ν.support ∧ μ.support.card = 8 ∧ (1 : G) ∈ μ.support ∧
    (∀ s ∈ μ.support, s * s = 1) ∧
    (∀ s, ∃ q : ℚ, (q:ℝ) = μ s) ∧ (∀ s, ∃ q : ℚ, (q:ℝ) = ν s) ∧
    w ∈ μ.support ∧ w ≠ 1 ∧ μ w = μ 1 ∧ ν w = ν 1 ∧ Liouville μ ∧
    (∀ x, Tendsto (fun n => Posterior.test μ w n x) atTop (𝓝 0)) ∧
    ∃ f : G → ℝ, (∀ x, Tendsto (fun n => Posterior.test ν w n x) atTop (𝓝 (f x))) ∧
      (∀ x, |f x| ≤ 1) ∧ (∀ x, f x = ∑ y ∈ ν.support, ν y * f (x*y)) ∧
      (∀ x, f (w*x) = -f x) ∧ 0 < f 1 ∧ f w < 0

namespace Posterior
open Bank

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V) (P Q : Law (Option Color))

theorem example_of_gap (hP : ∀ a, 0 < P.val a) (hQ : ∀ a, 0 < Q.val a)
    (rP : RationalLaw P) (rQ : RationalLaw Q)
    (hi : Function.Injective (fun t => symbol g v (expand t))) (hs : ∀ c, g c * g c = 1)
    (hμ : Invariant (joint P fair) (symbol g v))
    (hν : ¬ Invariant (joint Q fair) (symbol g v)) (hh : Sublinear Q (Tensor.motion g)) :
    PosteriorExample := by
  let s := symbol g v
  let μ := pushed (generator s) (joint P fair)
  let ν := pushed (generator s) (joint Q fair)
  let w := generator s (none,true)
  have hp := joint_pos _ _ hP fair_pos
  have hq := joint_pos _ _ hQ fair_pos
  have sq := generator_sq s (symbol_sq _ _ hs)
  have hid : generator s (none,false) = 1 := Subtype.ext rfl
  have hw : w * w = 1 := sq _
  have hm : (↑μ.support : Set (generated s)) = Set.range (generator s) := pushed_range _ _ hp
  have hL : Liouville μ := (liouville_iff_invariant _ _ hp).mpr hμ
  obtain ⟨f,hf,hb,hu,ho,_⟩ := test_limit _ (generator s) hp (generator_closure s) sq hid hw
  have hz (x : generated s) : f x = 0 := by
    linarith only [hL f ⟨1,hb⟩ hu (w*x) x, ho x]
  obtain ⟨k,hk,hb',hu',ho',hd'⟩ := test_limit _ (generator s) hq (generator_closure s) sq hid hw
  have h1 := hd' (gap_write g v Q hQ hh hν)
  have hw' : k w < 0 := by
    have hk1 := ho' 1
    rw [mul_one] at hk1
    exact hk1.trans_lt (neg_neg_of_pos h1)
  refine ⟨generated s,_,μ,ν,w,
    pushed_admissible _ _ hp sq (generator_closure _),
    pushed_admissible _ _ hq sq (generator_closure _),
    (pushed_support _ _ hp).trans (pushed_support _ _ hq).symm,
    eight g v _ hp hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL, ?_,
    k,hk,hb',hu',ho',h1,hw'⟩
  · change 1 ∈ (↑μ.support : Set (generated s))
    rw [hm]
    exact ⟨(none,false),hid⟩
  · intro x hx
    have hu : x ∈ (↑μ.support : Set (generated s)) := hx
    rw [hm] at hu
    obtain ⟨a,rfl⟩ := hu
    exact sq _
  · exact fun x => one_event (fair_joint rP) (fun l => endpoint (generator s) l = x)
  · exact fun x => one_event (fair_joint rQ) (fun l => endpoint (generator s) l = x)
  · change w ∈ (↑μ.support : Set (generated s))
    rw [hm]
    exact ⟨(none,true), rfl⟩
  · intro he
    exact h1.not_ge (he ▸ hw'.le)
  · exact (write_mass g v P hi true).trans (write_mass g v P hi false).symm
  · exact (write_mass g v Q hi true).trans (write_mass g v Q hi false).symm
  · intro x
    rw [← hz x]
    exact hf _

end Posterior

theorem posterior_example : PosteriorExample := by
  obtain ⟨p, hr⟩ := Tensor.rational_plan
  obtain ⟨T,hg,hL,hp,hq⟩ := p.labels (TraceCalc.first p.d) (TraceCalc.second p.d)
  let g := p.label T
  let G := colors p.d g hg
  let v := atOrigin (J:=Tensor.Cycle p.C) p.star
  let P := Charge.first p.d.ε p.d.ε_pos
  let Q := Charge.second p.d.ε p.d.ε_pos
  exact Posterior.example_of_gap G v P.law Q.law P.law_pos Q.law_pos
    (Witness.first p.d.ε_pos hr) (Witness.second p.d.ε_pos hr)
    (distinct p.d.ray (Ray.mark g) (Ray.rev g hg) (both_kinds p.d) p.star_ne)
    (color_sq p.d.ray (Ray.mark g) (Ray.rev g hg))
    (invariant_private G v P.law P.law_pos (schedule_entropy p.d g hg hL P)
      (escape_zero p.d g hg p.star P hp))
    (noninvariant_private G v Q.law Q.law_pos (escape_pos p.d g hg p.star Q hq))
    (schedule_entropy p.d g hg hL Q)

end LiouvilleProblem

