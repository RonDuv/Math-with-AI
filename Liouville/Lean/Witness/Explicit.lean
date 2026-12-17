import Witness
import Witness.Rate
import Witness.Seven

/-! A uniform law on seven nonidentity involutions and an explicit
    reweighting of exactly the same generators. -/
open scoped BigOperators Topology
open Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem
open Bank RankTest Ray Boundary Witness Frequency

theorem seven_example : SevenExample := by
  obtain ⟨p⟩ := Tensor.has_plan
  obtain ⟨T,hg,hL,hp,hq⟩ := p.labels (TraceCalc.first p.d) (TraceCalc.second p.d)
  let g := p.label T
  let G := colors p.d g hg
  let v := atOrigin (J:=Tensor.Cycle p.C) p.star
  let P := Charge.first p.d.ε p.d.ε_pos
  let Q := Charge.second p.d.ε p.d.ε_pos
  refine Seven.of_invariance G v
    (distinct p.d.ray (Ray.mark g) (Ray.rev g hg) (both_kinds p.d) p.star_ne)
    (color_sq p.d.ray (Ray.mark g) (Ray.rev g hg)) ?_ ?_ ?_
  · intro ε h
    let W := Charge.first ε h
    apply invariant_private G v W.law W.law_pos (schedule_entropy p.d g hg hL W)
    rw [vanish_iff, ← charge_iff G v P W rfl, ← vanish_iff]
    exact escape_zero p.d g hg p.star P hp
  · intro ε h
    let W := Charge.second ε h
    apply noninvariant_private G v W.law W.law_pos
    exact (charge_iff G v Q W rfl).mp (escape_pos p.d g hg p.star Q hq)
  · exact fun ε h => schedule_entropy p.d g hg hL (Charge.second ε h)

def UniformExample : Prop :=
  ∃ (G : Type) (_ : Group G) (s : Fin 7 → G) (μ ν : G →₀ ℝ),
    Function.Injective s ∧ (∀ i, s i ≠ 1) ∧ (∀ i, s i * s i = 1) ∧
    Admissible μ ∧ Admissible ν ∧ (↑μ.support : Set G) = Set.range s ∧
    μ.support = ν.support ∧ μ.support.card = 7 ∧
    (∀ i, μ (s i) = 1/7) ∧
    (∀ i, ν (s i) = (![8,8,1,1,64,64,8] : Fin 7 → ℝ) i / 154) ∧
    Liouville μ ∧ ¬ Liouville ν ∧
    (∀ x, Tendsto (fun n => Posterior.test (Seven.held μ (s 6)) (s 6) n x) atTop (𝓝 0)) ∧
    ∃ f : G → ℝ,
      (∀ x, Tendsto (fun n => Posterior.test (Seven.held ν (s 6)) (s 6) n x) atTop (𝓝 (f x))) ∧
      (∀ x, |f x| ≤ 1) ∧
      (∀ x, f x = ∑ y ∈ ν.support, ν y * f (x*y)) ∧
      (∀ x, f (s 6 * x) = -f x) ∧ 0 < f 1 ∧ f (s 6) < 0

namespace Seven

/-- Two line colors, two slow-cycle colors, two fast-cycle colors and the write. -/
def order : Fin 7 → Option Color :=
  ![some (none,false), some (none,true), some (some false,false),
    some (some false,true), some (some true,false), some (some true,true), none]

theorem ordered : Function.Bijective order := by
  constructor
  · exact (by decide : ∀ i j, order i = order j → i = j)
  · rintro (_|⟨_|(_|_),(_|_)⟩)
    · exact ⟨6,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩

end Seven

theorem SevenExample.uniform (h : SevenExample) : UniformExample := by
  obtain ⟨G,I,s,hi,hn,hs,h⟩ := h
  obtain ⟨μ,ν,hμ,hν,hm,he,hc,hu,hv,hl,hf,ht⟩ := h 1 1 zero_lt_one zero_lt_one
  refine ⟨G,I,s ∘ Seven.order,μ,ν,hi.comp Seven.ordered.1,fun _ => hn _,fun _ => hs _,
    hμ,hν,?_,he,hc,?_,?_,hl,hf,ht⟩
  · rw [hm, Set.range_comp, Set.range_eq_univ.mpr Seven.ordered.2, Set.image_univ]
  · intro i
    rw [Function.comp_apply, hu]
    fin_cases i <;> norm_num [Seven.order,rate,chargeP]
  · intro i
    rw [Function.comp_apply, hv]
    fin_cases i <;> norm_num [Seven.order,rate,chargeQ]

theorem uniform_example : UniformExample := seven_example.uniform

end LiouvilleProblem
