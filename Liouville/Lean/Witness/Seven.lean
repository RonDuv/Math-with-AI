import Witness.HeldLimit

/-! A fixed group with seven distinct nonidentity involutions supports both
families of laws for every pair of positive real write rates. -/

open scoped BigOperators Topology
open Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem
open Classical Bank Boundary Ray RankTest

def SevenExample : Prop :=
  ∃ (G : Type) (_ : Group G) (s : Option Ray.Color → G),
    Function.Injective s ∧ (∀ a, s a ≠ 1) ∧ (∀ a, s a * s a = 1) ∧
    ∀ t u : ℝ, 0 < t → 0 < u → ∃ μ ν : G →₀ ℝ,
      Admissible μ ∧ Admissible ν ∧ (↑μ.support : Set G) = Set.range s ∧
      μ.support = ν.support ∧ μ.support.card = 7 ∧
      (∀ a, μ (s a) = Ray.rate t Ray.chargeP a / (6+t)) ∧
      (∀ a, ν (s a) = Ray.rate u Ray.chargeQ a / (73/4+u)) ∧
      Liouville μ ∧ ¬ Liouville ν ∧
      (∀ x, Tendsto (fun n => Posterior.test (Seven.held μ (s none)) (s none) n x) atTop (𝓝 0)) ∧
      ∃ f : G → ℝ,
        (∀ x, Tendsto (fun n => Posterior.test (Seven.held ν (s none)) (s none) n x)
          atTop (𝓝 (f x))) ∧
        (∀ x, |f x| ≤ 1) ∧
        (∀ x, f x = ∑ y ∈ ν.support, ν y * f (x*y)) ∧
        (∀ x, f (s none * x) = -f x) ∧ 0 < f 1 ∧ f (s none) < 0

namespace Seven

private theorem card_seven {G : Type} [Group G] {s : Option Color → G}
    (hi : Function.Injective s) (W : Charge) : (pushed s W.law).support.card = 7 := by
  have he : (pushed s W.law).support = Finset.univ.image s := by
    apply Finset.coe_injective
    rw [pushed_range _ _ W.law_pos, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [he, Finset.card_image_of_injective _ hi, Finset.card_univ]
  norm_num [Color, Fintype.card_prod]

private theorem total_first (t : ℝ) : total t chargeP = 6+t := by
  norm_num [total, Color, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, rate, chargeP]
  ring

private theorem total_second (u : ℝ) : total u chargeQ = 73/4+u := by
  norm_num [total, Color, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, rate, chargeQ]
  ring

variable {V : Type} [AddCommGroup V] [Module F V]
variable (g : Color → Tensor.Aut V) (v : V)

private theorem letter_val (a : Option Color) :
    (letter g v a : Equiv.Perm V) = symbol g v (Witness.expand (a.map some)) := by
  cases a <;> rfl

private theorem letter_injective
    (hi : Function.Injective (fun t => symbol g v (Witness.expand t))) :
    Function.Injective (letter g v) := by
  intro a b he
  have h := congrArg Subtype.val he
  rw [letter_val, letter_val] at h
  have hab : a.map some = b.map some := hi h
  exact Option.map_injective (Option.some_injective _) hab

private theorem letter_ne_one
    (hi : Function.Injective (fun t => symbol g v (Witness.expand t))) (a : Option Color) :
    letter g v a ≠ 1 := by
  intro he
  have h := congrArg Subtype.val he
  rw [letter_val] at h
  have ha : a.map some = some none := hi h
  cases a <;> simp at ha

theorem of_invariance
    (hi : Function.Injective (fun t => Boundary.symbol g v (Witness.expand t)))
    (hs : ∀ c, g c * g c = 1)
    (hp : ∀ (ε : ℝ) (h : 0 < ε),
      Boundary.Invariant (Boundary.joint (Ray.Charge.first ε h).law Boundary.fair) (Boundary.symbol g v))
    (hq : ∀ (ε : ℝ) (h : 0 < ε),
      ¬ Boundary.Invariant (Boundary.joint (Ray.Charge.second ε h).law Boundary.fair) (Boundary.symbol g v))
    (hz : ∀ (ε : ℝ) (h : 0 < ε), Sublinear (Charge.second ε h).law (Tensor.motion g)) :
    SevenExample := by
  have hinj := letter_injective g v hi
  have sq (a : Option Color) : letter g v a * letter g v a = 1 :=
    generator_sq _ (symbol_sq g v hs) (a,true)
  refine ⟨generated (symbol g v), _, letter g v, hinj, letter_ne_one g v hi, sq, ?_⟩
  intro t u ht hu
  let P := Charge.first t ht
  let Q := Charge.second u hu
  refine ⟨pushed (letter g v) P.law, pushed (letter g v) Q.law,
    pushed_admissible _ _ P.law_pos sq (letter_closure g v),
    pushed_admissible _ _ Q.law_pos sq (letter_closure g v),
    pushed_range _ _ P.law_pos, (pushed_support _ _ P.law_pos).trans (pushed_support _ _ Q.law_pos).symm,
    card_seven hinj P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [pushed_atom hinj, ← total_first t]
    rfl
  · intro a
    rw [pushed_atom hinj, ← total_second u]
    rfl
  · exact (liouville_drop g v P).mpr (hp (2*t) (mul_pos zero_lt_two ht))
  · exact fun hl => hq (2*u) (mul_pos zero_lt_two hu) ((liouville_drop g v Q).mp hl)
  · exact limit_zero g v P hinj hs (hp (2*t) (mul_pos zero_lt_two ht))
  · obtain ⟨f,ht',hb,hh,ho,hf⟩ := limit g v Q hinj hs
    have h1 := hf (hz (2*u) (mul_pos zero_lt_two hu)) (hq (2*u) (mul_pos zero_lt_two hu))
    have hw := ho 1
    rw [mul_one] at hw
    exact ⟨f,ht',hb,hh,ho,h1,hw.trans_lt (neg_neg_of_pos h1)⟩

end Seven
end LiouvilleProblem
