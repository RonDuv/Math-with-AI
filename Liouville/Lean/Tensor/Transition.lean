import Tensor.Local

/-! The new test action on actual records, with one occurrence of the
test category and an arbitrary number of earlier letters. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {C : ℕ → Alphabet} {X A : Type} [AddCommGroup A] [Module F A]

def evalBelow (read : X → List (Letter C)) (c : ℕ) (g : Letter C → Aut A)
    (x : Below read c) : Aut A := ((read x.val).map g).prod

def evalLevel (read : X → List (Letter C)) (c : ℕ) (g : Letter C → Aut A)
    (x : Level read c) : Aut A := ((read x.val).map g).prod

def restricted (r : Rates X) (read : X → List (Letter C)) (c : ℕ)
    (g : Letter C → Aut A) (z : A) (s : ℝ) :=
  (r.below read c).pivot (evalBelow read c g) z s

theorem restricted_mono (r : Rates X) (read : X → List (Letter C)) (c : ℕ)
    (g : Letter C → Aut A) (z : A) (hz : z ≠ 0) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    restricted r read c g z s ≤ restricted r read c g z t :=
  (r.below read c).pivot_mono _ _ hz hs hst

namespace Plan
variable (p : Plan) (i : ℕ)

theorem fullAt_below (T : p.Table i) (w : List (Letter p.C)) (hw : high (2*i+1) w = []) :
    (w.map (p.fullAt i T)).prod = (w.map (p.baseAt i)).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  exact p.fullAt_off i T a (ne_of_lt ((depth_mem ha).trans_le ((high_nil _ _).mp hw)))

theorem fullAt_single (z : p.TestKey i) (w : List (Letter p.C))
    (hw : high (2*i+1) w = [p.testKey i z]) :
    ∃ l r : Aut (p.E i), ∀ T : p.Table i,
      (w.map (p.fullAt i T)).prod = l * signed z.2 (T z.1.2) * r := by
  obtain ⟨l,r,rfl,hl,hr⟩ := high_decompose hw
  refine ⟨(l.map (p.baseAt i)).prod,(r.map (p.baseAt i)).prod,fun T => ?_⟩
  rw [List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    p.fullAt_below i T l hl,p.fullAt_below i T r hr, fullAt, tableAt_key]
  have h := p.testKey_cat i z
  rw [baseAt_off _ _ _ (by omega) (by omega),one_mul,mul_assoc]

theorem testAt_below (w : List (Letter p.C)) (hw : high (2*i+1) w = []) :
    (w.map (p.testAt (i+1))).prod = 1 :=
  prod_trivial _ _ hw (fun a ha => p.testAt_off i a ha.ne)

theorem testAt_single (z : p.TestKey i) (w : List (Letter p.C))
    (hw : high (2*i+1) w = [p.testKey i z]) :
    (w.map (p.testAt (i+1))).prod = (p.t (i+1)).g z.1.1 :=
  (prod_single _ _ hw (fun a ha => p.testAt_off i a ha.ne)).trans (p.testAt_key i z)

variable (g : Letter p.C → Aut A)

def before (a : Letter p.C) : Aut (A ⊗[F] p.V i) := tensor (g a) (p.testAt i a)

def mid (a : Letter p.C) : Aut (A ⊗[F] p.E i) := tensor (g a) (p.baseAt i a)

def complete (T : p.Table i) (a : Letter p.C) : Aut (A ⊗[F] p.E i) :=
  tensor (g a) (p.fullAt i T a)

def nextTest (T : p.Table i) : Letter p.C → Aut ((A ⊗[F] p.E i) ⊗[F] p.V (i+1)) :=
  p.before (i+1) (p.complete i g T)

variable {r : Rates X} {read : X → List (Letter p.C)} {q : Law (p.TestKey i)}
    {β : ℝ} (u : Cut r read (2*i+1) q β)

def transition (he : ∀ z, u.enc z = p.testKey i z) :
    Gate (p.t (i+1)) (Below read (2*i+1)) u.Clean A (p.E i) (p.J i) where
  ga := evalBelow read (2*i+1) g
  ge := evalBelow read (2*i+1) (p.baseAt i)
  ha := fun y => ((read y.2.val).map g).prod
  he := fun y M => ((read y.2.val).map (p.fullAt i (fun _ => M))).prod
  he_inj := by
    intro y
    obtain ⟨l,w,h⟩ := p.fullAt_single i y.1 (read y.2.val)
      (y.2.property.trans (congrArg (fun a => [a]) (he y.1)))
    intro M N hMN
    dsimp only at hMN
    rw [h,h] at hMN
    exact signed_inj y.1.2 (mul_left_cancel (mul_right_cancel hMN))
  index := fun y => y.1.1.2
  code := fun y => y.1.1.1

variable (he : ∀ z, u.enc z = p.testKey i z)

theorem transition_lower :
    (p.transition i g u he).lower = evalBelow read (2*i+1) (p.mid i g) := by
  funext x
  exact (tensor_list g (p.baseAt i) (read x.val)).symm

theorem transition_upper (T : p.Table i) (y : u.Clean) :
    (p.transition i g u he).upper T y = ((read y.2.val).map (p.complete i g T)).prod := by
  obtain ⟨l,w,h⟩ := p.fullAt_single i y.1 (read y.2.val)
    (y.2.property.trans (congrArg (fun a => [a]) (he y.1)))
  change tensor ((read y.2.val).map g).prod
    ((read y.2.val).map (p.fullAt i (fun _ => T y.1.1.2))).prod = _
  unfold complete
  rw [tensor_list, h, h]

theorem transition_eval (T : p.Table i) (x : Below read (2*i+1) ⊕ u.Clean) :
    (p.transition i g u he).action T x =
      evalBelow read (2*i+1+1) (p.nextTest i g T) (u.inclNext.f x) := by
  cases x with
  | inl x =>
    change tensor ((p.transition i g u he).lower x) (1 : Aut (p.V (i+1))) =
      ((read x.val).map (p.nextTest i g T)).prod
    rw [p.transition_lower i g u he]
    unfold evalBelow mid nextTest before complete
    rw [tensor_list,tensor_list,tensor_list, p.testAt_below i _ x.property,
      p.fullAt_below i T _ x.property]
  | inr y =>
    change tensor ((p.transition i g u he).upper T y) ((p.t (i+1)).g y.1.1.1) =
      ((read y.2.val).map (p.nextTest i g T)).prod
    rw [p.transition_upper i g u he]
    unfold nextTest before
    rw [tensor_list, p.testAt_single i y.1 (read y.2.val)
      (y.2.property.trans (congrArg (fun a => [a]) (he y.1)))]

end Plan
end LiouvilleProblem.Tensor
