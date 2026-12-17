import Tensor.Tower
import Exterior.Eventual

/-! One compatible table sequence and a common ambient space for all stages. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Plan

open Classical
variable {X : Type} (p : Plan) {read : X → List (Letter p.C)} {r : Rates X}

theorem safe_all (tr : p.TrQ read r) : ∃ T : p.Tables, ∀ i, p.safe read r i T := by
  let State (i : ℕ) := {T : p.Tables // p.safe read r i T}
  have hs (i : ℕ) (x : State i) :
      ∃ y : State (i+1), ∀ j < i, y.val j = x.val j := by
    obtain ⟨T,hT,he⟩ := p.extend_safe tr i x.val x.property
    exact ⟨⟨T,hT⟩,he⟩
  choose step hstep using hs
  let x₀ : State 0 := ⟨(1 : p.Tables), p.safe_zero read r _⟩
  let U : ∀ i, State i := Nat.rec x₀ step
  let T : p.Tables := fun j => (U (j+1)).val j
  have he (i j : ℕ) (hj : j < i) : (U i).val j = T j := by
    induction i,hj using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (hstep i (U i) j hi).trans ih
  refine ⟨T,fun i => ?_⟩
  have hu := (U i).property
  unfold safe at *
  rw [← p.initial_agree (U i).val T i (he i)]
  exact hu

abbrev Ambient := Eventual p.Space

def inc (i : ℕ) : p.Space i →ₗ[F] p.Space (i+1) :=
  addColumn (p.Space i) (p.e i)

theorem inc_inj (i : ℕ) : Function.Injective (p.inc i) :=
  addColumn_injective (p.e_ne i)

def star : p.Ambient := eventEmb p.inc 0 (p.old 0).v

theorem star_ne : p.star ≠ 0 := by
  intro h
  exact (p.old 0).ne (eventEmb_injective p.inc p.inc_inj 0 (h.trans (map_zero _).symm))

theorem star_at (i : ℕ) : eventEmb p.inc i (p.old i).v = p.star := by
  induction i with
  | zero => rfl
  | succ i ih => exact (eventEmb_succ p.inc i (p.old i).v).trans ih

def entry (i : ℕ) : p.Space i ⊗[F] p.V i →ₗ[F] p.Space (i+1) :=
  (TensorProduct.assoc F (p.Space i) (p.V i) (p.W i)).toLinearMap.comp
    (addColumn _ (basisVec (0 : p.G i)))

theorem entry_inj (i : ℕ) : Function.Injective (p.entry i) :=
  (TensorProduct.assoc F (p.Space i) (p.V i) (p.W i)).injective.comp
    (addColumn_injective (basisVec_ne _))

def embed (i : ℕ) : p.Space i ⊗[F] p.V i →ₗ[F] p.Ambient :=
  (eventEmb p.inc (i+1)).comp (p.entry i)

theorem embed_inj (i : ℕ) : Function.Injective (p.embed i) :=
  (eventEmb_injective p.inc p.inc_inj (i+1)).comp (p.entry_inj i)

theorem embed_point (i : ℕ) : p.embed i (p.point i) = p.star := by
  have he : p.entry i (p.point i) = (p.old (i+1)).v := by
    change TensorProduct.assoc _ _ _ _ (((p.old i).v ⊗ₜ[F] (p.t i).v) ⊗ₜ[F] basisVec (0:p.G i)) =
      (p.old i).v ⊗ₜ[F] ((p.t i).v ⊗ₜ[F] basisVec (0:p.G i))
    rw [TensorProduct.assoc_tmul]
  rw [embed,LinearMap.comp_apply,he,star_at]

def label (T : p.Tables) (a : Letter p.C) : Aut p.Ambient :=
  eventAut (W := p.Space) (fun i => p.act T i a)

theorem label_inv (T : p.Tables) (a : Letter p.C) :
    p.label T (reverse a) = (p.label T a)⁻¹ := by
  unfold label
  rw [← eventAut_inv]
  apply congrArg eventAut
  funext i
  exact p.act_inv T i a

variable (T : p.Tables) (i : ℕ)

theorem inc_act (a : Letter p.C) (ha : a.1+1 < 2*i) (x : p.Space i) :
    p.act T (i+1) a (p.inc i x) = p.inc i (p.act T i a x) := by
  change tensor (p.act T i a) (p.fullAt i (T i) a) (x ⊗ₜ[F] p.e i) =
    p.act T i a x ⊗ₜ[F] p.e i
  rw [tensor_tmul,fullAt_later _ _ _ _ ha]
  rfl

theorem entry_act (a : Letter p.C) (ha : a.1 < 2*i) (x : p.Space i ⊗[F] p.V i) :
    p.entry i (p.initial T i a x) = p.act T (i+1) a (p.entry i x) := by
  let f := TensorProduct.assoc F (p.Space i) (p.V i) (p.W i)
  let e := basisVec (0 : p.G i)
  change f ((tensor (p.act T i a) (p.testAt i a) x) ⊗ₜ[F] e) =
    tensor (p.act T i a) (p.fullAt i (T i) a) (f (x ⊗ₜ[F] e))
  rw [fullAt_off _ _ _ _ (by omega), baseAt, padAt_off _ _ _ ha.ne, shift_zero]
  have h := assoc_move (p.act T i a) (p.testAt i a) (1 : Aut (p.W i)) (x ⊗ₜ[F] e)
  rw [tensor_tmul] at h
  exact h

theorem embed_act (a : Letter p.C) (ha : a.1 < 2*i) (x : p.Space i ⊗[F] p.V i) :
    p.embed i (p.initial T i a x) = p.label T a (p.embed i x) := by
  rw [embed,LinearMap.comp_apply,LinearMap.comp_apply,entry_act _ _ _ _ ha,label]
  exact (eventAut_emb p.inc (fun n => p.act T n a) (i+1)
    (fun n hn => p.inc_act T n a (by omega)) (p.entry i x)).symm

theorem embed_word (w : List (Letter p.C)) (hw : high (2*i) w = []) (x : p.Space i ⊗[F] p.V i) :
    p.embed i ((w.map (p.initial T i)).prod x) = (w.map (p.label T)).prod (p.embed i x) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hn := (high_nil _ _).mp hw
    rw [depth,max_le_iff] at hn
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_apply_eq_comp,
      mul_apply_eq_comp,embed_act _ _ _ _ hn.1,ih ((high_nil _ _).mpr hn.2)]

theorem restrict_global (read : X → List (Letter p.C)) (r : Rates X) (s : ℝ) :
    restricted r read (2*i) (p.initial T i) (p.point i) s =
      (r.below read (2*i)).pivot (fun x => word read (p.label T) x.val) p.star s := by
  have h := pivot_map (r.below read (2*i)) (evalBelow read (2*i) (p.initial T i))
    (fun x => word read (p.label T) x.val) (p.point i) (p.embed i) (p.embed_inj i)
    (fun x => p.embed_word T i (read x.val) x.property) s
  rw [p.embed_point] at h
  exact h

end LiouvilleProblem.Tensor.Plan
