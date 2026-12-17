import Tensor.Space
import Ray.Machine

/-!
# The particle as a decreasing state machine

Record a previously collected subspace and a test vector, both in the frame
of the present particle. Each linear label changes frame by its inverse.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U Ω : Type} [AddCommGroup U] [Module F U]

abbrev State (U : Type) [AddCommGroup U] [Module F U] := Submodule F U × U

def initial (v : U) : State U := (⊥,v)

def turn (a : Tensor.Aut U) (y : State U) : State U :=
  (y.1.comap a.toLinearMap, a.symm y.2)

@[simp] theorem turn_one (y : State U) : turn 1 y = y := rfl

theorem turn_mul (a b : Tensor.Aut U) (y : State U) :
    turn b (turn a y) = turn (a * b) y := rfl

theorem turn_mem (a : Tensor.Aut U) (y : State U) (W : Submodule F U) :
    (turn a y).2 ∈ (turn a y).1 ⊔ W ↔ y.2 ∈ y.1 ⊔ W.map a.toLinearMap := by
  simp only [turn, Submodule.mem_sup, Submodule.mem_comap, LinearEquiv.coe_coe,
    Submodule.mem_map]
  constructor
  · rintro ⟨u,hu,w,hw,huw⟩
    refine ⟨a u,hu,a w,⟨w,hw,rfl⟩,?_⟩
    rw [← map_add, huw, LinearEquiv.apply_symm_apply]
  · rintro ⟨u,hu,_,⟨w,hw,rfl⟩,huw⟩
    refine ⟨a.symm u, by simpa using hu, w, hw, ?_⟩
    apply a.injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact huw

variable (h : J → Bool → Tensor.Aut U) (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (v : U)

def label : Mark J → Tensor.Aut U
  | none => 1
  | some (j,b) => h j b

def marker (p : J × Bool) : Tensor.Aut U := h p.1 p.2

def pivotMachine (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (v : U) : Machine J (State U) where
  pay y := flag (y.2 ∉ y.1)
  nonneg _ := flag_nonneg _
  le_one _ := by unfold flag; split <;> norm_num
  turn j b := turn (h j b)
  undo j b y := by rw [turn_mul, hr, mul_inv_cancel, turn_one]
  preserve j b y := by simp [turn]
  write y := (y.1 ⊔ Submodule.span F {v}, y.2)
  decrease y := by
    by_cases hy : y.2 ∈ y.1
    · have hx : y.2 ∈ y.1 ⊔ Submodule.span F {v} :=
        Submodule.mem_sup.mpr ⟨_,hy,0,Submodule.zero_mem _,add_zero _⟩
      simp [flag,hy,hx]
    · simp only [flag,hy,not_false_eq_true, ite_true]
      split <;> norm_num

def particleSpace (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U) (v : U) :
    Vertex J → List (Option Color) → Submodule F U
  | _, [] => ⊥
  | x, none :: l =>
    if x = root then Submodule.span F {v} ⊔ particleSpace G h v x l
    else particleSpace G h v x l
  | x, some c :: l =>
    (particleSpace G h v (G.step x c).1 l).map (label h (G.step x c).2).toLinearMap

theorem mark_eq (m : Mark J) (y : State U) :
    (pivotMachine h hr v).mark m y = turn (label h m) y := by
  rcases m with _|⟨j,b⟩ <;> rfl

theorem marks_eq (l : List (J × Bool)) (y : State U) :
    (pivotMachine h hr v).applyMarks y l = turn (l.map (marker h)).prod y := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih =>
    rw [Machine.applyMarks, ih, List.map_cons, List.prod_cons]
    exact turn_mul _ _ _

theorem run_formula (G : Ray.Geometry J) (x : Vertex J) (y : State U)
    (l : List (Option Color)) :
    (pivotMachine h hr v).run G x y l = flag (y.2 ∉ y.1 ⊔ particleSpace G h v x l) := by
  induction l generalizing x y with
  | nil =>
    rw [Machine.run, particleSpace, sup_bot_eq]
    rfl
  | cons a l ih =>
    rw [Machine.run, ih]
    cases a with
    | none =>
      by_cases hx : x = root
      · simp [Machine.update, Ray.Geometry.go, particleSpace, hx, pivotMachine, sup_assoc]
      · simp [Machine.update, Ray.Geometry.go, particleSpace, hx]
    | some c =>
      simp only [Ray.Geometry.go, Machine.update, mark_eq, particleSpace, turn_mem]

theorem run_initial (G : Ray.Geometry J) (l : List (Option Color)) :
    (pivotMachine h hr v).run G root (initial v) l =
      flag (v ∉ particleSpace G h v root l) := by
  rw [run_formula]
  simp [initial]

theorem events_formula (read : Ω → List (J × Bool)) (y : State U) (l : List (Option Ω)) :
    (pivotMachine h hr v).runEvents read y l =
      flag (y.2 ∉ y.1 ⊔ space (fun x => ((read x).map (marker h)).prod) v l) := by
  induction l generalizing y with
  | nil =>
    rw [Machine.runEvents, space, sup_bot_eq]
    rfl
  | cons a l ih =>
    rw [Machine.runEvents, ih]
    cases a with
    | none => simp [Machine.event, space, pivotMachine, sup_assoc]
    | some a => simp only [Machine.event, marks_eq, space, turn_mem]

theorem events_initial (read : Ω → List (J × Bool)) (l : List (Option Ω)) :
    (pivotMachine h hr v).runEvents read (initial v) l =
      survives (fun x => ((read x).map (fun p => h p.1 p.2)).prod) v l := by
  rw [events_formula]
  simp only [initial,bot_sup_eq]
  rfl

end LiouvilleProblem.Boundary
