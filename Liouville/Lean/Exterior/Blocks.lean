module

public import Exterior.Shadow

/-! # Rank estimates for a completed block
The potential at an endpoint includes the entire polynomial part of the current
lattice. Its increase can be compared to the increase of the actual sample rank.
-/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
noncomputable section

variable {A E k ι V : Type} [Field E] [Field k] [Algebra E k] {W : ℕ}

/-- The marginal rank of a new space decreases with the space already observed. -/
theorem marginal [AddCommGroup V] [Module E V]
    {U Y : Submodule E V} [Module.Finite E U] [Module.Finite E Y]
    (h : U ≤ Y) (X : Submodule E V) [Module.Finite E X] :
    finrank E ↥(Y ⊔ X) + finrank E U ≤ finrank E ↥(U ⊔ X) + finrank E Y := by
  have h₁ := Y.finrank_sup_add_finrank_inf_eq X
  have h₂ := U.finrank_sup_add_finrank_inf_eq X
  have h₃ := Submodule.finrank_mono (inf_le_inf h (le_refl X))
  omega

/-- Amount by which an interval of ordinary steps overflows the planned width. -/
def excess (B n : ℕ) := n - 2*B

variable [Fintype ι] [DecidableEq ι] (E)

theorem rank_polyF {g h : Matrix ι ι k[X]} (he : g*h = 1)
    (U : Submodule E (ι → k[X])) :
    finrank E (U.map (polyF E g)) = finrank E U := by
  have hi : Function.Injective (polyF E g) := by
    intro v w hv
    have hh := congrArg (polyF E h) hv
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← polyF_mul,
      mul_eq_one_comm.mp he, polyF_one] at hh
    exact hh
  exact (Submodule.equivMapOfInjective _ hi U).finrank_eq.symm

variable [Module.Finite E k]

theorem rank_widen {g h : Matrix ι ι k[X]} (he : g*h = 1)
    (U : Submodule E (ι → k[X])) [Module.Finite E U] (B d : ℕ) :
    finrank E ↥(U ⊔ (win E k ι (B+d)).map (polyF E g)) ≤
      finrank E ↥(U ⊔ (win E k ι B).map (polyF E g)) + finrank E k * Fintype.card ι * d := by
  let X := (win E k ι B).map (polyF E g)
  let Y := (win E k ι (B+d)).map (polyF E g)
  have hxy : X ≤ Y := Submodule.map_mono (win_mono E (Nat.le_add_right _ _))
  have hm := marginal hxy U
  have hx : finrank E X + finrank E k * Fintype.card ι * d = finrank E Y := by
    unfold X Y
    rw [rank_polyF E he, rank_polyF E he, rank_win, rank_win, mul_add]
  rw [sup_comm Y, sup_comm X, ← hx] at hm
  change finrank E ↥(U ⊔ Y) ≤ finrank E ↥(U ⊔ X) + _
  omega

theorem rank_adjoin_win {g h : Matrix ι ι k[X]} (he : g*h = 1) (B : ℕ)
    (U : Submodule E (ι → k[X])) [Module.Finite E U] (hu : win E k ι B ≤ U) :
    finrank E ↥(win E k ι B ⊔ U.map (polyF E g)) ≤
      finrank E U + finrank E k * disp (rat g) := by
  have hm := marginal (Submodule.map_mono (f := polyF E g) hu) (win E k ι B)
  rw [sup_comm, sup_comm _ (win E k ι B), rank_polyF E he, rank_polyF E he] at hm
  have hw := Nat.mul_le_mul_left (finrank E k) (window_movement he B)
  rw [Nat.mul_add, ← rank_restrict, ← rank_restrict, Submodule.restrictScalars_sup,
    Submodule.restrictScalars_map] at hw
  change finrank E ↥(win E k ι B ⊔ (win E k ι B).map (polyF E g)) ≤
    finrank E (win E k ι B) + _ at hw
  omega

variable (g : A → Matrix ι ι k[X])

/-- Initial large window plus all sampled columns, for the upper bound. -/
def stock (B : ℕ) (x : List (Activity A k ι W)) : Submodule E (ι → k[X]) :=
  win E k ι (6*B) ⊔ shots E g x

instance finite_stock (B : ℕ) (x : List (Activity A k ι W)) :
    Module.Finite E (stock E g B x) := by unfold stock; infer_instance

/-- Samples and the polynomial residues of the endpoint, for the lower bound. -/
def frame (x : List (Activity A k ι W)) : Submodule E (ι → k[X]) :=
  shots E g x ⊔ shadowF E (advance g x)

instance finite_frame (x : List (Activity A k ι W)) :
    Module.Finite E (frame E g x) := by unfold frame; infer_instance

/-- Deterministic marginal value of the next window, conditional on the past. -/
def fresh (B : ℕ) (x : List (Activity A k ι W)) : ℕ :=
  finrank E ↥(frame E g x ⊔ (win E k ι (2*B)).map (polyF E (advance g x))) -
    finrank E (frame E g x)

theorem rank_fresh (B : ℕ) (x : List (Activity A k ι W)) :
    finrank E ↥(frame E g x ⊔ (win E k ι (2*B)).map (polyF E (advance g x))) =
      finrank E (frame E g x) + fresh E g B x :=
  (Nat.add_sub_of_le (Submodule.finrank_mono le_sup_left)).symm

theorem frame_lower (x : List (Activity A k ι W)) :
    finrank E k * disp (rat (advance g x)) ≤ finrank E (frame E g x) := by
  rw [← shadowF_rank]
  exact Submodule.finrank_mono le_sup_right

omit [Module.Finite E k] in
theorem shots_mono_append (x y : List (Activity A k ι W)) :
    shots E g x ≤ shots E g (x++y) := by rw [shots_append]; exact le_sup_left

omit [Module.Finite E k] in
theorem shots_growth (x y : List (Activity A k ι W)) :
    finrank E (shots E g x) ≤ finrank E (shots E g (x++y)) :=
  Submodule.finrank_mono (shots_mono_append E g x y)

theorem capture_growth (B : ℕ) (x y : List (Activity A k ι W))
    (h : win E k ι (2*B) ≤ shots E g y) :
    finrank E (shots E g x) + fresh E g B x ≤ finrank E (shots E g (x++y)) := by
  have hm := marginal (show shots E g x ≤ frame E g x from le_sup_left)
    ((win E k ι (2*B)).map (polyF E (advance g x)))
  rw [rank_fresh] at hm
  have hr := Submodule.finrank_mono
    (sup_le_sup (le_refl (shots E g x)) (Submodule.map_mono (f := polyF E (advance g x)) h))
  rw [shots_append]
  omega

variable {g}

theorem stock_block (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    {B : ℕ} (x y : List (Activity A k ι (4*B))) :
    finrank E (stock E g B (x++y)) ≤
      finrank E (stock E g B y) + finrank E k * disp (rat (advance g x)) +
        finrank E k * Fintype.card ι * excess B (countA x) := by
  let G := polyF E (advance g x)
  let d := excess B (countA x)
  let V := win E k ι (6*B) ⊔ (stock E g B y).map G
  have hv : win E k ι (6*B) ≤ V := le_sup_left
  have hr : finrank E V ≤ _ :=
    rank_adjoin_win E (advance_inv hs x) (6*B) (stock E g B y) le_sup_left
  have he := rank_widen E (one_mul (1 : Matrix ι ι k[X])) V (6*B) d
  rw [polyF_one, Submodule.map_id, Submodule.map_id, sup_eq_left.mpr hv] at he
  refine le_trans (Submodule.finrank_mono ?_) (he.trans (Nat.add_le_add_right hr _))
  unfold stock
  rw [shots_append]
  exact sup_le (hv.trans le_sup_left) (sup_le
    (((shots_bound E hd x).trans (win_mono E (by unfold d excess; omega))).trans le_sup_right)
    ((Submodule.map_mono (f := G) (show shots E g y ≤ stock E g B y from le_sup_right)).trans
      (le_sup_right.trans le_sup_left)))

theorem frame_block (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (B : ℕ) (x y : List (Activity A k ι W)) :
    finrank E (frame E g (x++y)) + finrank E (shots E g x) ≤
      finrank E (frame E g x) + fresh E g B x +
        finrank E k * Fintype.card ι * excess B (countA y) +
          finrank E (shots E g (x++y)) := by
  let G := polyF E (advance g x)
  let d := excess B (countA y)
  let V := frame E g x ⊔ (win E k ι (2*B+d)).map G
  have hf : frame E g x ≤ V := le_sup_left
  have hp : shots E g x ≤ V := le_sup_left.trans hf
  have hw := rank_widen E (advance_inv hs x) (frame E g x) (2*B) d
  rw [rank_fresh] at hw
  have hv : frame E g (x++y) ≤ V ⊔ (shots E g y).map G := by
    rw [frame, shots_append, advance_append]
    have hh : ∀ i j, (advance g y i j).natDegree ≤ 2*B+d :=
      fun i j => (advance_height hd y i j).trans (by unfold d excess; omega)
    exact sup_le (sup_le_sup hp le_rfl)
      (((shadowF_mul E (advance g x) hh).trans
        (sup_le_sup (show shadowF E (advance g x) ≤ frame E g x from le_sup_right)
          le_rfl)).trans le_sup_left)
  have hr := Submodule.finrank_mono hv
  have hm := marginal hp ((shots E g y).map G)
  rw [← shots_append] at hm
  exact (Nat.add_le_add_right hr _).trans
    (hm.trans ((Nat.add_le_add_left hw _).trans_eq (Nat.add_comm _ _)))

end

end LiouvilleProblem.Exterior
