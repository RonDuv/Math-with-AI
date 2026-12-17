import Tensor.Track

/-! Finite images of arbitrary discrete laws and one-letter recursion. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Law
open Classical

variable {X Y Z : Type} (p : Law X) {n : ℕ}

theorem has_flag (P : X → Prop) : p.Has (fun x => flag (P x)) (p.E (fun x => flag (P x))) :=
  p.has_le_const (fun _ => flag_nonneg _) (fun _ => flag_le_one _)

def image [Fintype Y] (f : X → Y) : Law Y where
  wt := fun y => p.E (fun x => flag (f x = y))
  nn := fun _ => (p.has_flag _).nonneg (fun _ => flag_nonneg _)
  hs := by
    have h := Has.sum Finset.univ (fun y _ => p.has_flag (fun x => f x = y))
    have he := h.congr (g := fun _ => 1) (by intro x; simp [flag])
    have hu := (p.has_const 1).eq.symm.trans he.eq
    exact hu.symm ▸ hasSum_fintype _

theorem tracks_image [Fintype Y] (f : X → Y) : p.Tracks f (p.image f) :=
  fun _ => p.has_flag _

theorem tracks_unique {p q : Law X} (h : ∀ x, p.wt x = q.wt x) : p = q := by
  cases p
  cases q
  cases funext h
  rfl

variable [Fintype X]

theorem E_nonneg (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  (p.has_finite _).nonneg hn

theorem E_sub (f g : X → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g :=
  ((p.has_finite f).sub (p.has_finite g)).eq

theorem E_swap [Fintype Y] (q : Law Y) (f : X → Y → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_cons (f : (Fin (n+1) → X) → ℝ) :
    (p.iid (n+1)).E f = p.E (fun x => (p.iid n).E (fun z => f (Fin.cons x z))) := by
  rw [E_eq_sum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X)),
    Fintype.sum_prod_type, E_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [E_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [iid, Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

omit [Fintype X] in
theorem E_zero (f : (Fin 0 → X) → ℝ) : (p.iid 0).E f = f Fin.elim0 := by
  have he : f = fun _ => f Fin.elim0 := by
    funext x
    rw [show x = Fin.elim0 by funext i; exact Fin.elim0 i]
  rw [he, E_const]

theorem E_eq_flag (x : X) : p.E (fun z => flag (z = x)) = p.wt x := by
  rw [E_eq_sum]
  simp [flag]

theorem E_mixture (q : Law X) {η : ℝ} (h : ∀ x, (1-η)*q.wt x ≤ p.wt x)
    {f : X → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) :
    p.E f ≤ (1-η)*q.E f + η*c := by
  have hle : (1-η)*q.E (fun x => c-f x) ≤ p.E (fun x => c-f x) := by
    rw [E_eq_sum, E_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x) (sub_nonneg.mpr (hf x))
  rw [E_sub, E_sub, E_const, E_const] at hle
  linarith

end LiouvilleProblem.Tensor.Law
