import Tensor.Sample
import Tensor.Torus

/-! A nominal return estimate remains sufficient if the true distribution
dominates a fixed fraction of the nominal distribution. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

def mixBound (η : ℝ) (M : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,j => M j
  | i+1,j => (1-η)*mixBound η M i (j+1) + η*mixBound η M i j

variable {η : ℝ} {M : ℕ → ℝ}

theorem mixBound_nn (hη : 0 ≤ η) (hη' : η ≤ 1) (hm : ∀ j, 0 ≤ M j) (i j : ℕ) :
    0 ≤ mixBound η M i j := by
  induction i generalizing j with
  | zero => exact hm j
  | succ i ih =>
    rw [mixBound]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hη') (ih _)) (mul_nonneg hη (ih _))

theorem mixBound_sum (hη : 0 ≤ η) (hη' : η ≤ 1) (hm : ∀ j, 0 ≤ M j) (n j : ℕ) :
    (1-η)*(∑ i ∈ Finset.range n, mixBound η M i j) ≤ ∑ i ∈ Finset.range n, M (j+i) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have he : (∑ i ∈ Finset.range (n+1), mixBound η M i j) =
        (1-η)*(∑ i ∈ Finset.range n, mixBound η M i (j+1)) +
        η*(∑ i ∈ Finset.range n, mixBound η M i j) + M j := by
      rw [Finset.sum_range_succ']
      simp only [mixBound, Finset.sum_add_distrib, Finset.mul_sum]
    have h₁ := ih (j+1)
    have h₂ : η * (∑ i ∈ Finset.range n, mixBound η M i j) ≤
        η * (∑ i ∈ Finset.range (n+1), mixBound η M i j) := by
      rw [Finset.sum_range_succ]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mixBound_nn hη hη' hm _ _)) hη
    have h₃ : (∑ i ∈ Finset.range (n+1), M (j+i)) =
        (∑ i ∈ Finset.range n, M ((j+1)+i)) + M j := by
      rw [Finset.sum_range_succ']
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [h₃]
    linarith

namespace Law
variable {G : Type} [AddCommGroup G] [Fintype G] (p q : Law G)

def prob : ℕ → G → ℝ
  | 0, t => flag ((0:G) = t)
  | n+1, t => p.E fun x => prob n (t-x)

theorem prob_eq (n : ℕ) (t : G) :
    p.prob n t = (p.iid n).E (fun z => flag ((∑ i, z i) = t)) := by
  induction n generalizing t with
  | zero => rw [prob, E_zero]; simp
  | succ n ih =>
    rw [prob, E_cons]
    apply congrArg p.E
    funext x
    rw [ih]
    apply congrArg (p.iid n).E
    funext z
    simp [Fin.sum_univ_succ, eq_sub_iff_add_eq']

theorem prob_nn (n : ℕ) (t : G) : 0 ≤ p.prob n t := by
  rw [prob_eq]
  exact (p.iid n).E_nonneg _ fun _ => flag_nonneg _

def mixed : ℕ → ℕ → G → ℝ
  | 0,j,t => q.prob j t
  | i+1,j,t => p.E fun x => mixed i j (t-x)

omit [Fintype G] in
theorem mixed_zero (i : ℕ) (t : G) : p.mixed q i 0 t = p.prob i t := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih => simp only [mixed, ih, prob]

theorem mixed_comm (i j : ℕ) (t : G) :
    q.E (fun x => p.mixed q i j (t-x)) = p.mixed q i (j+1) t := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    simp only [mixed]
    rw [q.E_swap p (fun x y => p.mixed q i j (t-x-y))]
    apply congrArg p.E
    funext y
    rw [← ih]
    apply congrArg q.E
    funext x
    rw [sub_right_comm]

theorem mixed_le (hη' : η ≤ 1) (hw : ∀ x, (1-η)*q.wt x ≤ p.wt x)
    (hm : ∀ j t, q.prob j t ≤ M j) (i j : ℕ) (t : G) :
    p.mixed q i j t ≤ mixBound η M i j := by
  induction i generalizing j t with
  | zero => exact hm j t
  | succ i ih =>
    rw [mixed, mixBound]
    refine le_trans (p.E_mixture q hw (fun x => ih j (t-x))) ?_
    rw [mixed_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr hη')) le_rfl

theorem prob_sum (hη : 0 ≤ η) (hη' : η ≤ 1) (hw : ∀ x, (1-η)*q.wt x ≤ p.wt x)
    (hm : ∀ j t, q.prob j t ≤ M j) (n : ℕ) :
    (1-η)*(∑ i ∈ Finset.range n, p.prob i 0) ≤ ∑ i ∈ Finset.range n, M i := by
  have hM : ∀ j, 0 ≤ M j := fun j => (q.prob_nn j 0).trans (hm j 0)
  refine le_trans ?_ (by simpa using mixBound_sum hη hη' hM n 0 :
    (1-η)*(∑ i ∈ Finset.range n, mixBound η M i 0) ≤ ∑ i ∈ Finset.range n, M i)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hη')
  exact Finset.sum_le_sum fun i _ => (p.mixed_zero q i 0).symm.le.trans
    (p.mixed_le q hη' hw hm i 0 0)

end Law

namespace Torus
variable {δ : ℝ} (τ : Torus (δ/4)) (m : ℕ) [NeZero m]

def jumpMod {d : ℝ} (τ : Torus d) (m : ℕ) (a : τ.A × Bool) := reduce m (τ.jump a)

def nominal {d : ℝ} (τ : Torus d) (m : ℕ) [NeZero m] : Law (TorusGroup m) :=
  (Law.uniform (τ.A × Bool)).image (τ.jumpMod m)

theorem nominal_prob {d : ℝ} (τ : Torus d) (m : ℕ) [NeZero m] (n : ℕ) (t : TorusGroup m) :
    (τ.nominal m).prob n t =
      ((Law.uniform (τ.A × Bool)).iid n).E
        (fun z => flag ((∑ i, reduce m (τ.jump (z i))) = t)) := by
  rw [Law.prob_eq]
  exact (((Law.uniform (τ.A × Bool)).tracks_image (τ.jumpMod m)).iid n |>.test
    (fun z => flag ((∑ i, z i) = t))).eq.symm

theorem actual_prob (p : Law (TorusGroup m)) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hd : η ≤ δ/4) (hw : ∀ x, (1-η)*(τ.nominal m).wt x ≤ p.wt x) (n : ℕ) :
    (∑ i ∈ Finset.range n, p.prob (i+1) 0) ≤ 8*(n:ℝ)/(m:ℝ)^3 + δ := by
  obtain ⟨B,hB,ht⟩ := τ.estimate m
  let M : ℕ → ℝ := fun j => Nat.casesOn j 1 B
  have hM (j : ℕ) (t : TorusGroup m) : (τ.nominal m).prob j t ≤ M j := by
    cases j with
    | zero => exact flag_le_one _
    | succ j => rw [nominal_prob]; exact ht j t
  have h := p.prob_sum (τ.nominal m) hη (by linarith) hw hM (n+1)
  rw [Finset.sum_range_succ', Finset.sum_range_succ' M, Law.prob] at h
  change (1-η)*(_ + flag ((0:TorusGroup m)=0)) ≤ (∑ i ∈ Finset.range n, B i) + 1 at h
  rw [show flag ((0:TorusGroup m)=0) = 1 by simp [flag]] at h
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, p.prob (i+1) 0 :=
    Finset.sum_nonneg fun _ _ => p.prob_nn _ _
  have hmul := mul_le_mul_of_nonneg_right hη' hsum
  rw [show 8*(n:ℝ)/(m:ℝ)^3 = 2*(4*(n:ℝ)/(m:ℝ)^3) by ring]
  linarith only [h,hB n, hmul,hd]

end Torus
end LiouvilleProblem.Tensor
