import Tensor.Uniform

/-! Project independent histories to their finite observed letters, and bound
the probability that an independent uniform index repeats. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

variable {X Y Z J : Type} {n : ℕ}

theorem flag_le_one (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag, hp, h hp]
  · simpa [flag, hp] using flag_nonneg q

theorem flag_exists_le {I : Type} [Fintype I] (p : I → Prop) :
    flag (∃ i, p i) ≤ ∑ i, flag (p i) := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    have hle := Finset.single_le_sum (f := fun j => flag (p j))
      (fun j _ => flag_nonneg _) (Finset.mem_univ i)
    exact (flag_le_one _).trans (by simpa [flag, hi] using hle)
  · rw [flag, ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => flag_nonneg _

namespace Law
variable {p : Law X} {q : Law Y} {r : Law Z} {f : X → Y} {g : Y → Z}

def Tracks (p : Law X) (f : X → Y) (q : Law Y) : Prop :=
  ∀ y, p.Has (fun x => flag (f x = y)) (q.wt y)

theorem Tracks.iid (h : p.Tracks f q) (n : ℕ) :
    (p.iid n).Tracks (fun x => f ∘ x) (q.iid n) := by
  intro y
  have h₁ := hs_tuple n (fun i x => p.wt x * flag (f x = y i))
    (fun i => q.wt (y i)) (fun i x => mul_nonneg (p.nn _) (flag_nonneg _))
    (fun i => h (y i))
  apply h₁.congr_fun
  intro x
  rw [Finset.prod_mul_distrib]
  change (∏ i, p.wt (x i)) * flag (f ∘ x = y) = _
  congr 1
  by_cases he : f ∘ x = y
  · subst y
    simp [flag]
  · have hn : ∃ i, f (x i) ≠ y i := Function.ne_iff.mp he
    obtain ⟨i,hi⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [flag,hi])]
    simp [flag,he]

theorem Tracks.test [Fintype Y] (h : p.Tracks f q) (k : Y → ℝ) :
    p.Has (fun x => k (f x)) (q.E k) := by
  have a := Has.sum Finset.univ (fun y _ => (h y).mul (k y))
  rw [E_eq_sum]
  simp_rw [mul_comm (q.wt _) _]
  apply a.congr
  intro x
  simp [flag]

theorem Tracks.comp [Fintype Y] (h : p.Tracks f q) (a : q.Tracks g r) :
    p.Tracks (g ∘ f) r := by
  intro z
  rw [← (a z).eq]
  exact h.test _

theorem both_fst (p : Law X) (q : Law Y) : (p.both q).Tracks Prod.fst p := by
  intro x
  have h : p.Has (fun z => flag (z = x)) (p.wt x) := by
    unfold Has
    apply (hasSum_ite_eq x (p.wt x)).congr_fun
    intro y
    by_cases h : y = x <;> simp [flag,h]
  exact h.left q (fun z => flag_nonneg _)

theorem both_snd (p : Law X) (q : Law Y) : (p.both q).Tracks Prod.snd q := by
  intro y
  exact ((both_fst q p) y).swap

theorem uniform_iid [Finite J] [Nonempty J] (n : ℕ) :
    (uniform J).iid n = uniform (Fin n → J) := by
  have eq : ∀ p q : Law (Fin n → J), p.wt = q.wt → p = q := by
    rintro ⟨x,_,_⟩ ⟨y,_,_⟩ h
    cases h
    rfl
  apply eq
  funext z
  simp [uniform, iid, Nat.card_fun]

theorem uniform_pair [Finite J] [Nonempty J] (i j : Fin n) :
    (uniform (Fin n → J)).E (fun z => flag (i ≠ j ∧ z i = z j)) ≤ 1/(Nat.card J : ℝ) := by
  apply uniform_flag_le _ Nat.card_pos
  let S := {z : Fin n → J // i ≠ j ∧ z i = z j}
  let pack : S × J → Fin n → J := fun a k => if k = i then a.2 else a.1.val k
  have hinj : Function.Injective pack := by
    rintro ⟨⟨z,hz⟩,a⟩ ⟨⟨w,hw⟩,b⟩ h
    have he : a = b := by simpa [pack] using congrFun h i
    have hne (k : Fin n) (hk : k ≠ i) : z k = w k := by simpa [pack,hk] using congrFun h k
    have he' : z = w := by
      funext k
      by_cases hk : k = i
      · rw [hk, hz.2, hw.2, hne j hz.1.symm]
      · exact hne k hk
    subst z b
    rfl
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective pack hinj

theorem uniform_repeat [Finite J] [Nonempty J] (n : ℕ) :
    ((uniform J).iid n).E (fun z => flag (¬ Function.Injective z)) ≤
      (n:ℝ)^2 / Nat.card J := by
  rw [uniform_iid]
  let p := uniform (Fin n → J)
  let f := fun i j (z : Fin n → J) => flag (i ≠ j ∧ z i = z j)
  have hle (z : Fin n → J) : flag (¬ Function.Injective z) ≤ ∑ i, ∑ j, f i j z := by
    refine le_trans (flag_mono (q := ∃ i j, i ≠ j ∧ z i = z j) ?_)
      ((flag_exists_le _).trans (Finset.sum_le_sum fun i _ => flag_exists_le _))
    intro h
    by_contra! h'
    exact h (fun {i j} he => by_contra fun hn => h' i j hn he)
  refine le_trans (p.E_le hle) ?_
  rw [p.E_sum Finset.univ (fun i z => ∑ j, f i j z)]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 1/(Nat.card J : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [p.E_sum Finset.univ (f i)]
      exact Finset.sum_le_sum fun j _ => uniform_pair i j
    _ = _ := by simp; ring

end Law
end LiouvilleProblem.Tensor
