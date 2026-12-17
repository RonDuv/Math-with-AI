import RankTest.Gate
import RankTest.Tails

/-! Successive ticks in a polynomial product. Fixing all the other letters, at most one
scalar can suppress the required degree increment across a passing interval. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Polynomial Matrix Classical Exterior

attribute [local instance] indexOrder orderDec
variable {N : ℕ} {k : Type} [Field k]

/-- Greatest degree in the column corresponding to the zero parity. -/
def height (l : List (Letter N k)) : ℕ :=
  Finset.univ.sup fun i => (prod l i 0).natDegree

theorem at_height (l : List (Letter N k)) :
    ∃ i, (prod l i 0).natDegree = height l ∧ prod l i 0 ≠ 0 := by
  by_cases h : height l = 0
  · have hl : prod l (parity l) 0 ≠ 0 := by
      intro hz
      have hh := prod_constant l (parity l) 0
      simp [hz] at hh
    have hd : (prod l (parity l) 0).natDegree ≤ height l :=
      Finset.le_sup (f := fun i => (prod l i 0).natDegree) (Finset.mem_univ _)
    exact ⟨parity l, by omega, hl⟩
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => (prod l i 0).natDegree)
    refine ⟨i, hi.symm, fun hz => h ?_⟩
    rw [height, hi, hz, natDegree_zero]

theorem height_le (l : List (Letter N k)) : height l ≤ maxDeg (prod l) := by
  unfold height maxDeg
  apply Finset.sup_le
  intro i hi
  exact (Finset.le_sup (f := fun j => (prod l i j).natDegree)
    (Finset.mem_univ (0 : H N))).trans (Finset.le_sup (f := fun r => Finset.univ.sup fun j => (prod l r j).natDegree) hi)


private theorem escape_unique (x y z : k[X]) (b c : k)
    (hx : x ≠ 0) (hz : z ≠ 0)
    (hb : (y + x * (X * C b) * z).natDegree ≤ x.natDegree)
    (hc : (y + x * (X * C c) * z).natDegree ≤ x.natDegree) : b = c := by
  have he := (natDegree_sub_le _ _).trans (max_le hb hc)
  by_contra hne
  have hbc := sub_ne_zero.mpr hne
  have hm : (y + x * (X * C b) * z) - (y + x * (X * C c) * z) =
      C (b-c) * (X * (x*z)) := by
    rw [map_sub]
    ring
  rw [hm, natDegree_C_mul hbc, natDegree_X_mul (mul_ne_zero hx hz),
    natDegree_mul hx hz] at he
  omega

theorem drop_unique (a l : List (Letter N k)) (x : Base N)
    (ht : x.1 = true) (hp : passes (parity l)) (b c : k)
    (hb : height (a ++ (x,b)::l) ≤ height a)
    (hc : height (a ++ (x,c)::l) ≤ height a) : b = c := by
  obtain ⟨i,hi,hz⟩ := at_height a
  have hm (d : k) (hd : height (a ++ (x,d)::l) ≤ height a) :
      (prod (a ++ (x,d)::l) i 0).natDegree ≤ (prod a i 0).natDegree := by
    rw [hi]
    exact (Finset.le_sup (f := fun j => (prod (a ++ (x,d)::l) j 0).natDegree)
      (Finset.mem_univ i)).trans hd
  have he (d : k) : prod (a ++ (x,d)::l) i 0 =
      (prod a * prod l) i 0 + prod a i 0 * (X * C d) * feedback (prod l) 0 := by
    rw [prod_append, show prod ((x,d)::l) = shear N d * prod l by
      simp [prod, gate, tick, ht], ← mul_assoc, shear_between]
  replace hb := hm b hb
  replace hc := hm c hc
  rw [he] at hb hc
  exact escape_unique _ _ _ b c hz (feedback_ne l hp) hb hc

def dropAt (a : List (Letter N k)) : List (Letter N k) → Prop
  | [] => False
  | c::l => 16*N ≤ l.length ∧ tick c = true ∧ height (a ++ c::l) ≤ height a

def grows (l : List (Letter N k)) : Prop :=
  ∀ a b c, l = a ++ b ++ c → ¬ dropAt a b

variable [Fintype k]

theorem drop_step (a l : List (Letter N k)) :
    (∑ c, (law N k true).val c * bit (dropAt a (c::l))) ≤
      bit (¬ passes (parity l)) + (Fintype.card k : ℝ)⁻¹ := by
  by_cases hp : passes (parity l)
  · rw [show bit (¬ passes (parity l)) = 0 by simp [bit, hp], zero_add]
    apply one_exception
    intro x b c hb hc
    exact drop_unique a l x hb.2.1 hp b c hb.2.2 hc.2.2
  · rw [show bit (¬ passes (parity l)) = 1 by simp [bit, hp]]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (law N k true).norm.le
    exact Finset.sum_le_sum fun c _ =>
      mul_le_of_le_one_right ((law N k true).nonneg c) (bit_le _)


theorem drop_prob (a : List (Letter N k)) (j : ℕ) :
    (law N k true).prob j (dropAt a) ≤ err N j + (Fintype.card k : ℝ)⁻¹ := by
  let P := law N k true
  by_cases hj : 16*N+1 ≤ j
  · obtain _|n := j
    · omega
    rw [Law.prob, Law.cons']
    have h := P.mono n (f := fun l => ∑ c, P.val c * bit (dropAt a (c::l)))
      (g := fun l => bit (¬ passes (parity l)) + (Fintype.card k : ℝ)⁻¹)
      (fun l _ => drop_step a l)
    apply h.trans
    rw [Law.add, Law.const]
    apply add_le_add_left
    refine (high_tail N k n (by omega)).trans ?_
    unfold err
    gcongr
    omega
  · apply Law.le
    intro l hl
    have h : ¬ dropAt a l := by
      cases l with
      | nil => simp [dropAt]
      | cons c l =>
        rw [List.length_cons] at hl
        exact fun h => hj (by have := h.1; omega)
    rw [show bit (dropAt a l) = 0 by simp [bit, h]]
    unfold err
    positivity

theorem growth_prob (N : ℕ) (k : Type) [Field k] [Fintype k] (n : ℕ) :
    (law N k true).prob n (fun l => ¬ grows l) ≤
      (n+1 : ℝ)^2 * (err N n + (Fintype.card k : ℝ)⁻¹) := by
  apply Law.interval _ _ dropAt _ (by unfold err; positivity)
  · intro a j hj
    apply (drop_prob a j).trans
    unfold err
    gcongr
  · intro l _ h
    unfold grows at h
    push Not at h
    exact h

end LiouvilleProblem.Bank
