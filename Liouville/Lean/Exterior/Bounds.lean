import Exterior.Capture

/-! # Averaging the marginal rank estimates over successive blocks -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
open LiouvilleProblem.RankTest LiouvilleProblem.Bank

variable {A k ι : Type} [Field k] [Algebra F k] [Fintype ι] [DecidableEq ι]
  {W R B : ℕ} {g : A → Matrix ι ι k[X]}

def movement (g : A → Matrix ι ι k[X]) (x : List (Activity A k ι W)) : ℝ :=
  (disp (rat (advance g x)) : ℝ)

def upperRank (B : ℕ) (g : A → Matrix ι ι k[X]) (x : List (Activity A k ι W)) : ℝ :=
  (finrank F (stock F g B x) : ℝ)

def lowerRank (g : A → Matrix ι ι k[X]) (x : List (Activity A k ι W)) : ℝ :=
  (finrank F (frame F g x) : ℝ)

variable [Fintype k] [Fintype A] (P : Law A) (hR : 2 ≤ R)

theorem mean_fresh (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hu : R = 100 * width k ι) (hB : 4 ≤ B) (x : List (Activity A k ι (4*B))) :
    size g x + (fresh F g B x : ℝ) * (1/2) ≤
      (mixed P (window k ι (4*B)) hR).E (R*B) (fun y => size g (x++y)) := by
  let L := mixed P (window k ι (4*B)) hR
  let cap := fun y : List (Activity A k ι (4*B)) => win F k ι (2*B) ≤ shots F g y
  have he : L.E (R*B) (fun y => size g x + fresh F g B x * bit (cap y)) ≤
      L.E (R*B) (fun y => size g (x++y)) := by
    apply L.mono
    intro y _
    by_cases hy : cap y
    · simp only [bit,ite_eq_left hy,mul_one,size]
      exact_mod_cast capture_growth F g B x y hy
    simp only [bit,ite_eq_right hy,mul_zero,add_zero,size]
    exact_mod_cast shots_growth F g x y
  rw [L.add, L.const, L.mul] at he
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (capture_prob P hR hs hd hu hB) (Nat.cast_nonneg _))) he

theorem lower_increment (hs : ∀ a, g a * g a = 1)
    (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hu : R = 100 * width k ι) (hB : 4 ≤ B) (x : List (Activity A k ι (4*B))) :
    (mixed P (window k ι (4*B)) hR).E (R*B)
        (fun y => lowerRank g (x++y) - 3*size g (x++y)) ≤
      (lowerRank g x - 3*size g x) + width k ι := by
  let L := mixed P (window k ι (4*B)) hR
  have he : L.E (R*B) (fun y => lowerRank g (x++y) + size g x) ≤
      L.E (R*B) (fun y => lowerRank g x + fresh F g B x +
        width k ι * (excess B (countA y) : ℝ) + size g (x++y)) := by
    apply L.mono
    intro y _
    unfold lowerRank size width
    exact_mod_cast frame_block F hs hd B x y
  rw [L.add, L.const, L.add, L.add, L.const, L.mul] at he
  have hw := mul_le_mul_of_nonneg_left (mean_excess P (window k ι (4*B)) hR
    (by omega : 0 < B)) (Nat.cast_nonneg (α := ℝ) (width k ι))
  have hn := mean_fresh P hR hs hd hu hB x
  rw [mean_sub, Law.mul]
  unfold L at he
  linarith only [he, hw, hn]

theorem lower_blocks (hs : ∀ a, g a * g a = 1)
    (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hu : R = 100 * width k ι) (hB : 4 ≤ B) (m : ℕ) :
    (mixed P (window k ι (4*B)) hR).E (m*(R*B)) (fun x => lowerRank g x - 3*size g x) ≤
      m * (width k ι : ℝ) := by
  let L := mixed P (window k ι (4*B)) hR
  induction m with
  | zero =>
    rw [Nat.zero_mul, Law.zero, lowerRank, frame, shots, advance_nil, shadowF_one, size, shots,
      bot_sup_eq, finrank_bot, Nat.cast_zero]
    norm_num
  | succ m ih =>
    rw [Nat.succ_mul m (R*B), Law.split]
    have he : L.E (m*(R*B)) (fun x => lowerRank g x - 3*size g x + width k ι) ≤
        ((m+1 : ℕ) : ℝ) * width k ι := by
      rw [L.add, L.const, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih le_rfl
    exact le_trans (L.mono _ (fun x _ => lower_increment P hR hs hd hu hB x)) he

theorem mean_lower (hs : ∀ a, g a * g a = 1)
    (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hu : R = 100 * width k ι) (hB : 4 ≤ B) :
    finrank F k * (mixed P (window k ι (4*B)) hR).E (R*B^2) (movement g) ≤
      3 * (mixed P (window k ι (4*B)) hR).E (R*B^2) (size g) + B * (width k ι : ℝ) := by
  let L := mixed P (window k ι (4*B)) hR
  have hl := lower_blocks P hR hs hd hu hB B
  rw [show B*(R*B) = R*B^2 by ring, mean_sub, Law.mul] at hl
  have h := sub_le_iff_le_add.mp hl
  rw [add_comm] at h
  refine le_trans ?_ h
  rw [← Law.mul]
  apply L.mono
  intro x _
  unfold movement lowerRank
  exact_mod_cast frame_lower F g x


theorem upper_increment (hs : ∀ a, g a * g a = 1)
    (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (n : ℕ) (x : List (Activity A k ι (4*B))) :
    (mixed P (window k ι (4*B)) hR).E n (fun y => upperRank B g (x++y)) ≤
      (mixed P (window k ι (4*B)) hR).E n (upperRank B g) +
        finrank F k * movement g x + width k ι * (excess B (countA x) : ℝ) := by
  let L := mixed P (window k ι (4*B)) hR
  have he : L.E n (fun y => upperRank B g (x++y)) ≤ L.E n
      (fun y => upperRank B g y + finrank F k * movement g x +
        width k ι * (excess B (countA x) : ℝ)) := by
    apply L.mono
    intro y _
    unfold upperRank movement width
    exact_mod_cast stock_block F hs hd x y
  rw [L.add, L.add, L.const, L.const] at he
  exact he

theorem upper_blocks (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hB : 0 < B) (m : ℕ) :
    (mixed P (window k ι (4*B)) hR).E (m*(R*B)) (upperRank B g) ≤
      (width k ι : ℝ) * (6*B) +
        m * (finrank F k * (mixed P (window k ι (4*B)) hR).E (R*B) (movement g) +
          width k ι) := by
  let L := mixed P (window k ι (4*B)) hR
  induction m with
  | zero =>
    rw [Nat.zero_mul, Law.zero, upperRank, stock, shots, sup_bot_eq, rank_win]
    unfold width
    push_cast
    simp
  | succ m ih =>
    rw [Nat.succ_mul m (R*B), add_comm (m*(R*B)), Law.split]
    have he := L.mono (R*B) (f := fun x => L.E (m*(R*B)) (fun y => upperRank B g (x++y)))
      (g := fun x => L.E (m*(R*B)) (upperRank B g) + finrank F k * movement g x +
        width k ι * (excess B (countA x) : ℝ))
      (fun x _ => upper_increment P hR hs hd (m*(R*B)) x)
    rw [L.add, L.add, L.const, L.mul, L.mul] at he
    have hw := mul_le_mul_of_nonneg_left (mean_excess P (window k ι (4*B)) hR hB)
      (Nat.cast_nonneg (α := ℝ) (width k ι))
    apply he.trans
    unfold L
    rw [Nat.cast_succ]
    linarith only [ih, hw]

theorem mean_upper (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hB : 0 < B) :
    (mixed P (window k ι (4*B)) hR).E (R*B^2) (size g) ≤
      (width k ι : ℝ) * (6*B) +
        B * (finrank F k * (mixed P (window k ι (4*B)) hR).E (R*B) (movement g) +
          width k ι) := by
  have he := upper_blocks P hR hs hd hB B
  rw [show B*(R*B) = R*B^2 by ring] at he
  refine le_trans (Law.mono _ _ ?_) he
  intro x _
  unfold upperRank size
  exact_mod_cast Submodule.finrank_mono
    (show shots F g x ≤ stock F g B x from le_sup_right)

end LiouvilleProblem.Exterior
