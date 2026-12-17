import Boundary.Writes
import Tensor.RotationCount

/-!
# Write rank and entropy

Translation invariance bounds every conditional atom by the reciprocal of
the cardinality of the write span. Its binary dimension therefore lower-bounds
conditional entropy in bits. Each write whose column lies outside the later
span contributes one dimension.
-/

open scoped BigOperators
open Finset Real Equiv
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank RankTest Tensor

variable {A V : Type} [AddCommGroup V] [Module F V]

theorem shift_count (W : Submodule F V) [Fintype W] (y z : Perm V) :
    ∑ u : W, bit (shift (u : V) * y = z) ≤ 1 := by
  by_cases h : ∃ u : W, shift (u : V) * y = z
  · obtain ⟨u,rfl⟩ := h
    rw [sum_eq_single u]
    · exact bit_le _
    · intro w _ hwu
      have hn : shift (w : V) * y ≠ shift (u : V) * y := by
        intro he
        have hx := congrArg (fun p : Perm V => p 0) (mul_right_cancel he)
        exact hwu (Subtype.ext (by simpa using hx))
      simp [bit, hn]
    · simp
  · push Not at h
    simp [bit, h]

variable (g : A → Tensor.Aut V) (v : V)

/-- All translations by the write span give distinct, equally likely
group elements. This is enough to bound the largest atom. -/
theorem write_mass (l : List (Option A)) (z : Perm V) :
    (2 : ℝ) ^ Tensor.size g v l * mass fair (written g v l) l.length z ≤ 1 := by
  let _ : Finite (space g v l) := Module.finite_of_finite F
  let _ := Fintype.ofFinite (space g v l)
  have hs : fair.E l.length (fun b =>
      ∑ u : space g v l, bit (shift (u : V) * written g v l b = z)) ≤ 1 :=
    fair.le _ fun _ _ => shift_count _ _ _
  have he (u : space g v l) : fair.E l.length
      (fun b => bit (shift (u : V) * written g v l b = z)) =
      mass fair (written g v l) l.length z :=
    given_shift g v l u.property (fun y => bit (y = z))
  rw [fair.sum _ univ (fun (u : space g v l) b => bit (shift (u : V) * written g v l b = z))] at hs
  simp only [he, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    vector_card, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs

theorem write_entropy (l : List (Option A)) :
    log 2 * Tensor.size g v l ≤ entropy fair (written g v l) l.length := by
  apply entropy_of_peak _ fair_pos
  intro z
  rw [mul_comm, ← log_pow, exp_neg, exp_log (by positivity), inv_eq_one_div,
    le_div_iff₀ (by positivity), mul_comm]
  exact write_mass g v l z

variable [Fintype A] (P : Law (Option A))

theorem rank_entropy (hP : ∀ a, 0 < P.val a) (n : ℕ) :
    log 2 * P.E n (fun l => (Tensor.size g v l : ℝ)) ≤
      entropy (joint P fair) (endpoint (symbol g v)) n := by
  refine le_trans ?_ (entropy_joint P fair hP fair_pos _ n)
  rw [← P.mul]
  apply P.mono
  intro l hl
  rw [← hl]
  exact write_entropy g v l

theorem rank_increment (n : ℕ) :
    P.E (n+1) (fun l => (Tensor.size g v l : ℝ)) =
    P.E n (fun l => (Tensor.size g v l : ℝ)) + P.val none * P.E n (survives g v) := by
  rw [P.cons, Fintype.sum_option]
  simp_rw [size_write, size_move, P.add]
  have hp := P.norm
  rw [Fintype.sum_option] at hp
  rw [← sum_mul, eq_sub_iff_add_eq'.mpr hp]
  ring

theorem linear_rank {c : ℝ} (hc : ∀ n, c ≤ P.E n (survives g v)) (n : ℕ) :
    P.val none * c * n ≤ P.E n (fun l => (Tensor.size g v l : ℝ)) := by
  induction n with
  | zero => simp [Law.zero, Tensor.size, space]
  | succ n ih =>
    rw [rank_increment, Nat.cast_succ, mul_add, mul_one]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (hc n) (P.nonneg _))

theorem positive_entropy (hP : ∀ a, 0 < P.val a)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ P.E n (survives g v)) :
    ¬ Sublinear (joint P fair) (endpoint (symbol g v)) := by
  obtain ⟨c,hc,h⟩ := hc
  have hlog : 0 < log 2 := log_pos (by norm_num)
  intro hh
  obtain ⟨n,hn⟩ := hh (log 2 * (P.val none * c)) (mul_pos hlog (mul_pos (hP _) hc))
  rw [mul_assoc] at hn
  exact hn.not_ge ((mul_le_mul_of_nonneg_left (linear_rank g v P h n) hlog.le).trans
    (rank_entropy g v P hP n))

end LiouvilleProblem.Boundary
