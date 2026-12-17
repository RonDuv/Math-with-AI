import Exterior.Tag
import RankTest.Probability

/-! # Identification of the trajectory rank of the finite binary test -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
open LiouvilleProblem.RankTest LiouvilleProblem.Bank

variable {A k ι : Type} [Field k] [Algebra F k] [Fintype ι] [DecidableEq ι]
  {W M n : ℕ} {g : A → Matrix ι ι k[X]}

instance fintype_window [Fintype k] : Fintype (window k ι W) := by
  let _ := Module.finite_of_finite k (M := window k ι W)
  exact Fintype.ofFinite _

omit [Algebra F k] [DecidableEq ι] in
theorem finite_register [Fintype k] (M : ℕ) : Finite (F × Tape k ι M) := by
  let _ := finite_tape (k := k) (ι := ι) M
  let _ := Module.finite_of_finite k (M := Tape k ι M)
  infer_instance

theorem step_columns (M : ℕ) (hs : ∀ a, g a * g a = 1) (x : Fin n → Activity A k ι W) :
    columns (trajectory (step F M hs) (tag F (Tape k ι M)) x) =
      plane ((shots F g (List.ofFn x)).map (storeF F k ι M)) := by
  induction n with
  | zero =>
    rw [columns_eq, zero_trajectory, List.ofFn_zero, shots, Submodule.map_bot, plane_bot]
    have he : later (trajectory (step F M hs) (tag F (Tape k ι M)) x) = ⊥ := by
      unfold later
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [he, bot_sup_eq]
  | succ n ih =>
    have h (a : Activity A k ι W) (l : Fin n → Activity A k ι W) :
        columns (trajectory (step F M hs) (tag F (Tape k ι M)) (Fin.cons a l)) =
          plane ((shots F g (List.ofFn (Fin.cons a l))).map (storeF F k ι M)) := by
      rw [columns_eq, zero_trajectory, later_cons, ih, List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact step_plane F M hs a (List.ofFn l)
    simpa only [Fin.cons_self_tail] using h (x 0) (Fin.tail x)

theorem step_finrank (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (x : Fin n → Activity A k ι W) (hM : W+n ≤ M) :
    finrank F (columns (trajectory (step F M hs) (tag F (Tape k ι M)) x)) =
      1 + finrank F (shots F g (List.ofFn x)) := by
  have h : shots F g (List.ofFn x) ≤ win F k ι M :=
    (shots_bound F hd _).trans (win_mono F
      ((Nat.add_le_add_left (count_le_length _) W).trans (by rw [List.length_ofFn]; exact hM)))
  rw [step_columns, plane_rank, storeF_rank h]

def size (g : A → Matrix ι ι k[X]) (x : List (Activity A k ι W)) : ℝ :=
  (finrank F (shots F g x) : ℝ)

theorem step_rank [Fintype A] [Fintype k] (P : Law (Activity A k ι W))
    (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hM : W+n ≤ M) :
    RankTest.rank P.val (step F M hs) (tag F (Tape k ι M)) n = 1 + P.E n (size g) := by
  unfold RankTest.rank
  simp_rw [step_finrank hs hd _ hM, Nat.cast_add, Nat.cast_one]
  rw [avg_add, avg_const P.val P.norm]
  rfl

end LiouvilleProblem.Exterior
