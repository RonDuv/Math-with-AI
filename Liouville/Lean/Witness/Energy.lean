import Witness.Access
import Witness.Score
import Witness.Converge

/-! A finite comparison of the optimal prediction scores at two different times. -/

open scoped Topology
open Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Posterior
open Bank Boundary

variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G) (a b : G)

theorem maximal (n : ℕ) :
    objective P s a b n (score P s a b n) = value P s a b n := by
  have hz (x : G) : walk P s n (fun _ => 0) x = 0 := P.const _ _
  simpa only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), hz, add_zero]
    using optimal P s a b n (score P s a b n)

/-- A test after m more steps gives, by averaging, at least as good a test now. -/
theorem objective_le (n m : ℕ) (u : G → ℝ) :
    objective P s a b (n+m) u ≤ objective P s a b n (walk P s m u) := by
  simp only [objective, cut_walk P s n m]
  linarith only [walk_le P s (square_walk P s m u) n a, walk_le P s (square_walk P s m u) n b]

/-- Drop in the optimal value controls the squared discrepancy at a. -/
theorem loss (n m : ℕ) :
    walk P s n (fun y => (score P s a b n y - walk P s m (score P s a b (n+m)) y)^2) a ≤
      value P s a b n - value P s a b (n+m) := by
  let u := score P s a b (n+m)
  have hb := walk_pos P s (fun y => sq_nonneg (score P s a b n y - walk P s m u y)) n b
  have hi := objective_le P s a b n m u
  rw [show objective P s a b (n+m) u = _ from maximal P s a b (n+m)] at hi
  linarith only [hb, hi, optimal P s a b n (walk P s m u)]

theorem decreasing : Antitone (value P s a b) := by
  intro n l h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  exact sub_nonneg.mp ((walk_pos P s (fun _ => sq_nonneg _) n a).trans (loss P s a b n m))

theorem value_nonneg (n : ℕ) : 0 ≤ value P s a b n := by
  have hz (x : G) : walk P s n (fun _ => 0) x = 0 := P.const _ _
  rw [← optimal P s a b n (fun _ => 0)]
  simp only [objective, zero_pow (by decide : (2:ℕ) ≠ 0), hz, sub_self, mul_zero, zero_add]
  exact add_nonneg (walk_pos P s (fun _ => sq_nonneg _) n a)
    (walk_pos P s (fun _ => sq_nonneg _) n b)

theorem score_limit (hp : ∀ i, 0 < P.val i) (hgen : Subgroup.closure (Set.range s) = ⊤)
    (hi : ∀ i, ∃ j, s j = (s i)⁻¹) {i : A} (hid : s i = 1) :
    ∃ F : G → ℝ, (∀ x, Tendsto (fun n => walk P s n (score P s a b n) x) atTop (𝓝 (F x))) ∧
      (∀ x, |F x| ≤ 1) ∧ Harmonic P s F :=
  converges P s hid (hp i) _ (score_bound P s a b) _
    (decreasing P s a b) (value_nonneg P s a b)
    (delayed P s (reachable P s hp hgen hi a) _ _ (loss P s a b))

end LiouvilleProblem.Posterior

