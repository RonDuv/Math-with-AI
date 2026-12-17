import Tensor.Space
import Tensor.Stop

/-! Renewal identity for the rank and the write moments. -/
open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Rates

variable {X V : Type} [AddCommGroup V] [Module F V]
variable (r : Rates X) {s : ℝ}

/-- Compute a sum by removing the first letter. -/
theorem first_letter (hs : 0 < s) {f d : List (Option X) → ℝ} {a b : ℝ}
    (hn : ∀ u, 0 ≤ f u) (hz : f [] = 0)
    (hm : ∀ x u, f (some x :: u) = f u) (hw : ∀ u, f (none :: u) = f u + d u)
    (hf : HasSum (fun u => r.write.stop s u * f u) a)
    (hd : HasSum (fun u => r.write.stop s u * d u) b) :
    s * a = b := by
  let den := s + r.write.total
  have hden : 0 < den := r.write.total_pos hs
  let G : Option X → ℝ := fun z => match z with
    | none => (a+b)/den
    | some x => (r.wt x * a)/den
  have hG : HasSum G (r.total*a/den + (a+b)/den) :=
    hs_option ((r.hs.mul_right a).div_const den)
  have h : HasSum (fun z : Option X × List (Option X) =>
      r.write.stop s (z.1 :: z.2) * f (z.1 :: z.2))
      (r.total*a/den + (a+b)/den) := by
    refine hs_pair (fun z => mul_nonneg (r.write.stop_nn hs _) (hn _)) ?_ hG
    rintro (_ | x)
    · apply ((hf.add hd).div_const den).congr_fun
      intro u
      rw [stop_cons', hw, show r.write.wt none = 1 by rfl]
      unfold den
      ring
    · apply ((hf.mul_left (r.wt x)).div_const den).congr_fun
      intro u
      rw [stop_cons', hm, show r.write.wt (some x) = r.wt x by rfl]
      unfold den
      ring
  have he := hf.unique (hs_cons (f := fun u => r.write.stop s u * f u) h)
  rw [hz, mul_zero, add_zero, ← add_div] at he
  have ha := (eq_div_iff hden.ne').mp he
  change a * (s+(r.total+1)) = _ at ha
  linarith

theorem hs_writes (hs : 0 < s) :
    HasSum (fun u => r.write.stop s u * writes u) (1/s) := by
  let h : Summable (fun u => r.write.stop s u * writes u) :=
    (r.write.hs_first hs).summable.of_nonneg_of_le
      (fun u => mul_nonneg (r.write.stop_nn hs _) (Nat.cast_nonneg _))
      (fun u => mul_le_mul_of_nonneg_left (by exact_mod_cast writes_le u) (r.write.stop_nn hs _))
  have he := r.first_letter hs (b := 1) (f := fun u => writes u) (d := fun _ => 1)
    (fun u => Nat.cast_nonneg _) (by simp [writes]) (fun x u => rfl)
    (fun u => by simp [writes]) h.hasSum (by simpa using r.write.hs_stop hs)
  rw [← he, mul_div_cancel_left₀ _ hs.ne']
  exact h.hasSum

theorem hs_writes_sq (hs : 0 < s) :
    HasSum (fun u => r.write.stop s u * (writes u : ℝ)^2) (1/s*(1+2*(1/s))) := by
  let h : Summable (fun u => r.write.stop s u * (writes u : ℝ)^2) :=
    (r.write.hs_second hs).summable.of_nonneg_of_le
      (fun u => mul_nonneg (r.write.stop_nn hs _) (sq_nonneg _))
      (fun u => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast writes_le u) 2) (r.write.stop_nn hs _))
  have hd : HasSum (fun u => r.write.stop s u * (1 + 2*(writes u : ℝ))) (1+2*(1/s)) := by
    apply ((r.write.hs_stop hs).add ((r.hs_writes hs).mul_left 2)).congr_fun
    intro u
    ring
  have he := r.first_letter hs (f := fun u => (writes u : ℝ)^2) (d := fun u => 1+2*(writes u : ℝ))
    (fun u => sq_nonneg _) (by simp [writes]) (fun x u => rfl)
    (fun u => by simp [writes]; ring) h.hasSum hd
  rw [← he, ← mul_assoc, one_div, inv_mul_cancel₀ hs.ne', one_mul]
  exact h.hasSum

variable (g : X → Aut V) (v : V)

def rank (s : ℝ) := ∑' u, r.write.stop s u * size g v u

def pivot (s : ℝ) := ∑' u, r.write.stop s u * survives g v u

theorem hs_rank (hs : 0 < s) :
    HasSum (fun u => r.write.stop s u * size g v u) (r.rank g v s) := by
  exact ((r.hs_writes hs).summable.of_nonneg_of_le
    (fun u => mul_nonneg (r.write.stop_nn hs _) (Nat.cast_nonneg (α := ℝ) (size g v u)))
    (fun u => mul_le_mul_of_nonneg_left (by exact_mod_cast size_le g v u)
      (r.write.stop_nn hs _))).hasSum

theorem hs_pivot (hs : 0 < s) :
    HasSum (fun u => r.write.stop s u * survives g v u) (r.pivot g v s) := by
  exact ((r.write.hs_stop hs).summable.of_nonneg_of_le
    (fun u => mul_nonneg (r.write.stop_nn hs _) (survives_nonneg g v u))
    (fun u => mul_le_of_le_one_right (r.write.stop_nn hs _) (survives_le_one g v u))).hasSum

theorem renewal (hs : 0 < s) : s * r.rank g v s = r.pivot g v s :=
  r.first_letter hs (f := fun u => size g v u) (d := survives g v)
    (fun u => Nat.cast_nonneg _) (by unfold size; rw [space, finrank_bot, Nat.cast_zero])
    (fun x u => by rw [size_move]) (size_write g v) (r.hs_rank g v hs) (r.hs_pivot g v hs)

theorem pivot_nonneg (hs : 0 < s) : 0 ≤ r.pivot g v s :=
  (r.hs_pivot g v hs).nonneg (fun u => mul_nonneg (r.write.stop_nn hs _) (survives_nonneg g v u))

theorem pivot_le_one (hs : 0 < s) : r.pivot g v s ≤ 1 :=
  hasSum_le (fun u => mul_le_of_le_one_right (r.write.stop_nn hs _) (survives_le_one g v u))
    (r.hs_pivot g v hs) (r.write.hs_stop hs)

theorem rank_nonneg (hs : 0 < s) : 0 ≤ r.rank g v s :=
  (r.hs_rank g v hs).nonneg (fun _ => mul_nonneg (r.write.stop_nn hs _) (Nat.cast_nonneg _))

theorem rank_le (hs : 0 < s) : r.rank g v s ≤ 1/s := by
  rw [le_div_iff₀ hs, mul_comm, renewal r g v hs]
  exact r.pivot_le_one g v hs

end LiouvilleProblem.Tensor.Rates
