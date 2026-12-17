import Tensor.Intervals
import Tensor.Law
import Tensor.Compare

/-! Independent words conditional on the number of upper category events. -/
open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y V : Type} [AddCommGroup V] [Module F V]

theorem writes_low (w : LowerWord X) : writes (w.map (low (Y := Y))) = writes w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · exact congrArg (fun n : ℕ => n+1) ih
    · exact ih

theorem writes_assemble {n : ℕ} (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    writes (assemble y u) = ∑ i, writes (u i) := by
  induction n with
  | zero => simp [assemble_zero, writes_low]
  | succ n ih =>
    rw [assemble_succ, writes_append, writes_low, Fin.sum_univ_succ]
    simp only [top, writes, ih]

namespace Rates
variable (r : Rates X) (b : Rates Y) {s : ℝ}

theorem stop_low_prepend (s : ℝ) (u : LowerWord X) (z : LowerWord (X ⊕ Y)) :
    (r.union b).write.stop s (u.map low ++ z) =
      r.write.reach (s+b.total) u * (r.union b).write.stop s z := by
  have hd : s + (r.union b).write.total = s+b.total+r.write.total := by
    change s+(r.total+b.total+1)=s+b.total+(r.total+1)
    ring
  have hw (a : Option X) : (r.union b).write.wt (low a) = r.write.wt a := by
    cases a <;> rfl
  induction u with
  | nil => simp [reach]
  | cons a u ih =>
    rw [List.map_cons, List.cons_append, stop_cons, reach_cons, hw, hd, ih, mul_assoc]

theorem stop_low (hs : 0 < s) (u : LowerWord X) :
    (r.union b).write.stop s (u.map low) =
      s/(s+b.total) * r.write.stop (s+b.total) u := by
  have h := r.stop_low_prepend b s u []
  have ht := b.total_pos hs
  have hd : s + (r.union b).write.total = s+b.total+r.write.total := by
    change s+(r.total+b.total+1)=s+b.total+(r.total+1)
    ring
  rw [List.append_nil, stop_nil, hd] at h
  rw [h]
  change _ = s/(s+b.total) * ((s+b.total)/(s+b.total+r.write.total) * r.write.reach _ u)
  rw [← mul_assoc, div_mul_div_cancel₀ ht.ne', mul_comm]

theorem stop_interval (hs : 0 < s) (hb : 0 < b.total)
    (u : LowerWord X) (y : Y) (z : LowerWord (X ⊕ Y)) :
    (r.union b).write.stop s (u.map low ++ top y :: z) =
      b.total/(s+b.total) * (b.normal hb).wt y * r.write.stop (s+b.total) u *
      (r.union b).write.stop s z := by
  have ht := b.total_pos hs
  have hu := r.write.total_pos ht
  have hd : s + (r.union b).write.total = s+b.total+r.write.total := by
    change s+(r.total+b.total+1)=s+b.total+(r.total+1)
    ring
  rw [stop_low_prepend, stop_cons, hd, show (r.union b).write.wt (top y) = b.wt y by rfl]
  change _ = b.total/(s+b.total) * (b.wt y/b.total) *
    ((s+b.total)/(s+b.total+r.write.total)*r.write.reach _ u) * _
  field_simp

def intervals (hs : 0 < s) := r.write.stopped (b.total_pos hs)

def histories (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    Law ((Fin n → Y) × (Fin (n+1) → LowerWord X)) :=
  ((b.normal hb).iid n).both ((r.intervals b hs).iid (n+1))

theorem stop_assemble (hs : 0 < s) (hb : 0 < b.total)
    {n : ℕ} (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    (r.union b).write.stop s (assemble y u) =
      geom s b.total n * (r.histories b hs hb n).wt (y,u) := by
  induction n with
  | zero =>
    rw [assemble_zero, stop_low r b hs]
    simp [histories, intervals, stopped, Law.iid, Law.both, geom]
  | succ n ih =>
    rw [assemble_succ, stop_interval r b hs hb, ih]
    simp only [histories, intervals, stopped, Law.iid, Law.both, geom, pow_succ]
    rw [Fin.prod_univ_succ (fun i => (b.normal hb).wt (y i)),
      Fin.prod_univ_succ (fun i => r.write.stop (s+b.total) (u i))]
    ring

/-- Disintegrate a stopped expectation into conditional expectations over
a fixed number of upper events. -/
theorem split (hs : 0 < s) (hb : 0 < b.total)
    {f : LowerWord (X ⊕ Y) → ℝ} {a : ℝ} {g : ℕ → ℝ}
    (hf : HasSum (fun w => (r.union b).write.stop s w * f w) a)
    (hg : ∀ n, (r.histories b hs hb n).Has (fun z => f (assemble z.1 z.2)) (g n)) :
    HasSum (fun n => geom s b.total n * g n) a := by
  have h := (chunkEquiv X Y).hasSum_iff.mpr hf
  apply h.sigma
  intro n
  apply (HasSum.mul_left (geom s b.total n) (hg n)).congr_fun
  rintro ⟨y,u⟩
  rw [Function.comp_apply, chunkEquiv_apply, stop_assemble r b hs hb, mul_assoc]

theorem histories_writes (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    (r.histories b hs hb n).Has (fun z => (writes (assemble z.1 z.2) : ℝ))
      ((n+1 : ℕ) * (1/(s+b.total))) := by
  have hw : (r.intervals b hs).Has (fun u => (writes u : ℝ)) (1/(s+b.total)) :=
    r.hs_writes (b.total_pos hs)
  have h := (hw.sum_iid (fun u => Nat.cast_nonneg _) (n+1)).right ((b.normal hb).iid n)
    (fun u => Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
  apply h.congr
  intro z
  rw [writes_assemble, Nat.cast_sum]

def condRank (hs : 0 < s) (hb : 0 < b.total) (g : (X ⊕ Y) → Aut V) (v : V) (n : ℕ) :=
  (r.histories b hs hb n).E (fun z => (size g v (assemble z.1 z.2) : ℝ))

theorem hs_condRank (hs : 0 < s) (hb : 0 < b.total)
    (g : (X ⊕ Y) → Aut V) (v : V) (n : ℕ) :
    (r.histories b hs hb n).Has (fun z => (size g v (assemble z.1 z.2) : ℝ))
      (r.condRank b hs hb g v n) :=
  (r.histories_writes b hs hb n).dominate (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_le.mpr (size_le _ _ _))

theorem split_rank (hs : 0 < s) (hb : 0 < b.total) (g : (X ⊕ Y) → Aut V) (v : V) :
    HasSum (fun n => geom s b.total n * r.condRank b hs hb g v n)
      ((r.union b).rank g v s) :=
  r.split b hs hb ((r.union b).hs_rank g v hs) (r.hs_condRank b hs hb g v)

end Rates
end LiouvilleProblem.Tensor
