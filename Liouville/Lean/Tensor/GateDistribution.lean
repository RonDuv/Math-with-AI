import Tensor.Gate
import Tensor.GeometricBounds
import RankTest.Words

/-! Conditional expectations for the costs charged at a test stage. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {X Y A E J T : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] {t : Test} {n : ℕ}

def lawP (t : Test) : Law t.A :=
  ⟨t.P, fun x => (t.posP x).le, by rw [← t.normP]; exact hasSum_fintype _⟩

def lawQ (t : Test) : Law t.A :=
  ⟨t.Q, fun x => (t.posQ x).le, by rw [← t.normQ]; exact hasSum_fintype _⟩

theorem Law.finite_average [Finite T] {p : Law X} (q : Law T) {f : T → X → ℝ} {a : T → ℝ}
    (h : ∀ t, p.Has (f t) (a t)) :
    p.Has (fun x => q.E (fun t => f t x)) (q.E a) := by
  let _ := Fintype.ofFinite T
  simp only [Law.E_eq_sum]
  exact Law.Has.sum Finset.univ fun i _ => (h i).mul (q.wt i)

namespace Gate
variable (q : Gate t X Y A E J) (z : A ⊗[F] E) (r : Rates X) (b : Rates Y) {s : ℝ}

theorem hs_failures (hs : 0 < s) (hb : 0 < b.total)
    (hc : (b.normal hb).Tracks q.code (lawQ t)) (n k : ℕ) :
    (r.histories b hs hb n).Has (fun a =>
      ∑ i, flag (failed (q.cols a.1) k i.val) * (writes (a.2 i) : ℝ))
    (avg t.Q n (fun y => failures (path t.g t.v y) k (n+1)) * (1/(s+b.total))) := by
  let f := fun i : Fin (n+1) => fun y : Fin n → t.A => flag (failed (path t.g t.v y) k i.val)
  let a := fun i => ((lawQ t).iid n).E (f i)
  have hw : (r.intervals b hs).Has (fun u => (writes u : ℝ)) (1/(s+b.total)) :=
    r.hs_writes (b.total_pos hs)
  have hh : avg t.Q n (fun y => failures (path t.g t.v y) k (n+1)) = ∑ i, a i := by
    unfold a
    rw [← Law.E_sum _ _ f, Law.iid_E_avg]
    change avg t.Q n _ = avg t.Q n _
    congr 1
    funext y
    exact (Fin.sum_univ_eq_sum_range (fun i => flag (failed (path t.g t.v y) k i)) (n+1)).symm
  rw [hh, Finset.sum_mul]
  refine Law.Has.sum (p := r.histories b hs hb n) Finset.univ
    (F := fun i u => f i (q.code ∘ u.1) * (writes (u.2 i) : ℝ))
    (b := fun i => a i * (1 / (s + b.total))) ?_
  intro i _
  have ha := (hc.iid n).test (f i)
  have hb' := hw.coordinate (fun _ => Nat.cast_nonneg _) i
  have hprod := ha.prod hb' (fun _ => flag_nonneg _) (fun _ => Nat.cast_nonneg _)
  exact hprod

theorem hs_repeat [Finite J] [Nonempty J] (hs : 0 < s) (hb : 0 < b.total)
    (hi : (b.normal hb).Tracks q.index (Law.uniform J)) (n : ℕ) :
    (r.histories b hs hb n).Has (fun a =>
      flag (¬ Function.Injective (q.index ∘ a.1)) * ∑ i, (writes (a.2 i) : ℝ))
      (((Law.uniform J).iid n).E (fun y => flag (¬ Function.Injective y)) *
      (((n:ℝ)+1) * (1/(s+b.total)))) := by
  have hw : (r.intervals b hs).Has (fun u => (writes u : ℝ)) (1/(s+b.total)) :=
    r.hs_writes (b.total_pos hs)
  have hsum := hw.sum_iid (fun _ => Nat.cast_nonneg _) (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hsum
  let _ := Fintype.ofFinite J
  have hprod := ((hi.iid n).test (fun y => flag (¬ Function.Injective y))).prod hsum
    (fun _ => flag_nonneg _) (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  exact hprod

theorem hs_local (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    (r.histories b hs hb n).Has (fun a => ∑ i, (size q.lower z (a.2 i) : ℝ))
      (((n:ℝ)+1) * r.rank q.lower z (s+b.total)) := by
  have hw : (r.intervals b hs).Has (fun u => (size q.lower z u : ℝ))
      (r.rank q.lower z (s+b.total)) := r.hs_rank _ _ (b.total_pos hs)
  have hsum := hw.sum_iid (fun _ => Nat.cast_nonneg _) (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hsum
  exact hsum.right _ (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem hs_count (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    (r.histories b hs hb n).Has (fun a => ∑ i, (writes (a.2 i) : ℝ))
      (((n:ℝ)+1) * (1/(s+b.total))) := by
  have hw : (r.intervals b hs).Has (fun u => (writes u : ℝ)) (1/(s+b.total)) :=
    r.hs_writes (b.total_pos hs)
  have hsum := hw.sum_iid (fun _ => Nat.cast_nonneg _) (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hsum
  exact hsum.right _ (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem hs_count_sq (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    (r.histories b hs hb n).Has (fun a => ∑ i, (writes (a.2 i) : ℝ)^2)
      (((n:ℝ)+1) * (1/(s+b.total) * (1+2*(1/(s+b.total))))) := by
  have hw : (r.intervals b hs).Has (fun u => (writes u : ℝ)^2)
      (1/(s+b.total) * (1+2*(1/(s+b.total)))) := r.hs_writes_sq (b.total_pos hs)
  have hsum := hw.sum_iid (fun _ => sq_nonneg _) (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hsum
  exact hsum.right _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem hs_table [Finite T] (p : Law T) (f : T → J → Aut E)
    (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    (r.histories b hs hb n).Has
      (fun a => p.E (fun t => q.rank z (f t) a.1 a.2))
      (p.E (fun i => r.condRank b hs hb (q.action (f i)) (z ⊗ₜ[F] t.v) n)) :=
  Law.finite_average (p := r.histories b hs hb n) p (f := fun i a => q.rank z (f i) a.1 a.2)
    (a := fun i => r.condRank b hs hb (q.action (f i)) (z ⊗ₜ[F] t.v) n)
    (fun i => r.hs_condRank b hs hb (q.action (f i)) (z ⊗ₜ[F] t.v) n)

theorem conditional_upper [FiniteDimensional F A] [FiniteDimensional F E]
    (hs : 0 < s) (hb : 0 < b.total) (hc : (b.normal hb).Tracks q.code (lawP t))
    (T : J → Aut E) (hn : n ≤ t.L) :
    r.condRank b hs hb (q.action T) (z ⊗ₜ[F] t.v) n ≤
      finrank F (A ⊗[F] E) * t.r := by
  let f := fun y : Fin n → t.A => (finrank F (columns (trajectory t.g t.v y)) : ℝ)
  have h := ((hc.iid n).test f).left ((r.intervals b hs).iid (n+1)) (fun _ => Nat.cast_nonneg _)
  have hh := (r.hs_condRank b hs hb (q.action T) (z ⊗ₜ[F] t.v) n).le
    (h.mul (finrank F (A ⊗[F] E))) (fun a => q.upper_rank z T a.1 a.2)
  rw [Law.iid_E_avg] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact RankTest.rank_mono t.P t.g t.v (fun a => (t.posP a).le) t.normP hn

end Gate
end LiouvilleProblem.Tensor
