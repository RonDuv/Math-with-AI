import Tensor.Shift
import Tensor.GeometricBounds

/-! Rank gain by adjoining a finite translation factor. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {G X Y A : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup A] [Module F A] (g : X → Aut A) (h : Y → Aut A)
    (k : Y → G) (a : A) (r : Rates X) (b : Rates Y) {s : ℝ}

theorem hs_padloss (hs : 0 < s) (hb : 0 < b.total)
    (p : Law G) (hp : (b.normal hb).Tracks k p) (n : ℕ) :
    (r.histories b hs hb n).Has (fun z =>
      ∑ i, flag (duplicate (k ∘ z.1) i) * (writes (z.2 i) : ℝ))
      ((p.iid n).E collisions * (1/(s+b.total))) := by
  let f := fun i : Fin (n+1) => fun y : Fin n → G => flag (duplicate y i)
  have hw : (r.intervals b hs).Has (fun u => (writes u : ℝ)) (1/(s+b.total)) :=
    r.hs_writes (b.total_pos hs)
  change (r.histories b hs hb n).Has _ ((p.iid n).E (fun y => ∑ i, f i y) * (1/(s+b.total)))
  rw [Law.E_sum _ _ f, Finset.sum_mul]
  refine Law.Has.sum (p := r.histories b hs hb n) Finset.univ
    (F := fun i z => f i (k ∘ z.1) * (writes (z.2 i) : ℝ))
    (b := fun i => (p.iid n).E (f i) * (1 / (s + b.total))) ?_
  intro i _
  have ha := (hp.iid n).test (f i)
  have hb' := hw.coordinate (fun _ => Nat.cast_nonneg _) i
  have hprod := ha.prod hb' (fun _ => flag_nonneg _) (fun _ => Nat.cast_nonneg _)
  exact hprod

theorem hs_intervals (hs : 0 < s) (hb : 0 < b.total) (n : ℕ) :
    (r.histories b hs hb n).Has (fun z => ∑ i, (size g a (z.2 i) : ℝ))
      (((n:ℝ)+1) * r.rank g a (s+b.total)) := by
  have hw : (r.intervals b hs).Has (fun u => (size g a u : ℝ))
      (r.rank g a (s+b.total)) := r.hs_rank g a (b.total_pos hs)
  have hsum := hw.sum_iid (fun _ => Nat.cast_nonneg _) (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hsum
  exact hsum.right _ (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem pad_arithmetic {n c r a u w δ d : ℝ} (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hr : u*w ≤ r)
    (ha : a ≤ n*(d*n+δ)) (h : (n+1)*r ≤ c + a*w) :
    (n+1)*(u-δ-d*n)*w ≤ c := by
  have h₁ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ n+1)
  have h₂ := mul_le_mul_of_nonneg_right ha hw
  have h₃ := mul_nonneg (add_nonneg (mul_nonneg hd hn) hδ) hw
  linarith

variable [FiniteDimensional F A] {δ d u : ℝ}

theorem pad_conditional (hs : 0 < s) (hb : 0 < b.total) (p : Law G)
    (hp : (b.normal hb).Tracks k p) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hu : u ≤ r.pivot g a (s+b.total)) (n : ℕ)
    (hm : (∑ i ∈ Finset.range n, p.prob (i+1) 0) ≤ d*n+δ) :
    ((n:ℝ)+1)*(u-δ-d*n)/(s+b.total) ≤
      r.condRank b hs hb (padAction g h k) (a ⊗ₜ[F] basisVec (0:G)) n := by
  have hlocal := hs_intervals g a r b hs hb n
  have hnew := r.hs_condRank b hs hb (padAction g h k) (a ⊗ₜ[F] basisVec (0:G)) n
  have hcost := hs_padloss k r b hs hb p hp n
  have hsum := hlocal.le (hnew.add hcost) (fun z => pad_cost g h k a z.1 z.2)
  have hcoll := (p.E_collisions n).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
  have ht := b.total_pos hs
  have hr : u * (1/(s+b.total)) ≤ r.rank g a (s+b.total) := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ ht, mul_comm, r.renewal g a ht]
    exact hu
  rw [div_eq_mul_inv, ← one_mul (s+b.total)⁻¹]
  exact pad_arithmetic (Nat.cast_nonneg _) (by positivity) hd hδ hr hcoll hsum

theorem pad_pivot (hs : 0 < s) (hb : 0 < b.total) (p : Law G)
    (hp : (b.normal hb).Tracks k p) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hu : u ≤ r.pivot g a (s+b.total))
    (hm : ∀ n : ℕ, (∑ i ∈ Finset.range n, p.prob (i+1) 0) ≤ d*n+δ) :
    u - δ - 2*d*(b.total/s) ≤ (r.union b).pivot (padAction g h k)
      (a ⊗ₜ[F] basisVec (0:G)) s :=
  r.pivot_lower b hs hb _ _ (fun n => pad_conditional g h k a r b hs hb p hp hd hδ hu n (hm n))

theorem pad_torus (m : ℕ) [NeZero m] (k : Y → TorusGroup m) (τ : Torus (δ/4))
    (hs : 0 < s) (hb : 0 < b.total) (hδ : 0 ≤ δ)
    (hu : u ≤ r.pivot g a (s+b.total)) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hd : η ≤ δ/4)
    (hw : ∀ x, (1-η)*(τ.nominal m).wt x ≤ ((b.normal hb).image k).wt x) :
    u - δ - 2*(8/(m:ℝ)^3)*(b.total/s) ≤
      (r.union b).pivot (padAction g h k) (a ⊗ₜ[F] basisVec (0:TorusGroup m)) s := by
  apply pad_pivot g h k a r b hs hb _ ((b.normal hb).tracks_image k) (by positivity) hδ hu
  intro n
  rw [div_mul_eq_mul_div]
  exact τ.actual_prob m _ hη hη' hd hw n

end LiouvilleProblem.Tensor
