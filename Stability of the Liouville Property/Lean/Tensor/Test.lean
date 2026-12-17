import Tensor.GateDistribution
import Tensor.GateNumerics

/-! A complete test stage for an arbitrary pair of record alphabets before
and at the new level, with exactly the prescribed letter marginals. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

structure Budget (t : Test) (E J : Type) [AddCommGroup E] [Module F E]
    (δ b : ℝ) (k D l : ℕ) : Prop where
  pos : 0 < δ
  table : 1/(2^l:ℝ) ≤ δ
  lists : 0 < k
  cap : 0 < D
  many : 1 ≤ k*t.p*δ
  large : 1+2*(1/b) ≤ δ*D
  indices : (t.L:ℝ)^2 ≤ δ * Nat.card J
  dim : k*D+(t.L+1+l)+1 ≤ finrank F E

namespace Gate
variable {X Y A E J : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] {t : Test} (q : Gate t X Y A E J)
    (z : A ⊗[F] E) (r : Rates X) (b : Rates Y) {s δ : ℝ} {n k D l : ℕ}
    [FiniteDimensional F A] [FiniteDimensional F E]

theorem pivot_upper (hs : 0 < s) (hb : 0 < b.total)
    (hc : (b.normal hb).Tracks q.code (lawP t)) (T : J → Aut E) :
    (r.union b).pivot (q.action T) (z ⊗ₜ[F] t.v) s ≤
      s * (finrank F (A ⊗[F] E) * t.r) + 2*(1/t.L)*(b.total/s) := by
  have h := q.conditional_upper z r b hs hb hc T (n := t.L) le_rfl
  exact r.pivot_upper b hs hb _ _
    ((r.condRank_nonneg b hs hb _ _ _).trans h) t.posL
    (fun n hn => q.conditional_upper z r b hs hb hc T hn)

attribute [local instance] finite_aut
variable [Finite J] [Nonempty J]

theorem conditional_lower (hs : 0 < s) (hb : 0 < b.total)
    (hc : (b.normal hb).Tracks q.code (lawQ t))
    (hi : (b.normal hb).Tracks q.index (Law.uniform J))
    (h : Budget t E J δ b.total k D l) (hn : n ≤ t.L) {u : ℝ}
    (hu : u ≤ r.pivot q.lower z (s+b.total)) :
    ((n:ℝ)+1) * (u-4*δ)/(s+b.total) ≤
      (Law.uniform (J → Aut E)).E (fun T => r.condRank b hs hb (q.action T) (z ⊗ₜ[F] t.v) n) := by
  have hd : k*D+(n+1+l)+1 ≤ finrank F E := (by omega : k*D+(n+1+l)+1 ≤ k*D+(t.L+1+l)+1).trans h.dim
  have h₁ := q.hs_table z r b (Law.uniform (J → Aut E)) id hs hb n
  have h₂ := (hs_count r b hs hb n).mul (1/(2^l:ℝ))
  have h₃ := q.hs_repeat r b hs hb hi n
  have h₄ := q.hs_failures r b hs hb hc n k
  have h₅ := (hs_count_sq r b hs hb n).mul (1/(D:ℝ))
  have hsum := (((h₁.add h₂).add h₃).add h₄).add h₅
  have ht := (q.hs_local z r b hs hb n).le hsum
    (fun a => q.conditional_cost z a.1 a.2 hd h.lists h.cap)
  have hi' := (Law.uniform_repeat (J := J) n).trans
    (counts_le n t.L hn (Nat.card J) Nat.card_pos h.indices)
  have hf := failures_le t k n hn h.pos h.many
  have hD := square_loss h.cap hb hs h.large
  have hl : u * (1/(s+b.total)) ≤ r.rank q.lower z (s+b.total) := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (b.total_pos hs), mul_comm]
    rw [r.renewal q.lower z (b.total_pos hs)]
    exact hu
  have hpos := b.total_pos hs
  rw [div_eq_mul_inv, ← one_mul (s+b.total)⁻¹]
  exact retained_arithmetic (by positivity) (by positivity) hl h.table hi' hf hD ht

theorem pivot_lower (hs : 0 < s) (hb : 0 < b.total)
    (hc : (b.normal hb).Tracks q.code (lawQ t))
    (hi : (b.normal hb).Tracks q.index (Law.uniform J))
    (h : Budget t E J δ b.total k D l) {u : ℝ}
    (hu : u ≤ r.pivot q.lower z (s+b.total)) :
    ∃ T, u - 4*δ - 2*(1/t.L)*(b.total/s) ≤
      (r.union b).pivot (q.action T) (z ⊗ₜ[F] t.v) s := by
  have ha : u - 4*δ ≤ 1 :=
    (sub_le_self _ (mul_nonneg (by norm_num) h.pos.le)).trans
      (hu.trans (r.pivot_le_one q.lower z (b.total_pos hs)))
  exact r.pivot_lower_table b hs hb (Law.uniform (J → Aut E)) q.action (z ⊗ₜ[F] t.v) ha
    t.posL (fun n hn => q.conditional_lower z r b hs hb hc hi h hn hu)

end Gate
end LiouvilleProblem.Tensor
