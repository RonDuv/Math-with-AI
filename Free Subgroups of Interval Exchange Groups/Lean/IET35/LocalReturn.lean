import IET35.Means

/-! Quantitative returns of a set under an invariant finitely additive mean.
A union bound for pair intersections replaces integration of a square. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Localization
open Finset

variable {μ : Mean} {ρ : Action} {u v : Word} {L : Set Point} {n t K : ℕ}

theorem union_inter (μ : Mean) (A B : Set Point) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B := by
  have h := μ.add (Set.disjoint_sdiff_right (s := B) (t := A))
  rw [Set.union_sdiff_self, Set.union_comm] at h
  linarith [μ.inter_add_diff A B]

def piece (ρ : Action) (v : Word) (L : Set Point) (i : ℕ) :=
  ρ (v^i) '' L

def pieces (ρ : Action) (v : Word) (L : Set Point) (n : ℕ) :=
  ⋃ i ∈ range n, piece ρ v L i

theorem piece_inter (hi : Invariant μ ρ) (v : Word) (L : Set Point)
    {i n : ℕ} (hin : i ≤ n) :
    μ (piece ρ v L n ∩ piece ρ v L i) = μ (L ∩ ρ (v^(n-i)) '' L) := by
  rw [← hi.image (v^i) (L ∩ _), Set.image_inter (ρ (v^i)).injective]
  rw [← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, ← pow_add, Nat.add_sub_of_le hin]
  exact congrArg μ (Set.inter_comm ..)

theorem pieces_inter (hi : Invariant μ ρ) {e : ℝ}
    (hp : ∀ b : ℕ, 0 < b → b ≤ K → μ (L ∩ ρ (v^b) '' L) ≤ e)
    (hn : n ≤ K) :
    μ (piece ρ v L n ∩ pieces ρ v L n) ≤ n * e := by
  unfold pieces
  simp only [Set.inter_iUnion]
  refine (μ.biUnion_le (range n) (fun i => piece ρ v L n ∩ piece ρ v L i)).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, e := by
      apply sum_le_sum
      intro i hi'
      have hin := mem_range.mp hi'
      rw [piece_inter hi v L hin.le]
      exact hp _ (Nat.sub_pos_of_lt hin) ((Nat.sub_le ..).trans hn)
    _ = n * e := by simp

theorem pieces_cover (hi : Invariant μ ρ) {e : ℝ} (he : 0 ≤ e)
    (hp : ∀ b : ℕ, 0 < b → b ≤ K → μ (L ∩ ρ (v^b) '' L) ≤ e)
    (hn : n ≤ K) :
    n * μ L ≤ μ (pieces ρ v L n) + (n : ℝ)^2 * e := by
  induction n with
  | zero => simp [pieces]
  | succ n ih =>
    have hn' : n ≤ K := by omega
    have ha := union_inter μ (piece ρ v L n) (pieces ρ v L n)
    have hb := pieces_inter hi hp hn'
    have hc : μ (piece ρ v L n) = μ L := hi.image _ _
    have hs : pieces ρ v L (n+1) = piece ρ v L n ∪ pieces ρ v L n := by
      rw [pieces, range_add_one, set_biUnion_insert]
      rfl
    rw [hs, Nat.cast_succ]
    nlinarith only [ha, hb, hc, ih hn', he, mul_nonneg (Nat.cast_nonneg n) he]

/-- Use the first n translates with n = ceil(2/μ(L)). Their total mass
lies between 2 and 3, so at least one pair has a substantial overlap. -/
theorem return_time (hi : Invariant μ ρ) (v : Word) (L : Set Point)
    (ht : 0 < t) (hL : 1 / (400 * (t : ℝ)) < μ L) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 800*t ∧ (μ L)^2 / 10 ≤ μ (L ∩ ρ (v^b) '' L) := by
  have hp : 0 < μ L := lt_trans (by positivity) hL
  let n := ⌈2 / μ L⌉₊
  have hn : n ≤ 800*t := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp).mpr
    push_cast
    have hh := (div_lt_iff₀ (by positivity : 0 < 400*(t:ℝ))).mp hL
    linarith
  have hlo : 2 ≤ (n:ℝ) * μ L := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hhi : (n:ℝ) * μ L ≤ 3 := by
    have hh : (n:ℝ) ≤ 2/μ L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h := mul_le_mul_of_nonneg_right hh hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h
    linarith [μ.le_one L]
  by_contra! h
  have hcov := pieces_cover (v := v) (L := L) hi
    (show 0 ≤ (μ L)^2 / 10 by positivity) (fun b hb hb' => (h b hb hb').le) hn
  have hsq := mul_self_le_mul_self (show 0 ≤ (n:ℝ) * μ L by positivity) hhi
  nlinarith only [hcov, hlo, hsq, μ.le_one (pieces ρ v L n)]

end IET35.Localization
