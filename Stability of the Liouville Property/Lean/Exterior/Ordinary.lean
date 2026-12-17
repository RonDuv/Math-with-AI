import Exterior.Detector
import Exterior.Bounds

/-! # Degree estimates imply the required two displacement estimates -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
open LiouvilleProblem.RankTest LiouvilleProblem.Bank

theorem max_degree_le {k ι : Type} [Field k] [Fintype ι] {G : Matrix ι ι k[X]} {m : ℕ} :
    maxDeg G ≤ m ↔ ∀ i j, (G i j).natDegree ≤ m := by
  simp only [maxDeg, Finset.sup_le_iff, Finset.mem_univ, forall_const]

theorem degree_lower {k ι : Type} [Field k] [Fintype ι] [LinearOrder ι]
    {G H : Matrix ι ι k[X]} (h : G*H = 1) :
    Fintype.card (Finset ι) * maxDeg G ≤ 4 * disp (rat (compound G)) := by
  have hp : 0 < Fintype.card (Finset ι) := Fintype.card_pos
  rw [mul_comm, ← Nat.le_div_iff_mul_le hp, max_degree_le]
  intro i j
  rw [Nat.le_div_iff_mul_le hp, mul_comm]
  exact disp_compound_lower h i j

private theorem small_of_square {r D N n : ℕ} (hn : n ≤ 2 * N^6)
    (h : (4*r)^2 ≤ D^2 * (2*n*1)) : r ≤ D*N^3 := by
  have h' : (4*r)^2 ≤ (4*(D*N^3))^2 := by
    calc
      _ ≤ D^2 * (2*n*1) := h
      _ ≤ D^2 * (2*(2*N^6)*1) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
      _ ≤ _ := by ring_nf; omega
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h')
    (by decide : 0 < 4)

namespace Detector

variable {N T n : ℕ} (d : Detector N T)

def lawP : Law d.A := ⟨d.P,fun a => (d.posP a).le,d.normP⟩
def lawQ : Law d.A := ⟨d.Q,fun a => (d.posQ a).le,d.normQ⟩

/-- Ordinary gates on the direct sum of the exterior powers. -/
def gate (a : d.A) := compound (d.g a)

theorem gate_sq (a : d.A) : d.gate a * d.gate a = 1 := by
  rw [gate, ← compound_mul, d.sq, compound_one]

theorem gate_height (a : d.A) (i j : Finset d.ι) :
    (d.gate a i j).natDegree ≤ 1 := d.minors a i j

theorem gate_prod (l : List d.A) :
    (l.map d.gate).prod = compound (l.map d.g).prod := by
  induction l with
  | nil => simp [compound_one]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, compound_mul, ih, gate]

theorem inverse (x : Fin n → d.A) :
    product d.g x * (List.ofFn (d.g ∘ x)).reverse.prod = 1 := by
  apply involutive_list_prod
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  exact d.sq _

def cost (l : List d.A) : ℝ :=
  (disp (rat (l.map d.gate).prod) : ℝ)

theorem cost_eq (x : Fin n → d.A) :
    d.cost (List.ofFn x) = (disp (rat (compound (product d.g x))) : ℝ) := by
  rw [cost, gate_prod, List.map_ofFn]
  rfl

theorem cost_le (l : List d.A) :
    d.cost l ≤ (Fintype.card (Finset d.ι) : ℝ) * l.length := by
  unfold cost
  exact_mod_cast disp_le (product_height d.gate_height l)

theorem cost_small (hn : n ≤ 2*N^6) (x : Fin n → d.A) :
    d.cost (List.ofFn x) ≤
      (Fintype.card (Finset d.ι) : ℝ) * (N : ℝ)^3 +
      (Fintype.card (Finset d.ι) : ℝ) * (2*(N : ℝ)^6) * badDegree d.g x := by
  unfold badDegree
  split
  · rw [mul_one]
    have he := d.cost_le (List.ofFn x)
    rw [List.length_ofFn] at he
    exact he.trans (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)))
  · rename_i h
    push Not at h
    have hc := product_height d.gate_height (List.ofFn x)
    rw [d.gate_prod, List.map_ofFn, List.length_ofFn] at hc
    have hg := disp_compound_upper (d.inverse x) (max_degree_le.mp h.1) (max_degree_le.mp h.2) hc
    rw [mul_zero, add_zero, cost_eq]
    exact_mod_cast small_of_square hn hg

theorem costP_short (ht : N^6 ≤ T) (hn : n ≤ 2*N^6) :
    d.lawP.E n d.cost ≤ (Fintype.card (Finset d.ι) : ℝ) *
      ((N : ℝ)^3 + 2*(N : ℝ)^6 * (N : ℝ)⁻¹^10) := by
  let D := (Fintype.card (Finset d.ι) : ℝ)
  have he := avg_le d.P d.lawP.nonneg (n := n)
    (f := fun x => d.cost (List.ofFn x))
    (g := fun x => D * (N : ℝ)^3 + D * (2*(N : ℝ)^6) * badDegree d.g x)
    (d.cost_small hn)
  rw [avg_add, avg_const _ d.normP, avg_left] at he
  have hp := d.badP n (hn.trans (Nat.mul_le_mul_left _ ht))
  have hw := mul_le_mul_of_nonneg_left hp (show 0 ≤ D * (2*(N : ℝ)^6) by unfold D; positivity)
  apply (he.trans (add_le_add le_rfl hw)).trans_eq
  unfold D
  ring

theorem costP (ht : N^6 ≤ T) (n : ℕ) :
    d.lawP.E n d.cost ≤ (Fintype.card (Finset d.ι) : ℝ) *
      ((N : ℝ)^3 + 2*(N : ℝ)^6 * (N : ℝ)⁻¹^10 + heavy (N^6) n) := by
  by_cases hn : n ≤ 2*N^6
  · rw [heavy, bit, ite_eq_right (not_lt.mpr hn), zero_mul, add_zero]
    exact d.costP_short ht hn
  rw [heavy, bit, ite_eq_left (lt_of_not_ge hn), one_mul]
  apply d.lawP.le
  intro l hl
  apply (d.cost_le l).trans
  rw [hl]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem costQ_long (h₁ : T ≤ 2*n) (h₂ : n ≤ 2*T) :
    (Fintype.card (Finset d.ι) : ℝ) * T ≤ 2048 * N * d.lawQ.E n d.cost := by
  let D := (Fintype.card (Finset d.ι) : ℝ)
  have he : avg d.Q n (fun x => D * (maxDeg (product d.g x) : ℝ)) ≤
      avg d.Q n (fun x => 4 * d.cost (List.ofFn x)) := by
    apply avg_le _ d.lawQ.nonneg
    intro x
    rw [cost_eq]
    unfold D
    exact_mod_cast degree_lower (d.inverse x)
  rw [avg_left, avg_left] at he
  have hl := mul_le_mul_of_nonneg_left (d.largeQ n h₁ h₂) (show 0 ≤ D by unfold D; positivity)
  apply hl.trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 512*N)).trans_eq
  change _ = 2048 * (N : ℝ) * avg d.Q n (fun x => d.cost (List.ofFn x))
  ring

theorem costQ (n : ℕ) :
    (Fintype.card (Finset d.ι) : ℝ) * T * bit (T ≤ 2*n ∧ n ≤ 2*T) ≤
      2048 * N * d.lawQ.E n d.cost := by
  by_cases h : T ≤ 2*n ∧ n ≤ 2*T
  · rw [bit, ite_eq_left h, mul_one]
    exact d.costQ_long h.1 h.2
  rw [bit, ite_eq_right h, mul_zero]
  exact mul_nonneg (by positivity) (mean_nonneg _ _ fun x => Nat.cast_nonneg _)

variable {R : ℕ} (hR : 2 ≤ R)

/-- Estimate the displacement of a single block of the slower walk. -/
theorem block_movement (ht : N^6 ≤ T) (hn : 0 < N) :
    (mixed d.lawP (window d.k (Finset d.ι) (4*N^6)) hR).E (R*N^6) (movement d.gate) ≤
      (Fintype.card (Finset d.ι) : ℝ) *
        ((N : ℝ)^3 + 2*(N : ℝ)^6 * (N : ℝ)⁻¹^10 + 2) := by
  let U := ↥(window d.k (Finset d.ι) (4*N^6))
  let L := mixed d.lawP U hR
  change L.E (R*N^6) (fun x => d.cost (active x)) ≤ _
  rw [active_law d.lawP U hR]
  have he := L.mono (R*N^6) (f := fun x => d.lawP.E (countA x) d.cost)
    (g := fun x => (Fintype.card (Finset d.ι) : ℝ) *
      ((N : ℝ)^3 + 2*(N : ℝ)^6 * (N : ℝ)⁻¹^10 + heavy (N^6) (countA x)))
    (fun x _ => d.costP ht _)
  rw [L.mul, L.add, L.const] at he
  have hw := mean_heavy d.lawP U hR (pow_pos hn 6)
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (Nat.cast_nonneg _))

/-- Estimate the displacement at the terminal time of the faster walk. -/
theorem total_movement (ht : 8 ≤ T) (W : ℕ) :
    (Fintype.card (Finset d.ι) : ℝ) * T ≤
      4096 * N * (mixed d.lawQ (window d.k (Finset d.ι) W) hR).E (R*T) (movement d.gate) := by
  let U := ↥(window d.k (Finset d.ι) W)
  let L := mixed d.lawQ U hR
  let D := (Fintype.card (Finset d.ι) : ℝ)
  change D * T ≤ 4096 * N * L.E (R*T) (fun x => d.cost (active x))
  rw [active_law d.lawQ U hR]
  have he := L.mono (R*T)
    (f := fun x => D * T * bit (T ≤ 2 * countA x ∧ countA x ≤ 2*T))
    (g := fun x => 2048 * N * d.lawQ.E (countA x) d.cost)
    (fun x _ => d.costQ _)
  rw [L.mul, L.mul] at he
  have hh := mul_le_mul_of_nonneg_left (middle_prob d.lawQ U hR ht)
    (show 0 ≤ D * T by unfold D; positivity)
  have hh' := hh.trans he
  linarith only [hh']

end Detector

end LiouvilleProblem.Exterior
