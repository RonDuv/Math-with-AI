import Exterior.TorusKernel
import RankTest.Words

/-! # A uniform alphabet for the cycle product -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor.CycleEnergy

/-- The uniform law on a finite power is a product law. -/
theorem uniform_iid {U : Type} [Fintype U] [Nonempty U] (n : ℕ) (f : (Fin n → U) → ℝ) :
    (Law.uniform (Fin n → U)).E f = ((Law.uniform U).iid n).E f := by
  rw [Law.E_eq_sum, Law.E_eq_sum]
  simp [Law.iid,Law.uniform]

/-- Iterating a transition identity along independent letters. -/
theorem iterate {U V : Type} [Fintype U] [AddCommGroup V]
    (p : Law U) (d : U → V) (f : ℕ → V → ℝ) (K : ℕ)
    (h : ∀ i t, p.E (fun a => f i (t-d a)) = f (i+K) t)
    (n i : ℕ) (t : V) :
    (p.iid n).E (fun x => f i (t - ∑ j, d (x j))) = f (i+n*K) t := by
  induction n generalizing t with
  | zero => simp [Law.iid_E_avg, RankTest.avg]
  | succ n ih =>
    rw [Law.iid_E_avg, RankTest.avg_cons]
    have he (a : U) (x : Fin n → U) :
        (∑ j : Fin (n+1), d ((Fin.cons a x : Fin (n+1) → U) j)) = d a + ∑ j, d (x j) := by
      rw [Fin.sum_univ_succ]
      simp
    have hu (a : U) : RankTest.avg p.wt n (fun x => f i (t - ∑ j, d ((Fin.cons a x : Fin (n+1) → U) j))) =
        f (i+n*K) (t-d a) := by
      simp_rw [he, sub_add_eq_sub_sub]
      rw [← p.iid_E_avg]
      exact ih _
    simp_rw [hu]
    rw [Nat.succ_mul, ← add_assoc, ← h, Law.E_eq_sum]

abbrev BitPair := Bool × Bool
abbrev Roll := Fin 3 → BitPair
abbrev Packet (P : ℕ) := Fin P → Roll

def coin (a : BitPair) : ℤ := a.1.toInt - a.2.toInt
def delta (a : Roll) : Fin 3 → ℤ := fun i => coin (a i)

def unsigned {P : ℕ} (a : Packet P) : Fin 3 → ℤ := ∑ i, delta (a i)
def jump {P : ℕ} (z : Packet P × Bool) : Fin 3 → ℤ :=
  if z.2 then unsigned z.1 else -unsigned z.1

theorem jump_flip {P : ℕ} (a : Packet P) (d : Bool) :
    jump (a,!d) = -jump (a,d) := by cases d <;> simp [jump]

theorem jump_le {P : ℕ} (z : Packet P × Bool) (i : Fin 3) :
    |jump z i| ≤ (P : ℤ) := by
  have hc (a : BitPair) : |coin a| ≤ 1 := by
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [coin]
  have h : |unsigned z.1 i| ≤ (P : ℤ) := by
    rw [unsigned, Finset.sum_apply]
    calc
      _ ≤ ∑ j, |delta (z.1 j) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin P, (1 : ℤ) := Finset.sum_le_sum (fun _ _ => hc _)
      _ = (P : ℤ) := by simp
  unfold jump
  split
  · exact h
  simpa only [Pi.neg_apply, abs_neg] using h

variable (m : ℕ) [NeZero m]

def kernel (j : ℕ) (x : TorusGroup m) : ℝ := ∏ i, corr m j (x i)

theorem kernel_neg (j : ℕ) (x : TorusGroup m) : kernel m j (-x) = kernel m j x := by
  simp only [kernel, Pi.neg_apply, corr_neg]

theorem kernel_zero (x : TorusGroup m) : kernel m 0 x = flag (x = 0) := by
  by_cases h : x = 0
  · simp [h,kernel,flag,corr_zero]
  rw [flag,ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change x i ≠ 0 at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [corr_zero, ite_eq_right hi])

theorem kernel_bound (j : ℕ) (x : TorusGroup m) : kernel m j x ≤ (peak m j)^3 := by
  calc
    _ ≤ ∏ _ : Fin 3, peak m j := Finset.prod_le_prod₀
      (fun _ _ => corr_nonneg m j _) (fun _ _ => corr_le m j _)
    _ = _ := by simp

theorem coin_law (j : ℕ) (x : ZMod m) :
    (∑ a : BitPair, corr m j (x - (coin a : ZMod m))) = 4 * corr m (j+1) x := by
  rw [Fintype.sum_prod_type,corr_succ]
  simp only [Fintype.sum_bool, coin, Bool.toInt_true, Bool.toInt_false, Int.cast_sub,
    Int.cast_zero, Int.cast_one, sub_self, sub_zero, zero_sub, sub_neg_eq_add]
  ring

theorem delta_law (j : ℕ) (x : TorusGroup m) :
    (Law.uniform Roll).E (fun a => kernel m j (x - reduce m (delta a))) =
      kernel m (j+1) x := by
  rw [Law.E_eq_sum]
  have he : (∑ a : Roll, kernel m j (x - reduce m (delta a))) =
      4^3 * kernel m (j+1) x := by
    rw [show (∑ a : Roll, kernel m j (x - reduce m (delta a))) =
      ∑ a : Roll, ∏ i, corr m j (x i - (coin (a i) : ZMod m)) from rfl]
    rw [← Fintype.prod_sum (fun i (a : BitPair) => corr m j (x i - (coin a : ZMod m)))]
    simp only [coin_law, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin,kernel]
  have hc : Nat.card Roll = 4^3 := by
    simp [Nat.card_eq_fintype_card,Roll,BitPair]
  simp only [Law.uniform, ← Finset.mul_sum, he, hc]
  norm_num
  ring

end LiouvilleProblem.Tensor.CycleEnergy
