import IET35.Base

/-! Explicit margins for the number of alternatives, lengths, and errors. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Tree

theorem depth_exists {k : ℕ} (hk : 0 < k) :
    ∃ d : ℕ, k ≤ 2^d ∧ 2^d ≤ 2*k := by
  have hex : ∃ d : ℕ, k ≤ 2^d := ⟨k, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hd : Nat.find hex with
  | zero => simp; omega
  | succ d =>
    have hm := Nat.find_min hex (m := d) (by omega)
    rw [pow_succ]
    omega

private theorem cube_exp {a : ℕ} (ha : 32 ≤ a) : 16*a^3 < 2^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hb : (n+1)^3 ≤ 2*n^3 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
      rw [hr]
      ring_nf
      omega
    rw [pow_succ 2 n]
    omega

variable {t d N : ℕ}

theorem choice_margin (ht : 4 ≤ t) (hN : N = 2^((t+1)^4 - t^2))
    (hd : 2^d ≤ 2*t^4) :
    2*(2*(t^12*N)+1) ≤ N^2 ∧ (N^2)^(d+1) < 2^(N/2) := by
  let a := (t+1)^4 - t^2
  have hna : N = 2^a := hN
  have hta : t^4 ≤ a := by
    have he : (t+1)^4 = t^4 + 4*t^3 + 6*t^2 + 4*t + 1 := by ring
    unfold a
    rw [he]
    omega
  have ha : 32 ≤ a :=
    (show 32 ≤ 4^4 by decide).trans ((Nat.pow_le_pow_left ht _).trans hta)
  have hbig : 16*a^3 < N := (cube_exp ha).trans_eq hna.symm
  have hpos : 0 < a := by omega
  have h3 : 1 ≤ a^3 := Nat.pow_pos hpos
  have hnpos : 0 < N := by omega
  constructor
  · have h12 : t^12 ≤ a^3 := by
      rw [show t^12 = (t^4)^3 by ring]
      exact Nat.pow_le_pow_left hta 3
    have h := Nat.mul_le_mul_right N (show 4*t^12+2 ≤ N by omega)
    rw [sq]
    calc
      _ ≤ 4*t^12*N + 2*N := by
        rw [show 2*(2*(t^12*N)+1) = 4*t^12*N + 2 by ring]
        omega
      _ ≤ _ := by rwa [← Nat.add_mul]
  · have hd' : d+1 ≤ 2*a := Nat.lt_two_pow_self.trans_le
      (hd.trans (Nat.mul_le_mul_left _ hta))
    have h2 : a^2 ≤ a^3 := Nat.pow_le_pow_right hpos (by decide)
    have he : a*2*(d+1) ≤ 4*a^2 := by
      refine (Nat.mul_le_mul_left (a*2) hd').trans_eq ?_
      ring
    have hexp : a*2*(d+1) < N/2 := by omega
    rw [hna, ← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    rwa [← hna, ← mul_assoc]

theorem length_margin (ht : 4 ≤ t) (hd : 2^d ≤ 2*t^4) (N : ℕ) :
    4^d * (2*N) ≤ t^12*N := by
  have h : 4^d ≤ 4 * t^8 := by
    calc
      4^d = (2^d)^2 := by rw [← pow_mul, mul_comm d 2, pow_mul]; rfl
      _ ≤ (2*t^4)^2 := Nat.pow_le_pow_left hd _
      _ = _ := by ring
  have h8 : 8 ≤ t^4 := (show 8 ≤ 4^4 by decide).trans (Nat.pow_le_pow_left ht _)
  calc
    _ ≤ 4*t^8 * (2*N) := Nat.mul_le_mul_right _ h
    _ = 8 * (t^8*N) := by ring
    _ ≤ t^4 * (t^8*N) := Nat.mul_le_mul_right _ h8
    _ = _ := by ring

theorem mass_margin (ht : 4 ≤ t) (hd : 2^d ≤ 2*t^4) :
    ((t^4 : ℕ) : ℝ) * (4^d * (1 / (t:ℝ)^24)) ≤ 1/(t:ℝ)^8 := by
  have h4 : 4 ≤ (t : ℝ) := by exact_mod_cast ht
  have h1 : 1 ≤ (t : ℝ) := by linarith
  have hp : 0 < (t : ℝ) := by linarith
  have hd' : (2:ℝ)^d ≤ 2*(t:ℝ)^4 := by exact_mod_cast hd
  have h : (4:ℝ)^d ≤ 4 * (t:ℝ)^8 := by
    calc
      (4:ℝ)^d = ((2:ℝ)^d)^2 := by
        rw [← pow_mul, mul_comm d 2, pow_mul]
        norm_num
      _ ≤ (2*(t:ℝ)^4)^2 := by gcongr
      _ = _ := by ring
  have h4' : 4 ≤ (t:ℝ)^4 := h4.trans (le_self_pow₀ h1 (by decide))
  push_cast
  calc
    _ ≤ (t:ℝ)^4 * (4*(t:ℝ)^8 * (1/(t:ℝ)^24)) := by gcongr
    _ ≤ (t:ℝ)^4 * ((t:ℝ)^4*(t:ℝ)^8 * (1/(t:ℝ)^24)) := by gcongr
    _ = _ := by field_simp

end IET35.Tree
