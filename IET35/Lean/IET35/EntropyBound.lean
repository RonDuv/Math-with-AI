import IET35.Base
import IET35.EntropyCount

/-! Explicit compression estimates. These use only natural powers, including
a quadratic lower bound on powers of two to absorb the logarithmic cost. -/

set_option autoImplicit false
namespace IET35.Entropy

def small (C N t : ℕ) : ℕ := (C + 3)*N/t^5

def large (C N t : ℕ) : ℕ := (C + 3)*N/t

def grid (N t : ℕ) : ℕ := N*t^30

def den (C : ℕ) : ℕ := 1024*(C+3)

def bits (d : ℕ) : ℕ := 32*(2*d+3)

def threshold (C d : ℕ) : ℕ := (den C)^2 + 8*bits d*(C+3) + 4*(C+3) + 2

variable {C d N t k : ℕ}

/-- A loose elementary bound suffices in place of a logarithmic estimate. -/
theorem le_pow_of_square {D : ℕ} (hD : 0 < D) (ht : D^2 ≤ t) :
    t ≤ 2^(2*(t/D)) := by
  have h : D ≤ t/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [pow_two] using ht)
  calc
    t ≤ D*(t/D+1) := (Nat.lt_mul_div_succ t hD).le
    _ ≤ (t/D)*(t/D+1) := Nat.mul_le_mul_right _ h
    _ ≤ 2*(t/D)^2+1 := by nlinarith
    _ ≤ 2^(2*(t/D)) := Nat.two_mul_sq_add_one_le_two_pow_two_mul _

theorem lower_N (hN : N = 2^((t+1)^4 - t^2)) : t^5 ≤ N := by
  calc
    t^5 ≤ (2^t)^5 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(t*5) := (Nat.pow_mul ..).symm
    _ ≤ N := by
      rw [hN]
      apply Nat.pow_le_pow_right (by decide)
      have ht : t ≤ t^2 := Nat.le_self_pow (by decide) _
      have h : t*5+t^2 ≤ (t+1)^4 := by nlinarith
      omega

theorem upper_N (ht : 2 ≤ t) (hN : N = 2^((t+1)^4 - t^2)) :
    N + 2 ≤ 2^(32*t^4) := by
  have h2 : 2 ≤ N := le_trans (by decide : 2 ≤ 2^5)
    ((Nat.pow_le_pow_left ht _).trans (lower_N hN))
  calc
    N + 2 ≤ N * 2 := by omega
    _ = 2^((t+1)^4-t^2+1) := by rw [hN]; exact (Nat.pow_succ _ _).symm
    _ ≤ 2^(32*t^4) := by
      apply Nat.pow_le_pow_right (by decide)
      have h : (t+1)^4 ≤ (2*t)^4 := Nat.pow_le_pow_left (by omega) _
      rw [Nat.mul_pow] at h
      have h1 : 1 ≤ t^4 := Nat.one_le_pow _ _ (by omega)
      omega

theorem small_le {s a : ℕ} (ht : 0 < t) (hN : t^5 ≤ N)
    (hs : s ≤ N/t^5) (ha : a ≤ C*N/t^5) :
    s + 1 + a ≤ small C N t := by
  have h5 : 0 < t^5 := by positivity
  rw [small, Nat.le_div_iff_mul_le h5]
  rw [Nat.le_div_iff_mul_le h5] at hs ha
  nlinarith

theorem large_le {s a : ℕ} (ht : 0 < t) (hN : t^5 ≤ N)
    (hs : s ≤ N/t^5) (ha : a ≤ C*N/t) :
    s + 1 + a ≤ large C N t := by
  have h5 : t ≤ t^5 := Nat.le_self_pow (by decide) _
  have h1 := h5.trans hN
  have h2 := Nat.le_trans (Nat.mul_le_mul_left s h5)
    ((Nat.le_div_iff_mul_le (by positivity : 0 < t^5)).mp hs)
  rw [large, Nat.le_div_iff_mul_le ht]
  rw [Nat.le_div_iff_mul_le ht] at ha
  nlinarith

theorem grid_pos (ht : 0 < t) (hN : t^5 ≤ N) : 0 < grid N t := by
  have hN' : 0 < N := lt_of_lt_of_le (by positivity) hN
  unfold grid
  positivity

theorem grid_err (ht : 4*(C+3) ≤ t) (hN : t^5 ≤ N) :
    4 * (large C N t : ℝ) / (grid N t : ℝ) ≤ 1/(t : ℝ)^24 := by
  have hpos : 0 < t := by omega
  have hq : 0 < (grid N t : ℝ) := Nat.cast_pos.mpr (grid_pos hpos hN)
  have hm : 4 * large C N t ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    have h : large C N t * t ≤ (C+3)*N := Nat.div_mul_le_self _ _
    calc
      _ = 4 * (large C N t * t) := Nat.mul_assoc _ _ _
      _ ≤ 4 * ((C+3)*N) := Nat.mul_le_mul_left 4 h
      _ ≤ N*t := by nlinarith
  have h : 4 * large C N t * t^24 ≤ grid N t :=
    Nat.mul_le_mul hm (Nat.pow_le_pow_right hpos (by decide))
  rw [div_le_div_iff₀ hq (by positivity), one_mul]
  exact_mod_cast h


theorem alphabet_bound {s a b : ℕ} (hs : s ≤ N) (ha : a ≤ (N+2)^d)
    (hb : b ≤ (N+2)^d) :
    (s+1+a)*b+1 ≤ (N+2)^(2*d+3) := by
  let X := (N+2)^d
  have hx : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hl : s+1+a ≤ (N+2)*X := by
    change a ≤ X at ha
    nlinarith
  calc
    _ ≤ (N+2)*X*X+1 := Nat.add_le_add_right (Nat.mul_le_mul hl hb) _
    _ ≤ (N+2)*X*X*(N+2) := by
      have hp : 0 < (N+2)*X*X := by positivity
      nlinarith
    _ = (N+2)^(2*d+2) := by
      rw [Nat.mul_comm 2 d, Nat.pow_add, Nat.pow_mul]
      unfold X
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem exact_bits {a : ℕ} (ht : 2 ≤ t) (hb : 8*bits d*(C+3) ≤ t)
    (hN : N = 2^((t+1)^4 - t^2)) (ha : a+1 ≤ (N+2)^(2*d+3)) :
    (a+1)^(small C N t) ≤ 2^(N/8) := by
  have h1 : a + 1 ≤ 2^(bits d * t^4) := by
    refine ha.trans ((Nat.pow_le_pow_left (upper_N ht hN) _).trans_eq ?_)
    rw [← Nat.pow_mul, bits]
    congr 1
    ring
  calc
    _ ≤ (2^(bits d * t^4))^(small C N t) := Nat.pow_le_pow_left h1 _
    _ = 2^(bits d * t^4 * small C N t) := (Nat.pow_mul ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
      have hp : small C N t * t^5 ≤ (C+3)*N := Nat.div_mul_le_self _ _
      calc
        _ = 8*bits d * (small C N t * t^5) := by ring
        _ ≤ 8*bits d * ((C+3)*N) := Nat.mul_le_mul_left _ hp
        _ = 8*bits d * (C+3) * N := (Nat.mul_assoc ..).symm
        _ ≤ _ := by rw [Nat.mul_comm N t]; exact Nat.mul_le_mul_right _ hb

theorem sparse_width (ht : 2 ≤ t) (hN : t^5 ≤ N) (hk : k = t^4) :
    k * (grid N t + 1) + large C N t ≤ large C N t * t^40 := by
  have hp : 0 < t := by omega
  have htn : t ≤ N := le_trans (Nat.le_self_pow (by decide) _) hN
  have hm : N ≤ large C N t * t := by
    have hh : (C+3)*N < t*(large C N t + 1) := Nat.lt_mul_div_succ _ hp
    nlinarith
  have hq : grid N t + 1 ≤ 2*N*t^30 := by
    have h := grid_pos hp hN
    unfold grid at h ⊢
    nlinarith
  have ht' : 2*t^35+1 ≤ t^40 := by
    have h1 : 1 ≤ t^35 := Nat.one_le_pow _ _ hp
    have h2 : 3 ≤ t^5 := le_trans (by decide : 3 ≤ 2^5) (Nat.pow_le_pow_left ht _)
    calc
      _ ≤ 3*t^35 := by omega
      _ ≤ t^5*t^35 := Nat.mul_le_mul_right _ h2
      _ = _ := (Nat.pow_add ..).symm
  rw [hk]
  calc
    _ ≤ t^4*(2*(large C N t*t)*t^30) + large C N t := by
      have hq' := hq.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm))
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq') _
    _ = large C N t * (2*t^35+1) := by ring
    _ ≤ large C N t * t^40 := Nat.mul_le_mul_left _ ht'

theorem rounded_bits (ht : 2 ≤ t) (hd : den C ^ 2 ≤ t) :
    (4*t^40)^(large C N t) * (4*t^40)^(large C N t) ≤ 2^(N/4) := by
  let b := t / den C
  have hd' : 0 < den C := by unfold den; omega
  have hb : t ≤ 2^(2*b) := le_pow_of_square hd' hd
  have h4 : 4 ≤ t^2 := Nat.pow_le_pow_left ht 2
  have hq : 4*t^40 ≤ 2^(84*b) := by
    calc
      _ ≤ t^2*t^40 := Nat.mul_le_mul_right _ h4
      _ = t^42 := (Nat.pow_add ..).symm
      _ ≤ (2^(2*b))^42 := Nat.pow_le_pow_left hb _
      _ = _ := by rw [← Nat.pow_mul]; congr 1; omega
  have he := Nat.pow_le_pow_left hq (large C N t)
  refine (Nat.mul_le_mul he he).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
  have hm : large C N t * t ≤ (C+3)*N := Nat.div_mul_le_self _ _
  have hb' : den C * b ≤ t := Nat.mul_div_le _ _
  calc
    _ = 672*b * (large C N t * t) := by ring
    _ ≤ 672*b * ((C+3)*N) := Nat.mul_le_mul_left _ hm
    _ ≤ 1024*b * ((C+3)*N) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = den C * b * N := by unfold den; ring
    _ ≤ _ := by rw [Nat.mul_comm N t]; exact Nat.mul_le_mul_right _ hb'

theorem compressed {α : Type} [Fintype α] [DecidableEq α]
    (ht : threshold C d ≤ t) (hN : N = 2^((t+1)^4 - t^2)) (hk : k = t^4)
    (ha : Fintype.card α + 1 ≤ (N+2)^(2*d+3)) :
    Fintype.card (Records α (Fin k) (Fin (grid N t + 1)) (small C N t) (large C N t)) *
      2^(N/2) < 2^(N-1) := by
  unfold threshold at ht
  have ht' : 2 ≤ t := by omega
  have hN' : 32 ≤ N := (Nat.pow_le_pow_left ht' _).trans (lower_N hN)
  have h := records_bound (α := α) (κ := Fin k) (γ := Fin (grid N t + 1))
    (p := small C N t) (m := large C N t) (q := t^40)
    (by simpa using sparse_width (C := C) ht' (lower_N hN) hk)
  have he := exact_bits (C := C) ht' (by omega) hN ha
  have hr := rounded_bits (C := C) (N := N) ht' (by omega)
  calc
    _ ≤ 2^(N/8) * 2^(N/4) * 2^(N/2) :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul he hr))
    _ = 2^(N/8+N/4+N/2) := by rw [Nat.pow_add, Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

end IET35.Entropy
