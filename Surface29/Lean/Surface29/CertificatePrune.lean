import Surface29.CertificateBounds
import Surface29.CertificateStep

/-! Kernel-evaluated elimination of states at depth five in both directions. -/
set_option autoImplicit false
namespace Surface29.Certificate

def testMeet (a n : ℤ) : Bool :=
  let p := 25 * (n + 23) - 16 * a * a
  decide (max p 0 * max p 0 ≤ 57500 * n)

def good (s : Form) : Bool :=
  decide (0 < s.a) &&
  decide (s.a * s.d = N s.x s.y - 23) &&
  testMeet s.a (N s.x s.y) &&
  testMeet s.a (N s.x (s.y + 2 * s.a))

theorem good_iff (s : Form) : good s = true ↔ Live s := by
  simp [good, Live, testMeet, Meets, pow_two, and_assoc]

/-- Reachability along live states, with a prescribed direction of traversal. -/
def reach (step : Form → Bool → Form) : ℕ → Form → Bool
  | 0, s => good s
  | n + 1, s => good s &&
      (reach step n (step s false) || reach step n (step s true))

def survivor (n : ℕ) (s : Form) : Bool :=
  reach forward n s && reach backward n s

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && every p n

theorem every_of_lt {p : ℕ → Bool} {i n : ℕ} (h : every p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def scan (i : ℕ) : Bool :=
  every (fun j => every (fun k => !survivor 5 (cell i j k)) 19) 19

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem scan_all : every scan 23 = true := by decide +kernel

end Surface29.Certificate
