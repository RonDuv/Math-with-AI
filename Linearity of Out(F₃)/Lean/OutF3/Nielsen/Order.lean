import OutF3.Nielsen.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
The rank of a word refines its length and ignores orientation. At a fixed length
we compare the two initial half-words, rounded up, of the word and its inverse.
The encoding below need only be strictly increasing in either of the two keys
when the other is fixed. It gives a convenient natural-number ranking.
-/

set_option autoImplicit false

namespace OutF3.Nielsen

open List FreeGroup

def size (X : W) : ℕ := X.toWord.length

@[simp] theorem size_inv (X : W) : size X⁻¹ = size X := by simp [size]
@[simp] theorem size_gen (x : Letter) : size (gen x) = 1 := by simp [size]
@[simp] theorem size_zero_iff {X : W} : size X = 0 ↔ X = 1 := by simp [size]

theorem size_pos {X : W} (hx : X ≠ 1) : 0 < size X :=
  Nat.pos_of_ne_zero (size_zero_iff.not.mpr hx)

private def digit (x : Letter) := 2 * x.1.val + x.2.toNat

private theorem digit_lt (x : Letter) : digit x < 6 := by
  rcases x with ⟨i, b⟩
  cases b <;> simp [digit] <;> omega

private theorem digit_inj : Function.Injective digit := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  cases u <;> cases v <;> simp [digit] at h ⊢ <;> omega

def code (l : List Letter) := l.foldl (fun n x => 6 * n + digit x) 0

private theorem code_step (l : List Letter) (x : Letter) :
    code (l ++ [x]) = 6 * code l + digit x := by simp [code, foldl_append]

theorem code_lt (l : List Letter) : code l < 6 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_lt_one
  | append_singleton l x ih =>
    rw [code_step, length_append, length_singleton, pow_succ]
    have := digit_lt x
    omega

theorem code_inj {l r : List Letter} (hlen : l.length = r.length) (h : code l = code r) :
    l = r := by
  induction l using List.reverseRecOn generalizing r with
  | nil => simpa using hlen.symm
  | append_singleton l x ih =>
    induction r using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton r y _ =>
      rw [code_step, code_step] at h
      have hx := digit_lt x
      have hy := digit_lt y
      simp only [length_append, length_singleton, Nat.add_right_cancel_iff] at hlen
      rw [ih hlen (by omega), digit_inj (show digit x = digit y by omega)]

theorem code_append_lt_iff (l r s : List Letter) :
    code (l ++ s) < code (r ++ s) ↔ code l < code r := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s x ih =>
    rw [← append_assoc, ← append_assoc, code_step, code_step]
    omega

def half (X : W) := X.toWord.take ((size X + 1) / 2)
def key (X : W) := 6 ^ size X + code (half X)

@[simp] theorem length_half (X : W) : (half X).length = (size X + 1) / 2 := by
  rw [half, length_take]
  change min _ (size X) = _
  omega

theorem key_lt_of_size_lt {X Y : W} (h : size X < size Y) : key X < key Y := by
  have h₁ := code_lt (half X)
  rw [length_half] at h₁
  have h₂ : 6 ^ ((size X + 1) / 2) ≤ 6 ^ size X :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 6 ^ (size X + 1) ≤ 6 ^ size Y := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at h₃
  unfold key
  omega

theorem half_eq_of_key_eq {X Y : W} (hlen : size X = size Y) (h : key X = key Y) :
    half X = half Y := by
  apply code_inj
  · rw [length_half, length_half, hlen]
  · unfold key at h
    rw [hlen] at h
    exact Nat.add_left_cancel h

theorem take_invRev (l : List Letter) (i : ℕ) :
    (invRev l).take i = invRev (l.drop (l.length - i)) := by
  simp only [invRev, List.take_reverse, List.length_map, List.map_drop]

theorem eq_of_keys {X Y : W} (hlen : size X = size Y)
    (h : key X = key Y) (h' : key X⁻¹ = key Y⁻¹) : X = Y := by
  have hf := half_eq_of_key_eq hlen h
  have hb := half_eq_of_key_eq (by rwa [size_inv, size_inv]) h'
  let j := (size Y + 1) / 2
  let i := size Y - j
  have hij : i ≤ j := by unfold i j; omega
  unfold half at hf hb
  rw [hlen] at hf
  rw [size_inv, size_inv, hlen, toWord_inv, toWord_inv, take_invRev, take_invRev] at hb
  change invRev (X.toWord.drop (size X - j)) = invRev (Y.toWord.drop i) at hb
  rw [hlen] at hb
  have hdrop := invRev_injective hb
  have htake := congrArg (List.take i) hf
  rw [take_take, take_take, min_eq_left hij] at htake
  apply toWord_injective
  exact (take_append_drop i X.toWord).symm.trans <|
    (congrArg₂ (· ++ ·) htake hdrop).trans (take_append_drop i Y.toWord)

theorem key_ne_inv {X : W} (h : X ≠ 1) : key X ≠ key X⁻¹ := by
  intro h'
  have e : X = X⁻¹ := eq_of_keys (size_inv X).symm h' (by rw [inv_inv, h'])
  exact h (inv_eq_self.mp e.symm)

/-- Symmetric, injective on unordered pairs, and strictly monotone in each argument. -/
def paired (a b : ℕ) : ℕ := Nat.pair (min a b) (max a b)

theorem paired_comm (a b : ℕ) : paired a b = paired b a := by
  simp only [paired, min_comm a b, max_comm a b]

private theorem paired_lt_left {a b : ℕ} (h : a < b) (c : ℕ) :
    paired a c < paired b c := by
  unfold paired
  by_cases he : min a c = min b c
  · rw [he]
    exact Nat.pair_lt_pair_right _ (by omega)
  have h₁ := Nat.pair_lt_pair_left (max a c) (show min a c < min b c by omega)
  by_cases hf : max a c = max b c
  · rw [← hf]
    exact h₁
  exact h₁.trans (Nat.pair_lt_pair_right _ (by omega))

theorem paired_lt_left_iff {a b c : ℕ} : paired a c < paired b c ↔ a < b :=
  (show StrictMono (fun n => paired n c) from fun _ _ h => paired_lt_left h c).lt_iff_lt

theorem paired_lt_right_iff {a b c : ℕ} : paired c a < paired c b ↔ a < b := by
  rw [paired_comm c a, paired_comm c b, paired_lt_left_iff]

theorem paired_eq {a b c d : ℕ} (h : paired a b = paired c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have := Nat.pair_eq_pair.mp h
  omega

def wt (X : W) : ℕ := paired (key X) (key X⁻¹)

@[simp] theorem wt_inv (X : W) : wt X⁻¹ = wt X := by rw [wt, inv_inv, paired_comm]; rfl

theorem wt_lt_of_size_lt {X Y : W} (h : size X < size Y) : wt X < wt Y := by
  unfold wt
  exact lt_trans (paired_lt_left_iff.mpr (key_lt_of_size_lt h))
    (paired_lt_right_iff.mpr (key_lt_of_size_lt (by rwa [size_inv, size_inv])))

theorem size_le_of_wt_le {X Y : W} (h : wt X ≤ wt Y) : size X ≤ size Y :=
  le_of_not_gt fun h' => h.not_gt (wt_lt_of_size_lt h')

theorem wt_eq {X Y : W} (h : wt X = wt Y) : X = Y ∨ X = Y⁻¹ := by
  have hs := le_antisymm (size_le_of_wt_le h.le) (size_le_of_wt_le h.ge)
  rcases paired_eq h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (eq_of_keys hs h₁ h₂)
  · exact Or.inr (eq_of_keys (by rwa [size_inv]) h₁ (by rwa [inv_inv]))

end OutF3.Nielsen
