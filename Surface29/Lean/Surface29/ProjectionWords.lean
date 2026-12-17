import Surface29.ProjectionDisk

/-! The contraction tests imply the required homogeneous bounds on all words. -/
set_option autoImplicit false
namespace Surface29.Certificate

private def byWord (f : Bool → Mat) (w : List Bool) : Mat := (w.map f).prod

private theorem byWord_append (f : Bool → Mat) (u w : List Bool) :
    byWord f (u ++ w) = byWord f u * byWord f w := by
  induction u with
  | nil => simp [byWord]
  | cons i u ih =>
    change f i * byWord f (u ++ w) = f i * byWord f u * byWord f w
    rw [ih, mul_assoc]

private def checkPoints (f : Bool → Mat) (p : Eis) : ℕ → Col → Bool
  | 0, v => decide (10000 * (v.p - p * v.q).norm ≤ 6241 * v.q.norm)
  | n + 1, v =>
      checkPoints f p n ((f false).act v) && checkPoints f p n ((f true).act v)

private theorem checkPoints_sound (f : Bool → Mat) (p : Eis) (w : List Bool) (v : Col)
    (h : checkPoints f p w.length v = true) :
    SmallDisk p ((byWord f w.reverse).act v) := by
  induction w generalizing v with
  | nil =>
    simp [byWord]
    simpa [checkPoints, SmallDisk] using h
  | cons i w ih =>
    simp only [List.length_cons, checkPoints, Bool.and_eq_true] at h
    rw [List.reverse_cons, byWord_append, Mat.mul_act]
    have e : byWord f [i] = f i := mul_one _
    rw [e]
    apply ih
    cases i
    · exact h.1
    · exact h.2

private def shortTests (f : Bool → Mat) (p : Eis) (k : ℕ) : Bool :=
  checkPoints f p k cusp && checkPoints f p (k+1) cusp && checkPoints f p (k+2) cusp

private def inverseLetter (i : Bool) := (letter i).adj

set_option maxHeartbeats 4000000 in
private theorem initial_checks :
    shortTests letter center 0 = true ∧ shortTests inverseLetter 0 4 = true := by
  decide +kernel

private theorem disk_all (f : Bool → Mat) (p : Eis) (k : ℕ)
    (h0 : shortTests f p k = true)
    (h3 : ∀ i j l, Margin (f i * (f j * f l)) p ∧ (f i * (f j * f l)).det = 1) :
    ∀ w : List Bool, k ≤ w.length → SmallDisk p ((byWord f w).act cusp) := by
  suffices h : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
      k ≤ n → SmallDisk p ((byWord f w).act cusp) from fun w => h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw hk
    by_cases hshort : n < k + 3
    · have hc : checkPoints f p w.reverse.length cusp = true := by
        rw [List.length_reverse, hw]
        simp only [shortTests, Bool.and_eq_true] at h0
        have hcases : n = k ∨ n = k + 1 ∨ n = k + 2 := by omega
        rcases hcases with he | he | he
        · exact he.symm ▸ h0.1.1
        · exact he.symm ▸ h0.1.2
        · exact he.symm ▸ h0.2
      simpa using checkPoints_sound f p w.reverse cusp hc
    · obtain _ | ⟨i,w⟩ := w
      · simp at hw; omega
      obtain _ | ⟨j,w⟩ := w
      · simp at hw; omega
      obtain _ | ⟨l,w⟩ := w
      · simp at hw; omega
      simp only [List.length_cons] at hw
      have hs := ih w.length (by omega) w rfl (by omega)
      have e : byWord f (i::j::l::w) = f i * (f j * f l) * byWord f w := by
        change f i * (f j * (f l * byWord f w)) = _
        rw [mul_assoc, mul_assoc]
      rw [e, Mat.mul_act]
      exact (h3 i j l).1.maps (h3 i j l).2 hs.wide

theorem word_small (w : List Bool) :
    SmallDisk center ((word w).act cusp) := by
  apply disk_all letter center 0 initial_checks.1 _ w (Nat.zero_le _)
  intro i j k
  exact ⟨(triple_margin i j k).1, (block_checks i j k).1⟩

private theorem word_adj_eq (w : List Bool) :
    (word w).adj = byWord inverseLetter w.reverse := by
  induction w with
  | nil =>
    change (1 : Mat).adj = 1
    simp [Mat.adj, Mat.one_def]
  | cons i w ih =>
    rw [word_cons, Mat.adj_product, ih, List.reverse_cons, byWord_append]
    change _ = _ * ((letter i).adj * 1)
    rw [mul_one]

theorem inverse_word_small (w : List Bool) (hw : 4 ≤ w.length) :
    SmallDisk 0 ((word w).adj.act cusp) := by
  rw [word_adj_eq]
  apply disk_all inverseLetter 0 4 initial_checks.2 _ w.reverse (by simpa)
  intro i j k
  have h : inverseLetter i * (inverseLetter j * inverseLetter k) = (block k j i).adj := by
    simp only [inverseLetter, block, Mat.adj_product, mul_assoc]
  rw [h, Mat.det_adj]
  exact ⟨(triple_margin k j i).2, (block_checks k j i).1⟩

end Surface29.Certificate
