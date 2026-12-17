import SlowGrowth.Balls

/-! A one-letter buffer for each trajectory. Between visits to opposite
ends all emissions belong to one finite subgroup. A completed traversal
pays for at most two letters. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)

/-- The one-step contribution to the section at i. -/
def emit (a : Cmd) (i : P.I) : P.Aut := if i = P.pin a then P.gen a else 1

theorem record_cons (a : Cmd) (w : List Cmd) (i : P.I) :
    P.ev (P.record (a::w) i) =
      P.ev (P.record w (P.root a i)) * P.emit a i := by
  rw [record, emit]
  split <;> simp [ev_cons]

/-- True remembers the most recently visited end was the left one. -/
private def Pending (b : Bool) (g : P.Aut) : Prop :=
  if b then g = 1 ∨ g = P.gen none else ∃ h : H, g = P.gen (some h)

private def fee (b : Bool) : ℕ := if b then 1 else 2

private theorem pending_one (b : Bool) : P.Pending b 1 := by
  cases b
  · exact ⟨0, P.gen_zero.symm⟩
  · exact Or.inl rfl

private theorem pending_word {b : Bool} {g : P.Aut} (h : P.Pending b g) :
    ∃ z : List Cmd, z.length ≤ 1 ∧ P.ev z = g := by
  cases b
  · obtain ⟨h, rfl⟩ := h
    exact ⟨[some h], le_rfl, P.ev_single _⟩
  · change g = 1 ∨ g = P.gen none at h
    rcases h with rfl|rfl
    · exact ⟨[], Nat.zero_le _, rfl⟩
    · exact ⟨[none], le_rfl, P.ev_single _⟩

private theorem pending_mul {b : Bool} {g h : P.Aut}
    (hg : P.Pending b g) (hh : P.Pending b h) : P.Pending b (g * h) := by
  cases b
  · obtain ⟨u, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := hh
    exact ⟨u + v, P.gen_add u v⟩
  · simp only [Pending, ↓reduceIte] at hg hh ⊢
    rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> simp

private theorem pending_emit (a : Cmd) (i : P.I) (b : Bool) :
    P.Pending (armed 0 P.U i b) (P.emit a i) := by
  rw [emit]
  split
  · subst i
    have hl := P.large
    cases a with
    | none =>
      simp [pin, armed, Pending]
    | some h =>
      simp only [pin, last_val, armed, show ¬ P.U ≤ 0 by omega, le_refl, ↓reduceIte]
      exact ⟨h, rfl⟩
  · exact P.pending_one _

private theorem cost_change (x : ℕ) (b : Bool) (h : b ≠ armed 0 P.U x b) :
    1 + fee (armed 0 P.U x b) ≤ 2 * paid P.U x b + fee b := by
  have := P.large
  unfold armed at h ⊢
  unfold paid
  cases b <;> split_ifs at * <;> simp [fee] at *

private theorem shorten (w : List Cmd) (i : P.I) (b : Bool) (g : P.Aut)
    (hg : P.Pending b g) :
    ∃ z : List Cmd, z.length ≤ 2 * scan P.edge P.U 0 P.U w i b + fee b ∧
      P.ev z = P.ev (P.record w i) * g := by
  induction w generalizing i b g with
  | nil =>
    obtain ⟨z, hz, he⟩ := P.pending_word hg
    refine ⟨z, ?_, by simp [record, he]⟩
    cases b <;> simp only [fee, ↓reduceIte, Bool.false_eq_true] <;> omega
  | cons a w ih =>
    rw [scan, record_cons, mul_assoc]
    let b' := armed 0 P.U i b
    have ha := P.pending_emit a i b
    by_cases eq : b = b'
    · have hg' : P.Pending b' g := eq ▸ hg
      obtain ⟨z,hz,he⟩ := ih (P.root a i) b' _ (P.pending_mul ha hg')
      refine ⟨z, ?_, he⟩
      rw [root_val, ← eq] at hz
      change z.length ≤ 2 * (paid _ _ b + scan _ _ _ _ _ _ b') + fee b
      rw [← eq]
      omega
    · obtain ⟨z,hz,he⟩ := ih (P.root a i) b' _ ha
      obtain ⟨u,hu,eu⟩ := P.pending_word hg
      refine ⟨u ++ z, ?_, by rw [ev_app, he, eu, mul_assoc]⟩
      rw [List.length_append]
      rw [root_val] at hz
      have hc := P.cost_change i b eq
      dsimp [b'] at hz
      omega

def allowance (w : List Cmd) (i : P.I) : ℕ :=
  2 * scan P.edge P.U 0 P.U w i false + 2

/-- Each section has a representative within the allotted radius. -/
theorem section_bound (w : List Cmd) (i : P.I) :
    P.elt (P.record w i) ∈ ball P.S (P.allowance w i) := by
  obtain ⟨z,hz,he⟩ := P.shorten w i false 1 (P.pending_one false)
  rw [mul_one] at he
  exact (P.mem_ball _ _).mpr ⟨z,hz,Subtype.ext he⟩

theorem total_allowance (w : List Cmd) :
    (∑ i, P.allowance w i) = 2 * tau P.edge P.U w + 2 * Fintype.card P.I := by
  have hu := P.large
  simp only [allowance, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_scan_self P.matching (show 0 < P.U by omega), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  omega

/-- One permutation on the first level together with all the section
elements uniquely determines the element, for arbitrary word choices. -/
theorem recover (w w' : List Cmd) (hr : ∀ i, P.headMove w i = P.headMove w' i)
    (hs : ∀ i, P.elt (P.record w i) = P.elt (P.record w' i)) :
    P.elt w = P.elt w' := by
  apply Subtype.ext
  change P.ev w = P.ev w'
  apply Equiv.ext
  intro v
  cases v with
  | nil => simp
  | cons i v =>
    have e : P.ev (P.record w i) = P.ev (P.record w' i) :=
      congrArg Subtype.val (hs i)
    rw [ev_cons_apply, ev_cons_apply, e, hr]

end SlowGrowth.Path.Track
