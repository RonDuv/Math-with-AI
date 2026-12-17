import SlowGrowth.Path

/-! Counting traversals through subintervals. We follow every slot as a
separate trajectory, with one bit remembering a visit to the left end.
The sum of those counts equals the departure count in the isolated
interval. This makes containment and splitting at a time cut explicit. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path

def Matching (E : Edges) : Prop := ∀ a j, E a j → ¬ E a (j+1)

variable {E F : Edges} {U L N : ℕ}

theorem box_matching (f : ℕ → V) : Matching (boxEdge f) := by
  intro a j e e'
  cases a <;> simp only [boxEdge] at e e' <;> omega

theorem step_le (a : Cmd) {x : ℕ} (hx : x ≤ U) : step E U a x ≤ U := by
  unfold step
  split_ifs <;> omega

theorem step_inc (a : Cmd) (x : ℕ) : step E U a x ≤ x + 1 := by
  unfold step
  split_ifs <;> omega

theorem step_dec (a : Cmd) (x : ℕ) : x ≤ step E U a x + 1 := by
  unfold step
  split_ifs <;> omega

theorem step_forward {a : Cmd} {x : ℕ} (hlt : x < U) (he : E a x) :
    step E U a x = x + 1 := by
  rw [step, ite_eq_left ⟨hlt, he⟩]

theorem step_backward {a : Cmd} {x : ℕ} (m : Matching E) (he : E a x) :
    step E U a (x+1) = x := by
  simp [step, m a x he, he]

theorem step_step (m : Matching E) (a : Cmd) {x : ℕ} (hx : x ≤ U) :
    step E U a (step E U a x) = x := by
  by_cases ep : x < U ∧ E a x
  · rw [step_forward ep.1 ep.2, step_backward m ep.2]
  by_cases em : 0 < x ∧ E a (x-1)
  · have s : step E U a x = x - 1 := by rw [step, ite_eq_right ep, ite_eq_left em]
    rw [s, step_forward (by omega) em.2]
    omega
  · have s : step E U a x = x := by rw [step, ite_eq_right ep, ite_eq_right em]
    rw [s, s]

abbrev Slot (U : ℕ) := Fin (U+1)

def perm (m : Matching E) (U : ℕ) (a : Cmd) : Equiv.Perm (Slot U) where
  toFun i := ⟨step E U a i, Nat.lt_succ_of_le (step_le a (Nat.le_of_lt_succ i.isLt))⟩
  invFun i := ⟨step E U a i, Nat.lt_succ_of_le (step_le a (Nat.le_of_lt_succ i.isLt))⟩
  left_inv i := Fin.ext (step_step m a (Nat.le_of_lt_succ i.isLt))
  right_inv i := Fin.ext (step_step m a (Nat.le_of_lt_succ i.isLt))

@[simp] theorem perm_val (m : Matching E) (a : Cmd) (i : Slot U) :
    (perm m U a i).val = step E U a i := rfl

theorem perm_twice (m : Matching E) (a : Cmd) (i : Slot U) :
    perm m U a (perm m U a i) = i := (perm m U a).left_inv i

@[simp] theorem hit_top (E : Edges) (U : ℕ) (w : List Cmd) : hit E U w U = 1 := by
  cases w <;> simp [hit]

theorem hit_zero (E : Edges) (hn : 0 < N) (w : List Cmd) : hit E N w 0 = 0 := by
  cases w <;> simp [hit, Nat.ne_of_lt hn]

theorem hit_le_one (E : Edges) (U : ℕ) (w : List Cmd) (x : ℕ) :
    hit E U w x ≤ 1 := by
  induction w generalizing x with
  | nil => simp only [hit]; split <;> simp
  | cons a w ih =>
    rw [hit]
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | exact ih _

theorem tau_le_length (E : Edges) (U : ℕ) (w : List Cmd) :
    tau E U w ≤ w.length := by
  induction w with
  | nil => simp [tau]
  | cons a w ih =>
    rw [tau, List.length_cons]
    have := hit_le_one E U w (step E U a 0)
    omega

/-- Charge a pending crossing on reaching or passing the right endpoint. -/
def paid (r x : ℕ) (b : Bool) : ℕ := if r ≤ x then b.toNat else 0

def armed (l r x : ℕ) (b : Bool) : Bool :=
  if x ≤ l then true else if r ≤ x then false else b

def scan (E : Edges) (U l r : ℕ) : List Cmd → ℕ → Bool → ℕ
  | [], x, b => paid r x b
  | a :: w, x, b => paid r x b + scan E U l r w (step E U a x) (armed l r x b)

private theorem scan_credit {l r l' r' : ℕ} (ll : l ≤ l') (lr : l' < r')
    (rr : r' ≤ r) (x : ℕ) (b b' : Bool) :
    paid r x b + ((armed l r x b).toNat - (armed l' r' x b').toNat) ≤
    paid r' x b' + (b.toNat - b'.toNat) := by
  have hb : b'.toNat ≤ 1 := by cases b' <;> decide
  unfold paid armed
  split_ifs <;> (try simp only [Bool.toNat_true, Bool.toNat_false]) <;> omega

theorem scan_mono {l r l' r' : ℕ} (ll : l ≤ l') (lr : l' < r') (rr : r' ≤ r)
    (E : Edges) (U : ℕ) (w : List Cmd) (x : ℕ) (b b' : Bool) :
    scan E U l r w x b ≤ scan E U l' r' w x b' + (b.toNat - b'.toNat) := by
  induction w generalizing x b b' with
  | nil =>
    simp only [scan, paid]
    split_ifs <;> omega
  | cons a w ih =>
    simp only [scan]
    have h1 := scan_credit ll lr rr x b b'
    have h2 := ih (step E U a x) (armed l r x b) (armed l' r' x b')
    omega

/-- The interval from L through L+N has exactly the internal edges of F. -/
def IsPart (E : Edges) (U : ℕ) (F : Edges) (L N : ℕ) : Prop :=
  L + N ≤ U ∧ 0 < N ∧ ∀ a j, j < N → (E a (L+j) ↔ F a j)

theorem self_part (E : Edges) (hU : 0 < U) : IsPart E U E 0 U := by
  simp [IsPart, hU]

theorem IsPart.shift (h : IsPart E U F L N) (a : Cmd) {x : ℕ}
    (hx : L ≤ x) (hx' : x < L + N) :
    step E U a x - L = step F N a (x-L) := by
  have hxU : x < U := by have := h.1; omega
  have hN : x - L < N := by omega
  have h1 : E a x ↔ F a (x-L) := by
    simpa only [Nat.add_sub_of_le hx] using h.2.2 a (x-L) hN
  have h2 : L < x → (E a (x-1) ↔ F a (x-L-1)) := by
    intro hlt
    have z : L + (x - L - 1) = x - 1 := by omega
    simpa only [z] using h.2.2 a (x-L-1) (by omega)
  simp only [step, hxU, hN, h1, true_and]
  by_cases hs : L < x
  · simp only [h2 hs, show 0 < x by omega, show 0 < x-L by omega, true_and]
    split_ifs <;> omega
  · split_ifs <;> omega

theorem scan_delta (h : IsPart E U F L N) (w : List Cmd)
    {x : ℕ} (hx : x ≤ L + N) :
    scan E U L (L+N) w x true =
      scan E U L (L+N) w x false + hit F N w (x-L) := by
  have hn := h.2.1
  induction w generalizing x with
  | nil =>
    simp only [scan, paid, hit, Bool.toNat_true, Bool.toNat_false]
    split_ifs <;> omega
  | cons a w ih =>
    have e : L + N ≤ x ↔ x - L = N := by omega
    have z : x ≤ L ↔ x - L = 0 := by omega
    by_cases hR : L+N ≤ x
    · have hL : ¬ x ≤ L := by omega
      simp [scan, paid, armed, hL, hR, e.mp hR, Nat.add_comm]
    have hR' := mt e.mpr hR
    by_cases hL : x ≤ L
    · simp [scan, paid, armed, hL, hR, z.mp hL, hit_zero F hn]
    have hL' := mt z.mpr hL
    have s := h.shift a (x := x) (by omega) (by omega)
    have b : step E U a x ≤ L + N := by
      have := step_inc (E := E) (U := U) a x
      omega
    simp only [scan, paid, armed, hL, hR, ↓reduceIte, Nat.zero_add]
    rw [ih b, s, hit, ite_eq_right hR', ite_eq_right hL']

private theorem scan_cons (h : IsPart E U F L N) (a : Cmd) (w : List Cmd) (x : ℕ) :
    scan E U L (L+N) (a::w) x false =
      scan E U L (L+N) w (step E U a x) false +
      (if x = L then hit F N w (step F N a 0) else 0) := by
  have hn := h.2.1
  have hb := step_inc (E := E) (U := U) a x
  rw [scan]
  simp only [paid, Bool.toNat_false, ite_self, Nat.zero_add]
  by_cases hl : x ≤ L
  · rw [armed, ite_eq_left hl, scan_delta h w (by omega)]
    by_cases hx : x = L
    · subst x
      have he := h.shift a (le_refl L) (by omega)
      simp [he]
    · simp [hx, show step E U a x - L = 0 by omega, hit_zero F hn]
  · simp [armed, hl, show x ≠ L by omega]

theorem sum_scan (m : Matching E) (h : IsPart E U F L N) (w : List Cmd) :
    (∑ i : Slot U, scan E U L (L+N) w i false) = tau F N w := by
  induction w with
  | nil => simp [scan, paid, tau]
  | cons a w ih =>
    simp only [scan_cons h, Finset.sum_add_distrib, tau]
    have se := Equiv.sum_comp (perm m U a) (fun i : Slot U => scan E U L (L+N) w i false)
    simp only [perm_val] at se
    rw [se, ih]
    have hh := h.1
    let i₀ : Slot U := ⟨L, by omega⟩
    have eq : ∀ i : Slot U, (i.val = L) = (i = i₀) := by
      intro i
      exact propext ⟨fun x => Fin.ext x, fun x => congrArg Fin.val x⟩
    simp [eq, Nat.add_comm]

theorem sum_scan_self (m : Matching E) (hu : 0 < U) (w : List Cmd) :
    (∑ i : Slot U, scan E U 0 U w i false) = tau E U w := by
  simpa only [Nat.zero_add] using sum_scan m (self_part E hu) w

/-- A traversal of the full path costs a traversal of every subinterval. -/
theorem tau_part (m : Matching E) (h : IsPart E U F L N) (w : List Cmd) :
    tau E U w ≤ tau F N w := by
  have h₁ := h.1
  have h₂ := h.2.1
  rw [← sum_scan_self m (by omega) w, ← sum_scan m h w]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa using scan_mono (Nat.zero_le L) (show L < L+N by omega) h₁ E U w i false false

def travel (m : Matching E) (U : ℕ) : List Cmd → Equiv.Perm (Slot U)
  | [] => Equiv.refl _
  | a :: w => (perm m U a).trans (travel m U w)

private theorem scan_split (m : Matching E) (hu : 0 < U) (u v : List Cmd)
    (i : Slot U) (b : Bool) :
    scan E U 0 U (u ++ v) i b ≤
    scan E U 0 U u i b + scan E U 0 U v (travel m U u i) false + 1 := by
  induction u generalizing i b with
  | nil =>
    have h := scan_mono (le_refl 0) hu (le_refl U) E U v i b false
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [List.nil_append, travel, Equiv.refl_apply]
    omega
  | cons a u ih =>
    simp only [List.cons_append, scan, travel, Equiv.trans_apply]
    have h := ih (perm m U a i) (armed 0 U i b)
    rw [perm_val] at h
    omega

theorem tau_append (m : Matching E) (hu : 0 < U) (u v : List Cmd) :
    tau E U (u ++ v) ≤ tau E U u + tau E U v + (U+1) := by
  rw [← sum_scan_self m hu, ← sum_scan_self m hu u, ← sum_scan_self m hu v]
  have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Slot U) _ => scan_split m hu u v i false
  have se := Equiv.sum_comp (travel m U u) (fun i : Slot U => scan E U 0 U v i false)
  simpa only [Finset.sum_add_distrib, se, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] using h

end SlowGrowth.Path
