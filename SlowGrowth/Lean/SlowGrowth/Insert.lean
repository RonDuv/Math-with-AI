import SlowGrowth.Action

/-! Permutations supported after a single initial slot, and the transport
of conjugates through the two selected slots. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)

private def inserted (i : P.I) (g : P.Aut) : List P.I → List P.I
  | [] => []
  | j :: v => j :: (if j = i then g v else v)

/-- Insert a permutation of suffixes under slot i, fixing the complement. -/
def insertAt (i : P.I) (g : P.Aut) : P.Aut where
  toFun := P.inserted i g
  invFun := P.inserted i g⁻¹
  left_inv := by
    intro v
    cases v with
    | nil => rfl
    | cons j v => by_cases h : j = i <;> simp [inserted, h]
  right_inv := by
    intro v
    cases v with
    | nil => rfl
    | cons j v => by_cases h : j = i <;> simp [inserted, h]

@[simp] theorem insertAt_nil (i : P.I) (g : P.Aut) :
    P.insertAt i g [] = [] := rfl

theorem insertAt_cons (i : P.I) (g : P.Aut) (j : P.I) (v : List P.I) :
    P.insertAt i g (j :: v) = j :: (if j = i then g v else v) := rfl

def ins (b : Bool) : P.Aut → P.Aut :=
  P.insertAt (if b then P.second else P.left)

theorem ins_mul (b : Bool) (x y : P.Aut) :
    P.ins b (x*y) = P.ins b x * P.ins b y := by
  let i := if b then P.second else P.left
  change P.insertAt i (x*y) = P.insertAt i x * P.insertAt i y
  apply Equiv.ext
  intro v
  cases v with
  | nil => rfl
  | cons j v => by_cases h : j = i <;> simp [insertAt_cons, h]

theorem ins_inj (x y x' y' : P.Aut)
    (h : P.ins false x * P.ins true y = P.ins false x' * P.ins true y') :
    x = x' ∧ y = y' := by
  constructor
  · apply Equiv.ext
    intro v
    have hh := congrArg (fun g : P.Aut => g (P.left :: v)) h
    simpa [ins, insertAt_cons] using hh
  · apply Equiv.ext
    intro v
    have hh := congrArg (fun g : P.Aut => g (P.second :: v)) h
    simpa [ins, insertAt_cons, Ne.symm P.left_ne_second] using hh

private theorem apply_back (a : P.Aut) (v : List P.I) :
    a (a⁻¹ v) = v := a.apply_symm_apply v

/-- Only the action on the selected cylinder matters. A suffix permutation
there is onto, so no point of the complement can enter that cylinder. -/
private theorem insert_transport (i j : P.I) (a h : P.Aut)
    (ha : ∀ v : List P.I, a (i :: v) = j :: h v) (g : P.Aut) :
    P.insertAt j (h*g*h⁻¹) = a * P.insertAt i g * a⁻¹ := by
  have outside (x : List P.I) (hout : ∀ v : List P.I, x ≠ j :: v) :
      P.insertAt i g (a⁻¹ x) = a⁻¹ x := by
    cases he : a⁻¹ x with
    | nil => rfl
    | cons l v =>
      have hne : l ≠ i := by
        intro hl
        subst l
        have ht := congrArg (fun y => a y) he
        simp only [P.apply_back, ha] at ht
        exact hout _ ht
      simp [insertAt_cons, hne]
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  cases x with
  | nil => rw [outside [] (by simp), P.apply_back, insertAt_nil]
  | cons l v =>
    by_cases hj : l = j
    · subst l
      have hi : a⁻¹ (j :: v) = i :: h⁻¹ v := by
        apply a.injective
        simp [ha]
      simp [hi, insertAt_cons, ha]
    · rw [outside (l :: v) (by simp [hj]), P.apply_back]
      simp [insertAt_cons, hj]

/-- Move from the left endpoint to the given slot without changing any suffix.
The move to each next slot is available because every gate is nonzero. -/
private theorem go_right (n : ℕ) (hn : n ≤ P.U) :
    ∃ w : List Cmd, ∀ v : List P.I, P.ev w (P.left :: v) =
      (⟨n, Nat.lt_succ_of_le hn⟩ : P.I) :: v := by
  induction n with
  | zero => exact ⟨[], fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    let i : P.I := ⟨n, by omega⟩
    let j : P.I := ⟨n+1, by omega⟩
    have move : ∃ a : Cmd, P.root a i = j := by
      by_cases hp : n % 2 = 0
      · obtain ⟨h, hh⟩ := P.opens n
        refine ⟨some h, Fin.ext ?_⟩
        change step P.edge P.U (some h) n = n+1
        rw [P.h_left h (by omega) hp, ite_eq_left hh]
      · exact ⟨none, Fin.ext (P.c_left (x := n) (by omega) (by omega))⟩
    obtain ⟨a, ha⟩ := move
    have hne : i ≠ P.pin a := by
      intro h
      have hj : j = i := ha.symm.trans (by rw [h, root_pin])
      exact Nat.succ_ne_self n (congrArg Fin.val hj)
    refine ⟨w ++ [a], ?_⟩
    intro v
    rw [ev_app, ev_single, Equiv.Perm.mul_apply, hw]
    change P.gen a (i :: v) = j :: v
    rw [gen_cons, ha, ite_eq_right hne]

private theorem route (i : P.I) :
    ∃ w : List Cmd, ∀ v : List P.I, P.ev w (P.left :: v) = i :: v :=
  P.go_right i.val (Nat.le_of_lt_succ i.isLt)

theorem ins_switch :
    ∃ w : List Cmd, ∀ g : P.Aut,
      P.ins true g = P.ev w * P.ins false g * (P.ev w)⁻¹ := by
  obtain ⟨w, hw⟩ := P.route P.second
  refine ⟨w, fun g => ?_⟩
  simpa [ins] using P.insert_transport P.left P.second (P.ev w) 1 hw g

/-- A single bound works for sending either selected slot to either
recursive position, applying its generator, and returning. -/
private theorem generator_lifts :
    ∃ C : ℕ, ∀ (b : Bool) (a : Cmd), ∃ z : List Cmd, z.length ≤ C ∧
      ∀ v : List P.I, P.ev z ((if b then P.second else P.left) :: v) =
        (if b then P.second else P.left) :: P.gen a v := by
  obtain ⟨p, hp⟩ := P.route P.second
  obtain ⟨q, hq⟩ := P.route P.last
  refine ⟨2*(p.length + q.length) + 1, ?_⟩
  intro b a
  let i := if b then P.second else P.left
  have toLeft : ∃ s : List Cmd, s.length ≤ p.length ∧
      ∀ v : List P.I, P.ev s (i :: v) = P.left :: v := by
    cases b with
    | false => exact ⟨[], Nat.zero_le _, fun _ => rfl⟩
    | true =>
      refine ⟨p.reverse, by simp, ?_⟩
      intro v
      rw [ev_rev]
      apply (P.ev p).injective
      rw [P.apply_back, hp]
      rfl
  have toPin : ∃ s : List Cmd, s.length ≤ q.length ∧
      ∀ v : List P.I, P.ev s (P.left :: v) = P.pin a :: v := by
    cases a with
    | none => exact ⟨[], Nat.zero_le _, fun _ => rfl⟩
    | some _ => exact ⟨q, le_rfl, hq⟩
  obtain ⟨s, hs, es⟩ := toLeft
  obtain ⟨t, ht, et⟩ := toPin
  let w := s ++ t
  have ew (v : List P.I) : P.ev w (i :: v) = P.pin a :: v := by
    rw [show w = s ++ t from rfl, ev_app, Equiv.Perm.mul_apply, es, et]
  refine ⟨w ++ [a] ++ w.reverse, ?_, ?_⟩
  · simp only [w, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega
  intro v
  change P.ev _ (i :: v) = i :: P.gen a v
  rw [ev_app, ev_app, ev_rev, ev_single, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    ew, gen_cons, root_pin, ite_eq_left rfl]
  apply (P.ev w).injective
  rw [P.apply_back, ew]

theorem lifts :
    ∃ C : ℕ, ∀ b (w : List Cmd), ∃ z : List Cmd,
      z.length ≤ C * w.length ∧ ∀ g : P.Aut,
        P.ins b (P.ev w * g * (P.ev w)⁻¹) = P.ev z * P.ins b g * (P.ev z)⁻¹ := by
  obtain ⟨C, hc⟩ := P.generator_lifts
  refine ⟨C, ?_⟩
  intro b w
  let i := if b then P.second else P.left
  have hw : ∃ z : List Cmd, z.length ≤ C * w.length ∧
      ∀ v : List P.I, P.ev z (i :: v) = i :: P.ev w v := by
    induction w with
    | nil => exact ⟨[], by simp, fun _ => rfl⟩
    | cons a w ih =>
      obtain ⟨u, hu, eu⟩ := hc b a
      obtain ⟨z, hz, ez⟩ := ih
      refine ⟨u ++ z, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · intro v
        change ∀ v : List P.I, P.ev u (i :: v) = i :: P.gen a v at eu
        rw [ev_app, Equiv.Perm.mul_apply, eu, ez, ev_cons, Equiv.Perm.mul_apply]
  obtain ⟨z, hz, ez⟩ := hw
  exact ⟨z, hz, P.insert_transport i i (P.ev z) (P.ev w) ez⟩

end SlowGrowth.Path.Track
