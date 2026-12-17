import SlowGrowth.Action

/-! The single finitely generated subgroup and the ordinary closed word
balls from the problem. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)

def generated : Subgroup P.Aut where
  carrier := {g | ∃ w, P.ev w = g}
  one_mem' := ⟨[], P.ev_nil⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨w ++ v, P.ev_app w v⟩
  inv_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨w.reverse, P.ev_rev w⟩

abbrev G := ↥P.generated

def elt (w : List Cmd) : P.G := ⟨P.ev w, w, rfl⟩

def cmd (a : Cmd) : P.G := ⟨P.gen a, [a], P.ev_single a⟩

@[simp] theorem elt_val (w : List Cmd) : (P.elt w).val = P.ev w := rfl
@[simp] theorem cmd_val (a : Cmd) : (P.cmd a).val = P.gen a := rfl
@[simp] theorem cmd_inv (a : Cmd) : (P.cmd a)⁻¹ = P.cmd a :=
  Subtype.ext (P.gen_inv a)
@[simp] theorem cmd_zero : P.cmd (some 0) = 1 := Subtype.ext P.gen_zero
@[simp] theorem elt_nil : P.elt [] = 1 := rfl
theorem elt_cons (a : Cmd) (w : List Cmd) : P.elt (a::w) = P.elt w * P.cmd a := rfl

def S : Finset P.G := (Finset.univ.image P.cmd).erase 1

theorem letter_iff (g : P.G) : g ∈ letters P.S ↔ ∃ a, P.cmd a = g := by
  simp only [letters, S, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨_, ha⟩ | ⟨x, ⟨_, a, rfl⟩, rfl⟩)
    · exact ⟨some 0, P.cmd_zero⟩
    · exact ha
    · exact ⟨a, (P.cmd_inv a).symm⟩
  · intro ha
    by_cases h : g = 1
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, ha⟩)

theorem ball_step (n : ℕ) (g : P.G) :
    g ∈ ball P.S (n+1) ↔ ∃ x ∈ ball P.S n, ∃ a, x * P.cmd a = g := by
  simp only [ball, Finset.mem_biUnion, Finset.mem_image, P.letter_iff]
  constructor
  · rintro ⟨x,hx,y,⟨a,rfl⟩,h⟩
    exact ⟨x,hx,a,h⟩
  · rintro ⟨x,hx,a,h⟩
    exact ⟨x,hx,P.cmd a,⟨a,rfl⟩,h⟩

theorem mem_ball (n : ℕ) (g : P.G) :
    g ∈ ball P.S n ↔ ∃ w : List Cmd, w.length ≤ n ∧ P.elt w = g := by
  induction n generalizing g with
  | zero => simp [ball]; exact eq_comm
  | succ n ih =>
    rw [P.ball_step]
    constructor
    · rintro ⟨x,hx,a,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (ih x).mp hx
      exact ⟨a::w, by simpa, P.elt_cons a w⟩
    · rintro ⟨w,hw,rfl⟩
      cases w with
      | nil =>
        refine ⟨1, (ih 1).mpr ⟨[], by simp, rfl⟩, some 0, ?_⟩
        simp
      | cons a w =>
        exact ⟨P.elt w, (ih _).mpr ⟨w, by simpa using hw, rfl⟩, a, rfl⟩

theorem generates : Generates P.S := by
  intro g
  obtain ⟨w, hw⟩ := g.property
  exact ⟨w.length, (P.mem_ball _ g).mpr ⟨w, le_rfl, Subtype.ext hw⟩⟩

theorem cover (n : ℕ) : ∃ f : Fin (volume P.S n) → P.Aut,
    ∀ w : List Cmd, w.length ≤ n → ∃ i, f i = P.ev w := by
  let e : ↥(ball P.S n) ≃ Fin (volume P.S n) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; rfl)
  refine ⟨fun i => (e.symm i).val.val, ?_⟩
  intro w hw
  let x : ↥(ball P.S n) := ⟨P.elt w, (P.mem_ball _ _).mpr ⟨w, hw, rfl⟩⟩
  exact ⟨e x, by simp only [Equiv.symm_apply_apply]; rfl⟩

end SlowGrowth.Path.Track
