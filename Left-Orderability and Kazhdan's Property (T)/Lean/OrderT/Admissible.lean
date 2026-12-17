import OrderT.Slope

/-! The parameter space for the contraction and admissible families of maps. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

abbrev Input := {v : Fin 4 → Lift // ∀ i, Bi 32 (v i) ∧ v i 0 = 0}

def Near (X Y : Input) (ε : ℝ) : Prop :=
  ∀ (i : Fin 4) (x : ℝ), |X.val i x - Y.val i x| ≤ ε

def Admissible (F : Input → Lift) : Prop :=
  ∃ L C : ℝ, 1 ≤ C ∧ (∀ X, Bi L (F X)) ∧
    ∀ (X Y : Input) (ε : ℝ), 0 ≤ ε → Near X Y ε →
      ∀ x : ℝ, |F X x - F Y x| ≤ C * ε

def Supported (f : Lift) (a b : ℝ) : Prop :=
  ∀ x : ℝ, b ≤ x → x ≤ a+1 → f x = x

abbrev Recipe := {p : Input → Lift // Admissible p ∧ ∀ X, p X 0 = 0}

theorem Lift.rot_zpow (t : ℝ) (n : ℤ) : (Lift.rot t) ^ n = Lift.rot (n*t) := by
  have natpow : ∀ i : ℕ, (Lift.rot t) ^ i = Lift.rot (i*t) := by
    intro i
    induction i with
    | zero => ext x; simp
    | succ i ih => rw [pow_succ,ih]; ext x; simp; ring
  cases n with
  | ofNat i => simpa using natpow i
  | negSucc i =>
    rw [zpow_negSucc,natpow,inv_eq_iff_mul_eq_one]
    ext x
    simp
    ring

theorem Near.symm {X Y : Input} {ε : ℝ} (h : Near X Y ε) : Near Y X ε :=
  fun i x => by rw [abs_sub_comm]; exact h i x

theorem Near.one (X Y : Input) : Near X Y 1 := by
  intro i x
  have lo : 0 ≤ x - ⌊x⌋ := sub_nonneg.mpr (Int.floor_le _)
  have hi : x - ⌊x⌋ ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hx := Lift.on_unit (X.property i).2 lo hi
  have hy := Lift.on_unit (Y.property i).2 lo hi
  rw [Lift.sub_int] at hx hy
  apply abs_le.mpr
  constructor <;> linarith

namespace Admissible
variable {F G : Input → Lift}

theorem const {f : Lift} {L : ℝ} (h : Bi L f) : Admissible (fun _ => f) := by
  exact ⟨L,1,le_rfl,fun _ => h,fun _ _ _ hε _ _ => by simpa using hε⟩

theorem var (i : Fin 4) : Admissible (fun X => X.val i) := by
  exact ⟨32,1,le_rfl,fun X => (X.property i).1,fun _ _ _ _ h x => by simpa using h i x⟩

theorem mul (h : Admissible F) (k : Admissible G) :
    Admissible fun X => F X * G X := by
  obtain ⟨L,C,hc,hf,bf⟩ := h
  obtain ⟨M,D,hd,hg,bg⟩ := k
  have hl : 1 ≤ L := (hf ⟨fun _ => 1, fun _ => ⟨Bi.ident.weaken (by norm_num),rfl⟩⟩).one
  refine ⟨L*M,C+L*D,?_,fun X => (hf X).mul (hg X), ?_⟩
  · have := one_le_mul_of_one_le_of_one_le hl hd
    linarith
  intro X Y ε hε hxy x
  calc
    _ ≤ |F X (G X x) - F Y (G X x)| + |F Y (G X x) - F Y (G Y x)| :=
      abs_sub_le _ _ _
    _ ≤ C * ε + L * (D * ε) := add_le_add (bf X Y ε hε hxy _)
      (((hf Y).abs_sub _ _).trans (mul_le_mul_of_nonneg_left (bg X Y ε hε hxy x) (hf Y).nn))
    _ = _ := by ring

theorem inv (h : Admissible F) : Admissible fun X => (F X)⁻¹ := by
  obtain ⟨L,C,hc,hf,bf⟩ := h
  have hl : 1 ≤ L := (hf ⟨fun _ => 1, fun _ => ⟨Bi.ident.weaken (by norm_num),rfl⟩⟩).one
  refine ⟨L,L*C,one_le_mul_of_one_le_of_one_le hl hc,fun X => (hf X).inv, ?_⟩
  intro X Y ε hε hxy x
  have a := (hf X).inv.abs_sub (F Y ((F Y)⁻¹ x)) (F X ((F Y)⁻¹ x))
  have b := a.trans (mul_le_mul_of_nonneg_left
    (bf Y X ε hε hxy.symm ((F Y)⁻¹ x)) (hf X).nn)
  simpa only [Lift.apply_inv,Lift.inv_apply,mul_assoc] using b

end Admissible
end OrderT
