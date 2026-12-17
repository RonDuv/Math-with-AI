import Ray.Cycle

/-! The exact positive half-line equations after eliminating all the attached cycles. -/

set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray

variable {J Y : Type}
namespace Geometry
variable (G : Geometry J)

def toll (W : Charge) (z : ℕ) : ℝ :=
  match G.locate z with
  | some j => W.w (G.kind j) / G.len j
  | none => 0

theorem toll_nonneg (W : Charge) (z : ℕ) : 0 ≤ G.toll W z := by
  unfold toll
  split
  · exact div_nonneg (W.w_pos _).le (by positivity)
  · exact le_rfl

def label (z : ℕ) (b : Bool) : Mark J :=
  (G.locate z).map fun j => (j,b)

theorem locate_nonpos {z : ℤ} (hz : z ≤ 0) : G.locate z = none :=
  G.locate_none fun j => by have := G.pos_pos j; omega

end Geometry

namespace Machine
variable (M : Machine J Y) (G : Geometry J) (W : Charge)

def atMark (z : ℕ) (b : Bool) (y : Y) : Y := M.mark (G.label z b) y

def Inside (u : ℕ → Y → ℝ) : Prop :=
  ∀ n y, (2 + 2 * G.toll W (n+1)) * u (n+1) y =
    u n y + u (n+2) y + G.toll W (n+1) *
      (u (n+1) (M.atMark G (n+1) true y) + u (n+1) (M.atMark G (n+1) false y))

def AtRoot (u : ℕ → Y → ℝ) : Prop :=
  ∀ y, (1+W.ε) * u 0 y = u 1 y + W.ε * u 0 (M.write y)

def Valid (u : ℕ → Y → ℝ) : Prop := ∀ n y, 0 ≤ u n y ∧ u n y ≤ M.pay y

def line (f : Vertex J × Y → ℝ) (n : ℕ) (y : Y) := f (.inl (n:ℤ),y)

variable (f : Vertex J × Y → ℝ)


theorem toll_eq (h : M.Interpolated G f) (n : ℕ) (y : Y) :
    (match G.locate n with
    | none => 0
    | some j => W.w (G.kind j) * M.flux G f (G.joint j) y (some (G.kind j))) =
    G.toll W n * (line f n (M.atMark G n true y) + line f n (M.atMark G n false y)
      - 2*line f n y) := by
  unfold Geometry.toll atMark Geometry.label
  cases he : G.locate n with
  | none => simp
  | some j =>
    simp only [Option.map_some, mark, M.flux_joint G f h]
    simp only [line, Geometry.joint,
      G.pos_of_locate he]
    ring

theorem positive_eq (h : M.Interpolated G f) (n : ℕ) (y : Y) :
    M.lap G W f (.inl ((n+1 : ℕ):ℤ)) y =
      line f n y + line f (n+2) y + G.toll W (n+1) *
        (line f (n+1) (M.atMark G (n+1) true y) +
         line f (n+1) (M.atMark G (n+1) false y)) -
        (2 + 2 * G.toll W (n+1)) * line f (n+1) y := by
  rw [line_lap, ite_eq_right (by omega : ((n+1:ℕ):ℤ) ≠ 0)]
  have ht := M.toll_eq G W f h (n+1) y
  cases hz : G.locate ((n+1:ℕ):ℤ) <;> rw [hz] at ht <;> simp only at ht ⊢ <;>
    unfold line at ht ⊢ <;>
    rw [show ((n+1 : ℕ):ℤ) + 1 = ((n+2:ℕ):ℤ) by omega,
      show ((n+1 : ℕ):ℤ) - 1 = (n:ℤ) by omega] <;> linarith only [ht]

theorem negative_eq (n : ℕ) (y : Y) :
    M.lap G W f (.inl (-((n+1 : ℕ):ℤ))) y =
      f (.inl (-(n:ℤ)), y) + f (.inl (-((n+2:ℕ):ℤ)),y) -
      2 * f (.inl (-((n+1:ℕ):ℤ)),y) := by
  rw [line_lap, ite_eq_right (by omega : -((n+1:ℕ):ℤ) ≠ 0),
    G.locate_nonpos (by omega : -((n+1:ℕ):ℤ) ≤ 0)]
  rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega,
      show -((n+1:ℕ):ℤ)-1 = -((n+2:ℕ):ℤ) by omega]
  simp

theorem zero_eq (h : ∀ y, f (.inl (-1),y) = f (.inl 0,y)) (y : Y) :
    M.lap G W f (.inl 0) y = line f 1 y + W.ε * line f 0 (M.write y) -
        (1+W.ε) * line f 0 y := by
  rw [line_lap, G.locate_nonpos (le_refl 0)]
  simp [line,h]
  ring


theorem restrict_fixed (ho : (M.physical G W).Ok f) (hf : (M.physical G W).Harmonic f) :
    M.Valid (line f) ∧ M.Inside G W (line f) ∧ M.AtRoot W (line f) := by
  have hl := (M.harmonic_iff G W f).mp hf
  have hi := M.interp_of_lap G W f hl
  refine ⟨fun n y => ho (.inl n,y), ?_, ?_⟩
  · intro n y
    exact (sub_eq_zero.mp ((M.positive_eq G W f hi n y).symm.trans (hl _ _))).symm
  · have he (y : Y) : f (.inl (-1),y) = f (.inl 0,y) := by
      let v (n : ℕ) := f (.inl (-(n:ℤ)),y)
      have h1 (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 :=
        ⟨(ho (.inl (-(n:ℤ)),y)).1, (ho (.inl (-(n:ℤ)),y)).2.trans (M.le_one y)⟩
      have h2 (n : ℕ) : 2*v (n+1) = v (n+2)+v n := by
        rw [add_comm (v (n+2))]
        exact (sub_eq_zero.mp ((M.negative_eq G W f n y).symm.trans (hl _ _))).symm
      simpa [v] using halfline_constant v h1 h2 1
    intro y
    exact (sub_eq_zero.mp ((M.zero_eq G W f he y).symm.trans (hl _ _))).symm

def extend (u : ℕ → Y → ℝ) : Vertex J × Y → ℝ := M.fill G (fun z => u z.toNat)

@[simp] theorem line_extend (u : ℕ → Y → ℝ) : line (M.extend G u) = u := by
  funext n y
  simp [line, extend]


theorem extend_fixed {u : ℕ → Y → ℝ} (ho : M.Valid u) (hi : M.Inside G W u)
    (h0 : M.AtRoot W u) :
    (M.physical G W).Ok (M.extend G u) ∧ (M.physical G W).Harmonic (M.extend G u) := by
  refine ⟨M.fill_ok G W _ (fun _ => ho _), (M.harmonic_iff G W _).mpr ?_⟩
  have he : M.Interpolated G (M.extend G u) := M.fill_interp G _
  rintro (z|⟨j,d⟩) y
  · rcases lt_trichotomy z 0 with hz|hz|hz
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, z = -((n+1:ℕ):ℤ) := ⟨(-z-1).toNat, by omega⟩
      rw [M.negative_eq]
      simp only [extend, fill_line,
        Int.toNat_eq_zero.mpr (show -(n:ℤ) ≤ 0 by omega),
        Int.toNat_eq_zero.mpr (show -((n+1:ℕ):ℤ) ≤ 0 by omega),
        Int.toNat_eq_zero.mpr (show -((n+2:ℕ):ℤ) ≤ 0 by omega)]
      ring
    · subst z
      rw [zero_eq, line_extend, h0, sub_self]
      intro y
      rfl
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, z = ((n+1:ℕ):ℤ) := ⟨(z-1).toNat, by omega⟩
      rw [M.positive_eq G W _ he, line_extend, hi, sub_self]
  · exact M.lap_of_interp G W _ he j y d

end Machine
end LiouvilleProblem.Ray
