import Ray.Paths

/-! Dirichlet problem on the positive half-line. Uniform boundedness gives uniqueness,
even though the auxiliary state need have no finiteness or compactness property. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray

variable {J Y : Type}
namespace Machine
variable (M : Machine J Y) (G : Geometry J) (W : Charge)

theorem max_principle {u v : ℕ → Y → ℝ} (hu : M.Valid u) (hv : M.Valid v)
    (hu' : M.Inside G W u) (hv' : M.Inside G W v)
    (h0 : ∀ y, u 0 y ≤ v 0 y) (n : ℕ) (y : Y) : u n y ≤ v n y := by
  let : Nonempty Y := ⟨y⟩
  let d (n : ℕ) := ⨆ y, (u n y - v n y)
  have h (n : ℕ) (z : Y) : u n z - v n z ≤ 1 :=
    (sub_le_self _ (hv _ _).1).trans ((hu _ _).2.trans (M.le_one _))
  have hd (n : ℕ) (z : Y) : u n z - v n z ≤ d n :=
    le_ciSup (show BddAbove (Set.range fun x => u n x - v n x) from
      ⟨1, by rintro _ ⟨x,rfl⟩; exact h n x⟩) z
  have hm (i : ℕ) : 2 * d (i+1) ≤ d (i+2) + d i := by
    let q := G.toll W (i+1)
    let c := d (i+2) + d i + 2*q*d (i+1)
    have hden : 0 < 2+2*q := G.denom_pos W _
    have hle : d (i+1) ≤ c / (2+2*q) := by
      apply ciSup_le
      intro z
      apply (le_div_iff₀ hden).mpr
      have ht (b : Bool) := mul_le_mul_of_nonneg_left
        (hd (i+1) (M.atMark G (i+1) b z)) (G.toll_nonneg W (i+1))
      dsimp only [c,q]
      linarith only [ht true, ht false, hd i z, hd (i+2) z, hu' i z, hv' i z]
    have he := (le_div_iff₀ hden).mp hle
    dsimp only [c] at he
    linarith
  have hz : d 0 ≤ 0 := ciSup_le (fun z => sub_nonpos.mpr (h0 z))
  exact sub_nonpos.mp ((hd n y).trans ((halfline_max d 1 (fun m => ciSup_le (h m)) hm
    (Nat.zero_le n)).trans hz))


theorem apply_pay (u : List (J × Bool)) (y : Y) :
    M.pay (M.applyMarks y u) = M.pay y := by
  induction u generalizing y with
  | nil => rfl
  | cons a u ih => rw [applyMarks, ih, M.preserve]

theorem apply_app (u v : List (J × Bool)) (y : Y) :
    M.applyMarks y (u++v) = M.applyMarks (M.applyMarks y u) v := by
  induction u generalizing y with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, applyMarks, ih]

theorem read_turn (z : ℕ) (b : Bool) (u : Path) (y : Y) :
    M.applyMarks y (G.read z ((true,b)::u)) =
      M.applyMarks (M.atMark G z b y) (G.read z u) := by
  simp only [Geometry.read, Geometry.tag, land, ↓reduceIte, apply_app, atMark]
  cases G.label z b <;> rfl

@[simp] theorem read_up (z : ℕ) (u : Path) :
    G.read z ((false,true)::u) = G.read (z+1) u := by
  simp [Geometry.read, Geometry.tag, land]

@[simp] theorem read_down (z : ℕ) (u : Path) :
    G.read (z+1) ((false,false)::u) = G.read z u := by
  simp [Geometry.read, Geometry.tag, land]

def solve (f : Y → ℝ) (n : ℕ) (y : Y) : ℝ :=
  G.avg W n fun u => f (M.applyMarks y (G.read n u))

@[simp] theorem solve_zero (f : Y → ℝ) (y : Y) : M.solve G W f 0 y = f y :=
  G.avg_zero W (fun u => f (M.applyMarks y (G.read 0 u)))

theorem solve_valid {f : Y → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ M.pay y) :
    M.Valid (M.solve G W f) := by
  intro n y
  apply G.avg_bounds W n (M.le_one y)
  intro u
  simpa only [M.apply_pay] using hf (M.applyMarks y (G.read n u))

theorem solve_inside {f : Y → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ M.pay y) :
    M.Inside G W (M.solve G W f) := by
  intro n y
  unfold solve
  rw [G.avg_rule W n _ (fun _ => ⟨(hf _).1, (hf _).2.trans (M.le_one _)⟩)]
  simp only [read_up, read_down, read_turn]

theorem unique {u : ℕ → Y → ℝ} (h : M.Valid u) (hi : M.Inside G W u) :
    u = M.solve G W (u 0) := by
  have hv := M.solve_valid G W (h 0)
  have hi' := M.solve_inside G W (h 0)
  funext n y
  exact le_antisymm (M.max_principle G W h hv hi hi' (by simp) n y)
    (M.max_principle G W hv h hi' hi (by simp) n y)

end Machine
end LiouvilleProblem.Ray
