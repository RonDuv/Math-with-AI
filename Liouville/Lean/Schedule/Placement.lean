import Schedule.Tile

/-! Placing all the cycles of a category, with geometric tail bounds on their rates. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule

variable {ε : ℝ}

private def slot (z : Tile ε) (a : z.B.A × Bool) : ℕ :=
  (Fintype.equivFin _ a).val + 1

private def site (z : Tile ε) (a : z.B.A × Bool) : ℕ :=
  2 * z.offset + 10 * z.gap * slot z a

private theorem site_upper (z : Tile ε) (a : z.B.A × Bool) : site z a ≤ z.ℓ := by
  have h := (Fintype.equivFin _ a).isLt
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.le 1)) _

private theorem site_lower (z : Tile ε) (a : z.B.A × Bool) :
    z.offset + 10 * z.gap ≤ site z a := by
  have h : 10 * z.gap ≤ 10 * z.gap * slot z a := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold site
  omega

private theorem site_even (z : Tile ε) (a : z.B.A × Bool) : Even (site z a) := by
  refine ⟨z.offset + 5*z.gap*slot z a, ?_⟩
  unfold site
  ring

private theorem site_inj (z : Tile ε) : Function.Injective (site z) := by
  intro a b he
  have h : 0 < 10 * z.gap := Nat.mul_pos (by decide) z.gap_pos
  have hs : slot z a = slot z b := Nat.eq_of_mul_eq_mul_left h (Nat.add_left_cancel he)
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_right_cancel hs))

private theorem site_gap (z : Tile ε) (a b : z.B.A × Bool) (hlt : site z a < site z b) :
    site z a + 10 * z.gap ≤ site z b := by
  have h : slot z a < slot z b := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hlt)
  have hh := Nat.mul_le_mul_left (10*z.gap) (show slot z a + 1 ≤ slot z b from h)
  unfold site
  rw [Nat.mul_succ] at hh
  omega

variable {f : ℕ → Tile ε} {N : ℕ → ℕ}

private theorem tip_mono (h : Spaced f N) : Monotone (fun c => (f c).ℓ) := by
  apply monotone_nat_of_le_succ
  intro c
  exact (h.follows c).trans (show (f (c+1)).offset ≤ (f (c+1)).ℓ by
    unfold Tile.ℓ tip
    omega)

private theorem site_after (h : Spaced f N) {c d : ℕ} (hcd : c < d)
    (b : (f d).B.A × Bool) :
    (f c).ℓ + 10 * (f d).gap ≤ site (f d) b := by
  have hu : (f c).ℓ ≤ (f d).offset := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact (tip_mono h (show c ≤ j by omega)).trans (h.follows j)
  exact (Nat.add_le_add_right hu _).trans (site_lower _ _)

private theorem site_before (h : Spaced f N) {c d : ℕ} (hcd : c < d)
    (a : (f c).B.A × Bool) (b : (f d).B.A × Bool) : site (f c) a < site (f d) b := by
  have hu := site_after h hcd b
  have hl := site_upper (f c) a
  have hg := (f d).gap_pos
  omega

private theorem summable_rate (h : Spaced f N) (c : ℕ) :
    Summable (fun j : ℕ => (f (j+c)).γ) ∧
      (∑' j : ℕ, (f (j+c)).γ) ≤ 2 * (f c).γ := by
  have hg : HasSum (fun j : ℕ => (1/2:ℝ)^j * (f c).γ) (2 * (f c).γ) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
      (f c).γ using 1
    norm_num
  have hb (j : ℕ) : (f (j+c)).γ ≤ (1/2:ℝ)^j * (f c).γ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add,pow_succ]
      linarith only [h.shrink (j+c),ih]
  have hs := hg.summable.of_nonneg_of_le (fun j => (f (j+c)).pos.le) hb
  exact ⟨hs, (hs.tsum_le_tsum hb hg.summable).trans_eq hg.tsum_eq⟩

private theorem rate_tail (h : Spaced f N) (c : ℕ) :
    (∑' j : ℕ, if c ≤ j then (f j).γ else 0) ≤ 2 * (f c).γ := by
  let b : ℕ → ℝ := fun j => if c ≤ j then (f j).γ else 0
  have hs : Summable b := (summable_rate h 0).1.of_nonneg_of_le
    (fun j => by unfold b; split; exact (f j).pos.le; exact le_rfl)
    (fun j => by unfold b; split; exact le_rfl; exact (f j).pos.le)
  have hz : ∑ j ∈ Finset.range c, b j = 0 := Finset.sum_eq_zero fun j hj =>
    ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))
  change (∑' j : ℕ, b j) ≤ _
  rw [← hs.sum_add_tsum_nat_add c,hz,zero_add]
  simp only [b,Nat.le_add_left,ite_true]
  exact (summable_rate h c).2

/-- Place each tile's cycles in equally spaced slots in its reserved interval.
The geometry has the prescribed rates, right endpoints and sequence of cutoffs. -/
def place (he : 0 < ε) (f : ℕ → Tile ε) (N : ℕ → ℕ) (h : Spaced f N) :
    Geometry (fun c => (f c).B) where
  ε := ε
  γ := fun c => (f c).γ
  ℓ := fun c => (f c).ℓ
  pos := fun a => site (f a.1) a.2
  len := fun a => (f a.1).len a.2
  N := N
  width := fun i => (f (2*i)).ℓ
  ε_pos := he
  γ_pos := fun c => (f c).pos
  γ_sum := (summable_rate h 0).1
  γ_tail := rate_tail h
  μ := fun c => (f c).μ
  ν := fun c => (f c).ν
  le_ℓ := fun a => site_upper (f a.1) a.2
  pos_inj := by
    rintro ⟨c,a⟩ ⟨d,b⟩ he
    change site (f c) a = site (f d) b at he
    rcases lt_trichotomy c d with hc|hc|hc
    · exact ((site_before h hc a b).ne he).elim
    · subst d
      rw [site_inj (f c) he]
    · exact ((site_before h hc b a).ne he.symm).elim
  pos_min := fun a => by
    have h₁ := site_lower (f a.1) a.2
    have h₂ := (f a.1).gap_pos
    omega
  len_min := fun a => by
    have h₁ := (f a.1).long a.2
    have h₂ := (f a.1).gap_pos
    omega
  pos_even := fun a => site_even (f a.1) a.2
  len_even := fun a => (f a.1).even a.2
  N_min := h.min
  N_grow := h.grow
  small := h.small
  inside := fun _ a ha => (site_upper (f a.1) a.2).trans (tip_mono h ha)
  far_pos := fun i a ha => (Nat.add_le_add_left (Nat.mul_le_mul_left 10 (h.far i a.1 ha)) _).trans
    (site_after h ha a.2)
  far_len := fun i a ha => (Nat.mul_le_mul_left 10 (h.far i a.1 ha)).trans ((f a.1).long a.2)
  far_gap := by
    rintro i ⟨c,a⟩ ⟨d,b⟩ _ hd hl
    change site (f c) a < site (f d) b at hl
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left 10 (h.far i d hd)) _).trans
    rcases lt_trichotomy c d with hc|hc|hc
    · exact (Nat.add_le_add_right (site_upper (f c) a) _).trans (site_after h hc b)
    · subst d
      exact site_gap (f c) a b hl
    · exact ((site_before h hc b a).not_ge hl.le).elim

end LiouvilleProblem.Tensor.Schedule
