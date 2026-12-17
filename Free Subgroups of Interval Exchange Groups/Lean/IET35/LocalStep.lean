import IET35.LocalReturn
import IET35.TreeMass
import IET35.Free

/-! One localization step. Outside the support of u a return under v
forces a fixed point of the new commutator. Inside the chosen set E we
track the exceptional sets themselves to avoid repeatedly doubling errors. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Localization

variable {μ : Mean} {ρ : Action} {u v h : Word} {E : Set Point}
  {n t : ℕ} {x y : Point}

def outside (ρ : Action) (u v : Word) : Set Point := mov ρ v \ mov ρ u

theorem pow_fixed (hv : ρ v x = x) (b : ℕ) : ρ (v^b) x = x := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, map_mul, Equiv.Perm.mul_apply, hv, ih]

theorem comm_left_fixed (hx : ρ u x = x) (hy : ρ u y = y) (hv : ρ v y = x) :
    ρ (Tree.comm u v) x = x := by
  simp only [Tree.comm, map_mul, map_inv, Equiv.Perm.mul_apply]
  change ρ u (ρ v ((ρ u).symm ((ρ v).symm x))) = x
  rw [(ρ v).symm_apply_eq.mpr hv.symm, (ρ u).symm_apply_eq.mpr hy.symm, hv, hx]

theorem comm_right_fixed (hx : ρ v x = x) (hy : ρ v y = y) (hu : ρ u y = x) :
    ρ (Tree.comm u v) x = x := by
  simp only [Tree.comm, map_mul, map_inv, Equiv.Perm.mul_apply]
  change ρ u (ρ v ((ρ u).symm ((ρ v).symm x))) = x
  rw [(ρ v).symm_apply_eq.mpr hx.symm, (ρ u).symm_apply_eq.mpr hu.symm, hy, hu]

theorem outside_subset (ρ : Action) (u v : Word) (b : ℕ) :
    outside ρ u (Tree.comm u (v^b)) ⊆
      outside ρ u v \ (outside ρ u v ∩ ρ (v^b) '' outside ρ u v) := by
  rintro x ⟨hm, hu⟩
  have hx : ρ u x = x := not_ne_iff.mp hu
  refine ⟨⟨?_, hu⟩, ?_⟩
  · intro hv
    exact hm (comm_left_fixed hx hx (pow_fixed hv b))
  · rintro ⟨_, y, hy, he⟩
    have hy' : ρ u y = y := not_ne_iff.mp hy.2
    exact hm (comm_left_fixed hx hy' he)

theorem outside_drop (hi : Invariant μ ρ) (ht : 0 < t)
    (hL : 1 / (400 * (t : ℝ)) < μ (outside ρ u v)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 800*t ∧
      μ (outside ρ u (Tree.comm u (v^b))) ≤
        μ (outside ρ u v) - μ (outside ρ u v)^2 / 10 := by
  obtain ⟨b, hb, hbt, hR⟩ := return_time hi v _ ht hL
  refine ⟨b, hb, hbt, (μ.mono (outside_subset ρ u v b)).trans ?_⟩
  rw [μ.diff Set.inter_subset_left]
  exact sub_le_sub_left hR _

def defect (ρ : Action) (E : Set Point) (u h : Word) :=
  (E ∩ mov ρ h) ∪ (E \ ρ u '' E)

def trail (ρ : Action) (u : Word) (B : Set Point) : ℕ → Set Point
  | 0 => B
  | n+1 => B ∪ ρ u '' trail ρ u B n

def safe (ρ : Action) (E : Set Point) (u h : Word) (n : ℕ) (v : Word) : Prop :=
  ∀ x ∈ E, x ∉ trail ρ u (defect ρ E u h) n → ρ v x = x

theorem trail_inc (ρ : Action) (u : Word) (B : Set Point) (n : ℕ) :
    trail ρ u B n ⊆ trail ρ u B (n+1) := by
  induction n with
  | zero => exact Set.subset_union_left
  | succ n ih => exact Set.union_subset_union_right _ (Set.image_mono ih)

theorem safe_init (ρ : Action) (E : Set Point) (u h : Word) : safe ρ E u h 0 h := by
  intro x hx hx'
  by_contra hne
  exact hx' (Or.inl ⟨hx, hne⟩)

theorem safe_inc (hs : safe ρ E u h n v) : safe ρ E u h (n+1) v :=
  fun x hx hx' => hs x hx (fun e => hx' (trail_inc _ _ _ _ e))

theorem safe_comm (hs : safe ρ E u h n v) (b : ℕ) :
    safe ρ E u h (n+1) (Tree.comm u (v^b)) := by
  intro x hx hx'
  have hxv := (safe_inc hs) x hx hx'
  have hm : x ∈ ρ u '' E := by
    by_contra hn
    exact hx' (Or.inl (Or.inr ⟨hx, hn⟩))
  obtain ⟨y, hy, he⟩ := hm
  have hyv := hs y hy (fun e => hx' (Or.inr ⟨y, e, he⟩))
  exact comm_right_fixed (pow_fixed hxv b) (pow_fixed hyv b) he

theorem trail_bound (hi : Invariant μ ρ) (u : Word) (B : Set Point) (n : ℕ) :
    μ (trail ρ u B n) ≤ ((n : ℝ)+1)*μ B := by
  induction n with
  | zero => simp [trail]
  | succ n ih =>
    rw [trail, Nat.cast_succ]
    refine (μ.union_le ..).trans ?_
    rw [hi.image]
    linarith

theorem defect_bound (hi : Invariant μ ρ) (E : Set Point) (u h : Word) :
    μ (defect ρ E u h) ≤ μ (E ∩ mov ρ h) + μ (E \ (ρ u ⁻¹' E)) := by
  refine (μ.union_le ..).trans ?_
  rw [μ.diff_swap (hi.image u E).symm, ← hi u (ρ u '' E \ E), Set.preimage_sdiff,
    Equiv.preimage_image]

theorem safe_bound (hi : Invariant μ ρ) (hs : safe ρ E u h n v) :
    μ (E ∩ mov ρ v) ≤ ((n : ℝ)+1) * (μ (E ∩ mov ρ h) + μ (E \ (ρ u ⁻¹' E))) := by
  have hm : E ∩ mov ρ v ⊆ trail ρ u (defect ρ E u h) n := by
    rintro x ⟨hx, hx'⟩
    by_contra hn
    exact hx' (hs x hx hn)
  exact (μ.mono hm).trans ((trail_bound hi _ _ _).trans
    (mul_le_mul_of_nonneg_left (defect_bound hi ..) (by positivity)))

end IET35.Localization
