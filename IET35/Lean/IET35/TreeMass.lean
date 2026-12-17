import IET35.Means
import IET35.Length

/-! One commutator node. Exit errors add under composition, while movement on
a part is small when either child nearly fixes it and the other rarely exits. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Tree

def comm (f g : Word) : Word := f * g * f⁻¹ * g⁻¹

theorem wl_comm (f g : Word) : wl (comm f g) ≤ 2*wl f + 2*wl g := by
  have h₁ := wl_mul_le f g
  have h₂ := wl_mul_le (f*g) f⁻¹
  have h₃ := wl_mul_le (f*g*f⁻¹) g⁻¹
  rw [wl_inv] at h₂ h₃
  unfold comm
  omega

def out (μ : Mean) (ρ : Action) (E : Set Point) (w : Word) : ℝ :=
  μ (E \ (ρ w ⁻¹' E))

def moved (μ : Mean) (ρ : Action) (E : Set Point) (w : Word) : ℝ :=
  μ (E ∩ mov ρ w)

variable {μ : Mean} {ρ : Action}

theorem out_mul (hi : Invariant μ ρ) (E : Set Point) (f g : Word) :
    out μ ρ E (f*g) ≤ out μ ρ E g + out μ ρ E f := by
  let G := E \ (ρ g ⁻¹' E)
  let F := E \ (ρ f ⁻¹' E)
  have hs : E \ (ρ (f*g) ⁻¹' E) ⊆ G ∪ (ρ g ⁻¹' F) := by
    intro x hx
    by_cases h : ρ g x ∈ E
    · right
      exact ⟨h, fun h' => hx.2 (by simpa only [Set.mem_preimage, map_mul,
        Equiv.Perm.mul_apply] using h')⟩
    · exact Or.inl ⟨hx.1, h⟩
  refine (μ.mono hs).trans ((μ.union_le ..).trans ?_)
  rw [hi]
  exact le_rfl

theorem out_inv (hi : Invariant μ ρ) (E : Set Point) (w : Word) :
    out μ ρ E w⁻¹ = out μ ρ E w := by
  have he : ρ w ⁻¹' (E \ (ρ w⁻¹ ⁻¹' E)) = (ρ w ⁻¹' E) \ E := by
    ext x
    simp [Set.mem_preimage]
  unfold out
  rw [← hi w (E \ (ρ w⁻¹ ⁻¹' E)), he]
  exact μ.diff_swap (hi w E)

theorem moved_inv (μ : Mean) (ρ : Action) (E : Set Point) (w : Word) :
    moved μ ρ E w⁻¹ = moved μ ρ E w := by
  have he : mov ρ w⁻¹ = mov ρ w := by
    ext x
    change ρ w⁻¹ x ≠ x ↔ ρ w x ≠ x
    apply not_congr
    constructor
    · intro h
      have hh := congrArg (ρ w) h
      simpa using hh.symm
    · intro h
      have hh := congrArg (ρ w⁻¹) h
      simpa using hh.symm
  rw [moved, moved, he]

theorem out_comm (hi : Invariant μ ρ) (E : Set Point) (f g : Word) :
    out μ ρ E (comm f g) ≤ 2 * out μ ρ E f + 2 * out μ ρ E g := by
  have h₁ := out_mul hi E f g
  have h₂ := out_mul hi E (f*g) f⁻¹
  have h₃ := out_mul hi E (f*g*f⁻¹) g⁻¹
  rw [out_inv hi] at h₂ h₃
  unfold comm
  linarith

theorem moved_comm_left (hi : Invariant μ ρ) (E : Set Point) (f g : Word) :
    moved μ ρ E (comm f g) ≤ 2 * moved μ ρ E f + out μ ρ E g := by
  let A := E ∩ mov ρ f
  let B := E \ (ρ g⁻¹ ⁻¹' E)
  let C := ρ g⁻¹ ⁻¹' (E ∩ mov ρ f⁻¹)
  have hs : E ∩ mov ρ (comm f g) ⊆ (A ∪ B) ∪ C := by
    rintro x ⟨hx, hm⟩
    by_cases hf : ρ f x = x
    · by_cases hg : ρ g⁻¹ x ∈ E
      · by_cases hf' : ρ f⁻¹ (ρ g⁻¹ x) = ρ g⁻¹ x
        · apply False.elim
          apply hm
          simp only [comm, map_mul, Equiv.Perm.mul_apply, hf']
          simpa using hf
        · exact Or.inr ⟨hg, hf'⟩
      · exact Or.inl (Or.inr ⟨hx, hg⟩)
    · exact Or.inl (Or.inl ⟨hx, hf⟩)
  have hC : μ C = moved μ ρ E f := by
    rw [← moved_inv μ ρ E f]
    exact hi g⁻¹ _
  have hB : μ B = out μ ρ E g := out_inv hi _ _
  have hA : μ A = moved μ ρ E f := rfl
  refine (μ.mono hs).trans ((μ.union_le ..).trans ?_)
  linarith [μ.union_le A B]

theorem moved_comm_right (hi : Invariant μ ρ) (E : Set Point) (f g : Word) :
    moved μ ρ E (comm f g) ≤ 2 * moved μ ρ E g + out μ ρ E f := by
  have he : (comm g f)⁻¹ = comm f g := by simp [comm, mul_assoc]
  rw [← he, moved_inv]
  exact moved_comm_left hi _ _ _

end IET35.Tree
