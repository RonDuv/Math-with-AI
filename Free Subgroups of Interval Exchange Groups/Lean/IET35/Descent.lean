import IET35.Length
import IET35.Means

/-!
A uniform one-step estimate gives a contradiction after finitely many
dyadic blocks. The termination argument uses no limiting theorem.
-/
set_option autoImplicit false
namespace IET35

def Improves (μ : Mean) (ρ : Action) (t : ℕ) : Prop :=
  ∀ u : Word, u ≠ 1 → wl u ≤ 2 ^ (t ^ 4) →
    ∃ v : Word, v ≠ 1 ∧ wl v ≤ 2 ^ ((t + 1) ^ 4) ∧
      μ (mov ρ v) + 1 / (200 * (t : ℝ)) ≤ μ (mov ρ u)

variable {μ : Mean} {ρ : Action}

/-- Between scales t and 2t all increments are at least 1/(400t). -/
theorem scale_block {t : ℕ} (ht : 0 < t)
    (step : ∀ s : ℕ, t ≤ s → Improves μ ρ s)
    (u : Word) (hu : u ≠ 1) (hw : wl u ≤ 2 ^ (t ^ 4)) :
    ∃ v : Word, v ≠ 1 ∧ wl v ≤ 2 ^ ((2*t) ^ 4) ∧
      μ (mov ρ v) + 1 / 400 ≤ μ (mov ρ u) := by
  have p : (0 : ℝ) < t := by exact_mod_cast ht
  have iter (k : ℕ) (hk : k ≤ t) :
      ∃ v : Word, v ≠ 1 ∧ wl v ≤ 2 ^ ((t+k) ^ 4) ∧
        μ (mov ρ v) + k * (1 / (400 * (t : ℝ))) ≤ μ (mov ρ u) := by
    induction k with
    | zero => exact ⟨u, hu, hw, by simp⟩
    | succ k ih =>
      obtain ⟨v, hv, len, he⟩ := ih (by omega)
      obtain ⟨w, hw', len', he'⟩ := step (t+k) (by omega) v hv len
      refine ⟨w, hw', len', ?_⟩
      have ha : (1 : ℝ) / (400 * t) ≤ 1 / (200 * ((t+k : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hb : (k : ℝ) ≤ t := by exact_mod_cast (show k ≤ t by omega)
        push_cast
        linarith
      rw [Nat.cast_succ]
      linarith
  obtain ⟨v, hv, len, he⟩ := iter t le_rfl
  rw [← two_mul] at len
  have e : (t : ℝ) * (1 / (400 * t)) = 1 / 400 := by field_simp
  exact ⟨v, hv, len, e ▸ he⟩

theorem impossible_descent (hb : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → Improves μ ρ t) :
    False := by
  obtain ⟨t₀, step⟩ := hb
  have lb (n : ℕ) : ∀ t : ℕ, t₀ < t →
      ∀ u : Word, u ≠ 1 → wl u ≤ 2^(t^4) → n / (400 : ℝ) ≤ μ (mov ρ u) := by
    induction n with
    | zero =>
      intro t ht u _ _
      simpa using μ.nonneg (mov ρ u)
    | succ n ih =>
      intro t ht u hu hw
      obtain ⟨v, hv, len, he⟩ :=
        scale_block (μ := μ) (ρ := ρ) (t := t) (by omega)
          (fun s hs => step s (by omega)) u hu hw
      have h := ih (2*t) (by omega) v hv len
      rw [Nat.cast_succ]
      linarith
  have h := lb 401 (t₀+1) (by omega) (FreeGroup.of false)
    (FreeGroup.of_ne_one _) (by rw [wl_of]; exact Nat.one_le_two_pow)
  have hle := μ.mono (Set.subset_univ (mov ρ (FreeGroup.of false)))
  rw [μ.univ] at hle
  norm_num at h
  linarith

end IET35
