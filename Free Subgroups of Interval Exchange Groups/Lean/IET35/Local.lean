import IET35.LocalIter
import IET35.EntropyBound

/-! Harmonic support improvement from one almost invariant set of sufficient
mass on which a bounded-length word has very small movement. -/

set_option autoImplicit false
noncomputable section
namespace IET35

namespace Localization
variable {μ : Mean} {ρ : Action} {u v h : Word} {E : Set Point} {t N : ℕ}

theorem spare (t : ℕ) : t^4 + t^2 ≤ (t+1)^4 := by
  have h : (t+1)^4 = t^4 + 4*t^3 + 6*t^2 + 4*t + 1 := by ring
  omega

theorem cap_final (ht : 20000^2 ≤ t) (hN : N = 2^((t+1)^4 - t^2)) :
    cap t N (4000*t) ≤ 2^((t+1)^4) := by
  let b := t / 20000
  have hb : t ≤ 2^(2*b) := Entropy.le_pow_of_square (by decide) ht
  have hd : 20000*b ≤ t := Nat.mul_div_le _ _
  have ht' : 3200*t ≤ t^2 := by nlinarith
  have h : (3200*t)^(4000*t)*t^12 ≤ 2^(t^2) := by
    calc
      _ ≤ (t^2)^(4000*t)*t^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' _)
      _ = t^(8000*t+12) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        omega
      _ ≤ (2^(2*b))^(8000*t+12) := Nat.pow_le_pow_left hb _
      _ = 2^(2*b*(8000*t+12)) := (Nat.pow_mul ..).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h1 : 2*(8000*t+12) ≤ 20000*t := by omega
        calc
          _ = b*(2*(8000*t+12)) := by ring
          _ ≤ b*(20000*t) := Nat.mul_le_mul_left _ h1
          _ = 20000*b*t := by ring
          _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hd
  rw [cap, ← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right N h).trans_eq ?_
  rw [hN, ← Nat.pow_add, Nat.add_sub_of_le ((Nat.le_add_left ..).trans (spare t))]

theorem leakage (ht : 20000^2 ≤ t) :
    (((4000*t : ℕ) : ℝ)+1) * (1/(t:ℝ)^8 + 1/(t:ℝ)^4) ≤ 1/(400*(t:ℝ)) := by
  have ht' : (20000 : ℝ)^2 ≤ (t:ℝ) := by exact_mod_cast ht
  have h1 : 1 ≤ (t:ℝ) := by linarith
  have hp : 0 < (t:ℝ) := by linarith
  have hpow : (t:ℝ)^4 ≤ (t:ℝ)^8 := pow_le_pow_right₀ h1 (by decide)
  have hsmall := one_div_le_one_div_of_le (by positivity : 0 < (t:ℝ)^4) hpow
  push_cast
  calc
    _ ≤ (4000*(t:ℝ)+1) * (2/(t:ℝ)^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (add_le_add_left hsmall _).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hq : 3200800 ≤ (t:ℝ)^2 := by nlinarith
      have hr := mul_le_mul_of_nonneg_right hq (sq_nonneg (t:ℝ))
      nlinarith only [hr, h1]

theorem gain (ht : 0 < t) (hE : E ⊆ mov ρ u)
    (hm : 1/(100*(t:ℝ)) ≤ μ E)
    (h₁ : μ (E ∩ mov ρ v) ≤ 1/(400*(t:ℝ)))
    (h₂ : μ (outside ρ u v) ≤ 1/(400*(t:ℝ))) :
    μ (mov ρ v) + 1/(200*(t:ℝ)) ≤ μ (mov ρ u) := by
  have hsub : mov ρ v ⊆ (mov ρ u \ E) ∪ (E ∩ mov ρ v) ∪ outside ρ u v := by
    intro x hx
    by_cases hu : x ∈ mov ρ u
    · by_cases he : x ∈ E
      · exact Or.inl (Or.inr ⟨he, hx⟩)
      · exact Or.inl (Or.inl ⟨hu, he⟩)
    · exact Or.inr ⟨hx, hu⟩
  have ha := (μ.mono hsub).trans (μ.union_le ..)
  have hb := μ.union_le (mov ρ u \ E) (E ∩ mov ρ v)
  rw [μ.diff hE] at hb
  have h100 : 1/(100*(t:ℝ)) = 4*(1/(400*(t:ℝ))) := by field_simp; ring
  have h200 : 1/(200*(t:ℝ)) = 2*(1/(400*(t:ℝ))) := by field_simp; ring
  linarith

end Localization
open Localization

theorem localize {ρ : Action} {μ : Mean} (hi : Invariant μ ρ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ N : ℕ, N = 2^((t+1)^4 - t^2) →
    ∀ u h : Word, ¬ Commute h u →
      wl u ≤ 2^(t^4) → wl h ≤ t^12*N →
    ∀ E : Set Point, E ⊆ mov ρ u →
      1/(100*(t:ℝ)) ≤ μ E →
      μ (E \ (ρ u ⁻¹' E)) ≤ 1/(t:ℝ)^4 →
      μ (E ∩ mov ρ h) ≤ 1/(t:ℝ)^8 →
    ∃ v : Word, v ≠ 1 ∧ wl v ≤ 2^((t+1)^4) ∧
      μ (mov ρ v) + 1/(200*(t:ℝ)) ≤ μ (mov ρ u) := by
  refine ⟨20000^2, ?_⟩
  intro t ht N hN u h hc hu hh E hE hm ha hb
  have ht' : 0 < t := by omega
  have hu' : wl u ≤ N := by
    refine hu.trans ?_
    rw [hN]
    exact Nat.pow_le_pow_right (by decide) (by have := spare t; omega)
  obtain ⟨v, hv, hl, hs, ho⟩ := after_steps hi ht' hu' hh hc E
  refine ⟨v, hv, hl.trans (cap_final ht hN), gain ht' hE hm ?_ ho⟩
  exact (safe_bound hi hs).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hb ha) (by positivity)).trans (leakage ht))

end IET35
