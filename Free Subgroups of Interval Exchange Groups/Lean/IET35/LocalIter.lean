import IET35.LocalStep

/-! Iterate the localization step. The elementary invariant n·ℓ ≤ 10 avoids
any division by the outside mass, which is allowed to vanish. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Localization

variable {μ : Mean} {ρ : Action} {u v h : Word} {E : Set Point}
  {n t N b : ℕ}

def cap (t N n : ℕ) := (3200*t)^n * (t^12*N)

theorem cap_ge (ht : 0 < t) (N n : ℕ) : N ≤ cap t N n := by
  have ha : 1 ≤ (3200*t)^n := Nat.one_le_pow _ _ (by positivity)
  have hb : 1 ≤ t^12 := Nat.one_le_pow _ _ ht
  simpa [cap] using Nat.mul_le_mul ha (Nat.mul_le_mul_right N hb)

theorem cap_inc (ht : 0 < t) (N n : ℕ) : cap t N n ≤ cap t N (n+1) := by
  unfold cap
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))

theorem cap_comm (ht : 0 < t) (hu : wl u ≤ N) (hv : wl v ≤ cap t N n)
    (hb : b ≤ 800*t) :
    wl (Tree.comm u (v^b)) ≤ cap t N (n+1) := by
  have ha := hu.trans (cap_ge ht N n)
  have hc := (wl_pow_le v b).trans (Nat.mul_le_mul hb hv)
  have hcap : cap t N (n+1) = 3200*t * cap t N n := by
    unfold cap
    rw [pow_succ', Nat.mul_assoc]
  rw [hcap]
  refine (Tree.wl_comm ..).trans ?_
  nlinarith

theorem advance {n x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hprev : n*x ≤ 10) (hdrop : y ≤ x - x^2/10) : (n+1)*y ≤ 10 := by
  have hn' : 0 ≤ n + 1 := by positivity
  rcases le_or_gt ((n+1)*x) 10 with h|h
  · have hy : y ≤ x := by nlinarith
    exact (mul_le_mul_of_nonneg_left hy hn').trans h
  · have h1 := mul_le_mul_of_nonneg_right h.le hx
    have h2 := mul_le_mul_of_nonneg_left hdrop hn'
    nlinarith only [h1, h2, hprev]

theorem iterate (hi : Invariant μ ρ) (ht : 0 < t) (hu : wl u ≤ N)
    (hh : wl h ≤ t^12*N) (hc : ¬ Commute h u) (E : Set Point) (n : ℕ) :
    ∃ v : Word, ¬ Commute v u ∧ wl v ≤ cap t N n ∧ safe ρ E u h n v ∧
      (μ (outside ρ u v) ≤ 1/(400*(t:ℝ)) ∨ (n:ℝ)*μ (outside ρ u v) ≤ 10) := by
  induction n with
  | zero =>
    exact ⟨h, hc, by simpa [cap] using hh, safe_init ρ E u h, Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨v, hv, hl, hs, hm⟩ := ih
    rcases le_or_gt (μ (outside ρ u v)) (1/(400*(t:ℝ))) with hdone|hmore
    · exact ⟨v, hv, hl.trans (cap_inc ht _ _), safe_inc hs, Or.inl hdone⟩
    · obtain ⟨b, hb, hbt, hdrop⟩ := outside_drop hi ht hmore
      have hprev := hm.resolve_left (not_le_of_gt hmore)
      refine ⟨Tree.comm u (v^b), keep_comm hv hb.ne', cap_comm ht hu hl hbt,
        safe_comm hs b, Or.inr ?_⟩
      rw [Nat.cast_succ]
      exact advance (Nat.cast_nonneg _) (μ.nonneg _) hprev hdrop

theorem after_steps (hi : Invariant μ ρ) (ht : 0 < t) (hu : wl u ≤ N)
    (hh : wl h ≤ t^12*N) (hc : ¬ Commute h u) (E : Set Point) :
    ∃ v : Word, v ≠ 1 ∧ wl v ≤ cap t N (4000*t) ∧ safe ρ E u h (4000*t) v ∧
      μ (outside ρ u v) ≤ 1/(400*(t:ℝ)) := by
  obtain ⟨v, hv, hl, hs, hm⟩ := iterate hi ht hu hh hc E (4000*t)
  refine ⟨v, fun he => hv (by simp [he]), hl, hs, ?_⟩
  rcases hm with h|h
  · exact h
  · push_cast at h
    apply (le_div_iff₀ (by positivity : 0 < 400*(t:ℝ))).mpr
    linarith

end IET35.Localization
