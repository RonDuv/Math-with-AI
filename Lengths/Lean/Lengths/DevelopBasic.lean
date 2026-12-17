import Lengths.Frame

/-!
# Reduction to one collar-enlarged cell

All allowed crossings and stops are open conditions. A crossing is allowed above
D, and a stop is allowed below D+1 in every end. In the resulting overlap
the two pullback formulas agree by a single application of collar invariance.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology

namespace Lengths.Hyp
open scoped Curv.Cached

structure DevelopData (R : Fin 3 → Frame) (τ : Fin 3 → V → ℝ) (D : ℝ)
    (r : V → ℝ) : Prop where
  continuous : ∀ i, Continuous (τ i)
  invol : ∀ i, Function.Involutive (R i).act
  reflect : ∀ i x, τ i ((R i).act x) = 2 * D - τ i x
  separated : ∀ i j x, D - 2 < τ i x → D - 2 < τ j x → i = j
  lower : ∀ x, 0 ≤ r x
  descent : ∃ δ : ℝ, 0 < δ ∧ ∀ i x, D + 1 < τ i x → r ((R i).act x) + δ ≤ r x

def CollarInvariant (R : Fin 3 → Frame) (τ : Fin 3 → V → ℝ) (D : ℝ)
    (k : Curv.Field) : Prop :=
  ∀ i x, |τ i x - D| < 1 → Curv.pullback k (R i).act x = k x

/-- One choice of continuation from x into the enlarged central cell. -/
inductive Reduction (R : Fin 3 → Frame) (τ : Fin 3 → V → ℝ) (D : ℝ) : V → Frame → Prop
  | stop (x : V) (h : ∀ i, τ i x < D + 1) : Reduction R τ D x Frame.refl
  | cross (x : V) (i : Fin 3) (F : Frame) (ht : D < τ i x)
      (hr : Reduction R τ D ((R i).act x) F) : Reduction R τ D x (F.comp (R i))

variable {R : Fin 3 → Frame} {τ : Fin 3 → V → ℝ} {D : ℝ} {r : V → ℝ}
  {x : V} {F G : Frame} {k : Curv.Field}

theorem DevelopData.low (hd : DevelopData R τ D r) {i : Fin 3}
    (hlo : D - 2 < τ i x) (hhi : τ i x ≤ D) (j : Fin 3) : τ j x ≤ D := by
  by_contra! h
  have he := hd.separated i j x hlo (by linarith)
  exact h.not_ge (he ▸ hhi)

theorem DevelopData.reflected_low (hd : DevelopData R τ D r) {i : Fin 3}
    (hlo : D ≤ τ i x) (hhi : τ i x < D + 2) (j : Fin 3) : τ j ((R i).act x) ≤ D := by
  apply hd.low (i := i)
  · rw [hd.reflect]
    linarith
  · rw [hd.reflect]
    linarith

/-- At exact height D+1 the next cell is already inside the stopping region.
Only strictly larger heights require the uniform decrease of r. -/
theorem DevelopData.reduce (hd : DevelopData R τ D r) (x : V) :
    ∃ F, Reduction R τ D x F := by
  obtain ⟨δ, hδ, hdrop⟩ := hd.descent
  suffices h : ∀ n : ℕ, ∀ y, r y < n * δ → ∃ F, Reduction R τ D y F by
    obtain ⟨n, hn⟩ := exists_nat_gt (r x / δ)
    exact h n x ((div_lt_iff₀ hδ).mp hn)
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [Nat.cast_zero, zero_mul] at hy
    exact False.elim (hy.not_ge (hd.lower y))
  | succ n ih =>
    intro y hy
    by_cases hstop : ∀ i, τ i y < D + 1
    · exact ⟨_, .stop y hstop⟩
    push Not at hstop
    obtain ⟨i, hi⟩ := hstop
    have ht : D < τ i y := by linarith
    obtain ⟨F, hF⟩ : ∃ F, Reduction R τ D ((R i).act y) F := by
      rcases hi.eq_or_lt with he | he
      · refine ⟨_, .stop _ (fun j => ?_)⟩
        have hj := hd.reflected_low ht.le (by linarith) j
        linarith
      · apply ih
        rw [Nat.cast_succ] at hy
        linarith [hdrop i y he]
    exact ⟨_, .cross y i F ht hF⟩

theorem Reduction.target (h : Reduction R τ D x F) (i : Fin 3) :
    τ i (F.act x) < D + 1 := by
  induction h with
  | stop x h => exact h i
  | cross x j F _ _ ih => rw [Frame.comp_act]; exact ih

theorem Reduction.nearby (h : Reduction R τ D x F) (hd : DevelopData R τ D r) :
    ∀ᶠ y in 𝓝 x, Reduction R τ D y F := by
  induction h with
  | stop x h =>
    have hs : ∀ᶠ y in 𝓝 x, ∀ i, τ i y < D + 1 := by
      apply eventually_all.mpr
      intro i
      exact ((hd.continuous i).tendsto x).eventually (eventually_lt_nhds (h i))
    filter_upwards [hs] with y hy
    exact .stop y hy
  | cross x i F ht _ ih =>
    filter_upwards [((hd.continuous i).tendsto x).eventually (eventually_gt_nhds ht),
      ((R i).diff x).continuousAt.tendsto.eventually ih] with y hy hF
    exact .cross y i F hy hF

theorem Reduction.forced_stop (h : Reduction R τ D x F) (hx : ∀ i, τ i x ≤ D) :
    F = Frame.refl := by
  cases h with
  | stop => rfl
  | cross _ i _ ht => exact False.elim (ht.not_ge (hx i))

theorem pullback_id (k : Curv.Field) : Curv.pullback k id = k := by
  ext x u v
  rw [Curv.pullback_apply, fderiv_id]
  rfl

theorem pullback_eq_at {g k : Curv.Field} {f : V → V} (e : g (f x) = k (f x)) :
    Curv.pullback g f x = Curv.pullback k f x := by
  unfold Curv.pullback
  rw [e]

theorem Reduction.in_source (h : Reduction R τ D x F) (hd : DevelopData R τ D r)
    (hc : CollarInvariant R τ D k) (hx : ∀ i, τ i x < D + 1) :
    Curv.pullback k F.act x = k x := by
  cases h with
  | stop => rw [Frame.refl_act, pullback_id]
  | cross x i F ht hr =>
    have he : F = Frame.refl :=
      hr.forced_stop (hd.reflected_low ht.le (by linarith [hx i]))
    rw [he, Frame.comp_act, Frame.refl_act, Function.id_comp]
    exact hc i x (abs_lt.mpr (by constructor <;> linarith [hx i]))

theorem Reduction.agree (h : Reduction R τ D x F) (h' : Reduction R τ D x G)
    (hd : DevelopData R τ D r) (hc : CollarInvariant R τ D k) :
    Curv.pullback k F.act x = Curv.pullback k G.act x := by
  induction h generalizing G with
  | stop x hx =>
    rw [Frame.refl_act, pullback_id]
    exact (h'.in_source hd hc hx).symm
  | cross x i F ht hr ih =>
    cases h' with
    | stop _ hx =>
      rw [Frame.refl_act, pullback_id]
      exact (Reduction.cross x i F ht hr).in_source hd hc hx
    | cross _ j G ht' hr' =>
      have he := hd.separated i j x (by linarith) (by linarith)
      subst j
      rw [Frame.comp_act, Frame.comp_act, Curv.pullback_comp k F.diff (R i).diff,
        Curv.pullback_comp k G.diff (R i).diff]
      exact pullback_eq_at (ih hr')

end Lengths.Hyp
