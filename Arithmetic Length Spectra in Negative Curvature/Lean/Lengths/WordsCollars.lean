import Lengths.WordsGlue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit saddle ends and the involutive seam

The end coordinates are (τ, X, Y). The geodesic clock t satisfies τ = t + phase X Y.
A midpoint switch reflects τ across T+S and exchanges the two transverse coordinates.
-/
set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Lengths.Words

abbrev Ends (X : Type) := Letter → ℝ → ℝ → ℝ → X

def phase (x y : ℝ) : ℝ := (Real.log (1 + x ^ 2) - Real.log (1 + y ^ 2)) / 2

theorem phase_swap (x y : ℝ) : phase y x = -phase x y := by
  unfold phase
  ring

variable {X : Type}

def clock (E : Ends X) (i : Letter) (t x y : ℝ) : X := E i (t + phase x y) x y

/-- Unit speed in the saddle model. The local metric proof supplies this fact. -/
def radial (E : Ends X) (T : ℝ) (i : Letter) (x y s : ℝ) : X :=
  clock E i (T + s) (x * Real.exp (-s)) (y * Real.exp s)

/-- Central segment and its two continuations into the ends. -/
def joined (E : Ends X) (C : Passages X) (D : Transfer) (L T : ℝ) : Passages X :=
  fun i j u v s =>
    if s < -L then radial E T i (D.input i j v) u (-L - s)
    else if L < s then radial E T j (D.output i j u) v (s - L)
    else C i j u v s

variable {E : Ends X} {C : Passages X} {D : Transfer} {B L T S : ℝ}

def CollarsAgree (E : Ends X) (C : Passages X) (D : Transfer) (B L T : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, |u| ≤ B → |v| ≤ B →
    (∀ᶠ s in 𝓝 (-L), C i j u v s = radial E T i (D.input i j v) u (-L - s)) ∧
    (∀ᶠ s in 𝓝 L, C i j u v s = radial E T j (D.output i j u) v (s - L))

variable [MetricSpace X] {f : Letter → Iso X}

def Reflects (f : Letter → Iso X) (E : Ends X) (H : ℝ) : Prop :=
  ∀ i τ x y, f i (E i τ x y) = E i (2 * H - τ) y x

theorem Reflects.clock_swap {H : ℝ} (h : Reflects f E H) (i : Letter) (t x y : ℝ) :
    f i (clock E i t x y) = clock E i (2 * H - t) y x := by
  rw [clock, h, clock, phase_swap]
  congr 1
  ring

private theorem exp_seam {r r' x y : ℝ} (h : r + r' = 2 * S)
    (hy : y = Real.exp (-2 * S) * x) :
    y * Real.exp r' = x * Real.exp (-r) := by
  rw [hy, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, show -2 * S + r' = -r by linarith]

theorem Reflects.radial_swap (h : Reflects f E (T + S)) {r r' x y x' y' : ℝ}
    (i : Letter) (hr : r + r' = 2 * S)
    (hy : y = Real.exp (-2 * S) * x') (hy' : y' = Real.exp (-2 * S) * x) :
    radial E T i x y r = f i (radial E T i x' y' r') := by
  rw [radial, radial, h.clock_swap, exp_seam hr hy',
    exp_seam (show r' + r = 2 * S by linarith) hy,
    show 2 * (T + S) - (T + r') = T + r by linarith]

/-- Exact compatibility on an open collar around every seam. -/
theorem Reflects.compatible (h : Reflects f E (T + S)) (hL : 0 < L) (hS : 0 < S) :
    Compatible f (joined E C D L T) D (Real.exp (-2 * S)) B (2 * (L + S)) := by
  intro i j k _ _ u v u' v' _ _ _ _ hj
  have h₁ : -2 * (L + S) / 2 < -L := by linarith
  have h₂ : L - 2 * (L + S) < -2 * (L + S) / 2 := by linarith
  change ∀ᶠ s in 𝓝 (-(2 * (L + S)) / 2), _
  rw [neg_mul] at h₁ h₂
  filter_upwards [eventually_lt_nhds h₁, eventually_gt_nhds h₂] with s hs ht
  rw [joined, ite_eq_right (show ¬s + 2 * (L + S) < -L by linarith),
    ite_eq_left (show L < s + 2 * (L + S) by linarith), joined, ite_eq_left hs]
  exact h.radial_swap j (by ring) hj.2 hj.1

omit [MetricSpace X] in
/-- At either internal interface the two formulas coincide on a neighborhood,
so the central formula still describes the germ at the endpoints. -/
theorem CollarsAgree.germ (h : CollarsAgree E C D B L T) {i j : Letter} (hne : i ≠ j)
    {u v t : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) (ht : t ∈ Set.Icc (-L) L) :
    joined E C D L T i j u v =ᶠ[𝓝 t] C i j u v := by
  have hl : ∀ᶠ s in 𝓝 t, s < -L →
      C i j u v s = radial E T i (D.input i j v) u (-L - s) := by
    rcases ht.1.eq_or_lt with he | he
    · rw [← he]
      filter_upwards [(h i j hne u v hu hv).1] with s hs _
      exact hs
    · filter_upwards [eventually_gt_nhds he] with s hs hs'
      exact False.elim (hs.not_ge hs'.le)
  have hr : ∀ᶠ s in 𝓝 t, L < s →
      C i j u v s = radial E T j (D.output i j u) v (s - L) := by
    rcases ht.2.eq_or_lt with he | he
    · rw [he]
      filter_upwards [(h i j hne u v hu hv).2] with s hs _
      exact hs
    · filter_upwards [eventually_lt_nhds he] with s hs hs'
      exact False.elim (hs.not_ge hs'.le)
  filter_upwards [hl, hr] with s hsl hsr
  rw [joined]
  split
  · exact (hsl ‹_›).symm
  split
  · exact (hsr ‹_›).symm
  · rfl

/-- An abstract local geodesic equation together with its global minimization
theorem. The final geometric proof has to construct this data in the given metric. -/
structure LineCriterion (f : Letter → Iso X) where
  good : (ℝ → X) → ℝ → Prop
  congr : ∀ {α β : ℝ → X} {t : ℝ}, α =ᶠ[𝓝 t] β → good β t → good α t
  shift : ∀ {α : ℝ → X} (t r : ℝ), good α (t - r) → good (fun s => α (s - r)) t
  flip : ∀ {α : ℝ → X} (t r : ℝ), good α (r - t) → good (fun s => α (r - s)) t
  act : ∀ (i : Letter) {α : ℝ → X} {t : ℝ}, good α t → good (fun s => f i (α s)) t
  minimizes : ∀ α : ℝ → X, (∀ t : ℝ, good α t) → Isometry α

namespace LineCriterion

variable (G : LineCriterion f)

theorem act_word (w : Word) {α : ℝ → X} {t : ℝ} (h : G.good α t) :
    G.good (fun s => eval f w (α s)) t := by
  induction w with
  | nil => exact h
  | cons i w ih => exact G.act i ih

/-- Local checks in the original cell only. No arbitrary word occurs here. -/
def GoodArcs (E : Ends X) (C : Passages X) (D : Transfer) (B L T S : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, |u| ≤ B → |v| ≤ B →
    (∀ s ∈ Set.Icc (-L) L, G.good (C i j u v) s) ∧
    ∀ s ∈ Set.Icc 0 S, G.good (radial E T i (D.input i j v) u) s ∧
      G.good (radial E T j (D.output i j u) v) s

theorem good_joined (hL : 0 < L) (hc : CollarsAgree E C D B L T)
    (hg : G.GoodArcs E C D B L T S) {i j : Letter} (hne : i ≠ j)
    {u v t : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B)
    (ht : t ∈ Set.Ico (-(2 * (L + S)) / 2) (2 * (L + S) / 2)) :
    G.good (joined E C D L T i j u v) t := by
  obtain ⟨hmid, hend⟩ := hg i j hne u v hu hv
  rcases lt_or_ge t (-L) with hleft | hleft
  · have hr : -L - t ∈ Set.Icc 0 S := by constructor <;> linarith [ht.1]
    apply G.congr _ (G.flip t (-L) (hend _ hr).1)
    filter_upwards [eventually_lt_nhds hleft] with s hs
    rw [joined, ite_eq_left hs]
  rcases lt_or_ge L t with hright | hright
  · have hr : t - L ∈ Set.Icc 0 S := by constructor <;> linarith [ht.2]
    apply G.congr _ (G.shift t L (hend _ hr).2)
    filter_upwards [eventually_gt_nhds hright] with s hs
    rw [joined, ite_eq_right (show ¬s < -L by linarith), ite_eq_left hs]
  · exact G.congr (hc.germ hne hu hv ⟨hleft, hright⟩) (hmid t ⟨hleft, hright⟩)

theorem follows_minimizes (hL : 0 < L) (hc : CollarsAgree E C D B L T)
    (hg : G.GoodArcs E C D B L T S) (α : ℝ → X)
    (hα : Follows f (joined E C D L T) B (2 * (L + S)) α) :
    Isometry α := by
  apply G.minimizes
  intro t
  obtain ⟨w, i, j, u, v, r, hne, hu, hv, ht, he⟩ := hα t
  exact G.congr he (G.act_word w (G.shift t r (G.good_joined hL hc hg hne hu hv ht)))

theorem periods_of_arcs (hv : ∀ i, f i * f i = 1)
    (hL : 0 < L) (hS : 0 < S) (hB : 0 ≤ B)
    (hr : Reflects f E (T + S)) (hvalid : D.Valid (Real.exp (-2 * S)) B)
    (hc : CollarsAgree E C D B L T) (hg : G.GoodArcs E C D B L T S) :
    Periods f (2 * (L + S)) :=
  periods_of_passages hv (by linarith) hB hvalid (hr.compatible hL hS)
    (G.follows_minimizes hL hc hg)

theorem refute_of_arcs (h₁ : CompleteSpace X) (h₂ : SimplyConnectedSpace X) (hP : Pinched X)
    (hv : ∀ i, f i * f i = 1) (hL : 0 < L) (hS : 0 < S) (hB : 0 ≤ B)
    (hr : Reflects f E (T + S)) (hvalid : D.Valid (Real.exp (-2 * S)) B)
    (hc : CollarsAgree E C D B L T) (hg : G.GoodArcs E C D B L T S) : ¬ Question :=
  refute_of_periods h₁ h₂ hP hv (G.periods_of_arcs hv hL hS hB hr hvalid hc hg)
    (by linarith)

end LineCriterion
end Lengths.Words
