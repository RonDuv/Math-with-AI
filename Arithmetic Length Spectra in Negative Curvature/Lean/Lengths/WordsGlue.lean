import Lengths.WordsAffine

/-!
# Seam-compatible local arcs define a global periodic line

The floor function chooses only a representative. At every seam the assembled
curve agrees on a full neighborhood with a single shifted chart formula.
-/
set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Lengths.Words

variable {X : Type} {c : ℝ}

/-- Integer-valued cell number for a real time. -/
def index (c t : ℝ) : ℤ := ⌊t / c + 1 / 2⌋

theorem index_iff (hc : 0 < c) {n : ℤ} {t : ℝ} :
    index c t = n ↔ t - n * c ∈ Set.Ico (-c / 2) (c / 2) := by
  unfold index
  rw [Int.floor_eq_iff, Set.mem_Ico]
  have h₁ := le_div_iff₀ (a := (n : ℝ) - 1 / 2) (b := t) hc
  have h₂ := div_lt_iff₀ (a := (n : ℝ) + 1 / 2) (b := t) hc
  constructor
  · intro h
    have hlo := h₁.mp (by linarith [h.1])
    have hhi := h₂.mp (by linarith [h.2])
    constructor <;> linarith
  · intro h
    have hlo := h₁.mpr (by linarith [h.1])
    have hhi := h₂.mpr (by linarith [h.2])
    constructor <;> linarith

def glue (c : ℝ) (F : ℤ → ℝ → X) (t : ℝ) : X :=
  F (index c t) (t - (index c t : ℝ) * c)

theorem glue_eq (F : ℤ → ℝ → X) (hc : 0 < c) {n : ℤ} {t : ℝ}
    (ht : t - n * c ∈ Set.Ico (-c / 2) (c / 2)) :
    glue c F t = F n (t - n * c) := by
  rw [glue, (index_iff hc).mpr ht]

/-- The pieces on adjacent cells agree as germs on both sides of their seam. -/
def Matches (c : ℝ) (F : ℤ → ℝ → X) : Prop :=
  ∀ n, ∀ᶠ s in 𝓝 (-c / 2), F n (s + c) = F (n + 1) s

theorem glue_germ {F : ℤ → ℝ → X} (hc : 0 < c) (h : Matches c F) (t : ℝ) :
    ∃ n : ℤ, t - n * c ∈ Set.Ico (-c / 2) (c / 2) ∧
      glue c F =ᶠ[𝓝 t] (fun x => F n (x - n * c)) := by
  let n := index c t
  have ht : t - n * c ∈ Set.Ico (-c / 2) (c / 2) := (index_iff hc).mp rfl
  refine ⟨n, ht, ?_⟩
  have hs : Tendsto (fun x : ℝ => x - n * c) (𝓝 t) (𝓝 (t - n * c)) :=
    (continuous_id.sub continuous_const).continuousAt
  rcases ht.1.eq_or_lt with he | hlo
  · have hlow : -c / 2 - c < t - n * c := by linarith
    have heq := h (n - 1)
    rw [sub_add_cancel, he] at heq
    filter_upwards [hs.eventually (eventually_gt_nhds hlow),
      hs.eventually (eventually_lt_nhds ht.2), hs.eventually heq] with x hx hy hz
    change -c / 2 - c < x - n * c at hx
    change x - n * c < c / 2 at hy
    rcases le_or_gt (-c / 2) (x - n * c) with hleft | hleft
    · exact glue_eq F hc ⟨hleft, hy⟩
    · have hshift : x - ((n - 1 : ℤ) : ℝ) * c = x - n * c + c := by push_cast; ring
      have hprev : x - ((n - 1 : ℤ) : ℝ) * c ∈ Set.Ico (-c / 2) (c / 2) := by
        rw [hshift]
        constructor <;> linarith
      rw [glue_eq F hc hprev, hshift]
      exact hz
  · filter_upwards [hs.eventually (eventually_gt_nhds hlo),
      hs.eventually (eventually_lt_nhds ht.2)] with x hx hy
    exact glue_eq F hc ⟨hx.le, hy⟩

theorem glue_period {F : ℤ → ℝ → X} {g : X → X} {m : ℕ} (hc : 0 < c)
    (h : ∀ n s, F (n + (m : ℤ)) s = g (F n s)) (t : ℝ) :
    g (glue c F t) = glue c F (t + m * c) := by
  let n := index c t
  have ht : t - n * c ∈ Set.Ico (-c / 2) (c / 2) := (index_iff hc).mp rfl
  have he : t + (m : ℝ) * c - ((n + m : ℤ) : ℝ) * c = t - n * c := by
    push_cast
    ring
  have ht' : t + (m : ℝ) * c - ((n + m : ℤ) : ℝ) * c ∈
      Set.Ico (-c / 2) (c / 2) := by rwa [he]
  rw [glue_eq F hc ht, glue_eq F hc ht', he, h]

variable [MetricSpace X] {f : Letter → Iso X}

theorem cell_word (hv : ∀ i, f i * f i = 1) (a : ℤ → Letter) (n : ℤ) :
    ∃ w : Word, cell f a n = eval f w := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w ++ [a k], by rw [cell_succ, hw, eval_append]; simp⟩
  | pred k _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ [a (k - 1)], ?_⟩
    have he := cell_succ f a (k - 1)
    rw [sub_add_cancel] at he
    rw [eval_append, eval_cons, eval_nil, mul_one, ← hw, he, mul_assoc, hv, mul_one]

/-- P i j u v s is the point in the base cell at central time s, for an i to j
passage with incoming and outgoing Y parameters u and v. -/
abbrev Passages (X : Type) := Letter → Letter → ℝ → ℝ → ℝ → X

def Compatible (f : Letter → Iso X) (P : Passages X) (D : Transfer) (lam B c : ℝ) : Prop :=
  ∀ i j k : Letter, i ≠ j → j ≠ k → ∀ u v u' v' : ℝ,
    |u| ≤ B → |v| ≤ B → |u'| ≤ B → |v'| ≤ B → D.Join lam i j k u v u' v' →
    ∀ᶠ s in 𝓝 (-c / 2), P i j u v (s + c) = f j (P j k u' v' s)

/-- Every point of the curve has a neighborhood described by one translated
passage with a real time shift. This is a local hypothesis on the curve. -/
def Follows (f : Letter → Iso X) (P : Passages X) (B c : ℝ) (α : ℝ → X) : Prop :=
  ∀ t : ℝ, ∃ (w : Word) (i j : Letter) (u v r : ℝ),
    i ≠ j ∧ |u| ≤ B ∧ |v| ≤ B ∧ t - r ∈ Set.Ico (-c / 2) (c / 2) ∧
      α =ᶠ[𝓝 t] (fun x => eval f w (P i j u v (x - r)))

def develop (f : Letter → Iso X) (P : Passages X)
    (a : ℤ → Letter) (u v : ℤ → ℝ) (n : ℤ) (s : ℝ) : X :=
  cell f a n (P (a (n - 1)) (a n) (u n) (v n) s)

variable {P : Passages X} {D : Transfer} {lam B : ℝ} {a : ℤ → Letter} {u v : ℤ → ℝ}

theorem Compatible.matches {m : ℕ} (h : Compatible f P D lam B c)
    (ha : ∀ n, a n ≠ a (n + 1)) (hr : D.Run lam B a m u v) :
    Matches c (develop f P a u v) := by
  intro n
  have ha' := ha (n - 1)
  rw [sub_add_cancel] at ha'
  filter_upwards [h _ _ _ ha' (ha n) _ _ _ _ (hr.u_bound n) (hr.v_bound n)
    (hr.u_bound (n + 1)) (hr.v_bound (n + 1)) (hr.join n)] with s hs
  rw [develop, develop, add_sub_cancel_right, hs, cell_succ, IsometryEquiv.mul_apply]

theorem Compatible.follows {m : ℕ} (h : Compatible f P D lam B c) (hc : 0 < c)
    (hv : ∀ i, f i * f i = 1) (ha : ∀ n, a n ≠ a (n + 1)) (hr : D.Run lam B a m u v) :
    Follows f P B c (glue c (develop f P a u v)) := by
  intro t
  obtain ⟨n, hnt, he⟩ := glue_germ hc (h.matches ha hr) t
  obtain ⟨w, hw⟩ := cell_word hv a n
  have ha' := ha (n - 1)
  rw [sub_add_cancel] at ha'
  refine ⟨w, a (n - 1), a n, u n, v n, n * c, ha', hr.u_bound n, hr.v_bound n, hnt, ?_⟩
  rw [← hw]
  exact he

theorem develop_period (f : Letter → Iso X) (P : Passages X) (w : Word) (hw : w ≠ [])
    (hr : D.Run lam B (code w hw) w.length u v) (n : ℤ) (s : ℝ) :
    develop f P (code w hw) u v (n + (w.length : ℤ)) s =
      eval f w (develop f P (code w hw) u v n s) := by
  rw [develop, develop, cell_period, IsometryEquiv.mul_apply, hr.u_period, hr.v_period,
    show n + w.length - 1 = n - 1 + (w.length : ℤ) by omega,
    code_periodic w hw, code_periodic w hw]

/-- Sufficient geometric interface for the entire period hypothesis. -/
theorem periods_of_passages (hv : ∀ i, f i * f i = 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hvalid : D.Valid lam B) (hseam : Compatible f P D lam B c)
    (hmin : ∀ α, Follows f P B c α → Isometry α) : Periods f c := by
  intro w hw hr
  have ha := code_adjacent w ⟨hw, hr⟩
  obtain ⟨u, v, hrun⟩ := hvalid.run hB (List.length_pos_iff.mpr hw) (code_periodic w hw) ha
  refine ⟨glue c (develop f P (code w hw) u v),
    hmin _ (hseam.follows hc hv ha hrun), ?_⟩
  exact glue_period (g := eval f w) hc (develop_period f P w hw hrun)

theorem refute_of_passages (h₁ : CompleteSpace X) (h₂ : SimplyConnectedSpace X)
    (hP : Pinched X) (hv : ∀ i, f i * f i = 1) (hc : 0 < c) (hB : 0 ≤ B)
    (hvalid : D.Valid lam B) (hseam : Compatible f P D lam B c)
    (hmin : ∀ α, Follows f P B c α → Isometry α) : ¬ Question :=
  refute_of_periods h₁ h₂ hP hv (periods_of_passages hv hc hB hvalid hseam hmin) hc

end Lengths.Words
