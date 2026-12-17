import Sanity
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation lengths and cyclic reduction for three involutions

The even subgroup avoids all torsion represented by single letters. No presentation,
properness, curvature comparison, or action on a tree is used in this reduction.
-/
set_option autoImplicit false

noncomputable section

namespace Lengths.Words

abbrev Letter := Fin 3
abbrev Word := List Letter

variable {X : Type} [MetricSpace X]

def eval (f : Letter → Iso X) : Word → Iso X
  | [] => 1
  | i :: w => f i * eval f w

variable {f : Letter → Iso X} {c : ℝ}

@[simp] theorem eval_nil : eval f [] = 1 := rfl
@[simp] theorem eval_cons (i : Letter) (w : Word) : eval f (i :: w) = f i * eval f w := rfl

theorem eval_append (u v : Word) : eval f (u ++ v) = eval f u * eval f v := by
  induction u with
  | nil => simp
  | cons i w ih => simp only [List.cons_append, eval_cons, ih, mul_assoc]

theorem eval_reverse (hv : ∀ i, f i * f i = 1) (w : Word) :
    eval f w.reverse = (eval f w)⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.reverse_cons, eval_append, ih]
    simp [inv_eq_of_mul_eq_one_right (hv i)]

/-- The subgroup consisting of evaluations of even lists. -/
def group (f : Letter → Iso X) (hv : ∀ i, f i * f i = 1) : Subgroup (Iso X) where
  carrier := {g | ∃ w : Word, w.length % 2 = 0 ∧ eval f w = g}
  one_mem' := ⟨[], rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv', rfl⟩
    exact ⟨u ++ v, by rw [List.length_append]; omega, eval_append u v⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.reverse, by rwa [List.length_reverse], eval_reverse hv w⟩

/-- A word without adjacent repetitions, including across the join. -/
def Cyclic (w : Word) : Prop := w ≠ [] ∧ (w ++ w).IsChain (· ≠ ·)

/-- A nonempty cyclically reduced word has a line translated by its prescribed period.
This formulation does not assume the infimum of displacement is attained. -/
def Periods (f : Letter → Iso X) (c : ℝ) : Prop :=
  ∀ w : Word, w ≠ [] → (w ++ w).IsChain (· ≠ ·) →
    ∃ α : ℝ → X, Isometry α ∧ ∀ t : ℝ, eval f w (α t) = α (t + (w.length : ℝ) * c)

theorem translation_le_dist (g : Iso X) (x : X) : translation g ≤ dist x (g x) := by
  unfold translation
  refine ciInf_le ⟨0, ?_⟩ x
  rintro _ ⟨z, rfl⟩
  exact dist_nonneg

theorem translation_conj [Nonempty X] (g h : Iso X) :
    translation (h * g * h⁻¹) = translation g := by
  apply le_antisymm
  · apply le_ciInf
    intro x
    have hle := translation_le_dist (h * g * h⁻¹) (h x)
    rwa [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
      h.dist_eq] at hle
  · apply le_ciInf
    intro x
    have hle := translation_le_dist g (h⁻¹ x)
    rw [← h.dist_eq (h⁻¹ x) (g (h⁻¹ x)), IsometryEquiv.apply_inv_self] at hle
    exact hle

theorem iter_line {g : Iso X} {α : ℝ → X} {L : ℝ}
    (h : ∀ t : ℝ, g (α t) = α (t + L)) (n : ℕ) (t : ℝ) :
    (g ^ n) (α t) = α (t + (n : ℝ) * L) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ', IsometryEquiv.mul_apply, ih, h, Nat.cast_succ, add_mul, one_mul, add_assoc]

theorem iter_dist (g : Iso X) (n : ℕ) (x : X) :
    dist x ((g ^ n) x) ≤ (n : ℝ) * dist x (g x) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact (dist_self x).le
  | succ n ih =>
    rw [pow_succ, IsometryEquiv.mul_apply, Nat.cast_succ, add_mul, one_mul]
    apply (dist_triangle _ ((g ^ n) x) _).trans
    rw [(g ^ n).dist_eq]
    exact add_le_add_left ih _

/-- An isometric line translated forward by L realizes the translation infimum.
The lower bound follows by comparing orbit distances at large integral times. -/
theorem translation_of_line {g : Iso X} {α : ℝ → X} {L : ℝ}
    (ha : Isometry α) (hL : 0 < L) (h : ∀ t : ℝ, g (α t) = α (t + L)) :
    translation g = L := by
  let : Nonempty X := ⟨α 0⟩
  apply le_antisymm
  · apply (translation_le_dist g (α 0)).trans
    rw [h, zero_add, ha.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hL]
  · apply le_ciInf
    intro x
    change L ≤ dist x (g x)
    by_contra! hx
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist (α 0) x / (L - dist x (g x)))
    have hn' := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
    have htri := dist_triangle4 (α 0) x ((g ^ n) x) ((g ^ n) (α 0))
    rw [(g ^ n).dist_eq, iter_line h, zero_add, ha.dist_eq, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hL.le),
      dist_comm x (α 0)] at htri
    linarith [iter_dist g n x]

theorem Periods.translation_eq (hp : Periods f c) (hc : 0 < c) {w : Word}
    (hw : Cyclic w) : translation (eval f w) = (w.length : ℝ) * c := by
  obtain ⟨α, ha, h⟩ := hp w hw.1 hw.2
  have hw' : 0 < (w.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hw.1
  exact translation_of_line ha (mul_pos hw' hc) h

theorem Periods.axis (hp : Periods f c) (hc : 0 < c) {w : Word} (hw : Cyclic w) :
    ∃ α : ℝ → X, Axis (eval f w) α := by
  obtain ⟨α, ha, h⟩ := hp w hw.1 hw.2
  have hw' : 0 < (w.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hw.1
  refine ⟨α, ha, ?_, ?_⟩
  · rw [hp.translation_eq hc hw]
    exact mul_pos hw' hc
  · rw [hp.translation_eq hc hw]
    exact h

theorem nonchain_decomp {w : Word} (h : ¬w.IsChain (· ≠ ·)) :
    ∃ (u v : Word) (i : Letter), w = u ++ i :: i :: v := by
  by_contra! h'
  apply h
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro i j u v hw hij
  subst j
  exact h' u v i hw

theorem noncyclic_decomp {w : Word} (he : w.length % 2 = 0) (hn : w ≠ [])
    (hr : w.IsChain (· ≠ ·)) (h : ¬(w ++ w).IsChain (· ≠ ·)) :
    ∃ (u : Word) (i : Letter), w = i :: (u ++ [i]) := by
  have heq : w.getLast hn = w.head hn := by
    by_contra! hne
    apply h
    apply hr.append hr
    rw [List.getLast?_eq_some_getLast hn, List.head?_eq_some_head hn]
    simpa using hne
  cases w with
  | nil => contradiction
  | cons i w =>
    have hw : w ≠ [] := by
      intro hw
      subst w
      simp at he
    refine ⟨w.dropLast, i, ?_⟩
    have hlast : w.getLast hw = i := by
      cases w with
      | nil => contradiction
      | cons j v => exact heq
    rw [← hlast, List.dropLast_append_getLast hw]

/-- An even word either represents the identity or has a positive integral length.
This induction removes internal pairs directly and end pairs by conjugation. -/
theorem reduced_length [Nonempty X] (hv : ∀ i, f i * f i = 1)
    (hp : Periods f c) (hc : 0 < c) (w : Word) (he : w.length % 2 = 0) :
    eval f w = 1 ∨ ∃ k : ℕ, 0 < k ∧ translation (eval f w) = (k : ℝ) * c := by
  by_cases hn : w = []
  · left
    rw [hn, eval_nil]
  by_cases hr : w.IsChain (· ≠ ·)
  · by_cases h : (w ++ w).IsChain (· ≠ ·)
    · exact Or.inr ⟨w.length, List.length_pos_iff.mpr hn, hp.translation_eq hc ⟨hn, h⟩⟩
    obtain ⟨u, i, hwi⟩ := noncyclic_decomp he hn hr h
    have hu : u.length % 2 = 0 := by
      simp only [hwi, List.length_cons, List.length_append, List.length_nil] at he
      omega
    have hconj : eval f w = f i * eval f u * (f i)⁻¹ := by
      rw [hwi, eval_cons, eval_append, eval_cons, eval_nil, mul_one, mul_assoc,
        inv_eq_of_mul_eq_one_right (hv i)]
    rw [hconj, translation_conj]
    rcases reduced_length hv hp hc u hu with hu' | hu'
    · left
      rw [hu', mul_one, mul_inv_cancel]
    · exact Or.inr hu'
  · obtain ⟨u, v, i, hwi⟩ := nonchain_decomp hr
    have huv : (u ++ v).length % 2 = 0 := by
      simp only [hwi, List.length_cons, List.length_append] at he
      rw [List.length_append]
      omega
    have heval : eval f w = eval f (u ++ v) := by
      rw [hwi, eval_append, eval_cons, eval_cons, ← mul_assoc (f i), hv i, one_mul, eval_append]
    rw [heval]
    exact reduced_length hv hp hc (u ++ v) huv
termination_by w.length
decreasing_by
  all_goals simp only [hwi, List.length_append, List.length_nil, List.length_cons]; omega

theorem discrete [Nonempty X] (hv : ∀ i, f i * f i = 1)
    (hp : Periods f c) (hc : 0 < c) : DiscreteAction (group f hv) := by
  classical
  let x : X := Classical.choice inferInstance
  refine ⟨{x}, c, hc, ?_⟩
  rintro _ ⟨w, he, rfl⟩ h
  rcases reduced_length hv hp hc w he with h' | ⟨k, hk, hk'⟩
  · exact h'
  · have hlt := h x (Finset.mem_singleton_self x)
    rw [dist_comm] at hlt
    have hle := translation_le_dist (eval f w) x
    rw [hk'] at hle
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact False.elim <| hlt.not_ge ((le_mul_of_one_le_left hc.le h₁).trans hle)

theorem arithmetic (hv : ∀ i, f i * f i = 1)
    (hp : Periods f c) (hc : 0 < c) :
    ∀ g ∈ group f hv, Hyperbolic g → ∃ k : ℤ, translation g = (k : ℝ) * c := by
  rintro _ ⟨w, he, rfl⟩ ⟨α, _, hpos, _⟩
  let : Nonempty X := ⟨α 0⟩
  rcases reduced_length hv hp hc w he with h' | ⟨k, _, hk⟩
  · have hle := translation_le_dist (eval f w) (α 0)
    rw [h'] at hle hpos
    exact False.elim <| hpos.not_ge (hle.trans (dist_self (α 0)).le)
  · exact ⟨k, by simpa using hk⟩

end Lengths.Words
