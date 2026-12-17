import Lengths.WordsSequence

/-!
# Periodic return equations

A finite composite of interval-preserving strictly contracting maps has a unique
fixed point there. Rotating the composite intertwines neighboring fixed points.
The argument works for either direction of a bi-infinite periodic itinerary.
-/
set_option autoImplicit false

noncomputable section

namespace Lengths.Words

/-- A return preserving the allowed parameter interval and strictly reducing distances. -/
structure Step (B : ℝ) (F : ℝ → ℝ) : Prop where
  continuous : Continuous F
  maps : ∀ x : ℝ, |x| ≤ B → |F x| ≤ B
  strict : ∀ x y : ℝ, x ≠ y → |F x - F y| < |x - y|

variable {B : ℝ} {F G : ℝ → ℝ}

theorem Step.le (h : Step B F) (x y : ℝ) : |F x - F y| ≤ |x - y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (h.strict x y hxy).le

theorem Step.comp (h : Step B F) (k : Step B G) : Step B (F ∘ G) where
  continuous := h.continuous.comp k.continuous
  maps x hx := h.maps _ (k.maps x hx)
  strict x y hxy := lt_of_le_of_lt (h.le _ _) (k.strict x y hxy)

theorem Step.exists_fixed (h : Step B F) (hB : 0 ≤ B) :
    ∃ x : ℝ, |x| ≤ B ∧ F x = x := by
  have hlo := (abs_le.mp (h.maps (-B) (by simp [abs_of_nonneg hB]))).1
  have hhi := (abs_le.mp (h.maps B (by simp [abs_of_nonneg hB]))).2
  have hcont : Continuous (fun x : ℝ => x - F x) := continuous_id.sub h.continuous
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (neg_le_self hB) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (-B - F (-B)) (B - F B) from
      ⟨sub_nonpos.mpr hlo, sub_nonneg.mpr hhi⟩)
  exact ⟨x, abs_le.mpr hx, (sub_eq_zero.mp he).symm⟩

theorem Step.fixed_unique (h : Step B F) {x y : ℝ} (hx : F x = x) (hy : F y = y) :
    x = y := by
  by_contra hne
  have hs := h.strict x y hne
  rw [hx, hy] at hs
  exact lt_irrefl _ hs

theorem Step.affine {a b : ℝ} (hb : |b| < 1) (hbox : |a| + |b| * B ≤ B) :
    Step B (fun x => a + b * x) where
  continuous := continuous_const.add (continuous_const.mul continuous_id)
  maps x hx := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) _).trans hbox
  strict x y hxy := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hxy)) hb

/-- One step entering the long edge, after the central transfer x ↦ a + b x. -/
theorem Step.edge {a b lam : ℝ} (hlam : 0 ≤ lam) (hb : lam * |b| < 1)
    (hbox : lam * (|a| + |b| * B) ≤ B) :
    Step B (fun x => lam * (a + b * x)) := by
  have hstep : Step B (fun x => lam * a + (lam * b) * x) := by
    apply Step.affine
    · rwa [abs_mul, abs_of_nonneg hlam]
    · rwa [abs_mul, abs_mul, abs_of_nonneg hlam, mul_assoc, ← mul_add]
  simpa only [mul_add, mul_assoc] using hstep

/-- Starting at n, compose k consecutive maps, reading in direction d. -/
def chain (U : ℤ → ℝ → ℝ) (d : ℤ) : ℕ → ℤ → ℝ → ℝ
  | 0, _ => id
  | k + 1, n => U n ∘ chain U d k (n + d)

theorem chain_step {U : ℤ → ℝ → ℝ} (h : ∀ n, Step B (U n))
    (d : ℤ) (k : ℕ) (hk : 0 < k) (n : ℤ) : Step B (chain U d k n) := by
  cases k with
  | zero => contradiction
  | succ k =>
    induction k generalizing n with
    | zero => simpa [chain] using h n
    | succ k ih =>
      rw [chain]
      exact (h n).comp (ih (n + d) (by omega))

theorem chain_periodic {U : ℤ → ℝ → ℝ} {p : ℤ} (hp : Function.Periodic U p)
    (d : ℤ) (k : ℕ) : Function.Periodic (chain U d k) p := by
  intro n
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [chain, chain, hp n, add_right_comm n p d, ih]

theorem chain_last (U : ℤ → ℝ → ℝ) (d : ℤ) (k : ℕ) (n : ℤ) (x : ℝ) :
    chain U d k n (U (n + d * (k : ℤ)) x) = U n (chain U d k (n + d) x) := by
  induction k generalizing n with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain, chain, Function.comp_apply, Function.comp_apply,
      show n + d * (↑(k + 1 : ℕ) : ℤ) = n + d + d * k by push_cast; ring, ih]

/-- Existence with the original period, without replacing it by a multiple. -/
theorem periodic_recurrence {U : ℤ → ℝ → ℝ} {m : ℕ} (hm : 0 < m)
    (hp : Function.Periodic U (m : ℤ)) (hB : 0 ≤ B) (h : ∀ n, Step B (U n)) (d : ℤ) :
    ∃ x : ℤ → ℝ, Function.Periodic x (m : ℤ) ∧
      (∀ n, |x n| ≤ B) ∧ ∀ n, x n = U n (x (n + d)) := by
  have hs := chain_step h d m hm
  choose x hx hfix using (fun n => (hs n).exists_fixed hB)
  refine ⟨x, ?_, hx, ?_⟩
  · intro n
    apply (hs n).fixed_unique _ (hfix n)
    rw [← chain_periodic hp d m n]
    exact hfix _
  · intro n
    apply (hs n).fixed_unique (hfix n)
    have he := chain_last U d m n (x (n + d))
    have hper : U (n + d * (m : ℤ)) = U n := by simpa using hp.int_mul d n
    rwa [hper, hfix] at he

/-- At a central passage from i to j, the incoming X coordinate is input i j v,
where v is the outgoing Y coordinate. The outgoing X coordinate is output i j u,
where u is the incoming Y coordinate. -/
structure Transfer where
  input : Letter → Letter → ℝ → ℝ
  output : Letter → Letter → ℝ → ℝ

def Transfer.Valid (D : Transfer) (lam B : ℝ) : Prop :=
  ∀ i j, i ≠ j → Step B (fun x => lam * D.input i j x) ∧
    Step B (fun x => lam * D.output i j x)

/-- The exact matching conditions across a seam for two consecutive cells.
Writing the second relation with lam on the right avoids any inverse convention. -/
def Transfer.Join (D : Transfer) (lam : ℝ) (i j k : Letter) (u v u' v' : ℝ) : Prop :=
  u' = lam * D.output i j u ∧ v = lam * D.input j k v'

structure Transfer.Run (D : Transfer) (lam B : ℝ) (a : ℤ → Letter)
    (m : ℕ) (u v : ℤ → ℝ) : Prop where
  u_period : Function.Periodic u (m : ℤ)
  v_period : Function.Periodic v (m : ℤ)
  u_bound : ∀ n, |u n| ≤ B
  v_bound : ∀ n, |v n| ≤ B
  join : ∀ n, D.Join lam (a (n - 1)) (a n) (a (n + 1)) (u n) (v n) (u (n + 1)) (v (n + 1))

theorem Transfer.Valid.run {D : Transfer} {lam B : ℝ} (h : D.Valid lam B) (hB : 0 ≤ B)
    {a : ℤ → Letter} {m : ℕ} (hm : 0 < m) (hp : Function.Periodic a (m : ℤ))
    (ha : ∀ n, a n ≠ a (n + 1)) :
    ∃ u v : ℤ → ℝ, D.Run lam B a m u v := by
  let U := fun (n : ℤ) (x : ℝ) => lam * D.output (a (n - 2)) (a (n - 1)) x
  let V := fun (n : ℤ) (x : ℝ) => lam * D.input (a n) (a (n + 1)) x
  have hup : Function.Periodic U (m : ℤ) := by
    intro n
    dsimp only [U]
    rw [show n + m - 2 = n - 2 + (m : ℤ) by omega,
      show n + m - 1 = n - 1 + (m : ℤ) by omega, hp, hp]
  have hvp : Function.Periodic V (m : ℤ) := by
    intro n
    dsimp only [V]
    rw [add_right_comm n (m : ℤ), hp, hp]
  have hu : ∀ n, Step B (U n) := by
    intro n
    have he := ha (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at he
    exact (h _ _ he).2
  have hv : ∀ n, Step B (V n) := fun n => (h _ _ (ha n)).1
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := periodic_recurrence hm hup hB hu (-1)
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := periodic_recurrence hm hvp hB hv 1
  refine ⟨u, v, hu₁, hv₁, hu₂, hv₂, fun n => ⟨?_, hv₃ n⟩⟩
  have he := hu₃ (n + 1)
  dsimp only [U] at he
  rwa [show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega,
    show n + 1 + -1 = n by omega] at he

/-- A central model with exact affine dependence on the opposite Y value.
The coefficients can carry independent signs for every oriented passage. -/
def affineTransfer (a b p q : Letter → Letter → ℝ) : Transfer where
  input i j y := a i j + p i j * y
  output i j y := b i j + q i j * y

theorem affine_valid {a b p q : Letter → Letter → ℝ} {E M lam B : ℝ}
    (hs : ∀ i j, i ≠ j → |a i j| = E ∧ |b i j| = E ∧ |p i j| = M ∧ |q i j| = M)
    (hlam : 0 ≤ lam) (hsmall : lam * M < 1) (hbox : lam * (E + M * B) ≤ B) :
    (affineTransfer a b p q).Valid lam B := by
  intro i j hne
  obtain ⟨ha, hb, hp, hq⟩ := hs i j hne
  constructor
  · exact Step.edge hlam (by rwa [hp]) (by rwa [ha, hp])
  · exact Step.edge hlam (by rwa [hq]) (by rwa [hb, hq])

/-- Uniform smallness can be checked on the scalar parameters alone. -/
theorem affine_run {a b p q : Letter → Letter → ℝ} {E M lam : ℝ}
    (hs : ∀ i j, i ≠ j → |a i j| = E ∧ |b i j| = E ∧ |p i j| = M ∧ |q i j| = M)
    (hlam : 0 ≤ lam) (hE : 0 ≤ E) (hsmall : lam * M < 1)
    {s : ℤ → Letter} {m : ℕ} (hm : 0 < m) (hp : Function.Periodic s (m : ℤ))
    (ha : ∀ n, s n ≠ s (n + 1)) :
    ∃ u v : ℤ → ℝ, (affineTransfer a b p q).Run lam (lam * E / (1 - lam * M)) s m u v := by
  have hpos := sub_pos.mpr hsmall
  have hbox : lam * (E + M * (lam * E / (1 - lam * M))) ≤ lam * E / (1 - lam * M) := by
    have h := div_mul_cancel₀ (lam * E) hpos.ne'
    linarith
  exact (affine_valid hs hlam hsmall hbox).run (div_nonneg (mul_nonneg hlam hE) hpos.le)
    hm hp ha

end Lengths.Words
