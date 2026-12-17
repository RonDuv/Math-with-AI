import OrderT.Periodic
import OrderT.Slots

/-!
# A schedule for the prescribed coordinate changes

Each prescription has a block of consecutive radii on which we interpolate
from the identity to its value and back. Neighboring coordinate changes
differ by a map with bi-Lipschitz bound two. For a varying input we estimate
the quotient at a common preimage, so its dependence costs at most three
times that of the prescription. A sufficiently late start of the block
makes the physical displacement small after rescaling by the target length.
-/

set_option autoImplicit false
noncomputable section
namespace OrderT
namespace Schedule

abbrev Parameter := Set.Icc (0 : ℝ) 1

def mix (s : Parameter) (x y : ℝ) : ℝ := (1 - s.val) * x + s.val * y

theorem mix_sub (s : Parameter) (x y x' y' : ℝ) :
    mix s x y - mix s x' y' = mix s (x-x') (y-y') := by
  unfold mix
  ring

theorem mix_slope {L x y : ℝ} (s : Parameter) (hL : 1 ≤ L) (hx : 0 ≤ x)
    (h : Slope L x y) : Slope L x (mix s x y) := by
  have k := ((Slope.refl hL hx).scale (sub_nonneg.mpr s.property.2)).add
    (h.scale s.property.1)
  rw [show (1 - s.val) * x + s.val * x = x by ring] at k
  exact k

theorem mix_compare {L x y : ℝ} {s t : Parameter} (hL : 1 ≤ L) (hx : 0 ≤ x)
    (h : Slope L x y) (hst : |t.val - s.val| * (L*L) ≤ 1) :
    mix t x y ≤ 2 * mix s x y := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hy := h.nonneg hpos hx
  have hs := mix_slope s hL hx h
  have hdiff : |y-x| ≤ L*x := by
    apply abs_sub_le_iff.mpr
    constructor
    · linarith only [h.1, hx]
    · linarith only [hy, le_mul_of_one_le_left hx hL]
  have hd : mix t x y - mix s x y ≤ mix s x y := by
    calc
      _ = (t.val-s.val) * (y-x) := by unfold mix; ring
      _ ≤ |t.val-s.val| * |y-x| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |t.val-s.val| * (L * (L * mix s x y)) :=
        mul_le_mul_of_nonneg_left
          (hdiff.trans (mul_le_mul_of_nonneg_left hs.2 hpos.le)) (abs_nonneg _)
      _ = |t.val-s.val| * (L*L) * mix s x y := by ring
      _ ≤ mix s x y := mul_le_of_le_one_left (hs.nonneg hpos hx) hst
  linarith only [hd]

theorem mix_bi {f : Lift} {L : ℝ} (hf : Bi L f) (s : Parameter) :
    Bi L (fun x => mix s x (f x)) := by
  refine ⟨hf.one, ?_⟩
  intro x y hxy
  rw [mix_sub]
  exact mix_slope s hf.one (sub_nonneg.mpr hxy) (hf.slope hxy)

def blend {f : Lift} {L : ℝ} (hf : Bi L f) (s : Parameter) : Lift :=
  Lift.ofBi (fun x => mix s x (f x)) (mix_bi hf s) (by
    intro x
    rw [Lift.add_one]
    unfold mix
    ring)

theorem blend_apply {f : Lift} {L : ℝ} (hf : Bi L f) (s : Parameter) (x : ℝ) :
    blend hf s x = mix s x (f x) := rfl

theorem blend_quotient {f : Lift} {L : ℝ} (hf : Bi L f) {s t : Parameter}
    (hst : |t.val - s.val| * (L*L) ≤ 1) :
    Bi 2 (blend hf t * (blend hf s)⁻¹ : Lift) := by
  have chord : ∀ x y : ℝ, x ≤ y →
      Slope 2 (blend hf s y - blend hf s x) (blend hf t y - blend hf t x) := by
    intro x y hxy
    simp only [blend_apply, mix_sub]
    refine ⟨mix_compare hf.one (sub_nonneg.mpr hxy) (hf.slope hxy) hst, ?_⟩
    apply mix_compare hf.one (sub_nonneg.mpr hxy) (hf.slope hxy)
    rw [abs_sub_comm]
    exact hst
  refine ⟨by norm_num, ?_⟩
  intro x y hxy
  simpa only [Lift.mul_apply, Lift.apply_inv] using
    chord _ _ ((blend hf s)⁻¹.mono hxy)

theorem blend_near {f g : Lift} {L C : ℝ} (hf : Bi L f) (hg : Bi L g)
    (s : Parameter) (h : ∀ x, |f x - g x| ≤ C) (x : ℝ) :
    |blend hf s x - blend hg s x| ≤ C := by
  rw [blend_apply, blend_apply, mix_sub, sub_self]
  simp only [mix, mul_zero, zero_add, abs_mul, abs_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) s.property.2).trans (h x)

/-- Compare two quotients using the same preimage under their denominators. -/
theorem quotient_near {a b c d : Lift} {C : ℝ} (hc : Bi 2 (c * d⁻¹ : Lift))
    (hac : ∀ x, |a x - c x| ≤ C) (hbd : ∀ x, |b x - d x| ≤ C) (t : ℝ) :
    |(a * b⁻¹ : Lift) t - (c * d⁻¹ : Lift) t| ≤ 3 * C := by
  let x := (b⁻¹ : Lift) t
  have hb : b x = t := b.apply_inv t
  have hd : (c * d⁻¹ : Lift) (d x) = c x := by simp
  have hdx : |d x - t| ≤ C := by rw [abs_sub_comm, ← hb]; exact hbd x
  have hk := (hc.abs_sub (d x) t).trans
    (mul_le_mul_of_nonneg_left hdx (by norm_num : (0 : ℝ) ≤ 2))
  rw [hd] at hk
  calc
    _ ≤ |a x - c x| + |c x - (c * d⁻¹ : Lift) t| := abs_sub_le _ _ _
    _ ≤ C + 2 * C := add_le_add (hac x) hk
    _ = _ := by ring

/-- Height of the triangular interpolation profile in integer units. -/
def height (b m n : ℕ) : ℕ := min (n - b) (b + m + m - n)

def parameter (b m n : ℕ) (hm : 0 < (m : ℝ)) : Parameter :=
  ⟨(height b m n : ℝ) / m, div_nonneg (Nat.cast_nonneg _) hm.le,
    (div_le_one hm).mpr (Nat.cast_le.mpr (by unfold height; omega))⟩

theorem parameter_zero {b m n : ℕ} (hm : 0 < (m : ℝ))
    (hn : n ≤ b ∨ b + m + m ≤ n) : (parameter b m n hm).val = 0 := by
  have h : height b m n = 0 := by unfold height; omega
  simp only [parameter, h, Nat.cast_zero, zero_div]

theorem parameter_one (b m : ℕ) (hm : 0 < (m : ℝ)) :
    (parameter b m (b + m) hm).val = 1 := by
  have h : height b m (b + m) = m := by unfold height; omega
  simp only [parameter, h, div_self hm.ne']

theorem parameter_step {L : ℝ} (b m n k : ℕ) (hm : 0 < (m : ℝ)) (hl : L*L ≤ m)
    (hn : n ≤ k + 1 ∧ k ≤ n + 1) :
    |(parameter b m n hm).val - (parameter b m k hm).val| * (L*L) ≤ 1 := by
  have h₁ : height b m n ≤ height b m k + 1 := by unfold height; omega
  have h₂ : height b m k ≤ height b m n + 1 := by unfold height; omega
  have h₁' : (height b m n : ℝ) ≤ height b m k + 1 := by exact_mod_cast h₁
  have h₂' : (height b m k : ℝ) ≤ height b m n + 1 := by exact_mod_cast h₂
  have hd : |(height b m n : ℝ) - height b m k| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith only [h₁'], by linarith only [h₂']⟩
  change |(height b m n : ℝ) / m - (height b m k : ℝ) / m| * (L*L) ≤ 1
  rw [← sub_div, abs_div, abs_of_pos hm]
  exact (mul_le_mul (div_le_div_of_nonneg_right hd hm.le) hl (mul_self_nonneg _)
    (one_div_pos.mpr hm).le).trans_eq (one_div_mul_cancel hm.ne')

variable {A : Type} [LinearOrder A] {e : A} {s : Fin 4 → Equiv.Perm A}
variable {D : Slots e s} {p : Recipe}

/-- Uniform bounds, a half-width, and a lower bound on a permissible start. -/
structure Block (D : Slots e s) (p : Recipe) where
  L : ℝ
  C : ℝ
  m : ℕ
  N : ℕ
  hC : 1 ≤ C
  hm : 0 < (m : ℝ)
  width : L*L ≤ m
  bi : ∀ X, Bi L (p.val X)
  near : ∀ (X Y : Input) (ε : ℝ), 0 ≤ ε → Near X Y ε →
    ∀ x, |p.val X x - p.val Y x| ≤ C * ε
  small : ∀ q, N ≤ D.d q → D.l q ≤ 1 / (6*C)

theorem block_exists (D : Slots e s) (p : Recipe) : Nonempty (Block D p) := by
  obtain ⟨L,C,hC,hbi,hnear⟩ := p.property.1
  obtain ⟨m,hm⟩ := exists_nat_gt (L*L)
  have hc : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨N,hN⟩ := D.small (1 / (6*C)) (by positivity)
  exact ⟨⟨L,C,m,N,hC,(mul_self_nonneg _).trans_lt hm,hm.le,hbi,hnear,hN⟩⟩

namespace Block
variable (B : Block D p)

def val (b : ℕ) (X : Input) (n : ℕ) : Lift :=
  blend (B.bi X) (parameter b B.m n B.hm)

theorem val_zero (b : ℕ) (X : Input) (n : ℕ) : B.val b X n 0 = 0 := by
  simp [val, blend_apply, mix, p.property.2]

theorem val_bi (b : ℕ) (X : Input) (n : ℕ) : Bi B.L (B.val b X n) :=
  mix_bi (B.bi X) _

theorem outer (b : ℕ) (X : Input) (n : ℕ) (hn : n ≤ b ∨ b + B.m + B.m ≤ n) :
    B.val b X n = 1 := by
  ext x
  simp [val, blend_apply, mix, parameter_zero B.hm hn]

theorem peak (b : ℕ) (X : Input) : B.val b X (b+B.m) = p.val X := by
  ext x
  simp [val, blend_apply, mix, parameter_one]

theorem neighboring {n k : ℕ} (b : ℕ) (X : Input) (hn : n ≤ k+1 ∧ k ≤ n+1) :
    Bi 2 (B.val b X n * (B.val b X k)⁻¹ : Lift) :=
  blend_quotient (B.bi X) (parameter_step b B.m n k B.hm B.width hn)

theorem val_near (b : ℕ) (X Y : Input) {ε : ℝ} (hε : 0 ≤ ε) (hxy : Near X Y ε)
    (n : ℕ) (x : ℝ) : |B.val b X n x - B.val b Y n x| ≤ B.C * ε :=
  blend_near (B.bi X) (B.bi Y) _ (B.near X Y ε hε hxy) x

theorem scaled_near {q : A} {k : ℕ} (b : ℕ) (X Y : Input) {ε : ℝ}
    (hε : 0 ≤ ε) (hxy : Near X Y ε) (hb : B.N ≤ D.d q)
    (hk : D.d q ≤ k+1 ∧ k ≤ D.d q+1) (t : ℝ) :
    D.l q * |(B.val b X (D.d q) * (B.val b X k)⁻¹ : Lift) t -
      (B.val b Y (D.d q) * (B.val b Y k)⁻¹ : Lift) t| ≤ ε / 2 := by
  have h := quotient_near (B.neighboring b Y hk) (B.val_near b X Y hε hxy _)
    (B.val_near b X Y hε hxy _) t
  have hc : 0 < B.C := zero_lt_one.trans_le B.hC
  calc
    _ ≤ (1 / (6*B.C)) * (3 * (B.C * ε)) :=
      mul_le_mul (B.small q hb) h (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

end Block

/-- Each block starts after its own threshold and after the previous block. -/
theorem place (m N : ℕ → ℕ) :
    ∃ b : ℕ → ℕ, (∀ j, N j ≤ b j) ∧ ∀ i j, i < j → b i + m i + m i < b j := by
  let b : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0)
    (fun i v => max (N (i+1)) (v + m i + m i + 1))
  have step (i : ℕ) : b (i+1) = max (N (i+1)) (b i + m i + m i + 1) := rfl
  have sep (i : ℕ) : b i + m i + m i < b (i+1) := by
    rw [step]
    omega
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun i => by
    have := sep i
    omega
  refine ⟨b, ?_, ?_⟩
  · intro j
    cases j with
    | zero => exact le_rfl
    | succ j => rw [step]; exact le_max_left _ _
  · intro i j hij
    exact (sep i).trans_le (hb.monotone (Nat.succ_le_of_lt hij))

structure Layout (D : Slots e s) (P : ℕ → Recipe) where
  B : ∀ j, Block D (P j)
  start : ℕ → ℕ
  late : ∀ j, (B j).N ≤ start j
  sep : ∀ i j, i < j → start i + (B i).m + (B i).m < start j

theorem layout_exists (D : Slots e s) (P : ℕ → Recipe) : Nonempty (Layout D P) := by
  let B := fun j => Classical.choice (block_exists D (P j))
  obtain ⟨b,hl,hs⟩ := place (fun j => (B j).m) (fun j => (B j).N)
  exact ⟨⟨B,b,hl,hs⟩⟩

namespace Layout
variable {P : ℕ → Recipe} (L : Layout D P)

def inside (j n : ℕ) : Prop :=
  L.start j < n ∧ n < L.start j + (L.B j).m + (L.B j).m

def run (X : Input) (n : ℕ) : Lift := by
  classical
  exact if h : ∃ j, L.inside j n then
    (L.B h.choose).val (L.start h.choose) X n
  else 1

theorem off (X : Input) {n : ℕ} (h : ¬∃ j, L.inside j n) : L.run X n = 1 := by
  simp [run, h]

theorem base (X : Input) : L.run X 0 = 1 := by
  apply L.off
  rintro ⟨j,hj⟩
  exact Nat.not_lt_zero _ hj.1

theorem zero (X : Input) (n : ℕ) : L.run X n 0 = 0 := by
  unfold run
  split
  · exact Block.val_zero _ _ _ _
  · rfl

theorem bi (X : Input) (n : ℕ) : ∃ K : ℝ, Bi K (L.run X n) := by
  unfold run
  split
  · exact ⟨_,Block.val_bi _ _ _ _⟩
  · exact ⟨_,Bi.ident⟩

/-- The formula on a closed block includes both endpoints, even though
the definition above selects a block only in the strict interior. -/
theorem on_block {j n : ℕ} (lo : L.start j ≤ n)
    (hi : n ≤ L.start j + (L.B j).m + (L.B j).m) (X : Input) :
    L.run X n = (L.B j).val (L.start j) X n := by
  unfold run
  split
  · rename_i h
    have hk := h.choose_spec
    unfold inside at hk
    have he : h.choose = j := by
      rcases lt_trichotomy h.choose j with hl | he | hg
      · exact False.elim (not_lt_of_ge lo (hk.2.trans (L.sep h.choose j hl)))
      · exact he
      · exact False.elim (not_lt_of_ge hi ((L.sep j h.choose hg).trans hk.1))
    rw [he]
  · rename_i h
    have hj : ¬ L.inside j n := fun hj => h ⟨j,hj⟩
    unfold inside at hj
    exact ((L.B j).outer (L.start j) X n (by omega)).symm

/-- Across an edge of the radius graph we can use one block for both
indices, or both maps are the identity. The threshold applies at the
first index even when only the second one is in the strict interior. -/
theorem edge {n k : ℕ} (h : n ≤ k + 1 ∧ k ≤ n + 1) :
    (∀ X, L.run X n = 1 ∧ L.run X k = 1) ∨
    ∃ j, (L.B j).N ≤ n ∧ ∀ X,
      L.run X n = (L.B j).val (L.start j) X n ∧
      L.run X k = (L.B j).val (L.start j) X k := by
  by_cases ha : ∃ j, L.inside j n ∨ L.inside j k
  · obtain ⟨j,hj⟩ := ha
    unfold inside at hj
    refine Or.inr ⟨j, (L.late j).trans (by omega), ?_⟩
    intro X
    exact ⟨L.on_block (j := j) (by omega) (by omega) X,
      L.on_block (j := j) (by omega) (by omega) X⟩
  · left
    intro X
    exact ⟨L.off X (by rintro ⟨j,hj⟩; exact ha ⟨j,.inl hj⟩),
      L.off X (by rintro ⟨j,hj⟩; exact ha ⟨j,.inr hj⟩)⟩

theorem recover (j : ℕ) : ∃ n, ∀ X, L.run X n = (P j).val X := by
  refine ⟨L.start j + (L.B j).m, ?_⟩
  intro X
  rw [L.on_block (j := j) (by omega) (by omega)]
  exact (L.B j).peak _ X

end Layout
end Schedule

open Schedule in
theorem schedule {A : Type} [LinearOrder A] {e : A} {s : Fin 4 → Equiv.Perm A}
    (D : Slots e s) (p : ℕ → Recipe) :
    ∃ u : Input → ℕ → Lift,
      (∀ X, u X 0 = 1) ∧
      (∀ X n, u X n 0 = 0) ∧
      (∀ X n, ∃ L : ℝ, Bi L (u X n)) ∧
      (∀ X i q, Bi 2 (u X (D.d (s i q)) * (u X (D.d q))⁻¹ : Lift)) ∧
      (∀ X Y ε, 0 ≤ ε → Near X Y ε → ∀ i q (t : ℝ),
        D.l (s i q) * |(u X (D.d (s i q)) * (u X (D.d q))⁻¹ : Lift) t -
          (u Y (D.d (s i q)) * (u Y (D.d q))⁻¹ : Lift) t| ≤ ε / 2) ∧
      (∀ j, ∃ n, ∀ X, u X n = (p j).val X) := by
  obtain ⟨L⟩ := layout_exists D p
  refine ⟨L.run, L.base, L.zero, L.bi, ?_, ?_, L.recover⟩
  · intro X i q
    rcases L.edge (D.move i q) with h | ⟨j,_,h⟩
    · rw [(h X).1, (h X).2, inv_one, one_mul]
      exact Bi.ident.weaken (by norm_num)
    · rw [(h X).1, (h X).2]
      exact (L.B j).neighboring _ X (D.move i q)
  · intro X Y ε hε hxy i q t
    rcases L.edge (D.move i q) with h | ⟨j,hj,h⟩
    · rw [(h X).1, (h X).2, (h Y).1, (h Y).2, sub_self, abs_zero, mul_zero]
      exact div_nonneg hε (by norm_num)
    · rw [(h X).1, (h X).2, (h Y).1, (h Y).2]
      exact (L.B j).scaled_near _ X Y hε hxy hj (D.move i q) t

end OrderT
