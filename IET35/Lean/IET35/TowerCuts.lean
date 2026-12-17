import IET35.Length

/-! Pulling back grid cuts along a finite orbit window. -/
set_option autoImplicit false
noncomputable section
namespace IET35.Tower
open Finset

private theorem pre_side {f : Equiv.Perm Point} {b g : Finset Point} (hf : CutFor f b)
    {x y : Point} (h : Same (b ∪ g.image f.symm) x y)
    {c : Point} (hc : c ∈ g) (hx : c ≤ f x) : c ≤ f y := by
  by_contra hc'
  have hy : (f y).val < c.val := lt_of_not_ge hc'
  have hxy : Same b x y := fun z hz => h z (mem_union.mpr (Or.inl hz))
  have he := hf hxy
  unfold shift at he
  change c.val ≤ (f x).val at hx
  have hlow : y.val < c.val - ((f x).val - x.val) := by linarith
  have hhigh : c.val - ((f x).val - x.val) ≤ x.val := by linarith
  let z : Point := ⟨_, y.property.1.trans hlow.le, hhigh.trans_lt x.property.2⟩
  have hyz : y < z := hlow
  have hzx : z ≤ x := hhigh
  have hxz : Same b x z :=
    fun a ha => ⟨fun ha' => ((hxy a ha).mp ha').trans hyz.le, fun ha' => ha'.trans hzx⟩
  have hz : f z = c := by
    apply Subtype.ext
    have hu := hf hxz
    change (f x).val - x.val = (f z).val - (c.val - ((f x).val - x.val)) at hu
    linarith
  have hm : z ∈ b ∪ g.image f.symm :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨c, hc, by rw [← hz, f.symm_apply_apply]⟩))
  exact (not_le_of_gt hyz) ((h z hm).mp hzx)

theorem pre_same {f : Equiv.Perm Point} {b g : Finset Point} (hf : CutFor f b)
    {x y : Point} (h : Same (b ∪ g.image f.symm) x y) : Same g (f x) (f y) :=
  fun _ hc => ⟨pre_side hf h hc, pre_side hf (fun a ha => (h a ha).symm) hc⟩

variable {ρ : Action}

theorem mov_cells (B : Book ρ) (u : Word) : CutsSet (B.cuts u) (mov ρ u) := by
  intro x y h
  have hsh := B.correct u h
  have he {a : Point} : a ∈ mov ρ u ↔ shift (ρ u) a ≠ 0 := by
    change ρ u a ≠ a ↔ _
    simp only [shift, Ne, sub_eq_zero, Subtype.val_inj]
  rw [he, he, hsh]

def windowCuts (B : Book ρ) (u : Word) (g : Finset Point) (L : ℕ) : Finset Point :=
  B.cuts u ∪ (range L).biUnion fun j =>
    B.cuts (u^j) ∪ g.image (ρ (u^j)).symm

theorem window_mov (B : Book ρ) (u : Word) (g : Finset Point) (L : ℕ) :
    CutsSet (windowCuts B u g L) (mov ρ u) := by
  intro x y h
  exact mov_cells B u (fun a ha => h a (mem_union.mpr (Or.inl ha)))

theorem window_on {β : Type*} (B : Book ρ) (u : Word) {g : Finset Point}
    {c : Point → β} (hgc : OnCells g c) {L : ℕ} {x y : Point}
    (h : Same (windowCuts B u g L) x y) :
    ∀ j < L, c (ρ (u^j) x) = c (ρ (u^j) y) := by
  intro j hj
  apply hgc
  apply pre_same (B.correct (u^j))
  exact fun a ha => h a (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j, mem_range.mpr hj, ha⟩)))

theorem window_size (B : Book ρ) (u : Word) (g : Finset Point) (L : ℕ) :
    (windowCuts B u g L).card ≤
      B.C * (wl u + 1) + L * (B.C * (L * wl u + 1) + g.card) := by
  unfold windowCuts
  refine (card_union_le ..).trans (Nat.add_le_add (B.size _) ?_)
  refine (card_biUnion_le ..).trans ?_
  calc
    _ ≤ ∑ _j ∈ range L, (B.C * (L * wl u + 1) + g.card) := by
      apply sum_le_sum
      intro j hj
      refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
      refine (B.size _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
      exact (wl_pow_le u j).trans (Nat.mul_le_mul_right _ (mem_range.mp hj).le)
    _ = _ := by simp

private theorem pow_margin {t : ℕ} (ht : 40 ≤ t) :
    t^28 * 2^(t^4) ≤ (2 : ℕ)^((t+1)^4 - t^2) := by
  have h1 : t ≤ 2^t := (Nat.lt_two_pow_self).le
  have h2 : 28*t ≤ 4*t^3 := by
    have h3 : 7 ≤ t^2 := by nlinarith
    calc
      28*t = 4*t*7 := by ring
      _ ≤ 4*t*t^2 := Nat.mul_le_mul_left _ h3
      _ = 4*t^3 := by ring
  calc
    _ ≤ (2^t)^28 * 2^(t^4) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = 2^(t*28 + t^4) := by rw [pow_add, pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have he : (t+1)^4 = t^4 + 4*t^3 + 6*t^2 + 4*t + 1 := by ring
      rw [he]
      omega

theorem window_budget (B : Book ρ) (u : Word) {g : Finset Point} {t : ℕ}
    (ht : 40 ≤ t) (hC : B.C ≤ t) (hu : wl u ≤ 2^(t^4)) (hg : g.card ≤ 5*t^16) :
    (windowCuts B u g (t^6)).card ≤ (2 : ℕ)^((t+1)^4-t^2) / t^5 := by
  have ht1 : 1 ≤ t := by omega
  have ht0 : 0 < t := by omega
  let D := (2 : ℕ)^(t^4)
  have hD : 0 < D := by unfold D; positivity
  have h6D : 0 < t^6*D := by positivity
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < t^5)).mpr
  have hbase : (windowCuts B u g (t^6)).card ≤ t^23 * D := by
    refine (window_size B u g _).trans ?_
    calc
      _ ≤ t * (D + D) + t^6 * (t * (t^6 * D + t^6*D) + 5*t^16) := by
        gcongr
        all_goals first | exact hD | exact h6D
      _ = 2*t*D + 2*t^13*D + 5*t^22 := by ring
      _ ≤ 2*t^22*D + 2*t^22*D + 5*t^22*D := by
        have h11 : t ≤ t^22 := by
          simpa using Nat.pow_le_pow_right ht1 (by decide : 1 ≤ 22)
        have h13 : t^13 ≤ t^22 := Nat.pow_le_pow_right ht1 (by decide)
        exact Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h11))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h13)))
          (Nat.le_mul_of_pos_right _ hD)
      _ = 9 * t^22 * D := by ring
      _ ≤ t * t^22 * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = t^23 * D := by ring
  exact (Nat.mul_le_mul_right _ hbase).trans
    ((show t^23 * D * t^5 = t^28 * D by ring).le.trans (pow_margin ht))

end IET35.Tower
