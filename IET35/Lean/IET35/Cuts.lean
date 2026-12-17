import Mathlib.Data.Finset.Preimage
import IET35.EntropyCuts
import IET35.Length
import Sanity

/-!
Translate the literal interval-exchange condition into finite cuts.
The endpoints themselves always belong to the piece on their right.
-/
set_option autoImplicit false
noncomputable section
namespace IET35
open Classical Finset Entropy

variable {x y z : Point} {s t : Finset Point} {f g : Equiv.Perm Point}

theorem Same.symm (h : Same s x y) : Same s y x := fun c hc => (h c hc).symm

theorem Same.trans (h : Same s x y) (k : Same s y z) : Same s x z :=
  fun c hc => (h c hc).trans (k c hc)

theorem Same.between (h : Same s x y) (hx : x ≤ z) (hy : z ≤ y) : Same s x z :=
  fun c hc => ⟨fun a => a.trans hx, fun a => (h c hc).mpr (a.trans hy)⟩

theorem shift_eq_zero_iff : shift f x = 0 ↔ f x = x := by
  simp only [shift, sub_eq_zero, Subtype.ext_iff]

theorem CutFor.mono (h : CutFor f s) (e : s ⊆ t) : CutFor f t :=
  fun _ _ hh => h (same_mono e hh)

theorem CutFor.maps_order (h : CutFor f s) (he : Same s x y) (hxy : x ≤ y) :
    f x ≤ f y := by
  have h' := h he
  unfold shift at h'
  change x.val ≤ y.val at hxy
  change (f x).val ≤ (f y).val
  linarith

/-- The inverse is translation between images of points in one source cell. -/
theorem CutFor.interpolate (h : CutFor f s) (he : Same s x y)
    (h₁ : f x ≤ z) (h₂ : z ≤ f y) :
    x ≤ f.symm z ∧ f.symm z ≤ y ∧ shift f (f.symm z) = shift f x := by
  have eq := h he
  change (f x).val ≤ z.val at h₁
  change z.val ≤ (f y).val at h₂
  unfold shift at eq
  let v := z.val - ((f x).val - x.val)
  have hv₁ : x.val ≤ v := by dsimp [v]; linarith
  have hv₂ : v ≤ y.val := by dsimp [v]; linarith
  let a : Point := ⟨v, x.property.1.trans hv₁, hv₂.trans_lt y.property.2⟩
  have ht : shift f x = shift f a := h (he.between (z := a) hv₁ hv₂)
  have ha : f.symm z = a := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change (f x).val - x.val = (f a).val - (z.val - ((f x).val - x.val)) at ht
    linarith
  rw [ha]
  exact ⟨hv₁,hv₂,ht.symm⟩

theorem CutFor.pull (h : CutFor f s)
    (he : Same (s ∪ t.image f.symm) x y) : Same t (f x) (f y) := by
  have aux {a b : Point} (hab : Same (s ∪ t.image f.symm) a b)
      (c : Point) (hc : c ∈ t) (hcb : c ≤ f b) : c ≤ f a := by
    by_contra! hlt
    have hsame := same_mono (subset_union_left ..) hab
    have h₁ := (h.interpolate hsame hlt.le hcb).2.1
    have h₂ := (hab (f.symm c) (mem_union.mpr (.inr (mem_image_of_mem _ hc)))).mpr h₁
    have h₃ := h.maps_order (hsame.between
      (h.interpolate hsame hlt.le hcb).1 h₁).symm h₂
    rw [Equiv.apply_symm_apply] at h₃
    exact hlt.not_ge h₃
  exact fun c hc => ⟨aux he.symm c hc, aux he c hc⟩

theorem CutFor.comp (hf : CutFor f s) (hg : CutFor g t) :
    CutFor (g * f) (s ∪ t.image f.symm) := by
  intro x y he
  have e := hf (same_mono (subset_union_left ..) he)
  have e' := hg (hf.pull he)
  simp only [shift, Equiv.Perm.mul_apply] at *
  linarith

theorem CutFor.inverse (h : CutFor f s) : CutFor f⁻¹ ((starts s).image f) := by
  have aux {a b : Point} (he : Same ((starts s).image f) a b) (hab : a ≤ b) :
      shift f⁻¹ a = shift f⁻¹ b := by
    obtain ⟨z, hz, hzb, hbz⟩ := cell_exists s (f.symm b)
    have hc := same_of_cell hzb hbz
    have h₁ : f z ≤ b := (h.maps_order hc hzb).trans_eq (f.apply_symm_apply b)
    have h₂ : f z ≤ a := (he _ (mem_image_of_mem _ hz)).mpr h₁
    have ht := (h.interpolate hc h₂ (hab.trans_eq (f.apply_symm_apply b).symm)).2.2.trans (h hc)
    simp only [shift, Equiv.apply_symm_apply] at ht
    change (f.symm a).val - a.val = (f.symm b).val - b.val
    linarith
  intro x y he
  rcases le_total x y with hxy|hyx
  · exact aux he hxy
  · exact (aux he.symm hyx).symm

/-- Get a finite cut set directly from the prescribed partition of IsIET. -/
theorem IsIET.hasCuts (h : IsIET f) : ∃ s, CutFor f s := by
  obtain ⟨n, a, d, _, h0, h1, _, ht⟩ := h
  let z := (range (n+1)).image a
  let r := z.preimage (@Subtype.val ℝ (fun x => 0 ≤ x ∧ x < 1))
      Subtype.val_injective.injOn
  have hh {i : ℕ} (hi : i ≤ n) {x y : Point} (he : Same r x y) :
      a i ≤ x.val ↔ a i ≤ y.val := by
    by_cases hj : 0 ≤ a i
    · by_cases hk : a i < 1
      · exact he ⟨a i, hj, hk⟩ (mem_preimage.mpr
          (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩))
      · exact iff_of_false (fun e => hk (e.trans_lt x.property.2))
          (fun e => hk (e.trans_lt y.property.2))
    · exact iff_of_true ((le_of_not_ge hj).trans x.property.1) ((le_of_not_ge hj).trans y.property.1)
  refine ⟨r, ?_⟩
  intro x y hxy
  obtain ⟨i, hi, hl, hr⟩ := covered a x h0 n (by rw [h1]; exact x.property.2)
  have hy₁ := (hh hi.le hxy).mp hl
  have hy₂ : y.val < a (i+1) := lt_of_not_ge fun e => hr.not_ge ((hh hi hxy).mpr e)
  simp only [shift, ht i hi x hl hr, ht i hi y hy₁ hy₂]
  ring

theorem cut_id : CutFor (1 : Equiv.Perm Point) ∅ := by
  intro x y _
  simp [shift]

end IET35
