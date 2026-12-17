import IET35.Cuts
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
A polynomial dictionary for all cuts of a word ball.
Only the cardinalities of lists of sums enter the estimates.
-/
set_option autoImplicit false
noncomputable section
namespace IET35
open Classical Finset Entropy

namespace Dictionary

def forms (v : Finset ℝ) (n : ℕ) : Finset ℝ :=
  univ.image (fun k : v → Fin (n+1) => ∑ a : v, ((k a).val : ℝ) * a.val)

theorem forms_card (v : Finset ℝ) (n : ℕ) :
    (forms v n).card ≤ (n+1)^v.card := by
  apply card_image_le.trans
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, le_refl]

theorem forms_zero (v : Finset ℝ) (n : ℕ) : (0 : ℝ) ∈ forms v n := by
  exact mem_image.mpr ⟨fun _ => 0, mem_univ _, by simp⟩

variable {v : Finset ℝ} {x a : ℝ} {n m : ℕ}

theorem forms_mono (h : n ≤ m) : forms v n ⊆ forms v m := by
  intro z hz
  obtain ⟨k, _, rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨fun b => ⟨(k b).val, (k b).isLt.trans_le (Nat.succ_le_succ h)⟩,
    mem_univ _, rfl⟩

theorem forms_add (ha : a ∈ v) (hx : x ∈ forms v n) :
    a + x ∈ forms v (n+1) := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp hx
  let b : v := ⟨a, ha⟩
  let k' : v → Fin (n+1+1) := fun y =>
    ⟨(k y).val + if y = b then 1 else 0, by have := (k y).isLt; split <;> omega⟩
  refine mem_image.mpr ⟨k', mem_univ _, ?_⟩
  change (∑ y : v, ((k' y).val : ℝ) * y.val) = _
  simp only [k', Nat.cast_add, add_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [ite_mul, b]

def locReal (s : Finset Point) (v : Finset ℝ) (n : ℕ) : Finset ℝ :=
  (s ×ˢ forms v n).image (fun p => p.1.val - p.2)

def loc (s : Finset Point) (v : Finset ℝ) (n : ℕ) : Finset Point :=
  (locReal s v n).preimage (@Subtype.val ℝ (fun y => 0 ≤ y ∧ y < 1)) Subtype.val_injective.injOn

theorem loc_spec {s : Finset Point} {z : Point} :
    z ∈ loc s v n ↔ ∃ y ∈ s, ∃ d ∈ forms v n, y.val - d = z.val := by
  simp [loc, locReal, mem_preimage, and_assoc]

theorem loc_mono {s : Finset Point} (h : n ≤ m) : loc s v n ⊆ loc s v m := by
  intro z hz
  obtain ⟨y, hy, d, hd, e⟩ := loc_spec.mp hz
  exact loc_spec.mpr ⟨y, hy, d, forms_mono h hd, e⟩

theorem loc_card (s : Finset Point) (v : Finset ℝ) (n : ℕ) :
    (loc s v n).card ≤ s.card * (n+1)^v.card := by
  calc
    _ ≤ (locReal s v n).card := by
      apply card_le_card_of_injOn (fun z : Point => z.val)
      · exact fun _ hz => mem_preimage.mp hz
      · exact Subtype.val_injective.injOn
    _ ≤ (s ×ˢ forms v n).card := card_image_le
    _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_left _ (forms_card ..)

abbrev Letter := Bool × Bool

def basic (p : Bool → Equiv.Perm Point) (l : Letter) : Equiv.Perm Point :=
  bif l.2 then p l.1 else (p l.1)⁻¹

theorem common (p : Bool → Equiv.Perm Point) (hp : ∀ i, IsIET (p i)) :
    ∃ (s : Finset Point) (v : Finset ℝ),
      ∀ l : Letter, CutFor (basic p l) s ∧ ∀ x, shift (basic p l) x ∈ v := by
  have ha (l : Letter) : ∃ t, CutFor (basic p l) t := by
    obtain ⟨i, b⟩ := l
    obtain ⟨u, hu⟩ := (hp i).hasCuts
    cases b
    · exact ⟨_, hu.inverse⟩
    · exact ⟨_, hu⟩
  choose t ht using ha
  let s := univ.biUnion t
  let v := univ.biUnion (fun l => (starts s).image (shift (basic p l)))
  refine ⟨s, v, ?_⟩
  intro l
  have h : CutFor (basic p l) s :=
    (ht l).mono (fun _ hx => mem_biUnion.mpr ⟨l, mem_univ _, hx⟩)
  refine ⟨h, fun x => ?_⟩
  obtain ⟨b, hb, hbx, hxb⟩ := cell_exists s x
  exact mem_biUnion.mpr ⟨l, mem_univ _, mem_image.mpr ⟨b, hb, h (same_of_cell hbx hxb)⟩⟩

theorem list_book {p : Bool → Equiv.Perm Point} {s : Finset Point}
    (h : ∀ l, CutFor (basic p l) s ∧ ∀ z, shift (basic p l) z ∈ v)
    (L : List Letter) :
    ∃ r : Finset Point, CutFor (L.map (basic p)).prod r ∧
      r.card ≤ s.card * L.length ∧ r ⊆ loc s v L.length ∧
      ∀ z, shift (L.map (basic p)).prod z ∈ forms v L.length := by
  induction L with
  | nil =>
    refine ⟨∅, by simpa using cut_id, by simp, empty_subset _, ?_⟩
    intro z
    simpa [shift] using forms_zero v 0
  | cons l L ih =>
    obtain ⟨r, hr, hsize, hloc, hform⟩ := ih
    let f := (L.map (basic p)).prod
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨r ∪ s.image f.symm, hr.comp (h l).1, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le ..).trans (Nat.add_le_add hsize card_image_le)
    · intro z hz
      rcases mem_union.mp hz with h'|h'
      · exact loc_mono (Nat.le_succ _) (hloc h')
      obtain ⟨b, hb, rfl⟩ := mem_image.mp h'
      refine loc_spec.mpr ⟨b, hb, shift f (f.symm b), forms_mono (Nat.le_succ _) (hform _), ?_⟩
      simp [shift]
    · intro z
      have eq : shift (basic p l * f) z = shift (basic p l) (f z) + shift f z := by
        simp only [shift, Equiv.Perm.mul_apply]
        ring
      rw [eq]
      exact forms_add ((h l).2 _) (hform _)

end Dictionary

open Dictionary

theorem book_exists (p : Bool → Equiv.Perm Point) (hp : ∀ i, IsIET (p i)) :
    Nonempty (Book (evaluate p)) := by
  obtain ⟨s, v, h⟩ := common p hp
  have each (w : Word) :
      ∃ r : Finset Point, CutFor (evaluate p w) r ∧
      r.card ≤ s.card * wl w ∧ r ⊆ loc s v (wl w) ∧
      ∀ z, shift (evaluate p w) z ∈ forms v (wl w) := by
    have eq : evaluate p w = (w.toWord.map (basic p)).prod := by
      calc
        evaluate p w = evaluate p (FreeGroup.mk w.toWord) := by rw [FreeGroup.mk_toWord]
        _ = _ := FreeGroup.lift_mk
    rw [eq]
    exact list_book h w.toWord
  choose r hr using each
  refine ⟨{ C := s.card+1, d := s.card+v.card, Cpos := Nat.succ_pos _
            cuts := r, correct := fun w => (hr w).1
            size := fun w => (hr w).2.1.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
            points := loc s v, offsets := forms v
            points_bound := ?_, offsets_bound := ?_
            has_point := fun w _ he => (hr w).2.2.1.trans (loc_mono he)
            has_offset := fun w _ he x => forms_mono he ((hr w).2.2.2 x) }⟩
  · intro n
    rw [pow_add]
    refine (loc_card ..).trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) _))
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  · intro n
    exact (forms_card ..).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))

theorem Book.poly {ρ : Action} (B : Book ρ) : PolyAction ρ := by
  refine ⟨B.d + 1, fun n => ⟨?_, ?_⟩⟩
  · refine ⟨starts (B.points n), ?_, ?_⟩
    · apply (card_insert_le ..).trans
      rw [pow_succ]
      have h := B.points_bound n
      have hp : 0 < (n+2)^B.d := by positivity
      nlinarith
    intro w hw hx
    apply Equiv.ext
    intro x
    obtain ⟨a, ha, hax, hxa⟩ := cell_exists (B.points n) x
    have he := B.correct w (same_mono (B.has_point w n hw) (same_of_cell hax hxa))
    exact shift_eq_zero_iff.mp (he.symm.trans (shift_eq_zero_iff.mpr (hx a ha)))
  · intro x
    let V := (B.offsets n).image (fun d => d + x.val)
    let U := V.preimage (@Subtype.val ℝ (fun y => 0 ≤ y ∧ y < 1)) Subtype.val_injective.injOn
    refine ⟨U, ?_, ?_⟩
    · have hcard : U.card ≤ V.card := by
        apply card_le_card_of_injOn (fun z : Point => z.val)
        · exact fun _ hz => mem_preimage.mp hz
        · exact Subtype.val_injective.injOn
      exact hcard.trans (card_image_le.trans ((B.offsets_bound n).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))
    intro w hw
    exact mem_preimage.mpr (mem_image.mpr
      ⟨shift (ρ w) x, B.has_offset w n hw x, by simp [shift]⟩)

private theorem positive_reduced (l : List Bool) :
    FreeGroup.IsReduced (l.map (fun i => (i, true))) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.isChain_cons_cons]
      exact ⟨fun _ => rfl, ih⟩

theorem many_words (N : ℕ) :
    ∃ W : Finset Word, W.card = 2^N ∧ ∀ w ∈ W, wl w ≤ N := by
  let f (a : Fin N → Bool) := FreeGroup.mk ((List.ofFn a).map (fun b => (b, true)))
  have hf (a : Fin N → Bool) :
      (f a).toWord = (List.ofFn a).map (fun b => (b, true)) := by
    rw [show f a = _ from rfl, FreeGroup.toWord_mk, (positive_reduced _).reduce_eq]
  have hinj : Function.Injective f := by
    intro a b hab
    have e := congrArg (fun w : Word => w.toWord) hab
    change (f a).toWord = (f b).toWord at e
    rw [hf, hf] at e
    apply List.ofFn_injective
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) e
  refine ⟨univ.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    simp [Fintype.card_fun]
  intro w hw
  obtain ⟨a, -, rfl⟩ := mem_image.mp hw
  simp [wl, hf]

end IET35
