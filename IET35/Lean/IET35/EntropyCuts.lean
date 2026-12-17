import IET35.Base
import IET35.EntropyCount

/-! Refining a common cut list by the cuts of a single permutation.
Each active cell is counted once, even when some listed cuts coincide. -/

set_option autoImplicit false
noncomputable section

namespace IET35.Entropy

open Classical Finset

variable {κ : Type} {S T : Finset Point} {E : κ → Set Point}
  {f g : Equiv.Perm Point} {x y a : Point}

def zeroPoint : Point := ⟨0, le_rfl, zero_lt_one⟩

def starts (S : Finset Point) : Finset Point := insert zeroPoint S

def active (S : Finset Point) (A : Set Point) : Finset Point :=
  (starts S).filter fun a => a ∈ A

theorem active_bound (S T : Finset Point) (A : Set Point) :
    (active (S ∪ T) A).card ≤
      S.card + 1 + (T.filter fun x => x ∈ A).card := by
  have h : active (S ∪ T) A ⊆ starts S ∪ (T.filter fun x => x ∈ A) := by
    intro a ha
    simp only [active, starts, mem_filter, mem_insert, mem_union] at ha ⊢
    rcases ha with ⟨(h|h|h), ha⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, ha⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) _))

def successors (S : Finset Point) (a : Point) : Finset ℝ :=
  insert 1 ((S.filter fun b => a < b).image Subtype.val)

theorem successors_nonempty (S : Finset Point) (a : Point) :
    (successors S a).Nonempty := ⟨1, mem_insert_self ..⟩

def right (S : Finset Point) (a : Point) : ℝ :=
  (successors S a).min' (successors_nonempty S a)

theorem right_le_one (S : Finset Point) (a : Point) : right S a ≤ 1 :=
  min'_le _ _ (mem_insert_self ..)

theorem right_gt (S : Finset Point) (a : Point) : a.val < right S a := by
  rw [right, lt_min'_iff]
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact a.property.2
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hb).2

theorem same_of_cell (hx : a ≤ x) (hr : x.val < right S a) :
    Same S a x := by
  intro b hb
  refine ⟨fun h => h.trans hx, ?_⟩
  intro hbx
  by_contra hab
  have he : b.val ∈ successors S a :=
    mem_insert_of_mem (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, lt_of_not_ge hab⟩, rfl⟩)
  exact not_le_of_gt hr ((min'_le _ _ he).trans hbx)

theorem cell_exists (S : Finset Point) (x : Point) :
    ∃ a ∈ starts S, a ≤ x ∧ x.val < right S a := by
  let s := (starts S).filter (· ≤ x)
  have hs : s.Nonempty :=
    ⟨zeroPoint, mem_filter.mpr ⟨mem_insert_self .., x.property.1⟩⟩
  let a := s.max' hs
  obtain ⟨ha, hax⟩ := mem_filter.mp (s.max'_mem hs)
  refine ⟨a, ha, hax, ?_⟩
  rw [right, lt_min'_iff]
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact x.property.2
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    obtain ⟨hbS, hab⟩ := mem_filter.mp hb
    by_contra h
    have hb' : b ∈ s := mem_filter.mpr ⟨mem_insert_of_mem hbS, le_of_not_gt h⟩
    exact not_le_of_gt hab (le_max' _ _ hb')

theorem same_mono (h : S ⊆ T) (hs : Same T x y) : Same S x y :=
  fun b hb => hs b (h hb)

/-- Record the shift at every active cell start. -/
def steps (S : Finset Point) (A : Set Point) (f : Equiv.Perm Point) :
    Finset (Point × ℝ) := (active S A).image fun a => (a, shift f a)

theorem mem_steps {A : Set Point} {d : ℝ} :
    (a,d) ∈ steps S A f ↔ a ∈ starts S ∧ a ∈ A ∧ shift f a = d := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hl, hr⟩ := mem_filter.mp hb
    exact ⟨hl, hr, rfl⟩
  · rintro ⟨h₁, h₂, rfl⟩
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨h₁, h₂⟩, rfl⟩

theorem steps_determine {A : Set Point} {U : Finset Point}
    (hf : CutFor f T) (hg : CutFor g U) (hA : CutsSet S A)
    (he : steps (S ∪ T) A f = steps (S ∪ U) A g) {x : Point} (hx : x ∈ A) :
    f x = g x := by
  obtain ⟨a, ha, hax, hxa⟩ := cell_exists (S ∪ T ∪ U) x
  have hc := same_of_cell hax hxa
  have hfa := hf (same_mono (fun _ h => mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h))) : T ⊆ S ∪ T ∪ U) hc)
  have hga := hg (same_mono (fun _ h => mem_union.mpr (Or.inr h) : U ⊆ S ∪ T ∪ U) hc)
  have haA := (hA (same_mono (by simp : S ⊆ S ∪ T ∪ U) hc)).mpr hx
  have hfg : shift f a = shift g a := by
    have ha' : a ∈ starts (S ∪ T) ∨ a ∈ starts (S ∪ U) := by
      simp only [starts, mem_insert, mem_union] at ha ⊢
      tauto
    rcases ha' with ha'|ha'
    · have hmem := (mem_steps.mpr ⟨ha', haA, rfl⟩ : (a, shift f a) ∈ steps (S ∪ T) A f)
      rw [he] at hmem
      exact (mem_steps.mp hmem).2.2.symm
    · have hmem := (mem_steps.mpr ⟨ha', haA, rfl⟩ : (a, shift g a) ∈ steps (S ∪ U) A g)
      rw [← he] at hmem
      exact (mem_steps.mp hmem).2.2
  exact Subtype.ext (sub_left_inj.mp ((hfa.symm.trans hfg).trans hga))

/-- The auxiliary default index is used only outside the union. -/
def mark (i : κ) (E : κ → Set Point) (x : Point) : κ :=
  if h : ∃ j, x ∈ E j then h.choose else i

theorem mem_mark (i : κ) (h : x ∈ ⋃ j, E j) : x ∈ E (mark i E x) := by
  have h' := Set.mem_iUnion.mp h
  rw [mark, dite_eq_left h']
  exact h'.choose_spec

theorem mark_eq (i : κ) {j : κ} (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (h : x ∈ E j) : mark i E x = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hd _ j hne) (mem_mark i (Set.mem_iUnion.mpr ⟨j, h⟩)) h

def mapped (i : κ) (E : κ → Set Point) (S : Finset Point) (f : Equiv.Perm Point)
    (a : Point) : Cell κ :=
  (mark i E a, a.val + shift f a, right S a + shift f a)

def cells (i : κ) (E : κ → Set Point) (S : Finset Point) (f : Equiv.Perm Point) :
    Finset (Cell κ) :=
  (active S (⋃ j, E j)).image (mapped i E S f)

theorem cells_proper (i : κ) (E : κ → Set Point) (S : Finset Point) (f : Equiv.Perm Point) :
    ∀ p ∈ cells i E S f, p.2.1 ≤ p.2.2 := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := mem_image.mp hp
  exact add_le_add_left (right_gt S a).le _

theorem cells_union (i j : κ) (hf : CutFor f T) (hE : ∀ j, CutsSet S (E j))
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j)) :
    unionCells (cells i E (S ∪ T) f) j = f '' E j := by
  have hs {a y : Point} (h : Same (S ∪ T) a y) : shift f a = shift f y :=
    hf (same_mono (subset_union_right ..) h)
  have hm {a y : Point} (h : Same (S ∪ T) a y) : a ∈ E j ↔ y ∈ E j :=
    hE j (same_mono (subset_union_left ..) h)
  ext x
  constructor
  · rintro ⟨p, hp, hj, hl, hr⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    change mark i E a = j at hj
    change a.val + shift f a ≤ x.val at hl
    change x.val < right (S ∪ T) a + shift f a at hr
    have ha' : a ∈ E j := hj ▸ mem_mark i (mem_filter.mp ha).2
    have hlo := (le_sub_iff_add_le.mpr hl)
    have hhi := (sub_lt_iff_lt_add.mpr hr)
    let y : Point := ⟨x.val - shift f a, a.property.1.trans hlo, hhi.trans_le (right_le_one ..)⟩
    have hc := same_of_cell (show a ≤ y from hlo) hhi
    refine ⟨y, (hm hc).mp ha', Subtype.ext ?_⟩
    have h := hs hc
    change shift f a = (f y).val - (x.val - shift f a) at h
    linarith
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hlo, hhi⟩ := cell_exists (S ∪ T) y
    have hc := same_of_cell hlo hhi
    have ha' := (hm hc).mpr hy
    have haa : a ∈ active (S ∪ T) (⋃ j, E j) :=
      mem_filter.mpr ⟨ha, Set.mem_iUnion.mpr ⟨j, ha'⟩⟩
    refine ⟨mapped i E (S ∪ T) f a, mem_image_of_mem _ haa, mark_eq i hd ha', ?_⟩
    change a.val + shift f a ≤ (f y).val ∧ (f y).val < right (S ∪ T) a + shift f a
    change a.val ≤ y.val at hlo
    rw [hs hc, shift]
    constructor <;> linarith

end IET35.Entropy
