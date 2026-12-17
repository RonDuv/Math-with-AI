import OutF3.Nielsen.Equations
import OutF3.Nielsen.Shorten
import Mathlib.Data.Fintype.Card

/-!
Oriented free bases are indexed by actual automorphisms of the rank-three
free group. The terminal vertices for descent are precisely signed permutations.
-/

set_option autoImplicit false

namespace OutF3.Nielsen

open List
open FreeGroup hiding map_one map_mul map_inv

def entry (f : MulAut W) (x : Letter) := f (gen x)

@[simp] theorem entry_bar (f : MulAut W) (x : Letter) :
    entry f (bar x) = (entry f x)⁻¹ := by simp [entry]

theorem entry_ne_one (f : MulAut W) (x : Letter) : entry f x ≠ 1 := by
  intro h
  exact gen_ne_one x (f.injective (h.trans (map_one f).symm))

theorem entry_injective (f : MulAut W) : Function.Injective (entry f) :=
  f.injective.comp gen_injective

@[simp] theorem entry_signed (f : MulAut W) (p : S) (x : Letter) :
    entry (f * signed p) x = entry f (p.1 x) := by simp [entry]

theorem entry_E_self (f : MulAut W) {x y : Letter} (h : x.1 ≠ y.1) :
    entry (f * E x y) x = (entry f y)⁻¹ * entry f x := by
  rw [entry, MulAut.mul_apply, E_self h, map_mul, map_inv]
  rfl

theorem entry_E_right (f : MulAut W) {x y : Letter} (h : x.1 ≠ y.1) :
    entry (f * E (bar x) y) x = entry f x * entry f y := by
  rw [entry, MulAut.mul_apply, E_right h, map_mul]
  rfl

theorem entry_E_other (f : MulAut W) {x u : Letter} (h : u.1 ≠ x.1) (y : Letter) :
    entry (f * E x y) u = entry f u := by
  rw [entry, MulAut.mul_apply, E_other h]
  rfl

theorem wt_entry_iff (f : MulAut W) (x y : Letter) :
    wt (entry f x) = wt (entry f y) ↔ x.1 = y.1 := by
  constructor
  · intro h
    rcases wt_eq h with he | he
    · exact congrArg Prod.fst (entry_injective f he)
    · rw [← entry_bar] at he
      exact (congrArg Prod.fst (entry_injective f he)).trans (bar_fst y)
  · intro h
    rcases eq_or_eq_bar h with he | he <;> simp [he]

theorem size_E_word {x y : Letter} (h : x.1 ≠ y.1) : size ((gen y)⁻¹ * gen x) = 2 := by
  change size (mk [bar y, x]) = 2
  have hred : IsReduced [bar y, x] :=
    isReduced_cons_cons.mpr ⟨fun he => False.elim (h he.symm), IsReduced.singleton⟩
  rw [size, toWord_mk, hred.reduce_eq]
  rfl

theorem wt_entry_changed (f : MulAut W) {x y : Letter} (h : x.1 ≠ y.1) :
    wt (entry (f * E x y) x) ≠ wt (entry f x) := by
  intro he
  rw [entry, MulAut.mul_apply, E_self h, entry] at he
  have hs := size_E_word h
  rcases wt_eq he with he | he
  · rw [f.injective he, size_gen] at hs
    contradiction
  · rw [← map_inv] at he
    rw [f.injective he, size_inv, size_gen] at hs
    contradiction

/-- A descending move requires the multiplier and the new entry to have
strictly smaller weight than the entry being shortened. -/
structure Down (f : MulAut W) (x y : Letter) : Prop where
  valid : x.1 ≠ y.1
  below : Below (entry f y) (entry f x)

def Terminal (f : MulAut W) := ∀ x y, ¬ Down f x y

theorem terminal_signed (p : S) : Terminal (signed p) := by
  intro x y h
  have hx := h.below.diff
  simp only [entry, signed_gen] at hx
  apply hx.not_ge
  exact (wt_lt_of_size_lt (by
    rw [size_gen, size_E_word ((act_fst_iff p x y).not.mpr h.valid)]
    decide)).le

namespace Terminal

variable {f : MulAut W}

theorem determine (h : Terminal f) {x y : Letter} {w : List Letter}
    (hx : pref (entry f x) <+: w) (hy : pref (entry f y) <+: w) : x = y := by
  rcases lt_trichotomy (wt (entry f x)) (wt (entry f y)) with hlt | he | hgt
  · exact False.elim (h y x ⟨Ne.symm ((wt_entry_iff _ _ _).not.mp hlt.ne),
      Below.of_prefix hlt (entry_ne_one _ _) (pref_mono hlt hx hy)⟩)
  · rcases eq_or_eq_bar ((wt_entry_iff _ _ _).mp he) with he | he
    · exact he
    · rw [he, entry_bar] at hx
      exact False.elim (no_common_inv (entry_ne_one _ _) hy hx)
  · exact False.elim (h x y ⟨Ne.symm ((wt_entry_iff _ _ _).not.mp hgt.ne),
      Below.of_prefix hgt (entry_ne_one _ _) (pref_mono hgt hy hx)⟩)

/-- Products of the entries along reduced words start with the preferred
prefix of the first entry. -/
theorem pref_mk (h : Terminal f) (x : Letter) (u : List Letter) (hu : IsReduced (x :: u)) :
    pref (entry f x) <+: (f (mk (x :: u))).toWord := by
  induction u generalizing x with
  | nil => exact pref_prefix (entry f x)
  | cons y u ih =>
    rw [show mk (x :: y :: u) = gen x * mk (y :: u) by rfl, map_mul]
    apply pref_mul (entry_ne_one f x)
    rw [← entry_bar]
    intro hi
    obtain ⟨hne, htail⟩ := isReduced_cons_cons.mp hu
    have hy := h.determine hi (ih y htail)
    subst y
    exact ne_bar x (Prod.ext rfl (hne rfl))

theorem contains_singleton (h : Terminal f) (t : Letter) :
    ∃ x, pref (entry f x) = [t] := by
  obtain ⟨Y, hY⟩ := f.surjective (gen t)
  have hval : f (mk Y.toWord) = gen t := by rw [mk_toWord, hY]
  have hr := isReduced_toWord (x := Y)
  cases he : Y.toWord with
  | nil =>
    rw [he, ← one_eq_mk, map_one] at hval
    exact False.elim (gen_ne_one t hval.symm)
  | cons x u =>
    rw [he] at hval hr
    have hp := h.pref_mk x u hr
    rw [hval, toWord_gen] at hp
    exact ⟨x, hp.eq_of_length (by rw [pref_length, pref_singleton (entry_ne_one _ _) hp,
      length_singleton])⟩

theorem cut_eq (h : Terminal f) (x : Letter) : cut (entry f x) = 1 := by
  obtain ⟨g, hg⟩ := Classical.skolem.mp h.contains_singleton
  have hi : Function.Injective g := by
    intro t u he
    exact singleton_inj.mp (by rw [← hg t, ← hg u, he])
  obtain ⟨t, rfl⟩ := Finite.surjective_of_injective hi x
  exact pref_singleton (entry_ne_one _ _) (by rw [hg])

theorem entry_singleton (h : Terminal f) (x : Letter) : ∃ t, entry f x = gen t := by
  have hs := cut_add_inv (entry_ne_one f x)
  rw [← entry_bar, h.cut_eq, h.cut_eq] at hs
  have hl : size (entry f x) = 1 := by omega
  obtain ⟨t, ht⟩ := length_eq_one_iff.mp hl
  exact ⟨t, toWord_injective (ht.trans (toWord_gen _).symm)⟩

theorem signed_basis (h : Terminal f) : ∃ p : S, f = signed p := by
  obtain ⟨g, hg⟩ := Classical.skolem.mp h.entry_singleton
  have hi : Function.Injective g := by
    intro x y he
    apply entry_injective f
    rw [hg, hg, he]
  let p := Equiv.ofBijective g ⟨hi, Finite.surjective_of_injective hi⟩
  have hp : p ∈ S := by
    intro x
    change g (bar x) = bar (g x)
    apply gen_injective
    rw [gen_bar, ← hg, ← hg, entry_bar]
  refine ⟨⟨p, hp⟩, ext_aut (fun x => ?_)⟩
  rw [signed_gen]
  exact hg x

end Terminal

end OutF3.Nielsen
