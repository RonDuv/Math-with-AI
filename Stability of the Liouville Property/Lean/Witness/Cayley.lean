import Witness.Small
import Witness.Uniform
import Witness.Multiplicity

/-! Adding the product of two existing generators to a simple Cayley
walk. The second generator can be taken central. The two directions of
change use separate choices of the group and generating set. -/

set_option autoImplicit false
open Classical Finset
namespace LiouvilleProblem
namespace Cayley

variable {G V : Type} [Group G] [CommGroup V] [Fintype V]
variable {S : Finset G} {F H : G → Finset V}

/-- A change of a Boolean property along the inclusion of two finite sets
occurs at some one-element extension, with the smaller endpoint retained. -/
theorem first_change {K : Type} (P : Finset K → Prop) {A B : Finset K}
    (h : A ⊆ B) (ha : P A) (hb : ¬ P B) :
    ∃ (U : Finset K) (y : K), A ⊆ U ∧ U ⊆ B ∧ y ∈ B ∧ y ∉ U ∧ P U ∧ ¬ P (insert y U) := by
  by_contra! rule
  have path (T : Finset K) (ht : T ⊆ B) : P (A ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simpa using ha
    | @insert y T _ ih =>
      have hT := (subset_insert y T).trans ht
      have h₁ := ih hT
      rw [union_insert]
      by_cases hy : y ∈ A ∪ T
      · rwa [insert_eq_of_mem hy]
      · exact rule _ _ subset_union_left (union_subset h hT) (ht (mem_insert_self _ _)) hy h₁
  exact hb (by simpa only [union_eq_right.mpr h] using path B (Subset.refl _))

theorem bundle_mono (hle : ∀ s ∈ S, F s ⊆ H s) : bundle S F ⊆ bundle S H := by
  rintro ⟨s,v⟩ hx
  rw [mem_bundle] at hx ⊢
  exact hx.imp_right fun h => ⟨h.1,hle s h.1 h.2⟩

theorem bundle_sq (hs : ∀ s ∈ S, s*s = 1) (hv : ∀ v : V, v*v = 1) :
    ∀ z ∈ bundle S F, z*z = 1 := by
  rintro ⟨s,v⟩ hx
  rw [Prod.mk_mul_mk,hv]
  rcases mem_bundle.mp hx with ⟨rfl,_⟩ | ⟨h,_⟩
  · rw [one_mul]
    rfl
  · rw [hs _ h]
    rfl

theorem bundle_no_id (h : 1 ∉ S) : (1 : G × V) ∉ bundle S F := by
  intro hx
  rcases mem_bundle.mp (show ((1:G),(1:V)) ∈ bundle S F from hx) with a|a
  · exact a.2 rfl
  · exact h a.1

theorem bundle_generates (hs : Subgroup.closure (↑S : Set G) = ⊤)
    (hf : ∀ s ∈ S, (F s).Nonempty) :
    Subgroup.closure (↑(bundle S F) : Set (G × V)) = ⊤ := by
  let K := Subgroup.closure (↑(bundle S F) : Set (G × V))
  have hV (v : V) : ((1:G),v) ∈ K := by
    by_cases hx : v = 1
    · subst v
      exact K.one_mem
    · exact Subgroup.subset_closure (mem_bundle.mpr (Or.inl ⟨rfl,hx⟩))
  have hG : (⊤ : Subgroup G) ≤ K.comap (MonoidHom.inl G V) := by
    rw [← hs, Subgroup.closure_le]
    intro s h
    obtain ⟨v,hv⟩ := hf s h
    have hz : (s,v) ∈ K := Subgroup.subset_closure (mem_bundle.mpr (Or.inr ⟨h,hv⟩))
    change (s,(1:V)) ∈ K
    simpa using K.mul_mem hz (hV v⁻¹)
  apply top_unique
  rintro ⟨s,v⟩ _
  have hz : (s,1) ∈ K := hG (Subgroup.mem_top s)
  simpa using K.mul_mem hz (hV v)

/-- Every newly available lift is an old lift times a nonidentity
central element already in the smaller set. -/
theorem two_steps (hf : ∀ s ∈ S, (F s).Nonempty) {y : G × V}
    (hy : y ∈ bundle S H) (hn : y ∉ bundle S F) :
    ∃ a ∈ bundle S F, ∃ b ∈ bundle S F, (∀ z, z*b = b*z) ∧ a*b = y := by
  obtain ⟨s,v⟩ := y
  rcases mem_bundle.mp hy with h | h
  · exact (hn (mem_bundle.mpr (Or.inl h))).elim
  obtain ⟨w,hw⟩ := hf s h.1
  have hx : w⁻¹ * v ≠ 1 := by
    intro he
    have he' := inv_mul_eq_one.mp he
    exact hn (mem_bundle.mpr (Or.inr ⟨h.1,he' ▸ hw⟩))
  refine ⟨(s,w),mem_bundle.mpr (Or.inr ⟨h.1,hw⟩),
    (1,w⁻¹*v),mem_bundle.mpr (Or.inl ⟨rfl,hx⟩),?_,?_⟩
  · rintro ⟨t,u⟩
    simp only [Prod.mk_mul_mk,one_mul,mul_one,mul_comm u]
  · simp


end Cayley

open Cayley Reduction Tensor.Schedule

/-- Simple walks on a Cayley graph before and after a single extra
matching. Taking b central makes the new generator the product of
two commuting old generators. -/
def MatchingChange (before : Prop) : Prop :=
  ∃ (K : Type) (_ : Group K) (S : Finset K) (a b : K),
    a ∈ S ∧ b ∈ S ∧ (∀ x : K, x*b = b*x) ∧ a*b ∉ S ∧
    1 ∉ insert (a*b) S ∧ (∀ x ∈ insert (a*b) S, x*x = 1) ∧
    Admissible (uniform S) ∧ Admissible (uniform (insert (a*b) S)) ∧
    (Liouville (uniform S) ↔ before) ∧
    (Liouville (uniform (insert (a*b) S)) ↔ ¬ before)

namespace Cayley
variable {G : Type} [Group G] {p q : G →₀ ℝ} {before : Prop}

/-- Realize comparable sets of lifts, then use the finite chain of
intermediate simple walks. The smaller lift already generates. -/
theorem matching (hp : Admissible p) (hq : Admissible q) (hs : p.support = q.support)
    (rp : ∀ x, RatReal (p x)) (rq : ∀ x, RatReal (q x)) (h1 : 1 ∉ p.support)
    (hi : ∀ x ∈ p.support, x*x = 1) (lp : Liouville p ↔ before)
    (lq : Liouville q ↔ ¬ before) : MatchingChange before := by
  obtain ⟨V,I,J,F,H,D,E,hv,hd,he,hf,hh,hle⟩ := nested_fibers hp hq hs rp rq
  let : DecidableEq (G × V) := fun a b => Classical.propDecidable (a = b)
  have hn : p.support.Nonempty :=
    nonempty_of_ne_empty (fun h => by have := hp.2.1; simp [h] at this)
  have hf' (s) (h : s ∈ p.support) : (F s).Nonempty := by
    have hpos := (hf s h).symm ▸ mul_pos hd (pos_of_mem hp h)
    rw [← card_pos]
    exact_mod_cast hpos
  have hfL := (bundle_iff hp h1 hn hd hf).trans lp
  have hhL := (bundle_iff hq (hs ▸ h1) (hs ▸ hn) he hh).trans lq
  rw [← hs] at hhL
  let P (T : Finset (G × V)) := Liouville (uniform T) ↔ before
  have hhN : ¬ P (bundle p.support H) := by
    intro h
    exact iff_not_self (h.symm.trans hhL)
  obtain ⟨T,y,ha,hb,hy,hny,ht,hy'⟩ := first_change P (bundle_mono hle) hfL hhN
  obtain ⟨a,ha',b,hb',hcomm,rfl⟩ := two_steps hf' hy (fun h => hny (ha h))
  have hs' : insert (a*b) T ⊆ bundle p.support H := insert_subset hy hb
  have hsquare := fun z hz => bundle_sq hi hv z (hs' hz)
  have hgen := bundle_generates hp.2.2.2 hf'
  have hfull (W : Finset (G × V)) (hw : T ⊆ W) (hw' : W ⊆ insert (a*b) T) :
      Admissible (uniform W) := by
    refine admissible_uniform ⟨a,hw (ha ha')⟩ (fun z hz => hsquare z (hw' hz)) ?_
    apply top_unique
    rw [← hgen]
    exact Subgroup.closure_mono (show (↑(bundle p.support F) : Set (G × V)) ⊆ ↑W
      from fun _ hx => hw (ha hx))
  refine ⟨G × V,inferInstance,T,a,b,ha ha',ha hb',hcomm,hny,
    fun hx => bundle_no_id h1 (hs' hx),hsquare,
    hfull T (Subset.refl _) (subset_insert _ _),
    hfull _ (subset_insert _ _) (Subset.refl _),ht,?_⟩
  change ¬ (Liouville _ ↔ before) at hy'
  constructor
  · intro hp hb
    exact hy' (iff_of_true hp hb)
  · intro hn
    exact by_contra fun h => hy' (iff_of_false h hn)

end Cayley

/-- The two directions may use different groups. -/
theorem matching_changes : MatchingChange True ∧ MatchingChange False := by
  obtain ⟨G,I,S,c,_,h1,_,hi,H⟩ := small_changes
  obtain ⟨p,w,hp,sp,hq,sq,rp,_,rq,_,_,lp,lq⟩ := H 2 (by norm_num)
  exact ⟨Cayley.matching hp hq (sp.trans sq.symm) rp rq (sp.symm ▸ h1)
    (sp.symm ▸ hi) (iff_true_intro lp) (iff_of_false lq (by simp)),
    Cayley.matching hq hp (sq.trans sp.symm) rq rp (sq.symm ▸ h1)
      (sq.symm ▸ hi) (iff_false_intro lq) (iff_of_true lp (by simp))⟩

end LiouvilleProblem
