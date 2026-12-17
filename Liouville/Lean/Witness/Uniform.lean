import Problem

/-!
Uniform walks obtained by assigning each base step a prescribed number of
distinct lifts. Vertical steps include every nonidentity element of the
finite factor. After adding a holding term to each harmonic equation,
the vertical sum is the same throughout a fiber.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Cayley

open Classical Finset

variable {K : Type}

/-- The uniform law on a finite set, with the empty set giving the zero measure. -/
def uniform (T : Finset K) : K →₀ ℝ where
  support := T
  toFun x := if x ∈ T then 1 / (T.card : ℝ) else 0
  mem_support_toFun x := by
    by_cases hx : x ∈ T
    · have ht : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x,hx⟩)
      simp [hx, ht]
    · simp [hx]

theorem support_uniform (T : Finset K) : (uniform T).support = T := rfl

theorem uniform_mem {T : Finset K} {x : K} (hx : x ∈ T) :
    uniform T x = 1 / (T.card : ℝ) := ite_eq_left hx

theorem uniform_notMem {T : Finset K} {x : K} (hx : x ∉ T) :
    uniform T x = 0 := ite_eq_right hx

theorem admissible_uniform [Group K] {T : Finset K} (hn : T.Nonempty)
    (hi : ∀ x ∈ T, x * x = 1) (hg : Subgroup.closure (↑T : Set K) = ⊤) :
    Admissible (uniform T) := by
  have ht : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hn)
  refine ⟨?_, ?_, ?_, hg⟩
  · intro x
    by_cases hx : x ∈ T
    · rw [uniform_mem hx]
      positivity
    · rw [uniform_notMem hx]
  · rw [support_uniform, sum_congr rfl (fun _ hx => uniform_mem hx), sum_const,
      nsmul_eq_mul, one_div, mul_inv_cancel₀ ht]
  · intro x
    by_cases hx : x ∈ T
    · rw [inv_eq_of_mul_eq_one_right (hi x hx)]
    have hy : x⁻¹ ∉ T := by
      intro hy
      have he := inv_eq_of_mul_eq_one_right (hi x⁻¹ hy)
      rw [inv_inv] at he
      exact hx (he.symm ▸ hy)
    rw [uniform_notMem hx, uniform_notMem hy]

private theorem uniform_eq_iff {T : Finset K} (hn : T.Nonempty) (r : ℝ) (f : K → ℝ) :
    r = (∑ s ∈ (uniform T).support, uniform T s * f s) ↔
      (T.card : ℝ) * r = ∑ s ∈ T, f s := by
  have ht : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hn)
  rw [support_uniform, sum_congr rfl (fun s hs => congrArg (· * f s) (uniform_mem hs)),
    ← mul_sum, one_div, ← div_eq_inv_mul, eq_div_iff ht, mul_comm r]

variable {G V : Type} [Group G] [CommGroup V] [Fintype V]

/-- All nontrivial vertical steps, and a set of lifts of each base step. -/
def bundle (S : Finset G) (F : G → Finset V) : Finset (G × V) :=
  ({1} ×ˢ (univ.erase 1)) ∪ S.biUnion (fun s => {s} ×ˢ F s)

theorem mem_bundle {S : Finset G} {F : G → Finset V} {s : G} {v : V} :
    (s,v) ∈ bundle S F ↔ (s = 1 ∧ v ≠ 1) ∨ (s ∈ S ∧ v ∈ F s) := by
  simp only [bundle, mem_union, mem_product, mem_singleton, mem_erase, mem_univ, and_true,
    mem_biUnion]
  simp

private theorem sum_bundle {S : Finset G} {F : G → Finset V} (h1 : 1 ∉ S)
    (f : G × V → ℝ) :
    f (1,1) + (∑ z ∈ bundle S F, f z) =
      (∑ v : V, f (1,v)) + ∑ s ∈ S, ∑ v ∈ F s, f (s,v) := by
  have hd : Disjoint ({1} ×ˢ (univ.erase 1))
      (S.biUnion fun s => {s} ×ˢ F s) := by
    apply disjoint_left.mpr
    rintro ⟨s,v⟩ hs ht
    have he : s = 1 := mem_singleton.mp (mem_product.mp hs).1
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp ht
    have he' : s = t := mem_singleton.mp (mem_product.mp hm).1
    exact h1 ((he'.symm.trans he) ▸ ht)
  have hp : (↑S : Set G).PairwiseDisjoint (fun s => {s} ×ˢ F s) := by
    intro s _ t _ hst
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hs ht
    have he : u = s := mem_singleton.mp (mem_product.mp hs).1
    have he' : u = t := mem_singleton.mp (mem_product.mp ht).1
    exact hst (he.symm.trans he')
  rw [bundle, sum_union hd, sum_biUnion hp]
  simp only [sum_product, sum_singleton]
  rw [← add_assoc, add_sum_erase univ (fun v => f (1,v)) (mem_univ 1)]

variable {p : G →₀ ℝ} {F : G → Finset V} {D : ℝ}

omit [Group G] [CommGroup V] [Fintype V] in
private theorem sum_lifts (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g)
    (h : G → ℝ) :
    (∑ s ∈ p.support, ∑ _ ∈ F s, h s) = D * ∑ s ∈ p.support, p s * h s := by
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_const, nsmul_eq_mul, hc s hs, mul_assoc]

omit [CommGroup V] [Fintype V] in
private theorem sum_lifts_const (ha : Admissible p)
    (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g) (c : ℝ) :
    (∑ s ∈ p.support, ∑ _ ∈ F s, c) = D * c := by
  rw [sum_lifts hc (fun _ => c), ← sum_mul, ha.2.1, one_mul]

theorem card_bundle (ha : Admissible p) (h1 : 1 ∉ p.support)
    (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g) :
    1 + ((bundle p.support F).card : ℝ) = (Fintype.card V : ℝ) + D := by
  have h := sum_bundle (F := F) h1 (fun _ => 1)
  rw [sum_lifts_const ha hc] at h
  simpa using h

private theorem bundle_nonempty (ha : Admissible p) (hn : p.support.Nonempty)
    (hd : 0 < D) (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g) :
    (bundle p.support F).Nonempty := by
  obtain ⟨s,hs⟩ := hn
  have hp : 0 < p s := lt_of_le_of_ne (ha.1 s) (Finsupp.mem_support_iff.mp hs).symm
  have hf : 0 < ((F s).card : ℝ) := (hc s hs).symm ▸ mul_pos hd hp
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (F s).card by exact_mod_cast hf)
  exact ⟨(s,v), mem_bundle.mpr (.inr ⟨hs,hv⟩)⟩

/-- The unnormalized harmonic equation with one holding term added. -/
private def balanced (S : Finset G) (F : G → Finset V) (D : ℝ)
    (f : G × V → ℝ) (x : G) (v : V) : Prop :=
  ((Fintype.card V : ℝ) + D) * f (x,v) =
    (∑ u : V, f (x,u)) + ∑ s ∈ S, ∑ u ∈ F s, f (x*s,v*u)

private theorem bundle_eq_iff (ha : Admissible p) (h1 : 1 ∉ p.support)
    (hn : p.support.Nonempty) (hd : 0 < D)
    (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g)
    (f : G × V → ℝ) (x : G) (v : V) :
    f (x,v) = (∑ t ∈ (uniform (bundle p.support F)).support,
      uniform (bundle p.support F) t * f ((x,v) * t)) ↔
      balanced p.support F D f x v := by
  have h := sum_bundle (F := F) h1 (fun z => f ((x,v)*z))
  have hv : (∑ u : V, f (x,v*u)) = ∑ u : V, f (x,u) :=
    Equiv.sum_comp (Equiv.mulLeft v) (fun u => f (x,u))
  simp only [Prod.mk_mul_mk, mul_one, hv] at h
  rw [uniform_eq_iff (bundle_nonempty ha hn hd hc) _ (fun z => f ((x,v)*z)),
    balanced, ← card_bundle ha h1 hc, add_mul, one_mul, ← h, add_right_inj]

private theorem balanced_project_iff (hd : 0 < D)
    (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g)
    {f : G × V → ℝ} {h : G → ℝ} (he : ∀ x v, f (x,v) = h x) (x : G) (v : V) :
    balanced p.support F D f x v ↔ h x = ∑ s ∈ p.support, p s * h (x*s) := by
  simp only [balanced, he]
  rw [sum_lifts hc (fun s => h (x*s)), sum_const, card_univ, nsmul_eq_mul,
    add_mul, add_right_inj, mul_right_inj' hd.ne']

/-- In a difference of two equations the vertical sums cancel. The remaining
terms have total coefficient `D` against `card V + D` on the left. -/
private theorem fiber_constant (ha : Admissible p) (hd : 0 < D)
    (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g)
    {f : G × V → ℝ} {C : ℝ} (hb : ∀ z, |f z| ≤ C)
    (hf : ∀ x v, balanced p.support F D f x v) (x : G) (v w : V) :
    f (x,v) = f (x,w) := by
  let T := Set.range (fun z : G × V × V => f (z.1,z.2.1) - f (z.1,z.2.2))
  have hbounded : BddAbove T := by
    refine ⟨C+C, ?_⟩
    rintro _ ⟨⟨y,a,b⟩, rfl⟩
    exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hb _) (hb _)))
  have hle (y : G) (a b : V) : f (y,a) - f (y,b) ≤ sSup T :=
    le_csSup hbounded ⟨(y,a,b), rfl⟩
  have hv : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hp := add_pos hv hd
  have hm : sSup T ≤ D * sSup T / ((Fintype.card V : ℝ) + D) := by
    apply csSup_le (show T.Nonempty from ⟨_, (x,v,w), rfl⟩)
    rintro _ ⟨⟨y,a,b⟩, rfl⟩
    dsimp only
    apply (le_div_iff₀ hp).mpr
    have ha' := hf y a
    have hb' := hf y b
    unfold balanced at ha' hb'
    rw [mul_comm, mul_sub, ha', hb', add_sub_add_left_eq_sub, ← sum_sub_distrib,
      ← sum_lifts_const ha hc (sSup T)]
    refine sum_le_sum fun s _ => ?_
    rw [← sum_sub_distrib]
    exact sum_le_sum fun u _ => hle (y*s) (a*u) (b*u)
  have hz : sSup T ≤ 0 := by
    have hm' := (le_div_iff₀ hp).mp hm
    rw [mul_comm, add_mul] at hm'
    exact nonpos_of_mul_nonpos_right (add_le_iff_nonpos_left.mp hm') hv
  exact le_antisymm (sub_nonpos.mp ((hle x v w).trans hz))
    (sub_nonpos.mp ((hle x w v).trans hz))

/-- The uniform walk on the bundle has the same Liouville property as
the base walk. No assumption about generation by the lifts is needed. -/
theorem bundle_iff (ha : Admissible p) (h1 : 1 ∉ p.support) (hn : p.support.Nonempty)
    (hd : 0 < D) (hc : ∀ g ∈ p.support, ((F g).card : ℝ) = D * p g) :
    Liouville (uniform (bundle p.support F)) ↔ Liouville p := by
  constructor
  · rintro h f ⟨C,hC⟩ hf x y
    let g := fun z : G × V => f z.1
    refine h g ⟨C, fun z => hC z.1⟩ ?_ (x,1) (y,1)
    rintro ⟨z,v⟩
    apply (bundle_eq_iff ha h1 hn hd hc g z v).mpr
    exact (balanced_project_iff hd hc (f := g) (h := f) (fun _ _ => rfl) z v).mpr (hf z)
  · rintro h f ⟨C,hC⟩ hf ⟨x,v⟩ ⟨y,w⟩
    have he (z : G) (u : V) := (bundle_eq_iff ha h1 hn hd hc f z u).mp (hf (z,u))
    let g := fun z : G => f (z,1)
    have hfg (z : G) (u : V) : f (z,u) = g z := fiber_constant ha hd hc hC he z u 1
    rw [hfg, hfg]
    exact h g ⟨C, fun z => hC (z,1)⟩
      (fun z => (balanced_project_iff hd hc hfg z 1).mp (he z 1)) x y

end LiouvilleProblem.Cayley
