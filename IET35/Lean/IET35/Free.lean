import IET35.Length
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic.Group

/-! Quantitative consequences of cyclic reduction and the centralizer theorem. -/
set_option autoImplicit false
noncomputable section
namespace IET35
open FreeGroup

theorem word_pow_ne_one {u : Word} (hu : u ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    u ^ n ≠ 1 := by
  intro h
  exact hu (HasUniqueRoots.pow_left_injective hn (h.trans (one_pow n).symm))

theorem wl_pow_formula (u : Word) (n : ℕ) (hn : n ≠ 0) :
    wl (u ^ n) = (reduceCyclically.conjugator u.toWord).length +
      (n * (reduceCyclically u.toWord).length +
        (reduceCyclically.conjugator u.toWord).length) := by
  simp [wl, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord, hn]

theorem core_pos {u : Word} (hu : u ≠ 1) :
    0 < (reduceCyclically u.toWord).length := by
  by_contra! h
  have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have hw := congrArg FreeGroup.mk
    (reduceCyclically.conj_conjugator_reduceCyclically u.toWord)
  rw [he, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel, mk_toWord] at hw
  exact hu hw.symm

theorem wl_zpow (u : Word) (i : ℤ) : wl (u ^ i) = wl (u ^ i.natAbs) := by
  rcases Int.natAbs_eq i with h | h
  · exact congrArg wl ((congrArg (fun n : ℤ => u ^ n) h).trans (zpow_natCast ..))
  · rw [congrArg (fun n : ℤ => u ^ n) h, zpow_neg, wl_inv, zpow_natCast]

theorem natAbs_le_wl_zpow {u : Word} (hu : u ≠ 1) (i : ℤ) :
    i.natAbs ≤ wl (u ^ i) := by
  rw [wl_zpow]
  by_cases h : i.natAbs = 0
  · simp [h]
  rw [wl_pow_formula u _ h]
  have := Nat.mul_le_mul_left i.natAbs (core_pos hu)
  omega

private theorem zpow_conj_le {c x : Word} (hc : c ≠ 1) {i j : ℤ}
    (hi : i ≠ 0) (hj : j ≠ 0) (h : c ^ i = x * c ^ j * x⁻¹) :
    i.natAbs ≤ j.natAbs := by
  let n := 2 * wl x + 1
  have hn : n ≠ 0 := by unfold n; omega
  have hi' : i.natAbs ≠ 0 := by simpa
  have hj' : j.natAbs ≠ 0 := by simpa
  have he : wl (c ^ (i.natAbs * n)) ≤ wl x + wl (c ^ (j.natAbs * n)) + wl x := by
    have eq (k : ℤ) : wl (c ^ (k.natAbs * n)) = wl ((c ^ k)^n) := by
      rw [← zpow_natCast (c ^ k), ← zpow_mul, wl_zpow, Int.natAbs_mul, Int.natAbs_natCast]
    rw [eq, eq, h, conj_pow]
    refine (wl_mul_le ..).trans ?_
    rw [wl_inv]
    exact Nat.add_le_add_right (wl_mul_le ..) _
  rw [wl_pow_formula _ _ (mul_ne_zero hi' hn), wl_pow_formula _ _ (mul_ne_zero hj' hn)] at he
  by_contra! hgt
  have hm := Nat.mul_le_mul_right n hgt
  rw [Nat.succ_mul] at hm
  have hm' := Nat.mul_le_mul_right (reduceCyclically c.toWord).length hm
  rw [Nat.add_mul] at hm'
  have hp := Nat.mul_le_mul_left n (core_pos hc)
  unfold n at *
  omega

/-- If a conjugate commutes with the original word, the conjugator commutes too. -/
theorem comm_of_conj {u x : Word} (hu : u ≠ 1)
    (h : Commute u (x * u * x⁻¹)) : Commute x u := by
  obtain ⟨c, j, i, hj, hi⟩ := IsFreeGroup.commute_iff_exists_zpow.mp h
  have hc : c ≠ 1 := fun e => hu (by rw [hj, e, one_zpow])
  have hj' : j ≠ 0 := fun e => hu (by rw [hj, e, zpow_zero])
  have hi' : i ≠ 0 := by
    intro e
    rw [e, zpow_zero] at hi
    have ha := mul_inv_eq_one.mp hi
    exact hu (mul_left_cancel (ha.trans (mul_one x).symm))
  have a : c ^ i = x * c ^ j * x⁻¹ := by rw [← hj, hi]
  have b : c ^ j = x⁻¹ * c ^ i * (x⁻¹)⁻¹ := by rw [a]; group
  have ht := Nat.le_antisymm (zpow_conj_le hc hi' hj' a) (zpow_conj_le hc hj' hi' b)
  have hc₂ : Commute (x ^ 2) u := by
    have hex : x ^ 2 * u * (x ^ 2)⁻¹ = u := by
      rw [show x ^ 2 * u * (x ^ 2)⁻¹ = x * (x * u * x⁻¹) * x⁻¹ by simp [pow_two, mul_assoc]]
      rcases Int.natAbs_eq_natAbs_iff.mp ht with e | e
      · rw [e, ← hj] at hi
        rw [hi, hi]
      · rw [e, zpow_neg, ← hj] at hi
        rw [hi, ← show (x * u * x⁻¹)⁻¹ = x * u⁻¹ * x⁻¹ by group, hi, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.mp hex)
  by_cases hx : x = 1
  · simp [hx]
  exact IsFreeGroup.commute_trans ((Commute.refl x).pow_right 2) hc₂
    (word_pow_ne_one hx (by decide))

theorem not_both_gens : ¬ Commute (FreeGroup.of false) (FreeGroup.of true) := by
  intro h
  have hh := FreeGroup.mem_zpowers_of_iff.mp (FreeGroup.commute_of_iff.mp h)
  have hf := hh (true, true) (by simp)
  cases hf

theorem pickComm : PickComm := by
  intro u v hu hv
  by_contra! h
  have h0 : Commute u v := by simpa using h 1 (by simp)
  have f (a : Bool) : Commute (FreeGroup.of a) u := by
    apply comm_of_conj hu
    exact IsFreeGroup.commute_trans h0 (h _ (by cases a <;> simp)).symm hv
  exact not_both_gens (IsFreeGroup.commute_trans (f false) (f true).symm hu)

theorem keep_comm {u v : Word} (h : ¬ Commute v u) {n : ℕ} (hn : n ≠ 0) :
    ¬ Commute (u * v ^ n * u⁻¹ * (v ^ n)⁻¹) u := by
  have hu : u ≠ 1 := fun h' => h (by simp [h'])
  have hv : v ≠ 1 := fun h' => h (by simp [h'])
  intro he
  have hc : Commute ((v^n) * u * (v^n)⁻¹) u := by
    have ht := ((Commute.refl u).inv_left.mul_left he).inv_left
    rw [show (u⁻¹ * (u * v ^ n * u⁻¹ * (v ^ n)⁻¹))⁻¹ =
      v ^ n * u * (v ^ n)⁻¹ by group] at ht
    exact ht
  exact h (IsFreeGroup.commute_trans ((Commute.refl v).pow_right n)
    (comm_of_conj hu hc.symm) (word_pow_ne_one hv hn))


/-- Within a length ball, a cyclic centralizer is covered by the corresponding
finite lists of positive and negative powers of a generator. -/
theorem centralCover {v : Word} (hv : v ≠ 1) (n : ℕ) :
    ∃ s : Finset Word, s.card ≤ 2 * (n + 1) ∧
      ∀ w : Word, wl w ≤ n → Commute w v → w ∈ s := by
  obtain ⟨g, hg⟩ := IsFreeGroup.isCyclic_centralizer hv
  let c : Word := g.val
  have hp (w : Word) (h : Commute w v) : ∃ j : ℤ, c^j = w := by
    obtain ⟨i, hi⟩ := hg ⟨w, Subgroup.mem_centralizer_singleton_iff.mpr h⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hc : c ≠ 1 := by
    intro h
    obtain ⟨i, hi⟩ := hp _ (Commute.refl v)
    rw [h, one_zpow] at hi
    exact hv hi.symm
  let a := (Finset.range (n+1)).image (fun j : ℕ => c ^ j)
  let b := (Finset.range (n+1)).image (fun j : ℕ => (c ^ j)⁻¹)
  refine ⟨a ∪ b, ?_, ?_⟩
  · have ha : a.card ≤ n+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have hb : b.card ≤ n+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    exact (Finset.card_union_le a b).trans (by omega)
  intro w hw h
  obtain ⟨i, rfl⟩ := hp w h
  have hi : i.natAbs ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((natAbs_le_wl_zpow hc i).trans hw))
  apply Finset.mem_union.mpr
  rcases Int.natAbs_eq i with e | e
  · exact Or.inl (Finset.mem_image.mpr ⟨i.natAbs, hi, by rw [← zpow_natCast, ← e]⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨i.natAbs, hi, by rw [← zpow_natCast, ← zpow_neg, ← e]⟩)

end IET35
