module

public import Exterior.Bounded

/-! # Diagonal reduction by degree-preserving changes of coordinates -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix
noncomputable section

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι]

private def permute (σ : Equiv.Perm ι) : Matrix ι ι (RatFunc k) :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private theorem bdd_permute (σ : Equiv.Perm ι) :
    Bdd (permute (k := k) σ) := by
  intro i j
  by_cases h : σ i = j
  · simp [permute, h]
  · simp [permute, h]

variable [Fintype ι]

private theorem permute_mul (σ : Equiv.Perm ι) (M : Matrix ι ι (RatFunc k)) (i j : ι) :
    (permute (k := k) σ * M) i j = M (σ i) j := by
  simp [Matrix.mul_apply, permute, ite_mul]

private theorem good_permute (σ : Equiv.Perm ι) :
    Good (permute (k := k) σ) := by
  refine ⟨bdd_permute σ, permute σ.symm, bdd_permute _, ?_, ?_⟩
  · ext i j
    rw [permute_mul]
    simp [permute, Matrix.one_apply]
  · ext i j
    rw [permute_mul]
    simp [permute, Matrix.one_apply]

private theorem good_shear {x y : ι → RatFunc k}
    (hx : ∀ i, x i ∈ boundedRing k) (hy : ∀ i, y i ∈ boundedRing k)
    (hxy : y ⬝ᵥ x = 0) : Good (1 - vecMulVec x y) := by
  have he : Bdd (vecMulVec x y) := fun i j => (boundedRing k).mul_mem (hx i) (hy j)
  have hs : vecMulVec x y * vecMulVec x y = 0 := by
    rw [vecMulVec_mul_vecMulVec, hxy, zero_smul, vecMulVec_zero]
  refine ⟨by rw [sub_eq_add_neg]; exact bdd_one.add he.neg, 1 + vecMulVec x y,
    bdd_one.add he, ?_, ?_⟩
  · simp only [mul_add, sub_mul, mul_one, one_mul, hs]
    abel
  · simp only [mul_sub, add_mul, mul_one, one_mul, hs]
    abel

omit [Fintype ι] in
private theorem single_bdd (a i : ι) : (Pi.single a 1 : ι → RatFunc k) i ∈ boundedRing k := by
  by_cases hi : i = a <;> simp [hi]

private def clearLeft (a : ι) (x : ι → RatFunc k) : Matrix ι ι (RatFunc k) :=
  1 - vecMulVec x (Pi.single a 1)

private def clearRight (a : ι) (y : ι → RatFunc k) : Matrix ι ι (RatFunc k) :=
  1 - vecMulVec (Pi.single a 1) y

private theorem clearLeft_mul (a : ι) (x : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (i j : ι) :
    (clearLeft a x * M) i j = M i j - x i * M a j := by
  rw [clearLeft, sub_mul, one_mul, vecMulVec_mul, single_vecMul]
  simp [vecMulVec_apply]

private theorem mul_clearRight (a : ι) (y : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (i j : ι) :
    (M * clearRight a y) i j = M i j - M i a * y j := by
  rw [clearRight, mul_sub, mul_one, mul_vecMulVec, mulVec_single]
  simp [vecMulVec_apply]

private def Outside (s : Finset ι) (M : Matrix ι ι (RatFunc k)) : Prop :=
  ∀ i j, i ≠ j → M i j ≠ 0 → i ∈ s ∧ j ∈ s

private theorem clear_pivot {s : Finset ι} {M : Matrix ι ι (RatFunc k)}
    (hM : Outside s M) (a : ι) (ha : a ∈ s) (hne : M a a ≠ 0)
    (hmax : ∀ i ∈ s, ∀ j ∈ s, M i j ≠ 0 → (M i j).intDegree ≤ (M a a).intDegree) :
    ∃ P Q : Matrix ι ι (RatFunc k), Good P ∧ Good Q ∧ Outside (s.erase a) (P*M*Q) := by
  let x : ι → RatFunc k := fun i => if i = a then 0 else M i a / M a a
  let y : ι → RatFunc k := fun i => if i = a then 0 else M a i / M a a
  have hxa : x a = 0 := by simp [x]
  have hya : y a = 0 := by simp [y]
  have hx : ∀ i, x i ∈ boundedRing k := by
    intro i
    by_cases hi : i = a
    · simp [x, hi]
    by_cases h : M i a = 0
    · simp [x, h]
    rw [mem_boundedRing]
    simp only [x, ite_eq_right hi, RatFunc.intDegree_div h hne]
    exact sub_nonpos.mpr (hmax i (hM i a hi h).1 a ha h)
  have hy : ∀ j, y j ∈ boundedRing k := by
    intro j
    by_cases hj : j = a
    · simp [y, hj]
    by_cases h : M a j = 0
    · simp [y, h]
    rw [mem_boundedRing]
    simp only [y, ite_eq_right hj, RatFunc.intDegree_div h hne]
    exact sub_nonpos.mpr (hmax a ha j (hM a j (Ne.symm hj) h).2 h)
  have hleft : Good (clearLeft a x) :=
    good_shear hx (single_bdd a) (by simp [hxa])
  have hright : Good (clearRight a y) :=
    good_shear (single_bdd a) hy (by simp [hya])
  refine ⟨clearLeft a x, clearRight a y, hleft, hright, ?_⟩
  intro i j hij hij'
  rw [mul_clearRight, clearLeft_mul, clearLeft_mul] at hij'
  have hi : i ≠ a := by
    rintro rfl
    apply hij'
    rw [hxa, zero_mul, zero_mul, sub_zero, sub_zero]
    simp [y, Ne.symm hij, hne, mul_div_cancel₀]
  have hj : j ≠ a := by
    rintro rfl
    apply hij'
    rw [hya, mul_zero, sub_zero]
    simp [x, hij, hne]
  have hij0 : M i j ≠ 0 ∨ M i a ≠ 0 ∧ M a j ≠ 0 := by
    by_cases hn : M i j = 0
    · right
      constructor
      · intro he
        exact hij' (by simp [x, he, hn])
      · intro he
        exact hij' (by simp [y, he, hn])
    exact Or.inl hn
  have hs : i ∈ s ∧ j ∈ s := by
    rcases hij0 with h | ⟨h, h'⟩
    · exact hM i j hij h
    · exact ⟨(hM i a hi h).1, (hM a j (Ne.symm hj) h').2⟩
  exact ⟨Finset.mem_erase.mpr ⟨hi, hs.1⟩, Finset.mem_erase.mpr ⟨hj, hs.2⟩⟩

private theorem permute_pivot {s : Finset ι} {M : Matrix ι ι (RatFunc k)}
    (hM : Outside s M) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hne : M a b ≠ 0)
    (hmax : ∀ i ∈ s, ∀ j ∈ s, M i j ≠ 0 → (M i j).intDegree ≤ (M a b).intDegree) :
    ∃ P Q : Matrix ι ι (RatFunc k), Good P ∧ Good Q ∧ Outside (s.erase b) (P*M*Q) := by
  let σ := Equiv.swap b a
  let R := permute (k := k) σ
  have hb' : (R*M) b b = M a b := by rw [permute_mul]; simp [σ]
  have hs : ∀ i, σ i ∈ s ↔ i ∈ s := by
    intro i
    by_cases h1 : i = b
    · simp [h1, σ, ha, hb]
    by_cases h2 : i = a
    · simp [h2, σ, ha, hb]
    rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hR : Outside s (R*M) := by
    intro i j hij hz
    rw [permute_mul] at hz
    by_cases h : σ i = j
    · have hi : i ∈ s := by
        by_cases h1 : i = b
        · exact h1.symm ▸ hb
        by_cases h2 : i = a
        · exact h2.symm ▸ ha
        exact False.elim (hij ((Equiv.swap_apply_of_ne_of_ne h1 h2).symm.trans h))
      exact ⟨hi, h ▸ (hs i).mpr hi⟩
    exact ⟨(hs i).mp (hM _ _ h hz).1, (hM _ _ h hz).2⟩
  have hRmax : ∀ i ∈ s, ∀ j ∈ s, (R*M) i j ≠ 0 →
      ((R*M) i j).intDegree ≤ ((R*M) b b).intDegree := by
    intro i hi j hj hx
    rw [hb', permute_mul]
    rw [permute_mul] at hx
    exact hmax _ ((hs i).mpr hi) j hj hx
  obtain ⟨P, Q, hp, hq, he⟩ :=
    clear_pivot hR b hb (by rw [hb']; exact hne) hRmax
  exact ⟨P*R, Q, hp.mul (good_permute σ), hq, by rw [mul_assoc P]; exact he⟩

private theorem reduce_aux (s : Finset ι) (M : Matrix ι ι (RatFunc k))
    (hM : Outside s M) :
    ∃ (P Q : Matrix ι ι (RatFunc k)) (d : ι → RatFunc k),
      Good P ∧ Good Q ∧ P * M * Q = diagonal d := by
  classical
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    let t := (s ×ˢ s).filter fun p : ι × ι => M p.1 p.2 ≠ 0
    by_cases ht : t.Nonempty
    · obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
        Finset.exists_max_image t (fun p => (M p.1 p.2).intDegree) ht
      obtain ⟨hab, hne⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨P, Q, hP, hQ, hpq⟩ := permute_pivot hM (a := a) (b := b) ha hb hne
        (fun i hi j hj hz => hmax (i,j)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hz⟩))
      obtain ⟨P', Q', d, hP', hQ', he⟩ := ih (s.erase b) (Finset.erase_ssubset hb) _ hpq
      exact ⟨P'*P, Q*Q', d, hP'.mul hP, hQ.mul hQ', by simpa only [mul_assoc] using he⟩
    · refine ⟨1, 1, fun i => M i i, good_one, good_one, ?_⟩
      rw [one_mul, mul_one]
      ext i j
      by_cases he : i = j
      · subst j; simp
      rw [diagonal_apply, ite_eq_right he]
      by_contra hz
      exact ht ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hM i j he hz), hz⟩⟩

/-- Diagonal reduction by changes of coordinates invertible over the bounded ring. -/
theorem diagonal_reduction (M : Matrix ι ι (RatFunc k)) :
    ∃ (P Q : Matrix ι ι (RatFunc k)) (d : ι → RatFunc k),
      Good P ∧ Good Q ∧ P * M * Q = diagonal d :=
  reduce_aux Finset.univ M (fun i j _ _ => ⟨Finset.mem_univ i, Finset.mem_univ j⟩)

end

end LiouvilleProblem.Exterior
