import IET35.Base

/-! Finitely additive probabilities suffice throughout the argument. -/
set_option autoImplicit false
noncomputable section
namespace IET35
namespace Mean
variable (μ : Mean) {E F : Set Point}

@[simp] theorem empty : μ ∅ = 0 := by
  have h := μ.add (E := ∅) (F := ∅) (by simp)
  simp only [Set.union_self] at h
  linarith

theorem diff (h : F ⊆ E) : μ (E \ F) = μ E - μ F := by
  have he := μ.add (Set.disjoint_sdiff_right (s := F) (t := E))
  rw [Set.union_sdiff_cancel h] at he
  linarith

theorem mono (h : E ⊆ F) : μ E ≤ μ F :=
  sub_nonneg.mp ((μ.diff h) ▸ μ.nonneg (F \ E) : 0 ≤ μ F - μ E)

theorem le_one (E : Set Point) : μ E ≤ 1 :=
  (μ.mono (Set.subset_univ E)).trans_eq μ.univ

theorem union_le (E F : Set Point) : μ (E ∪ F) ≤ μ E + μ F := by
  have he := μ.add (Set.disjoint_sdiff_right (s := E) (t := F))
  rw [Set.union_sdiff_self] at he
  rw [he]
  exact add_le_add le_rfl (μ.mono Set.sdiff_subset)

theorem diff_le (E F : Set Point) : μ (E \ F) ≤ μ E := μ.mono Set.sdiff_subset

theorem inter_add_diff (E F : Set Point) : μ (E ∩ F) + μ (E \ F) = μ E := by
  rw [← μ.add (by exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2)]
  rw [Set.inter_union_sdiff]

@[simp] theorem compl (E : Set Point) : μ Eᶜ = 1 - μ E := by
  have eq : Eᶜ = Set.univ \ E := by ext x; simp
  rw [eq, μ.diff (Set.subset_univ E), μ.univ]

theorem le_diff_add (E F : Set Point) : μ E ≤ μ (E \ F) + μ F := by
  have h := μ.mono (Set.inter_subset_right (s := E) (t := F))
  linarith [μ.inter_add_diff E F]

theorem diff_swap (h : μ E = μ F) : μ (E \ F) = μ (F \ E) := by
  have he := μ.inter_add_diff F E
  rw [Set.inter_comm] at he
  linarith [μ.inter_add_diff E F]

variable {ι : Type*}

theorem biUnion_le (s : Finset ι) (A : ι → Set Point) :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (μ.union_le ..).trans (add_le_add le_rfl ih)

theorem biUnion (s : Finset ι) (A : ι → Set Point)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, μ.add]
    · rw [ih (fun i hi j hj => h i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj))]
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (h a (by simp) j (Finset.mem_insert_of_mem hj)
        (fun e => ha (e ▸ hj))) hx hxj

theorem iUnion_le [Fintype ι] (A : ι → Set Point) :
    μ (⋃ i, A i) ≤ ∑ i, μ (A i) := by simpa using μ.biUnion_le Finset.univ A

theorem iUnion [Fintype ι] (A : ι → Set Point)
    (h : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    μ (⋃ i, A i) = ∑ i, μ (A i) := by
  simpa using μ.biUnion Finset.univ A (fun i _ j _ => h i j)

end Mean

theorem Invariant.image {μ : Mean} {ρ : Action} (hi : Invariant μ ρ) (w : Word)
    (E : Set Point) : μ (ρ w '' E) = μ E := by
  rw [Equiv.image_eq_preimage_symm]
  simpa using hi w⁻¹ E

end IET35
