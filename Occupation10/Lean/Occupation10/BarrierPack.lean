import Occupation10.Dilation

/-! Packing translates along a word crossing a displacement ball. -/
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace Occupation10.Barrier
variable {G : Type} [Group G] {S : Finset G} {v : G →₀ ℝ} {a b r : ℝ}

theorem member (hv : ‖v‖ = 1) (hr : r ≤ 1) {x : G} :
    x ∈ dball v r ↔ ‖rho x v - v‖ ≤ r :=
  mem_dball (by rwa [hv]) (norm_pos_iff.mp (by rw [hv]; exact one_pos))

theorem crossing (ha : 0 < a) (hr : 0 ≤ r)
    (hgen : ∀ s ∈ S, ‖rho s v - v‖ ≤ a)
    (w : List G) (hw : ∀ s ∈ w, s ∈ S) (h : r ≤ ‖rho w.prod v - v‖) :
    ∃ g : G, r ≤ ‖rho g v - v‖ ∧ ‖rho g v - v‖ ≤ r+a := by
  induction w with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · exact h
    · simp; linarith
  | cons s w ih =>
    by_cases hw' : r ≤ ‖rho w.prod v - v‖
    · exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hw'
    · refine ⟨(s::w).prod, h, ?_⟩
      rw [List.prod_cons]
      exact (disp_mul_le v s w.prod).trans (by
        linarith only [hw', hgen s (hw s (List.mem_cons_self ..))])

theorem pack [Infinite G] (hS : Marks S) (hv : ‖v‖ = 1)
    (ha : 0 < a) (hb : b ≤ 1) (hgen : ∀ s ∈ S, ‖rho s v - v‖ ≤ a)
    (N : ℕ) (hN : (4*(N:ℝ)+2)*a ≤ b) :
    N * (dball v a).card ≤ (dball v b).card := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (dball v b)
  rw [member hv hb] at hx
  obtain ⟨w, hw, rfl⟩ := hS.2.2 x
  have centers (i : Fin N) :
      ∃ g : G, 4*(i.val : ℝ)*a ≤ ‖rho g v - v‖ ∧
        ‖rho g v - v‖ ≤ 4*(i.val : ℝ)*a + a := by
    apply crossing ha (by positivity) hgen w hw
    have h : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    linarith only [hN, ha, hx, mul_le_mul_of_nonneg_right h ha.le]
  choose g hg hg' using centers
  let f : Fin N × G → G := fun p => g p.1 * p.2
  have bounds (i : Fin N) {y : G} (hy : y ∈ dball v a) :
      4*(i.val : ℝ)*a-a ≤ ‖rho (g i * y) v - v‖ ∧
      ‖rho (g i * y) v - v‖ ≤ 4*(i.val : ℝ)*a+2*a := by
    have hh := disp_mul_le v (g i * y) y⁻¹
    rw [mul_inv_cancel_right, disp_inv] at hh
    constructor
    · linarith only [hh, hg i, dball_disp hy]
    · linarith only [disp_mul_le v (g i) y, hg' i, dball_disp hy]
  have sep {i j : Fin N} (hij : i < j) {y z : G} (hy : y ∈ dball v a) (hz : z ∈ dball v a) :
      ‖rho (g i * y) v - v‖ < ‖rho (g j * z) v - v‖ := by
    have h : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith only [ha, (bounds i hy).2, (bounds j hz).1, mul_le_mul_of_nonneg_right h ha.le]
  let T := (Finset.univ : Finset (Fin N)) ×ˢ dball v a
  have hmap : Set.MapsTo f ↑T ↑(dball v b) := by
    rintro ⟨i,y⟩ hp
    have hy := (Finset.mem_product.mp hp).2
    have h : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    exact (member hv hb).mpr ((bounds i hy).2.trans (by
      linarith only [hN, mul_le_mul_of_nonneg_right h ha.le]))
  have hinj : Set.InjOn f ↑T := by
    rintro ⟨i,y⟩ hp ⟨j,z⟩ hq he
    have hy := (Finset.mem_product.mp hp).2
    have hz := (Finset.mem_product.mp hq).2
    change g i * y = g j * z at he
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((sep h hy hz).ne (congrArg (fun u => ‖rho u v - v‖) he))
    · exact Prod.ext rfl (mul_left_cancel he)
    · exact False.elim ((sep h hz hy).ne (congrArg (fun u => ‖rho u v - v‖) he.symm))
  simpa only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card_of_injOn f hmap hinj

end Occupation10.Barrier
