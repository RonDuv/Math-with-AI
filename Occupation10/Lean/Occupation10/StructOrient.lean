import Occupation10.StructLine

/-! On an approximate line, two far-apart translates of a finite orbit have opposite orientations. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural.Mark
variable {G : Type} [Group G] (m : Mark G)

theorem translation_bounds {e n : ℕ} {f : G → ℕ}
    (hf : ∀ x : G, m.d 1 x ≤ n → ∀ y : G, m.d 1 y ≤ n → m.Approx e f x y)
    {a h x : G} (ha : m.d 1 a ≤ n) (hah : m.d 1 (a*h) ≤ n) (hax : m.d 1 (a*x) ≤ n)
    (hfar : m.d 1 x + 2*e < m.d 1 h) :
    (f a ≤ f (a*h) →
      f (a*x) + m.d x h ≤ f (a*h)+e ∧ f (a*h) ≤ f (a*x) + m.d x h + e) ∧
    (¬ f a ≤ f (a*h) →
      f (a*h) + m.d x h ≤ f (a*x)+e ∧ f (a*x) ≤ f (a*h) + m.d x h + e) := by
  have hax' := hf _ ha _ hax
  have hah' := hf _ ha _ hah
  have hxh := hf _ hax _ hah
  simp only [Approx,right_step,left] at hax' hah' hxh
  omega

theorem pair_displacement {e n : ℕ} {f : G → ℕ}
    (hf : ∀ x : G, m.d 1 x ≤ n → ∀ y : G, m.d 1 y ≤ n → m.Approx e f x y)
    {a b h x : G} (ha : m.d 1 a ≤ n) (hb : m.d 1 b ≤ n)
    (hah : m.d 1 (a*h) ≤ n) (hbh : m.d 1 (b*h) ≤ n)
    (hax : m.d 1 (a*x) ≤ n) (hbx : m.d 1 (b*x) ≤ n)
    (hfar : m.d 1 x + 2*e < m.d 1 h)
    (hs : f a ≤ f (a*h) ↔ f b ≤ f (b*h)) :
    f (a*x) + f b ≤ f (b*x) + f a + 4*e ∧
    f (b*x) + f a ≤ f (a*x) + f b + 4*e := by
  have hax' := m.translation_bounds hf ha hah hax hfar
  have hbx' := m.translation_bounds hf hb hbh hbx hfar
  have hah' := hf _ ha _ hah
  have hbh' := hf _ hb _ hbh
  simp only [Approx,right_step] at hah' hbh'
  by_cases hdir : f a ≤ f (a*h)
  · have h1 := hax'.1 hdir
    have h2 := hbx'.1 (hs.mp hdir)
    omega
  · have h1 := hax'.2 hdir
    have h2 := hbx'.2 (mt hs.mpr hdir)
    omega

theorem opposite {e n R : ℕ} {f : G → ℕ}
    (hf : ∀ x : G, m.d 1 x ≤ n → ∀ y : G, m.d 1 y ≤ n → m.Approx e f x y)
    {a b h : G} (ha : m.d 1 a ≤ R) (hb : m.d 1 b ≤ R)
    (hn : 2*R + m.d 1 h ≤ n) (hfar : R + 2*e < m.d 1 h)
    (hab : 5*e < m.d a b)
    (E : Finset G) (he : E.Nonempty) (heR : ∀ x ∈ E, m.d 1 x ≤ R)
    (hec : ∀ x ∈ E, a⁻¹*b*x ∈ E) :
    ¬ (f a ≤ f (a*h) ↔ f b ≤ f (b*h)) := by
  intro hs
  have hh : ∀ x ∈ E, f (a*x) + f b ≤ f (b*x) + f a + 4*e ∧
      f (b*x) + f a ≤ f (a*x) + f b + 4*e := by
    intro x hx
    have hd := heR x hx
    apply m.pair_displacement hf (by omega) (by omega) _ _ _ _ (by omega) hs
    · exact (m.mul_le _ _).trans (by omega)
    · exact (m.mul_le _ _).trans (by omega)
    · exact (m.mul_le _ _).trans (by omega)
    · exact (m.mul_le _ _).trans (by omega)
  obtain ⟨u,hu,hmin⟩ := E.exists_min_image (fun x => f (a*x)) he
  obtain ⟨v,hv,hmax⟩ := E.exists_max_image (fun x => f (a*x)) he
  have hu' := hmin _ (hec _ hu)
  have hv' := hmax _ (hec _ hv)
  rw [← mul_assoc a (a⁻¹*b) u,mul_inv_cancel_left] at hu'
  rw [← mul_assoc a (a⁻¹*b) v,mul_inv_cancel_left] at hv'
  have hu1 := (hh u hu).2
  have hv1 := (hh v hv).1
  have hab' := hf a (by omega) b (by omega)
  unfold Approx at hab'
  omega

theorem orbit {a b : G} {k : ℕ} (hk : 0 < k) (he : (a⁻¹*b)^k = 1) :
    ∃ E : Finset G, E.Nonempty ∧ ∀ x ∈ E, a⁻¹*b*x ∈ E := by
  let g := a⁻¹*b
  refine ⟨(range k).image (fun i : ℕ => g^i),
    ⟨_,mem_image_of_mem _ (mem_range.mpr hk)⟩,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_range] at hi
  change g * g^i ∈ _
  rw [← pow_succ']
  by_cases h : i+1 < k
  · exact mem_image_of_mem _ (mem_range.mpr h)
  · have h' : i+1 = k := by omega
    exact mem_image.mpr ⟨0,mem_range.mpr hk,by rw [h',pow_zero]; exact he.symm⟩

theorem infinite_order [Infinite G] {r : ℕ} (hr : 2 ≤ r) (hn : m.Narrow r) :
    ∃ u : G, ∀ k : ℕ, 0 < k → u^k ≠ 1 := by
  by_contra! hper
  let e := 50*r
  obtain ⟨a,ha⟩ := m.exists_far (5*e+1)
  obtain ⟨b,hb⟩ := m.exists_far (5*e+1 + m.d 1 a)
  have hab : 5*e < m.d a b := by have := m.tri 1 a b; omega
  obtain ⟨i,hi,hei⟩ := hper (1⁻¹*a)
  obtain ⟨j,hj,hej⟩ := hper (1⁻¹*b)
  obtain ⟨k,hk,hek⟩ := hper (a⁻¹*b)
  obtain ⟨A,hA,hAc⟩ := orbit hi hei
  obtain ⟨B,hB,hBc⟩ := orbit hj hej
  obtain ⟨C,hC,hCc⟩ := orbit hk hek
  let S := insert a (insert b (A ∪ B ∪ C))
  obtain ⟨x,_,hmax⟩ := S.exists_max_image (m.d 1) ⟨a,mem_insert_self _ _⟩
  let R := m.d 1 x
  have haR : m.d 1 a ≤ R := hmax _ (by simp [S])
  have hbR : m.d 1 b ≤ R := hmax _ (by simp [S])
  have hoR : m.d 1 1 ≤ R := by simp
  obtain ⟨h,hh⟩ := m.exists_far (R+2*e+1)
  obtain ⟨f,hf⟩ := m.approximate hr hn (2*R + m.d 1 h)
  change ∀ x : G, _ → ∀ y : G, _ → m.Approx e f x y at hf
  have hh' : R+2*e < m.d 1 h := hh
  have h1 := m.opposite hf hoR haR le_rfl hh' ha A hA
    (fun y hy => hmax y (by simp [S,hy])) hAc
  have h2 := m.opposite hf hoR hbR le_rfl hh' (by omega) B hB
    (fun y hy => hmax y (by simp [S,hy])) hBc
  have h3 := m.opposite hf haR hbR le_rfl hh' hab C hC
    (fun y hy => hmax y (by simp [S,hy])) hCc
  tauto

end Occupation10.Structural.Mark
