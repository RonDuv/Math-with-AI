import OrderT.Tent

/-! The five families used for periodic fragmentation. The integer parameter
is kept fixed while the input varies. -/
set_option autoImplicit false

noncomputable section
namespace OrderT.Frag
open Arc

variable {F V H : Input → Lift}

def clip (F : Input → Lift) (j : ℤ) (X : Input) : ℝ :=
  max (-1/8) (min (1/8) (F X 0 - j/8))

theorem clip_mem (F : Input → Lift) (j : ℤ) (X : Input) :
    -(1/8) ≤ clip F j X ∧ clip F j X ≤ 1/8 := by
  unfold clip
  exact ⟨(by norm_num : -(1/8 : ℝ) ≤ -1/8).trans (le_max_left _ _),
    max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {j : ℤ} {X : Input} (hj : |F X 0 - j/8| ≤ 1/8) :
    clip F j X = F X 0 - j/8 := by
  obtain ⟨h,h'⟩ := abs_le.mp hj
  rw [clip, min_eq_right h', max_eq_right (by linarith)]

theorem clip_le (F : Input → Lift) (j : ℤ) (X Y : Input) :
    |clip F j X - clip F j Y| ≤ |F X 0 - F Y 0| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  rw [sub_sub_sub_cancel_right]

def shifted (F : Input → Lift) (j : ℤ) (X : Input) : Lift :=
  Lift.rot (clip F j X - F X 0) * F X

theorem shifted_zero (F : Input → Lift) (j : ℤ) (X : Input) :
    shifted F j X 0 = clip F j X := by
  rw [shifted, Lift.mul_apply, Lift.rot_apply]
  ring

theorem shifted_eq {j : ℤ} {X : Input} (hj : |F X 0 - j/8| ≤ 1/8) :
    F X = (Lift.rot (1/8)) ^ j * shifted F j X := by
  ext x
  simp only [shifted, Lift.rot_zpow, Lift.mul_apply, Lift.rot_apply, clip_eq hj]
  ring

theorem shifted_admissible (h : Admissible F) (j : ℤ) : Admissible (shifted F j) := by
  obtain ⟨L,C,hc,hb,hn⟩ := h
  refine ⟨1*L,3*C,by linarith,fun X => (Bi.rot _).mul (hb X),?_⟩
  intro X Y ε he hnear t
  have h₁ := abs_le.mp (hn X Y ε he hnear t)
  have h₂ := abs_le.mp (hn X Y ε he hnear 0)
  have h₃ := abs_le.mp ((clip_le F j X Y).trans (hn X Y ε he hnear 0))
  simp only [shifted, Lift.mul_apply, Lift.rot_apply]
  apply abs_le.mpr
  constructor <;> linarith

theorem removeZero (h : Admissible F) (j : ℤ) :
    ∃ A V : Input → Lift, Admissible A ∧ Admissible V ∧
      (∀ X, Supported (A X) (-1/4) (1/4)) ∧ (∀ X, V X 0 = 0) ∧
      ∀ X, |F X 0 - j/8| ≤ 1/8 → F X = (Lift.rot (1/8)) ^ j * A X * V X := by
  have hg := shifted_admissible h j
  obtain ⟨_,C,hc,_,hn⟩ := h
  have hv : Varies C (clip F j) :=
    fun X Y ε he hnear => (clip_le F j X Y).trans (hn X Y ε he hnear 0)
  obtain ⟨A,hA,ha⟩ := tents (a := -1/4) (c := 0) (b := 1/4) (δ := 1/8)
    (by norm_num) (by norm_num) (by norm_num) (clip F j) (by norm_num) hc
    (fun X => by constructor <;> linarith [clip_mem F j X]) hv
  refine ⟨A, fun X => (A X)⁻¹ * shifted F j X, hA, hA.inv.mul hg, fun X => (ha X).1, ?_, ?_⟩
  · intro X
    rw [Lift.mul_apply, shifted_zero, ← (ha X).2.2.1, Lift.inv_apply]
  · intro X hj
    rw [mul_assoc, mul_inv_cancel_left]
    exact shifted_eq hj


theorem middle (h : Admissible V) (hv : ∀ X, V X 0 = 0) :
    ∃ B C H : Input → Lift, Admissible B ∧ Admissible C ∧ Admissible H ∧
      (∀ X, Supported (B X) 0 (3/4)) ∧ (∀ X, Supported (C X) (1/4) 1) ∧
      (∀ X, H X 0 = 0) ∧ (∀ X, H X (1/2) = 1/2) ∧
      ∀ X, V X = B X * C X * H X := by
  obtain ⟨L,K,hk,hb,hn⟩ := id h
  let y (X : Input) := V X (1/2)
  have hl : 0 < L := (hb ⟨fun _ => 1,fun _ => ⟨Bi.ident.weaken (by norm_num),rfl⟩⟩).pos
  let δ := min ((1/2)/L) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have hy (X : Input) : δ ≤ y X ∧ δ ≤ 1 - y X := by
    have hu : V X 1 = 1 := by simpa [hv X] using (V X).add_one 0
    have h₁ := ((hb X).slope (show 0 ≤ (1/2 : ℝ) by norm_num)).2
    have h₂ := ((hb X).slope (show (1/2 : ℝ) ≤ 1 by norm_num)).2
    rw [hv] at h₁
    rw [hu] at h₂
    constructor <;> apply (min_le_left _ _).trans <;>
      apply (div_le_iff₀' hl).mpr <;> dsimp [y] <;> linarith
  have hb₁ (X : Input) : δ ≤ min (y X) (1/2) - 0 ∧ δ ≤ 3/4 - min (y X) (1/2) := by
    rw [sub_zero]
    exact ⟨le_min (hy X).1 (by linarith),by linarith [min_le_right (y X) (1/2)]⟩
  have hb₂ (X : Input) : δ ≤ max (y X) (1/2) - 1/4 ∧ δ ≤ 1 - max (y X) (1/2) := by
    have h₁ : y X ≤ 1-δ := by linarith [hy X]
    have h₂ : (1/2 : ℝ) ≤ 1-δ := by linarith
    exact ⟨by linarith [le_max_right (y X) (1/2)],by linarith [max_le h₁ h₂]⟩
  have hn₁ : Varies K (fun X => min (y X) (1/2)) := by
    intro X Y ε he hnear
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hn X Y ε he hnear _) ?_)
    simpa using mul_nonneg (zero_le_one.trans hk) he
  have hn₂ : Varies K (fun X => max (y X) (1/2)) := by
    intro X Y ε he hnear
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hn X Y ε he hnear _) ?_)
    simpa using mul_nonneg (zero_le_one.trans hk) he
  obtain ⟨B,hB,hb'⟩ := tents (a := 0) (b := 3/4) (c := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (fun X => min (y X) (1/2)) hd hk hb₁ hn₁
  obtain ⟨C,hC,hc'⟩ := tents (a := 1/4) (b := 1) (c := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (fun X => max (y X) (1/2)) hd hk hb₂ hn₂
  have hz (X : Input) : (B X * C X) 0 = V X 0 := by
    have ht := (hc' X).1 1 le_rfl (by norm_num)
    have he := (C X).add_one 0
    rw [zero_add,ht] at he
    rw [Lift.mul_apply, show C X 0 = 0 by linarith, (hb' X).2.1, hv]
  have hh (X : Input) : (B X * C X) (1/2) = y X := by
    rw [Lift.mul_apply]
    rcases le_total (y X) (1/2) with e|e
    · rw [(hc' X).2.2.2 (max_eq_right e), Lift.one_apply, (hb' X).2.2.1, min_eq_left e]
    · rw [(hb' X).2.2.2 (min_eq_right e), Lift.one_apply, (hc' X).2.2.1, max_eq_left e]
  refine ⟨B,C,fun X => (B X * C X)⁻¹ * V X,hB,hC,(hB.mul hC).inv.mul h,
    fun X => (hb' X).1,fun X => (hc' X).1,?_,?_,?_⟩
  · intro X
    rw [Lift.mul_apply, ← hz X, Lift.inv_apply]
  · intro X
    rw [Lift.mul_apply, ← show (B X * C X) (1/2) = V X (1/2) from hh X, Lift.inv_apply]
  · intro X
    rw [mul_inv_cancel_left]


theorem halve (h : Admissible H) (hz : ∀ X, H X 0 = 0)
    (hh : ∀ X, H X (1/2) = 1/2) :
    ∃ D E : Input → Lift, Admissible D ∧ Admissible E ∧
      (∀ X, Supported (D X) 0 (3/4)) ∧ (∀ X, Supported (E X) (1/4) 1) ∧
      ∀ X, H X = D X * E X := by
  obtain ⟨L,K,hk,hb,hn⟩ := id h
  have hl : 1 ≤ L := (hb ⟨fun _ => 1,fun _ => ⟨Bi.ident.weaken (by norm_num),rfl⟩⟩).one
  let u (X : Input) (x : ℝ) := if x ≤ 1/2 then H X x else x
  have ul (X : Input) (x : ℝ) (hx : x ≤ 1/2) : u X x = H X x := ite_eq_left hx
  have ur (X : Input) (x : ℝ) (hx : 1/2 ≤ x) : u X x = x := by
    rcases hx.eq_or_lt with rfl|e
    · rw [ul _ _ le_rfl, hh]
    · exact ite_eq_right e.not_ge
  have hs (X : Input) : OnSeg L 0 (0 + 1) (u X) :=
    (seg_congr ((hb X).onSeg 0 (1/2)) (fun x _ hx => ul X x hx)).join
      (seg_congr (seg_id hl _ _) (fun x hx _ => ur X x hx))
  have hp (X : Input) : u X (0+1) = u X 0 + 1 := by
    rw [ul _ 0 (by norm_num), hz, ur _ _ (by norm_num)]
  obtain ⟨D,hD,hd⟩ := extended u 0 L K hl hk hs hp (by
    intro X Y ε he hnear t _ _
    rcases le_total t (1/2) with ht|ht
    · rw [ul X _ ht,ul Y _ ht]
      exact hn X Y ε he hnear t
    · rw [ur X _ ht,ur Y _ ht,sub_self,abs_zero]
      exact mul_nonneg (zero_le_one.trans hk) he)
  refine ⟨D,fun X => (D X)⁻¹ * H X,hD,hD.inv.mul h,?_,?_,?_⟩
  · intro X x hxl hxr
    rw [hd _ _ (by linarith) hxr, ur _ _ (by linarith)]
  · intro X x hxl hxr
    have hx : D X x = H X x := by
      rw [← sub_add_cancel x 1, Lift.add_one, Lift.add_one,
        hd X _ (by linarith) (by linarith), ul _ _ (by linarith)]
    rw [Lift.mul_apply, ← hx, Lift.inv_apply]
  · intro X
    rw [mul_inv_cancel_left]

end OrderT.Frag

