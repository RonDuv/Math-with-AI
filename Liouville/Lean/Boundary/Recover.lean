import Boundary.Code

/-! On a safe word the finite record determines all labeled trajectories. -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U : Type} [AddCommGroup U] [Module F U]
variable {G : Ray.Geometry J} {h : J → Bool → Tensor.Aut U}
variable (hr : ∀ j b, h j (!b) = (h j b)⁻¹)
variable {k : ℕ} {l m : Word}

include hr in
theorem SameCode.cross (he : SameCode G h k l m) (hs : SparseAt G k)
    (hl : l.length = k^4) (hm : m.length = k^4)
    {j : J} (hj : k < G.pos j) (p : Cross) (hp : fits (k^3) p) :
    travel G h (crossVertex G j p) l = travel G h (crossVertex G j p) m := by
  have hk : 0 < k := by have := hs.large; omega
  have ht : k^3 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  exact travel_cross_eq G h hr (hs.isolated j hj) hp ht hl hm (he.crosses _ _ hp)

include hr in
theorem SameCode.horizontal (he : SameCode G h k l m) (hs : SparseAt G k)
    (hl : l.length = k^4) (hm : m.length = k^4)
    (hl' : safe (k^3) l) (hm' : safe (k^3) m) (z : ℤ) :
    travel G h (.inl z) l = travel G h (.inl z) m := by
  by_cases hx : within (k+k^3) z
  · exact he.near _ hx
  by_cases hn : ∃ j, k < G.pos j ∧ within (k^3) (z - G.pos j)
  · obtain ⟨j,hj,hz⟩ := hn
    let p : Cross := (z - G.pos j,0)
    have hp : fits (k^3) p := ⟨hz,by simp [p,within],Or.inr rfl⟩
    have hq : crossVertex G j p = .inl z := by simp [crossVertex,p]
    rw [← hq]
    exact he.cross hr hs hl hm hj p hp
  have hz : ∀ d, within (k^3) d → G.locate (z+d) = none := by
    intro d hd
    apply G.locate_none
    intro j hu
    unfold within at hx hd
    by_cases hj : k < G.pos j
    · exact hn ⟨j,hj,by unfold within; omega⟩
    · omega
  rw [travel_horizontal _ _ _ _ _ hl' hz, travel_horizontal _ _ _ _ _ hm' hz, he.lines]

include hr in
theorem SameCode.vertical (he : SameCode G h k l m) (hs : SparseAt G k)
    (hl : l.length = k^4) (hm : m.length = k^4)
    (hl' : safe (k^3) l) (hm' : safe (k^3) m) (j : J) (d : ℕ) :
    travel G h (.inr (j,d)) l = travel G h (.inr (j,d)) m := by
  by_cases hv : 0 < d ∧ d < G.len j
  · by_cases hj : k < G.pos j
    · by_cases hp : k^3 < d
      · by_cases hq : d+k^3 < G.len j
        · rw [travel_vertical _ _ _ _ _ _ hl' hp hq, travel_vertical _ _ _ _ _ _ hm' hp hq,
            he.lines]
        · let p : Cross := (0, (d : ℤ) - G.len j)
          have hfit : fits (k^3) p := 
            ⟨by simp [p,within],by simp only [p,within]; omega,Or.inl rfl⟩
          have heq : crossVertex G j p = .inr (j,d) := by
            have hneg : (d : ℤ) - G.len j < 0 := by omega
            simp [p,crossVertex,hneg.ne]
            omega
          rw [← heq]
          exact he.cross hr hs hl hm hj p hfit
      · let p : Cross := (0,d)
        have hfit : fits (k^3) p := 
          ⟨by simp [p,within],by simp only [p,within]; omega,Or.inl rfl⟩
        have heq : crossVertex G j p = .inr (j,d) := by
          simp [p,crossVertex,hv.1,hv.1.ne']
        rw [← heq]
        exact he.cross hr hs hl hm hj p hfit
    · have hj' := le_of_not_gt hj
      exact he.near _ ⟨hj',hv.2.le.trans (hs.small _ hj')⟩
  · rw [travel_unused _ _ _ _ hv, travel_unused _ _ _ _ hv]

theorem code_determines (hs : SparseAt G k) (hl : l.length = k^4) (hm : m.length = k^4)
    (hl' : safe (k^3) l) (hm' : safe (k^3) m) (he : SameCode G h k l m) :
    motion (colorAction G h hr) l = motion (colorAction G h hr) m := by
  apply motion_of_travel
  rintro (z|⟨j,d⟩)
  · exact he.horizontal hr hs hl hm hl' hm' z
  · exact he.vertical hr hs hl hm hl' hm' j d

end LiouvilleProblem.Boundary
