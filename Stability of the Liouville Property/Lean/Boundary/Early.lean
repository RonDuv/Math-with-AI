import Boundary.Cross

/-!
# The finite initial region

At horizon k^4 all early attachments and their cycles have coordinates
at most k, and the next attachment is far away. The labels accumulated from
nearby starting points therefore belong to the prescribed list of products.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray

variable {J U : Type} [AddCommGroup U] [Module F U]
variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)

structure SparseAt (k : ℕ) : Prop where
  large : 2 ≤ k
  small : ∀ j, G.pos j ≤ k → G.len j ≤ k
  distant : ∀ j, k < G.pos j → 10*k^4 ≤ G.pos j
  isolated : ∀ j, k < G.pos j → Isolated G (k^4) j

def LabelsAt (k : ℕ) (S : Finset (Tensor.Aut U)) : Prop :=
  ∀ l : List (J × Bool), l.length ≤ k^4 → (∀ p ∈ l, G.pos p.1 ≤ k) →
    (l.map (marker h)).prod ∈ S

theorem LabelsAt.one {k : ℕ} {S : Finset (Tensor.Aut U)} (L : LabelsAt G h k S) :
    (1 : Tensor.Aut U) ∈ S := L [] (Nat.zero_le _) (by simp)

def early (k B : ℕ) : Vertex J → Prop
  | .inl z => within B z
  | .inr (j,d) => G.pos j ≤ k ∧ d ≤ k

def earlyMark (k : ℕ) : Mark J → Prop
  | none => True
  | some (j,_) => G.pos j ≤ k

theorem early_mono {k B C : ℕ} (hB : B ≤ C) {x : Vertex J} (hx : early G k B x) :
    early G k C x := by
  rcases x with z|⟨j,d⟩
  · exact within_mono hB hx
  · exact hx

theorem early_atCycle {k B : ℕ} (hB : k ≤ B) (j : J) (hj : G.pos j ≤ k)
    (hl : G.len j ≤ k) (d : ℕ) : early G k B (G.atCycle j d) := by
  unfold Ray.Geometry.atCycle
  split
  next hd => exact ⟨hj,hd.2.le.trans hl⟩
  · simp only [Ray.Geometry.joint,early,within]
    omega

theorem early_step {k B : ℕ} (hs : SparseAt G k) (hb : k ≤ B) (hn : B ≤ 3*k^4)
    {x : Vertex J} (hx : early G k B x) (s : Option Color) :
    early G k (B+1) (G.go x s).1 ∧ earlyMark G k (G.go x s).2 := by
  have stay (he : G.go x s = (x,none)) :
      early G k (B+1) (G.go x s).1 ∧ earlyMark G k (G.go x s).2 := by
    rw [he]
    exact ⟨early_mono G (Nat.le_succ _) hx,trivial⟩
  rcases s with _|⟨_|t,b⟩
  · exact stay rfl
  · rcases x with z|⟨j,d⟩
    · refine ⟨?_,trivial⟩
      simp only [Ray.Geometry.go,G.step_horizontal,early,within] at hx ⊢
      unfold advance
      split <;> omega
    · exact stay rfl
  · rcases x with z|⟨j,d⟩
    · cases he : G.locate z with
      | none => exact stay (by simp [Ray.Geometry.go,Ray.Geometry.step,he])
      | some j =>
        by_cases heq : G.kind j = t
        · have hp := G.pos_of_locate he
          have hj : G.pos j ≤ k := by
            by_contra! ht
            have := hs.distant j ht
            have := hs.large
            simp only [early,within] at hx
            omega
          have hl := hs.small j hj
          have hk := hs.large
          cases b <;>
            simp [Ray.Geometry.go,Ray.Geometry.step,he,heq,Ray.Geometry.depart,early,
              earlyMark,hj] <;> omega
        · exact stay (by simp [Ray.Geometry.go,Ray.Geometry.step,he,heq])
    · by_cases he : 0 < d ∧ d < G.len j ∧ G.kind j = t
      · have hj : G.pos j ≤ k := hx.1
        have hearly := early_atCycle G (Nat.le_succ_of_le hb) j hj (hs.small j hj)
        obtain ⟨hd,hl,rfl⟩ := he
        rw [Ray.Geometry.go, G.step_inside j hd hl]
        split_ifs <;> exact ⟨hearly _, by simp [earlyMark,hj]⟩
      · exact stay (by simp only [Ray.Geometry.go,Ray.Geometry.step,he,ite_false])

theorem early_travel {k B : ℕ} (hs : SparseAt G k) (hb : k ≤ B) (l : Word)
    (hn : B + l.length ≤ 3*k^4) {x : Vertex J} (hx : early G k B x) :
    early G k (B+l.length) (travel G h x l).1 ∧
      ∃ w : List (J × Bool), w.length ≤ l.length ∧ (∀ p ∈ w, G.pos p.1 ≤ k) ∧
        (travel G h x l).2 = (w.map (marker h)).prod := by
  induction l generalizing B x with
  | nil => exact ⟨hx,[],Nat.le_refl _,by simp,rfl⟩
  | cons s l ih =>
    have he := early_step G hs hb (by omega) hx s
    rw [List.length_cons] at hn
    obtain ⟨hy,w,hw,hm,ht⟩ := ih (Nat.le_succ_of_le hb) (by omega) he.1
    rw [travel_cons,List.length_cons,show B+(l.length+1) = B+1+l.length by omega]
    refine ⟨hy,?_⟩
    have hmark := he.2
    cases hv : (G.go x s).2 with
    | none =>
      exact ⟨w,Nat.le_succ_of_le hw,hm,by simp [label,ht]⟩
    | some p =>
      rw [hv] at hmark
      refine ⟨p::w,by simp [hw],?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact hmark
        · exact hm q hq
      · simp [label,marker,ht]

theorem early_travel_bound {k : ℕ} (hs : SparseAt G k)
    {S : Finset (Tensor.Aut U)} (L : LabelsAt G h k S) (l : Word) (hl : l.length = k^4)
    {x : Vertex J} (hx : early G k (k+k^3) x) :
    early G k (3*k^4) (travel G h x l).1 ∧ (travel G h x l).2 ∈ S := by
  have hk : 1 ≤ k := by have := hs.large; omega
  have he : k ≤ k^4 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 4)
  have he' : k^3 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  have hlen : k+k^3+l.length ≤ 3*k^4 := by omega
  obtain ⟨hv,w,hw,hm,ht⟩ := early_travel G h hs (Nat.le_add_right _ _) l hlen hx
  exact ⟨early_mono G hlen hv, ht.symm ▸ L w (hw.trans_eq hl) hm⟩

end LiouvilleProblem.Boundary
