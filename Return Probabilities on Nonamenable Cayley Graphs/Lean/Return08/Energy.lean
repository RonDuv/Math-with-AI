import Return08.Flux

/-! A three-column energy estimate. The potential is a ratio of two
positive linear combinations. The condition at c controls its denominator. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G} {L : ℝ}

private lemma local_energy {A B u v u' v' w M d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hu' : 0 < u') (hv' : 0 < v') (hw : 0 < w) (hd : 0 < d)
    (huw : u*w ≤ A*M) (hvw : v*w ≤ B*M) (hr : u' ≤ d*u) (ht : v' ≤ d*v) :
    w^2 * (v*u' - u*v')^2 ≤ 4*d*M^2*A*B *
      ((v*u' - u*v') * (B*u'/(B*u' + A*v') - B*u/(B*u + A*v))) := by
  let D := B*u + A*v
  let D' := B*u' + A*v'
  have hp : 0 < D := add_pos (mul_pos hB hu) (mul_pos hA hv)
  have hq : 0 < D' := add_pos (mul_pos hB hu') (mul_pos hA hv')
  have hφ : (v*u' - u*v') * (B*u'/D' - B*u/D) =
      A*B*(v*u' - u*v')^2/(D*D') := by
    field_simp
    unfold D D'
    ring
  have hD : D' ≤ d*D := by
    unfold D' D
    linarith only [mul_le_mul_of_nonneg_left hr hB.le, mul_le_mul_of_nonneg_left ht hA.le]
  have hwD : w*D ≤ 2*M*A*B := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left huw hB.le, mul_le_mul_of_nonneg_left hvw hA.le]
  have hk : w^2 * (D*D') ≤ 4*d*M^2*A*B * (A*B) := by
    calc
      _ ≤ w^2 * (D*(d*D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hD hp.le) (sq_nonneg _)
      _ = d * (w*D)^2 := by ring
      _ ≤ d * (2*M*A*B)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_pos hw hp).le hwD 2) hd.le
      _ = _ := by ring
  rw [hφ, ← mul_div_assoc, le_div_iff₀ (mul_pos hp hq)]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (v*u' - u*v'))]

/-- Local contribution on the directed edge x to xs, with no 1/d factor. -/
def energy (S : Finset G) (L : ℝ) (a b c x s : G) : ℝ :=
  (green S L x c)^2 * (current S L a b x (x*s))^2

private def potential (S : Finset G) (L : ℝ) (a b c x : G) : ℝ :=
  (green S L b c * green S L x a) /
    (green S L b c * green S L x a + green S L a c * green S L x b)

private lemma potential_interval (hm : Marking S) (hL : spectralRadius S < L)
    (a b c x : G) :
    0 ≤ potential S L a b c x ∧ potential S L a b c x ≤ 1 := by
  have hp := mul_pos (green_pos hm hL b c) (green_pos hm hL x a)
  have hq := mul_pos (green_pos hm hL a c) (green_pos hm hL x b)
  exact ⟨(div_pos hp (add_pos hp hq)).le,
    (div_le_one (add_pos hp hq)).mpr (le_add_of_nonneg_right hq.le)⟩

private lemma pointwise_energy (hm : Marking S) (hL : spectralRadius S < L) (h1 : L ≤ 1)
    (a b c x : G) {s : G} (hs : s ∈ S) :
    energy S L a b c x s ≤
      4 * S.card * (green S L 1 1)^2 * green S L a c * green S L b c *
      (current S L a b x (x*s) * (potential S L a b c (x*s) - potential S L a b c x)) := by
  have hp := green_pos hm hL
  have hh (z : G) : green S L (x*s) z ≤ S.card * green S L x z :=
    (green_neighbor hm hL hs x z).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (degree_pos hm).le h1) (hp _ _).le)
  have ht (z : G) : green S L x z * green S L x c ≤ green S L z c * green S L 1 1 := by
    rw [green_symm hm L x z]
    exact three_point hm hL z x c
  exact local_energy (hp _ _) (hp _ _) (hp _ _) (hp _ _) (hp _ _) (hp _ _) (hp _ _)
    (degree_pos hm) (ht a) (ht b) (hh a) (hh b)

/-- The three-column estimate on any finite set of tails. The full
pairing is absolutely convergent and dominates every finite energy sum. -/
lemma energy_upper (hm : Marking S) (hL : spectralRadius S < L) (h1 : L ≤ 1)
    (a b c : G) (X : Finset G) :
    (∑ x ∈ X, ∑ s ∈ S, energy S L a b c x s) ≤
      8 * (S.card : ℝ)^2 * (green S L 1 1)^2 * triangle S L a b c := by
  let K := 4 * S.card * (green S L 1 1)^2 * green S L a c * green S L b c
  let φ := potential S L a b c
  let W := fun x => ∑ s ∈ S, current S L a b x (x*s) * (φ (x*s) - φ x)
  have hi := potential_interval hm hL a b c
  have hd := degree_pos hm
  have hp := green_pos hm hL
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (sq_nonneg _)) (hp _ _).le) (hp _ _).le
  have hu (x : G) : ∑ s ∈ S, energy S L a b c x s ≤ K * W x := by
    unfold W
    rw [mul_sum]
    exact sum_le_sum fun s hs => pointwise_energy hm hL h1 a b c x hs
  have hn (x : G) : 0 ≤ K * W x :=
    (sum_nonneg (s := S) (f := fun s => energy S L a b c x s)
      (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hu x)
  have ht := (flux_sum hm hL a b (φ := φ) (fun x => (hi x).1) (fun x => (hi x).2)).mul_left K
  refine (sum_le_sum (s := X) (fun x _ => hu x)).trans ((fin_le ht hn X).trans ?_)
  calc
    _ ≤ K * (2 * S.card * green S L a b) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
        (mul_nonneg (by positivity) (hp a b).le)
        (sub_le_self _ (hi b).1 |>.trans (hi a).2)) hK
    _ = _ := by unfold K triangle; ring

end Return08
end
