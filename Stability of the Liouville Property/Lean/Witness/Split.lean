import DoubleWeight
import Schedule.Basics

/-!
Split the mass of one involution across two lifts in a product with a
two-element group. This adds just one generator. The difference of the two
sections of a bounded harmonic function is fixed by a strict contraction.
The projected walk is unchanged until the new generator is reweighted.
-/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Sensitivity

open Classical Finset DoubleWeight Reduction Tensor.Schedule

variable {G : Type}

/-- Add one second lift of `c` to the copy of `S` in the first factor. -/
def liftSet (S : Finset G) (c : G) : Finset (G × Bit) :=
  insert (c,flip) (S.image (fun x => (x,(1 : Bit))))

theorem card_liftSet (S : Finset G) (c : G) : (liftSet S c).card = S.card + 1 := by
  have hn : (c,flip) ∉ S.image (fun x => (x,(1 : Bit))) := by
    simp [flip_ne_one.symm]
  have hi : Function.Injective (fun x : G => (x,(1 : Bit))) :=
    fun _ _ h => congrArg Prod.fst h
  rw [liftSet, card_insert_of_notMem hn, card_image_of_injective _ hi]

theorem flip_mem_liftSet (S : Finset G) (c : G) : (c,flip) ∈ liftSet S c :=
  mem_insert_self _ _

private theorem mem_liftSet_one (S : Finset G) (c x : G) :
    (x,(1 : Bit)) ∈ liftSet S c ↔ x ∈ S := by
  simp [liftSet, flip_ne_one.symm]

private theorem mem_liftSet_flip (S : Finset G) (c x : G) :
    (x,flip) ∈ liftSet S c ↔ x = c := by
  simp [liftSet, flip_ne_one.symm]

variable {p : G →₀ ℝ} {c : G} {d : ℝ}

/-- Transfer `d` units of mass from `(c,1)` to `(c,flip)`. -/
private def splitLaw (hc : c ∈ p.support) (d : ℝ) : G × Bit →₀ ℝ :=
  Finsupp.onFinset (p.support ×ˢ (univ : Finset Bit))
    (fun z => if z.2 = 1 then p z.1 - Finsupp.single c d z.1 else Finsupp.single c d z.1)
    (by
      rintro ⟨x,b⟩ h
      refine mem_product.mpr ⟨?_, mem_univ _⟩
      by_cases hx : x = c
      · rwa [hx]
      apply Finsupp.mem_support_iff.mpr
      exact fun h0 => h (by simp [h0, Finsupp.single_eq_of_ne hx]))

private theorem splitLaw_one (hc : c ∈ p.support) (d : ℝ) (x : G) :
    splitLaw hc d (x,1) = p x - Finsupp.single c d x := by
  simp [splitLaw]

private theorem splitLaw_flip (hc : c ∈ p.support) (d : ℝ) (x : G) :
    splitLaw hc d (x,flip) = Finsupp.single c d x := by
  simp [splitLaw, flip_ne_one]

private theorem support_splitLaw (hc : c ∈ p.support) (hd : 0 < d) (hd' : d < p c) :
    (splitLaw hc d).support = liftSet p.support c := by
  ext ⟨x,b⟩
  rcases bit_cases b with rfl | rfl
  · rw [Finsupp.mem_support_iff, splitLaw_one, mem_liftSet_one]
    by_cases hx : x = c
    · subst x
      rw [Finsupp.single_eq_same]
      exact iff_of_true (sub_pos.mpr hd').ne' hc
    rw [Finsupp.single_eq_of_ne hx, sub_zero, Finsupp.mem_support_iff]
  · rw [Finsupp.mem_support_iff, splitLaw_flip, Finsupp.single_apply_ne_zero,
      mem_liftSet_flip, and_iff_left hd.ne']

private theorem eval_splitLaw (hc : c ∈ p.support) (d : ℝ) (f : G × Bit → ℝ) :
    eval (splitLaw hc d) f =
      ∑ s ∈ p.support, ((p s - Finsupp.single c d s) * f (s,1) +
        Finsupp.single c d s * f (s,flip)) := by
  change (splitLaw hc d).sum (fun z w => w * f z) = _
  rw [splitLaw, Finsupp.sum_onFinset _ _ _ _ (by simp), sum_product, bit_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair flip_ne_one.symm]
  simp [flip_ne_one]

private theorem eval_project_splitLaw (hc : c ∈ p.support) (d : ℝ) (f : G → ℝ) :
    eval (splitLaw hc d) (fun s => f s.1) = eval p f := by
  rw [eval_splitLaw]
  refine sum_congr rfl fun s _ => ?_
  dsimp only
  ring

private theorem rat_sub {a b : ℝ} (ha : RatReal a) (hb : RatReal b) : RatReal (a-b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨_,Rat.cast_sub x y⟩

private theorem rat_splitLaw (hc : c ∈ p.support) (hp : ∀ x, RatReal (p x))
    (hd : RatReal d) (z : G × Bit) : RatReal (splitLaw hc d z) := by
  rcases z with ⟨x,b⟩
  have ht : RatReal (Finsupp.single c d x) := by
    by_cases hx : x = c
    · rwa [hx, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hx]
    exact ⟨0,by simp⟩
  rcases bit_cases b with rfl | rfl
  · rw [splitLaw_one]
    exact rat_sub (hp x) ht
  · rwa [splitLaw_flip]

variable [Group G]

theorem one_notMem_liftSet {S : Finset G} (h : (1 : G) ∉ S) :
    (1 : G × Bit) ∉ liftSet S c := fun hm => h ((mem_liftSet_one S c 1).mp hm)

theorem sq_liftSet {S : Finset G} (hc : c ∈ S) (hs : ∀ s ∈ S, s*s = 1) :
    ∀ z ∈ liftSet S c, z*z = 1 := by
  rintro ⟨x,b⟩ hz
  rcases bit_cases b with rfl | rfl
  · rw [Prod.mk_mul_mk, hs x ((mem_liftSet_one S c x).mp hz), one_mul]
    rfl
  · rw [Prod.mk_mul_mk, (mem_liftSet_flip S c x).mp hz, hs c hc, flip_mul]
    rfl

private theorem liftSet_generates (hp : Admissible p) :
    Subgroup.closure (↑(liftSet p.support c) : Set (G × Bit)) = ⊤ := by
  let K := Subgroup.closure (↑(liftSet p.support c) : Set (G × Bit))
  have hh : (⊤ : Subgroup G) ≤ K.comap (MonoidHom.inl G Bit) := by
    rw [← hp.2.2.2, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure ((mem_liftSet_one p.support c x).mpr hx)
  have hbase (x : G) : (x,1) ∈ K := hh (Subgroup.mem_top x)
  have hf : (c,flip) ∈ K := Subgroup.subset_closure (flip_mem_liftSet p.support c)
  apply top_unique
  rintro ⟨x,b⟩ _
  rcases bit_cases b with rfl | rfl
  · exact hbase x
  · simpa only [Prod.mk_mul_mk, inv_mul_cancel_right, one_mul] using
      K.mul_mem (hbase (x*c⁻¹)) hf

private theorem admissible_splitLaw (hp : Admissible p) (hc : c ∈ p.support)
    (hi : c⁻¹ = c) (hd : 0 < d) (hd' : d < p c) : Admissible (splitLaw hc d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x,b⟩
    rcases bit_cases b with rfl | rfl
    · rw [splitLaw_one]
      by_cases hx : x = c
      · rw [hx, Finsupp.single_eq_same]
        exact (sub_pos.mpr hd').le
      rw [Finsupp.single_eq_of_ne hx, sub_zero]
      exact hp.1 x
    · rw [splitLaw_flip]
      exact single_nonneg hd.le c x
  · simpa [eval, hp.2.1] using eval_project_splitLaw hc d (fun _ => 1)
  · rintro ⟨x,b⟩
    have he : c = x⁻¹ ↔ c = x := by rw [← inv_inj, inv_inv, hi]
    simp only [Prod.inv_mk, splitLaw, Finsupp.onFinset_apply, bit_inv, hp.2.2.1,
      Finsupp.single_apply, he]
  · rw [support_splitLaw hc hd hd']
    exact liftSet_generates hp

/-- A signed finite transition operator whose absolute weights sum to less
than one has only the zero bounded fixed point. -/
private theorem signed_fixed_zero {S : Finset G} {a u : G → ℝ} {B : ℝ}
    (ha : (∑ s ∈ S, |a s|) < 1) (hB : ∀ x, |u x| ≤ B)
    (hu : ∀ x, u x = ∑ s ∈ S, a s * u (x*s)) (x : G) : u x = 0 := by
  let T := Set.range (fun y => |u y|)
  have hb : BddAbove T := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hB y
  have hle (y : G) : |u y| ≤ sSup T := le_csSup hb ⟨y, rfl⟩
  have hm : sSup T ≤ (∑ s ∈ S, |a s|) * sSup T := by
    apply csSup_le (show T.Nonempty from ⟨|u 1|, 1, rfl⟩)
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hu y, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hle _) (abs_nonneg _)
  have hs : sSup T ≤ 0 := by
    by_contra! hs
    exact (not_lt_of_ge hm) (by simpa using mul_lt_mul_of_pos_right ha hs)
  exact abs_eq_zero.mp (le_antisymm ((hle x).trans hs) (abs_nonneg _))

/-- At `c` the two positive masses enter the difference with opposite signs.
Everywhere else the absolute coefficient equals the original mass. -/
private theorem split_contraction (hp : Admissible p) (hc : c ∈ p.support)
    (hd : 0 < d) (hd' : d < p c) :
    (∑ s ∈ p.support, |p s - 2 * Finsupp.single c d s|) < 1 := by
  have hlt : |p c - 2*d| < p c := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine lt_of_lt_of_eq ?_ hp.2.1
  apply sum_lt_sum
  · intro s _
    by_cases hs : s = c
    · rw [hs, Finsupp.single_eq_same]
      exact hlt.le
    rw [Finsupp.single_eq_of_ne hs, mul_zero, sub_zero, abs_of_nonneg (hp.1 s)]
  · exact ⟨c,hc,by rwa [Finsupp.single_eq_same]⟩

private theorem liouville_splitLaw (hp : Admissible p) (hc : c ∈ p.support)
    (hd : 0 < d) (hd' : d < p c) (hL : Liouville p) : Liouville (splitLaw hc d) := by
  rintro f ⟨C,hC⟩ hf ⟨x,b⟩ ⟨y,j⟩
  let u := fun s => f (s,1)
  let v := fun s => f (s,flip)
  let t := Finsupp.single c d
  have hu (z : G) : u z = ∑ s ∈ p.support, ((p s - t s) * u (z*s) + t s * v (z*s)) := by
    have h : u z = eval (splitLaw hc d) (fun s => f ((z,1) * s)) := hf _
    rw [eval_splitLaw] at h
    simpa only [Prod.mk_mul_mk, one_mul] using h
  have hv (z : G) : v z = ∑ s ∈ p.support, ((p s - t s) * v (z*s) + t s * u (z*s)) := by
    have h : v z = eval (splitLaw hc d) (fun s => f ((z,flip) * s)) := hf _
    rw [eval_splitLaw] at h
    simpa only [Prod.mk_mul_mk, mul_one, flip_mul] using h
  let D := fun s => u s - v s
  have hD (s : G) : |D s| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  have he (z : G) : D z = ∑ s ∈ p.support, (p s - 2*t s) * D (z*s) := by
    change u z - v z = _
    rw [hu z, hv z, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [D]
    ring
  have huv (z : G) : u z = v z :=
    sub_eq_zero.mp (signed_fixed_zero (split_contraction hp hc hd hd') hD he z)
  have hbase (z : G) : u z = ∑ s ∈ p.support, p s * u (z*s) := by
    rw [hu z]
    refine sum_congr rfl fun s _ => ?_
    rw [← huv (z*s)]
    ring
  have hsec (z : G) (i : Bit) : f (z,i) = u z := by
    rcases bit_cases i with rfl | rfl
    · rfl
    · exact (huv z).symm
  rw [hsec, hsec]
  exact hL u ⟨C, fun _ => hC _⟩ hbase x y

private theorem liouville_of_split_boost (hc : c ∈ p.support) (d : ℝ) {w : ℝ}
    (h : Liouville (boost (splitLaw hc d) (c,flip) w)) : Liouville (boost p c w) := by
  rintro f ⟨C,hC⟩ hf x y
  let F := fun z : G × Bit => f z.1
  have hF (z : G × Bit) :
      F z = eval (boost (splitLaw hc d) (c,flip) w) (fun s => F (z*s)) := by
    have hb : f z.1 = eval (boost p c w) (fun s => f (z.1*s)) := hf _
    rw [eval_boost] at hb ⊢
    change f z.1 = (1+w)⁻¹ * (eval (splitLaw hc d) (fun s => f (z.1*s.1)) + w * f (z.1*c))
    rw [eval_project_splitLaw hc d (fun s => f (z.1*s))]
    exact hb
  exact h F ⟨C, fun _ => hC _⟩ hF (x,1) (y,1)

/-- When the desired increment `w` is less than `(r-1)*p c`, a split into
two strictly positive masses realizes it by multiplying just the new
generator's weight by `r` before normalization. -/
theorem lift_factor {r w : ℝ} (hp : Admissible p) (hc : c ∈ p.support)
    (hi : c⁻¹ = c) (hrat : ∀ x, RatReal (p x)) (hr : 1 < r)
    (hw : 0 < w) (hw' : w < (r-1)*p c) (hwrat : RatReal w)
    (hL : Liouville p) (hn : ¬ Liouville (boost p c w)) :
    ∃ q : G × Bit →₀ ℝ, Admissible q ∧ q.support = liftSet p.support c ∧
      (RatReal r → ∀ x, RatReal (q x)) ∧ Liouville q ∧
      ¬ Liouville (boost q (c,flip) ((r-1)*q (c,flip))) := by
  let d := w / (r-1)
  have hr' : 0 < r-1 := sub_pos.mpr hr
  have hd : 0 < d := div_pos hw hr'
  have hd' : d < p c := (div_lt_iff₀ hr').mpr (by rwa [mul_comm])
  refine ⟨splitLaw hc d, admissible_splitLaw hp hc hi hd hd',
    support_splitLaw hc hd hd', ?_, liouville_splitLaw hp hc hd hd' hL, ?_⟩
  · intro hrq
    exact rat_splitLaw hc hrat (hwrat.div (rat_sub hrq ⟨1,by simp⟩))
  · have he : (r-1)*d = w := mul_div_cancel₀ w hr'.ne'
    rw [splitLaw_flip, Finsupp.single_eq_same, he]
    exact fun h => hn (liouville_of_split_boost hc d h)

end LiouvilleProblem.Sensitivity
