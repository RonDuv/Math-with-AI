import KLP.Kernel.FlatLip
import KLP.Kernel.Profile
import KLP.Kernel.Major

/-! Common estimates for two bounded values at displacements measured by t.
A single value M of the envelope may be used at both points. -/

open KLP.Haar KLP.Shell KLP.Exterior
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

structure PairEst (D M t : ℝ) (a b : ℂ) : Prop where
  val : ‖a‖ ≤ D * M
  val' : ‖b‖ ≤ D * M
  diff : ‖b-a‖ ≤ D * M * t

namespace PairEst

variable {D E M N t s : ℝ} {a b c d : ℂ}

theorem prod (h1 : PairEst D M t a b) (h2 : PairEst E N t c d) :
    PairEst (2*D*E) (M*N) t (a*c) (b*d) := by
  have hD := (norm_nonneg _).trans h1.val
  have hE := (norm_nonneg _).trans h2.val
  have hde := mul_nonneg hD hE
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul h1.val h2.val (norm_nonneg _) hD).trans ?_),
    (norm_mul_le _ _).trans ((mul_le_mul h1.val' h2.val' (norm_nonneg _) hD).trans ?_),
    (mul_diff_norm _ _ _ _).trans ?_⟩
  · linarith
  · linarith
  refine (add_le_add (mul_le_mul h1.diff h2.val' (norm_nonneg _) ((norm_nonneg _).trans h1.diff))
    (mul_le_mul h1.val h2.diff (norm_nonneg _) hD)).trans_eq ?_
  ring

theorem mul_right (h1 : PairEst D M t a b) (h2 : PairEst E 1 t c d) :
    PairEst (2*D*E) M t (a*c) (b*d) := by
  simpa only [mul_one] using h1.prod h2

theorem mul_left (h1 : PairEst D 1 t a b) (h2 : PairEst E N t c d) :
    PairEst (2*D*E) N t (a*c) (b*d) := by
  simpa only [one_mul] using h1.prod h2

theorem mono (h : PairEst D M t a b) (hm : 0 ≤ M) (ht : 0 ≤ t) (hDE : D ≤ E) :
    PairEst E M t a b :=
  ⟨h.val.trans (mul_le_mul_of_nonneg_right hDE hm),
    h.val'.trans (mul_le_mul_of_nonneg_right hDE hm),
    h.diff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDE hm) ht)⟩

theorem enlarge (h : PairEst D M t a b) (ht : t ≤ s) : PairEst D M s a b :=
  ⟨h.val,h.val',h.diff.trans (mul_le_mul_of_nonneg_left ht ((norm_nonneg _).trans h.val))⟩

theorem scale (h : PairEst D M t a b) {B : ℝ} (hB : 1 ≤ B) (ht : t ≤ B*s) :
    PairEst (D*B) M s a b := by
  have hm : 0 ≤ D * M := (norm_nonneg _).trans h.val
  have hu : D*M ≤ D*B*M := by
    rw [mul_right_comm D B]
    exact le_mul_of_one_le_right hm hB
  exact ⟨h.val.trans hu,h.val'.trans hu,h.diff.trans
    ((mul_le_mul_of_nonneg_left ht hm).trans_eq (by ring))⟩

theorem sum {ι : Type*} {f g : ι → ℂ} {I : Finset ι}
    (h : ∀ i ∈ I, PairEst D M t (f i) (g i)) :
    PairEst (I.card * D) M t (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  constructor
  · rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).val)
  · rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).val')
  rw [← Finset.sum_sub_distrib, mul_assoc _ _ M, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).diff)

theorem ofReal {x y : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D) (hd : |y-x| ≤ D*t) :
    PairEst D 1 t (x : ℂ) (y : ℂ) := by
  constructor <;> simp only [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · exact hx
  · exact hy
  · exact hd

end PairEst

theorem flatLip_pairs {f : G 7 → ℝ} (hf : FlatLip f) {K : Set (G 7)} (hK : IsCompact K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K,
      PairEst D 1 ‖flat y - flat x‖ (f x : ℂ) (f y : ℂ) := by
  obtain ⟨B,hB,hb⟩ := compact_bound hK hf.cont
  obtain ⟨A,hA,ha⟩ := hf.lip hK
  refine ⟨max A B,hB.trans (le_max_right _ _), fun x hx y hy =>
    PairEst.ofReal ((hb x hx).trans (le_max_right _ _)) ((hb y hy).trans (le_max_right _ _)) ?_⟩
  exact (ha y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

variable {Γ : Subgroup (G 7)} {R L D : ℝ}

structure KernelBound (R L D : ℝ) (F : Z Γ → positive 7 → Z Γ → ℂ) : Prop where
  one_le : 1 ≤ D
  shell : ∀ z p y, F z p y ≠ 0 → ‖kappa p.val - center R‖ ≤ L + D
  pair : ∀ z p y, ∀ {g h : G 7} {u v : positive 7},
    inc g ≤ 1 → inc u.val ≤ 1 → inc v.val ≤ 1 → inc h ≤ 1 →
      PairEst D (damped R L p) (inc g + inc u.val + inc v.val + inc h)
        (F z p y) (F (zAct z g) (u*p*v) (zAct y h))

namespace KernelBound

variable {F : Z Γ → positive 7 → Z Γ → ℂ} (H : KernelBound R L D F)

include H in
theorem pos : 0 < D := zero_lt_one.trans_le H.one_le

include H in
theorem bound (z : Z Γ) (p : positive 7) (y : Z Γ) :
    ‖F z p y‖ ≤ D * damped R L p :=
  (H.pair z p y (u := 1) (v := 1) (g := 1) (h := 1)
    (by simp) (by simp) (by simp) (by simp)).val

include H in
theorem diff (z : Z Γ) (p : positive 7) (y : Z Γ) {g h : G 7} {u v : positive 7}
    (hg : inc g ≤ 1) (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1) (hh : inc h ≤ 1) :
    ‖F (zAct z g) (u*p*v) (zAct y h) - F z p y‖ ≤
      D * damped R L p * (inc g + inc u.val + inc v.val + inc h) :=
  (H.pair z p y hg hu hv hh).diff

end KernelBound
end KLP.Kernel
