import IET35.Length
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite measures on nonidentity words. The finite index type permits repeated atoms.
The commutator is chosen after sampling both words. The estimate uses independence
only for each of the three fixed conjugating words. -/

set_option autoImplicit false
noncomputable section

namespace IET35.Sparse

open Classical

def bit (E : Set Point) (x : Point) : ℝ := if x ∈ E then 1 else 0

theorem bit_nonneg (E : Set Point) (x : Point) : 0 ≤ bit E x := by
  unfold bit
  split <;> norm_num

theorem bit_le_one (E : Set Point) (x : Point) : bit E x ≤ 1 := by
  unfold bit
  split <;> norm_num

def hit (ρ : Action) (w : Word) (x : Point) : ℝ := bit (mov ρ w) x

theorem hit_spec (ρ : Action) (w : Word) (x : Point) :
    hit ρ w x = if ρ w x = x then 0 else 1 := by
  by_cases hx : ρ w x = x <;> simp [hit, bit, mov, hx]

theorem hit_nonneg (ρ : Action) (w : Word) (x : Point) : 0 ≤ hit ρ w x :=
  bit_nonneg _ _

def cg (g w : Word) : Word := g * w * g⁻¹

theorem cg_ne (g : Word) {w : Word} (hw : w ≠ 1) : cg g w ≠ 1 := by
  intro h
  have he := congrArg (fun z : Word => g⁻¹ * z * g) h
  exact hw (by simpa [cg, mul_assoc] using he)

theorem hit_cg (ρ : Action) (g w : Word) (x : Point) :
    hit ρ (cg g w) x = hit ρ w (ρ g⁻¹ x) := by
  have hi : ρ g (ρ g⁻¹ x) = x := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  have he : ρ (cg g w) x = x ↔ ρ w (ρ g⁻¹ x) = ρ g⁻¹ x := by
    rw [cg, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (iff_of_eq (congrArg (fun y => ρ g (ρ w (ρ g⁻¹ x)) = y) hi.symm)).trans
      (ρ g).injective.eq_iff
  simp only [hit_spec, he]

/-- Finitely supported nonnegative measures, without a normalization requirement. -/
structure Law where
  ι : Type
  ft : Fintype ι
  atom : ι → Word
  wt : ι → ℝ
  good : ∀ i, atom i ≠ 1
  nn : ∀ i, 0 ≤ wt i

attribute [instance] Law.ft

namespace Law

def avg (b : Law) (f : Word → ℝ) : ℝ := ∑ i, b.wt i * f (b.atom i)

def mass (b : Law) : ℝ := b.avg (fun _ => 1)

def pay (b : Law) (ρ : Action) (x : Point) : ℝ := b.avg (fun u => hit ρ u x)

variable (b : Law)

theorem avg_mono {f g : Word → ℝ} (h : ∀ u, f u ≤ g u) : b.avg f ≤ b.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (b.nn i)

theorem avg_add (f g : Word → ℝ) :
    b.avg (fun u => f u + g u) = b.avg f + b.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_smul (a : ℝ) (f : Word → ℝ) :
    b.avg (fun u => a * f u) = a * b.avg f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_swap (f : Word → Word → ℝ) :
    b.avg (fun u => b.avg fun v => f u v) = b.avg (fun v => b.avg fun u => f u v) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem pay_nn (ρ : Action) (x : Point) : 0 ≤ b.pay ρ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (b.nn i) (hit_nonneg ..)

def single (w : Word) (hw : w ≠ 1) : Law :=
  ⟨Unit, inferInstance, fun _ => w, fun _ => 1, fun _ => hw, fun _ => zero_le_one⟩

@[simp] theorem avg_single (w : Word) (hw : w ≠ 1) (f : Word → ℝ) :
    (single w hw).avg f = f w := by
  change (∑ _ : Unit, (1 : ℝ) * f w) = f w
  simp

def scale (a : ℝ) (ha : 0 ≤ a) : Law :=
  ⟨b.ι, b.ft, b.atom, fun i => a * b.wt i, b.good, fun i => mul_nonneg ha (b.nn i)⟩

@[simp] theorem avg_scale (a : ℝ) (ha : 0 ≤ a) (f : Word → ℝ) :
    (b.scale a ha).avg f = a * b.avg f := by
  change (∑ i : b.ι, a * b.wt i * f (b.atom i)) = _
  simp only [avg, Finset.mul_sum, mul_assoc]

def plus (c : Law) : Law :=
  ⟨b.ι ⊕ c.ι, inferInstance, Sum.elim b.atom c.atom, Sum.elim b.wt c.wt,
    fun i => by cases i with
      | inl j => exact b.good j
      | inr j => exact c.good j,
    fun i => by cases i with
      | inl j => exact b.nn j
      | inr j => exact c.nn j⟩

@[simp] theorem avg_plus (c : Law) (f : Word → ℝ) :
    (b.plus c).avg f = b.avg f + c.avg f := by
  change (∑ i : b.ι ⊕ c.ι, Sum.elim b.wt c.wt i * f (Sum.elim b.atom c.atom i)) = _
  exact Fintype.sum_sum_type _

def translate (g : Word) : Law :=
  ⟨b.ι, b.ft, fun i => cg g⁻¹ (b.atom i), b.wt, fun i => cg_ne _ (b.good i), b.nn⟩

@[simp] theorem mass_translate (g : Word) : (b.translate g).mass = b.mass := rfl

@[simp] theorem pay_translate (g : Word) (ρ : Action) (x : Point) :
    (b.translate g).pay ρ x = b.pay ρ (ρ g x) := by
  change (∑ i : b.ι, b.wt i * hit ρ (cg g⁻¹ (b.atom i)) x) = _
  simp only [pay, avg, hit_cg, inv_inv]

end Law

def comm (u v : Word) : Word := (v * u)⁻¹ * (u * v)

theorem comm_ne {u v : Word} (h : ¬ Commute u v) : comm u v ≠ 1 :=
  fun he => h (inv_mul_eq_one.mp he).symm

def err (ρ : Action) (u v : Word) (x : Point) : ℝ :=
  hit ρ u x * hit ρ v x + hit ρ u x * hit ρ v (ρ u x) + hit ρ v x * hit ρ u (ρ v x)

theorem err_nn (ρ : Action) (u v : Word) (x : Point) : 0 ≤ err ρ u v x :=
  add_nonneg (add_nonneg (mul_nonneg (hit_nonneg ..) (hit_nonneg ..))
    (mul_nonneg (hit_nonneg ..) (hit_nonneg ..))) (mul_nonneg (hit_nonneg ..) (hit_nonneg ..))

theorem hit_comm (ρ : Action) (u v : Word) (x : Point) :
    hit ρ (comm u v) x ≤ err ρ u v x := by
  have he : ρ (comm u v) x = x ↔ ρ u (ρ v x) = ρ v (ρ u x) := by
    rw [comm, map_mul, map_inv, Equiv.Perm.mul_apply]
    change (ρ (v * u)).symm (ρ (u * v) x) = x ↔ _
    rw [Equiv.symm_apply_eq, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [hit_spec]
  simp only [he]
  split
  · exact err_nn ..
  · rename_i hneq
    by_cases hu : ρ u x = x
    · have hv : ρ v x ≠ x := fun hv => hneq (by simp [hu, hv])
      have hvu : ρ u (ρ v x) ≠ ρ v x := fun h => hneq (by rw [h, hu])
      simp [err, hit_spec, hu, hv, hvu]
    by_cases hv : ρ v x = x
    · have huv : ρ v (ρ u x) ≠ ρ u x := fun h => hneq (by rw [hv, h])
      simp [err, hit_spec, hu, hv, huv]
    have h₁ : hit ρ u x = 1 := by simp [hit_spec, hu]
    have h₂ : hit ρ v x = 1 := by simp [hit_spec, hv]
    simp only [err, h₁, h₂, one_mul]
    linarith [hit_nonneg ρ v (ρ u x), hit_nonneg ρ u (ρ v x)]

end IET35.Sparse
