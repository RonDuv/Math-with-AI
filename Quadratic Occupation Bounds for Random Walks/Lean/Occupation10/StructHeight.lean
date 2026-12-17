import Occupation10.StructBase

/-! Counting in fibers of a homomorphism to the integers. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset
noncomputable section
namespace Occupation10.Structural

variable {G : Type} [Group G]

/-- Arbitrarily strong uniform linear expansion at a fixed scale. -/
def Expands (G : Type) [Group G] : Prop :=
  ∀ L : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ T : Finset G, ∀ A : Finset G, 1 ∈ A →
    Symm A → T ⊆ A → L * k * A.card ≤ (A^k).card

variable (z : G →* Multiplicative ℤ)

def height (x : G) : ℤ := (z x).toAdd

@[simp] theorem ht_one : height z 1 = 0 := by simp [height]
@[simp] theorem ht_mul (x y : G) : height z (x*y) = height z x + height z y := by
  simp [height]
@[simp] theorem ht_inv (x : G) : height z x⁻¹ = -height z x := by simp [height]
@[simp] theorem ht_pow (x : G) (n : ℕ) : height z (x^n) = n * height z x := by
  simp [height]
@[simp] theorem ht_zpow (x : G) (n : ℤ) : height z (x^n) = n * height z x := by
  simp [height]
theorem ht_ker (x : G) : x ∈ z.ker ↔ height z x = 0 := by
  change z x = 1 ↔ (z x).toAdd = 0
  simp

@[simp] theorem ht_sub (x : z.ker) : height z x = 0 := (ht_ker z _).mp x.property

theorem fiber_upper (A : Finset G) (hs : Symm A) :
    A.card ≤ (A.image (height z)).card * (inside z.ker (A^2)).card := by
  apply factor_bound _ _ hs
  intro x y he
  rw [ht_ker]
  simp [he]

theorem fiber_lower (A : Finset G) (m n : ℕ) (B : Finset z.ker)
    (hb : ∀ b ∈ B, (b : G) ∈ A^n) :
    ((A^m).image (height z)).card * B.card ≤ (A^(m+n)).card := by
  let r (q : ℤ) := if h : ∃ x ∈ A^m, height z x = q then Classical.choose h else 1
  have hr : ∀ q ∈ (A^m).image (height z), r q ∈ A^m ∧ height z (r q) = q := by
    intro q hq
    have h := mem_image.mp hq
    dsimp [r]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  apply pack _ _ _ (fun q (b : z.ker) ↦ r q * (b:G))
  · exact fun q hq b hb' => mulpow (hr q hq).1 (hb b hb')
  · intro q hq b _ q' hq' b' _ he
    have h := congrArg (height z) he
    have eq : q = q' := by simpa [(hr q hq).2,(hr q' hq').2] using h
    subst q'
    exact ⟨rfl,Subtype.ext (mul_left_cancel he)⟩

theorem height_growth {t : G} (ht : height z t = 1) {A : Finset G} (ha : 1 ∈ A)
    (hs : Symm A) (hat : t ∈ A) (j : ℕ) :
    j * (A.image (height z)).card ≤ ((A^(3*j+1)).image (height z)).card := by
  obtain ⟨u,hu,hmax⟩ := A.exists_max_image (height z) ⟨t,hat⟩
  let M := height z u
  have hm : 1 ≤ M := ht.symm.trans_le (hmax t hat)
  have hr : ∀ q ∈ A.image (height z), -M ≤ q ∧ q ≤ M := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have h := hmax x⁻¹ (hs x hx)
    rw [ht_inv] at h
    exact ⟨neg_le.mp h, hmax x hx⟩
  have hlt : ∀ i k : ℕ, i < k → ∀ q ∈ A.image (height z), ∀ q' ∈ A.image (height z),
      (3*(i:ℤ))*M + q < (3*(k:ℤ))*M + q' := by
    intro i k hik q hq q' hq'
    have hmul := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ k by omega) (show 0 ≤ M by omega)
    nlinarith only [hm,hmul,(hr q hq).2,(hr q' hq').1]
  have hpack := pack (range j) (A.image (height z)) ((A^(3*j+1)).image (height z))
    (fun i q => (3*(i:ℤ))*M + q)
  rw [card_range] at hpack
  apply hpack
  · intro i hi q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have hm' : u^(3*i) ∈ A^(3*j) :=
      pow_subset_pow_right ha (Nat.mul_le_mul_left _ (mem_range.mp hi).le) (pow_mem_pow hu)
    apply mem_image.mpr
    refine ⟨u^(3*i)*x,by rw [pow_succ]; exact mul_mem_mul hm' hx,?_⟩
    simp [M]
  · intro i _ q hq k _ q' hq' he
    have hik : i = k := by
      rcases lt_trichotomy i k with h|h|h
      · exact ((hlt _ _ h _ hq _ hq').ne he).elim
      · exact h
      · exact ((hlt _ _ h _ hq' _ hq).ne he.symm).elim
    subst k
    exact ⟨rfl,add_left_cancel he⟩

theorem expands_wide {t : G} (ht : height z t = 1) (hg : Expands z.ker) : Wide G := by
  intro L
  obtain ⟨j,hj,T,hT⟩ := hg (36*L)
  refine ⟨6*j,by omega,insert t (T.image z.ker.subtype),fun A ha hs hA ↦ ?_⟩
  let B := inside z.ker (A^2)
  have hb : 1 ∈ B := mem_inside.mpr (one_mem_pow ha)
  have hbs : Symm B := fun b h => mem_inside.mpr (symm_pow hs 2 (b:G) (mem_inside.mp h))
  have hbt : T ⊆ B := by
    intro b h
    exact mem_inside.mpr (subset_pow ha (by decide)
      (hA (mem_insert_of_mem (mem_image_of_mem _ h))))
  have hp : ∀ b ∈ B^j, (b:G) ∈ A^(2*j) := by
    intro b h
    rw [pow_mul]
    exact pow_inside h
  have hh := height_growth z ht ha hs (hA (mem_insert_self _ _)) j
  calc
    L * (6*j)^2 * A.card ≤ L * (6*j)^2 * ((A.image (height z)).card * B.card) :=
      Nat.mul_le_mul_left _ (fiber_upper z A hs)
    _ = (j * (A.image (height z)).card) * (36*L*j * B.card) := by ring
    _ ≤ ((A^(3*j+1)).image (height z)).card * (B^j).card :=
      Nat.mul_le_mul hh (hT B hb hbs hbt)
    _ ≤ (A^(3*j+1+2*j)).card := fiber_lower z A _ _ _ hp
    _ ≤ (A^(6*j)).card := card_le_card (pow_subset_pow_right ha (by omega))

def interval (n : ℕ) : Finset ℤ := (range (2*n+1)).image (fun i : ℕ ↦ (i:ℤ) - n)

theorem mem_interval {n : ℕ} {a : ℤ} : a ∈ interval n ↔ -(n:ℤ) ≤ a ∧ a ≤ n := by
  simp only [interval,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(a+n).toNat,by omega,by omega⟩

theorem card_interval (n : ℕ) : (interval n).card ≤ 2*n+1 :=
  card_image_le.trans (le_of_eq (card_range _))

def shift (t : G) (i : ℤ) (x : G) : G := t^i * x * (t^i)⁻¹

@[simp] theorem shift_zero (t x : G) : shift t 0 x = x := by simp [shift]
@[simp] theorem shift_one (t : G) (i : ℤ) : shift t i 1 = 1 := by simp [shift]
@[simp] theorem shift_ht (t x : G) (i : ℤ) : height z (shift t i x) = height z x := by
  simp [shift]
theorem shift_mul (t x y : G) (i : ℤ) :
    shift t i (x*y) = shift t i x * shift t i y := by
  unfold shift
  group

theorem shift_add (t x : G) (i j : ℤ) :
    shift t (i+j) x = shift t i (shift t j x) := by
  unfold shift
  rw [zpow_add,mul_inv_rev]
  simp only [mul_assoc]

end Occupation10.Structural
