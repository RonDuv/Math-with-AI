import Problem
import Mathlib.Tactic.Group

/-!
# A normal form for the ambient moves

Work with actual automorphisms of the rank two free group and the two based
Nielsen moves. The proof only uses explicit equalities on free generators.
The central powers of the braid half twist are retained.
-/

set_option autoImplicit false
namespace Surface29.Nielsen

abbrev K := FreeGroup Bool
abbrev Aut := MulAut K
def a : K := FreeGroup.of false
def b : K := FreeGroup.of true
def c : K := a * b * a⁻¹ * b⁻¹

def subst (x y : K) : K →* K := FreeGroup.lift (fun i => if i then y else x)

@[simp] theorem subst_a (x y : K) : subst x y a = x := by simp [subst, a]
@[simp] theorem subst_b (x y : K) : subst x y b = y := by simp [subst, b]

theorem gen_ext {G : Type*} [Monoid G] {f g : K →* G} (ha : f a = g a)
    (hb : f b = g b) : f = g :=
  FreeGroup.ext_hom f g (by rintro (_|_) <;> assumption)

theorem aut_ext {f g : Aut} (ha : f a = g a) (hb : f b = g b) : f = g := by
  have h : MulEquiv.toMonoidHom f = MulEquiv.toMonoidHom g := gen_ext ha hb
  exact MulEquiv.ext (fun x => DFunLike.congr_fun h x)

def R : Aut :=
  (subst a (b*a)).toMulEquiv (subst a (b*a⁻¹))
    (gen_ext (by simp) (by simp)) (gen_ext (by simp) (by simp))

def S : Aut :=
  (subst (a*b) b).toMulEquiv (subst (a*b⁻¹) b)
    (gen_ext (by simp) (by simp)) (gen_ext (by simp) (by simp))

@[simp] theorem R_a : R a = a := subst_a a (b*a)
@[simp] theorem R_b : R b = b*a := subst_b a (b*a)
@[simp] theorem S_a : S a = a*b := subst_a (a*b) b
@[simp] theorem S_b : S b = b := subst_b (a*b) b
@[simp] theorem Ri_a : R⁻¹ a = a := subst_a a (b*a⁻¹)
@[simp] theorem Ri_b : R⁻¹ b = b*a⁻¹ := subst_b a (b*a⁻¹)
@[simp] theorem Si_a : S⁻¹ a = a*b⁻¹ := subst_a (a*b⁻¹) b
@[simp] theorem Si_b : S⁻¹ b = b := subst_b (a*b⁻¹) b

@[simp] theorem R_c : R c = c := by simp [c]; group
@[simp] theorem S_c : S c = c := by simp [c]
@[simp] theorem Ri_c : R⁻¹ c = c := by
  simp only [c, map_mul, map_inv, Ri_a, Ri_b]
  group
@[simp] theorem Si_c : S⁻¹ c = c := by
  simp only [c, map_mul, map_inv, Si_a, Si_b]
  group

def half : Aut := R * S⁻¹ * R
def phi : Aut := R * S

theorem braid : half = S⁻¹ * R * S⁻¹ := by
  apply aut_ext <;>
    simp only [half, MulAut.mul_apply, map_mul, map_inv, R_a, R_b, Si_a, Si_b, mul_inv_rev,
      inv_inv] <;> group

@[simp] theorem half_a : half a = b⁻¹ := by
  simp only [half, MulAut.mul_apply, map_mul, map_inv, R_a, R_b, Si_a, mul_inv_rev]
  group
@[simp] theorem half_b : half b = b*a*b⁻¹ := by
  simp only [half, MulAut.mul_apply, map_mul, map_inv, R_a, R_b, Si_a, Si_b, mul_inv_rev]
  group
@[simp] theorem halfi_a : half⁻¹ a = a*b*a⁻¹ := by
  simp only [half, MulAut.mul_apply, map_mul, S_a, Ri_a, Ri_b, mul_inv_rev, inv_inv]
  group
@[simp] theorem halfi_b : half⁻¹ b = a⁻¹ := by
  simp only [half, MulAut.mul_apply, map_mul, map_inv, S_a, S_b, Ri_a, Ri_b, mul_inv_rev, inv_inv]
  group

@[simp] theorem phi_a : phi a = a*b*a := by simp [phi, MulAut.mul_apply, mul_assoc]
@[simp] theorem phi_b : phi b = b*a := by simp [phi, MulAut.mul_apply]

theorem half_R : half * R = S⁻¹ * half := by
  conv => lhs; rw [braid]
  unfold half
  group

theorem half_S : half * S = R⁻¹ * half := by
  conv => lhs; rw [braid]
  unfold half
  group

theorem half_Ri : half * R⁻¹ = S * half := by
  calc
    _ = S * (half * R) * R⁻¹ := by rw [half_R]; group
    _ = _ := by group

theorem half_Si : half * S⁻¹ = R * half := by
  calc
    _ = R * (half * S) * S⁻¹ := by rw [half_S]; group
    _ = _ := by group

theorem R_Si : R * S⁻¹ = S * half := by
  rw [braid]
  group

theorem S_Ri : S * R⁻¹ = R * half⁻¹ := by
  unfold half
  group

/-- An arbitrary signed power, recorded by left multiplication to simplify induction. -/
inductive Spin : Aut → Prop
  | one : Spin 1
  | fw {g} : Spin g → Spin (half * g)
  | bw {g} : Spin g → Spin (half⁻¹ * g)

theorem Spin.mul {u v : Aut} (hu : Spin u) (hv : Spin v) : Spin (u * v) := by
  induction hu with
  | one => simpa using hv
  | fw _ ih => rw [mul_assoc]; exact .fw ih
  | bw _ ih => rw [mul_assoc]; exact .bw ih

theorem Spin.half : Spin Nielsen.half := by simpa using Spin.fw Spin.one
theorem Spin.halfi : Spin Nielsen.half⁻¹ := by simpa using Spin.bw Spin.one

def Signed (f : Aut) : Prop := f = R ∨ f = S ∨ f = R⁻¹ ∨ f = S⁻¹

theorem Signed.fixes {f : Aut} (hf : Signed f) : f c = c := by
  rcases hf with rfl|rfl|rfl|rfl
  · exact R_c
  · exact S_c
  · exact Ri_c
  · exact Si_c

theorem halfi_mul {f g : Aut} (e : half * f = g * half) : half⁻¹ * g = f * half⁻¹ := by
  calc
    _ = half⁻¹ * (g * half) * half⁻¹ := by group
    _ = _ := by rw [← e]; group

theorem Spin.move {u : Aut} (hu : Spin u) {f : Aut} (hf : Signed f) :
    ∃ g, Signed g ∧ u * f = g * u := by
  induction hu with
  | one => exact ⟨_,hf,by simp⟩
  | fw _ ih =>
    obtain ⟨g,hg,e⟩ := ih
    rw [mul_assoc, e, ← mul_assoc]
    rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by rw [half_R, mul_assoc]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [half_S, mul_assoc]⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by rw [half_Ri, mul_assoc]⟩
    · exact ⟨_, Or.inl rfl, by rw [half_Si, mul_assoc]⟩
  | bw _ ih =>
    obtain ⟨g,hg,e⟩ := ih
    rw [mul_assoc, e, ← mul_assoc]
    rcases hg with rfl|rfl|rfl|rfl
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by rw [halfi_mul half_Si, mul_assoc]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [halfi_mul half_Ri, mul_assoc]⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by rw [halfi_mul half_S, mul_assoc]⟩
    · exact ⟨_, Or.inl rfl, by rw [halfi_mul half_R, mul_assoc]⟩

def move : Bool → Aut
  | false => R
  | true => S

def positive (w : List Bool) : Aut := (w.map move).prod

@[simp] theorem pos_nil : positive [] = 1 := rfl
@[simp] theorem pos_cons (i : Bool) (w : List Bool) :
    positive (i::w) = move i * positive w := rfl
@[simp] theorem pos_snoc (w : List Bool) (i : Bool) :
    positive (w ++ [i]) = positive w * move i := by simp [positive]

def Normal (g : Aut) : Prop :=
  ∃ x w y, Spin x ∧ Spin y ∧ g = x * positive w * y

theorem normal_one : Normal 1 := ⟨1, [], 1, .one, .one, by simp⟩

theorem normal_end (w : List Bool) {g : Aut} (hg : Signed g) :
    Normal (positive w * g) := by
  rcases hg with rfl|rfl|rfl|rfl
  · exact ⟨1, w ++ [false], 1, .one, .one, by simp [move]⟩
  · exact ⟨1, w ++ [true], 1, .one, .one, by simp [move]⟩
  · induction w using List.reverseRecOn with
    | nil =>
      exact ⟨half, [true], half⁻¹, .half, .halfi, by simp [move]; rw [half_S]; group⟩
    | append_singleton w i _ =>
      cases i
      · exact ⟨1, w, 1, .one, .one, by simp [move]⟩
      · exact ⟨1, w ++ [false], half⁻¹, .one, .halfi, by simp [move, mul_assoc, S_Ri]⟩
  · induction w using List.reverseRecOn with
    | nil =>
      exact ⟨half, [false], half⁻¹, .half, .halfi, by simp [move]; rw [half_R]; group⟩
    | append_singleton w i _ =>
      cases i
      · exact ⟨1, w ++ [true], half, .one, .half, by simp [move, mul_assoc, R_Si]⟩
      · exact ⟨1, w, 1, .one, .one, by simp [move]⟩

theorem Normal.step {p g : Aut} (hp : Normal p) (hg : Signed g) : Normal (p * g) := by
  obtain ⟨x,w,y,hx,hy,rfl⟩ := hp
  obtain ⟨f,hf,hmove⟩ := hy.move hg
  obtain ⟨u,t,v,hu,hv,he⟩ := normal_end w hf
  refine ⟨x*u,t,v*y,hx.mul hu,hv.mul hy,?_⟩
  rw [mul_assoc, hmove, ← mul_assoc, mul_assoc x (positive w) f, he]
  simp only [mul_assoc]

end Surface29.Nielsen
