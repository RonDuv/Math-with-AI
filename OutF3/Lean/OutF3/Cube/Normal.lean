import OutF3.Nielsen.Moves

/-!
An elementary normal form for the 48 signed permutations. It supplies the
homomorphism out of the actual signed-permutation subgroup and its induction
principle, requiring only the six Coxeter equations in the target.
-/
set_option autoImplicit false

namespace OutF3.Cube.Signed
open Nielsen

abbrev Tail := Fin 4 × Bool
abbrev Form := Fin 6 × Tail

def sx : S := flipAt 1 * rot (pos 0) (pos 1)
def sy : S := flipAt 2 * rot (pos 1) (pos 2)
def sz : S := flipAt 2

section Generic
variable {G : Type} [Group G] (X Y Z : G)

def head (i : Fin 6) (t : G) : G :=
  match i.val with
  | 0 => t
  | 1 => X * t
  | 2 => Y * (X * t)
  | 3 => Z * (Y * (X * t))
  | 4 => Y * (Z * (Y * (X * t)))
  | _ => X * (Y * (Z * (Y * (X * t))))

def middle (j : Fin 4) (t : G) : G :=
  match j.val with
  | 0 => t
  | 1 => Y * t
  | 2 => Z * (Y * t)
  | _ => Y * (Z * (Y * t))

def tail (t : Tail) : G := middle Y Z t.1 (if t.2 then Z else 1)

def nval (n : Form) : G := head X Y Z n.1 (tail Y Z n.2)

def changeY (t : Tail) : Tail :=
  match t.1.val with
  | 0 => (1, t.2)
  | 1 => (0, t.2)
  | 2 => (3, t.2)
  | _ => (2, t.2)

def changeZ (t : Tail) : Tail :=
  match t.1.val with
  | 1 => (2, t.2)
  | 2 => (1, t.2)
  | _ => (t.1, !t.2)

def stepX (n : Form) : Form :=
  match n.1.val with
  | 0 => (1, n.2)
  | 1 => (0, n.2)
  | 4 => (5, n.2)
  | 5 => (4, n.2)
  | _ => (n.1, changeY n.2)

def stepY (n : Form) : Form :=
  match n.1.val with
  | 1 => (2, n.2)
  | 2 => (1, n.2)
  | 3 => (4, n.2)
  | 4 => (3, n.2)
  | _ => (n.1, changeY n.2)

def stepZ (n : Form) : Form :=
  match n.1.val with
  | 2 => (3, n.2)
  | 3 => (2, n.2)
  | _ => (n.1, changeZ n.2)

structure Laws : Prop where
  xx : X * X = 1
  yy : Y * Y = 1
  zz : Z * Z = 1
  xyx : X * Y * X = Y * X * Y
  yzyz : Y * Z * Y * Z = Z * Y * Z * Y
  xz : X * Z = Z * X

namespace Laws
variable {X Y Z : G} (h : Laws X Y Z)
include h

theorem x2 (t : G) : X * (X * t) = t := by rw [← mul_assoc, h.xx, one_mul]
theorem y2 (t : G) : Y * (Y * t) = t := by rw [← mul_assoc, h.yy, one_mul]
theorem z2 (t : G) : Z * (Z * t) = t := by rw [← mul_assoc, h.zz, one_mul]

theorem xy (t : G) : X * (Y * (X * t)) = Y * (X * (Y * t)) := by
  simp only [← mul_assoc, h.xyx]

theorem yz (t : G) : Z * (Y * (Z * (Y * t))) = Y * (Z * (Y * (Z * t))) := by
  simp only [← mul_assoc, h.yzyz]

theorem xz' (t : G) : X * (Z * t) = Z * (X * t) := by
  rw [← mul_assoc, h.xz, mul_assoc]

theorem tailY (t : Tail) : tail Y Z (changeY t) = Y * tail Y Z t := by
  rcases t with ⟨j,b⟩
  fin_cases j <;> first | rfl | exact (h.y2 _).symm

theorem lastZ (b : Bool) :
    (if !b then Z else 1) = Z * (if b then Z else 1) := by
  cases b <;> simp [h.zz]

theorem tailZ (t : Tail) : tail Y Z (changeZ t) = Z * tail Y Z t := by
  rcases t with ⟨j,b⟩
  fin_cases j
  · exact h.lastZ b
  · rfl
  · exact (h.z2 _).symm
  · change Y * (Z * (Y * (if !b then Z else 1))) =
      Z * (Y * (Z * (Y * (if b then Z else 1))))
    rw [h.lastZ, h.yz]

theorem leftX (n : Form) : nval X Y Z (stepX n) = X * nval X Y Z n := by
  rcases n with ⟨i, t⟩
  fin_cases i
  · rfl
  · exact (h.x2 _).symm
  · change Y * (X * tail Y Z (changeY t)) = X * (Y * (X * tail Y Z t))
    rw [h.tailY, h.xy]
  · change Z * (Y * (X * tail Y Z (changeY t))) = X * (Z * (Y * (X * tail Y Z t)))
    rw [h.tailY, h.xz', h.xy]
  · rfl
  · exact (h.x2 _).symm

theorem leftY (n : Form) : nval X Y Z (stepY n) = Y * nval X Y Z n := by
  rcases n with ⟨i, t⟩
  fin_cases i
  · exact h.tailY t
  · rfl
  · exact (h.y2 _).symm
  · rfl
  · exact (h.y2 _).symm
  · change X * (Y * (Z * (Y * (X * tail Y Z (changeY t))))) =
      Y * (X * (Y * (Z * (Y * (X * tail Y Z t)))))
    rw [h.tailY, ← h.xy, ← h.xz', h.xy]

theorem leftZ (n : Form) : nval X Y Z (stepZ n) = Z * nval X Y Z n := by
  rcases n with ⟨i, t⟩
  fin_cases i
  · exact h.tailZ t
  · change X * tail Y Z (changeZ t) = Z * (X * tail Y Z t)
    rw [h.tailZ, h.xz']
  · rfl
  · exact (h.z2 _).symm
  · change Y * (Z * (Y * (X * tail Y Z (changeZ t)))) =
      Z * (Y * (Z * (Y * (X * tail Y Z t))))
    rw [h.tailZ, h.xz', h.yz]
  · change X * (Y * (Z * (Y * (X * tail Y Z (changeZ t))))) =
      Z * (X * (Y * (Z * (Y * (X * tail Y Z t)))))
    rw [h.tailZ, h.xz', ← h.yz, h.xz']

end Laws
end Generic

theorem eq_of_images {p q : S} (h₀ : p.1 (pos 0) = q.1 (pos 0))
    (h₁ : p.1 (pos 1) = q.1 (pos 1)) (h₂ : p.1 (pos 2) = q.1 (pos 2)) : p = q := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro x
  have h (i : Fin 3) : p.1 (pos i) = q.1 (pos i) := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  rcases letter_cases x with hx | hx
  · rw [hx, h]
  · rw [hx, act_bar, act_bar, h]

theorem signed_laws : Laws sx sy sz := by
  constructor <;> apply eq_of_images <;> decide +kernel

def slot₁ (x : Letter) : Fin 6 :=
  if x.2 then ⟨x.1.val, by omega⟩ else ⟨5 - x.1.val, by omega⟩

def slot₂ (y : Letter) : Fin 4 :=
  if y.2 then ⟨y.1.val - 1, by omega⟩ else
    if y.1 = 2 then 2 else 3

def pack (x y z : Letter) : Form :=
  let i := slot₁ x
  let r := head sx sy sz i 1
  let j := slot₂ ((r⁻¹ : S).1 y)
  let q := head sx sy sz i (middle sy sz j 1)
  (i, j, !((q⁻¹ : S).1 z).2)

def normal (p : S) := pack (p.1 (pos 0)) (p.1 (pos 1)) (p.1 (pos 2))
def actual := nval sx sy sz

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

theorem normal_actual : ∀ n : Form, normal (actual n) = n := by decide +kernel

theorem pack_lemma : ∀ x y z : Letter, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
    (actual (pack x y z)).1 (pos 0) = x ∧
    (actual (pack x y z)).1 (pos 1) = y ∧
    (actual (pack x y z)).1 (pos 2) = z := by decide +kernel

theorem realize {x y z : Letter} (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    (hyz : y.1 ≠ z.1) : ∃ p : S, p.1 (pos 0) = x ∧ p.1 (pos 1) = y ∧ p.1 (pos 2) = z :=
  ⟨actual (pack x y z), pack_lemma x y z hxy hxz hyz⟩

theorem actual_normal (p : S) : actual (normal p) = p := by
  have t := pack_lemma (p.1 (pos 0)) (p.1 (pos 1)) (p.1 (pos 2))
    ((act_fst_iff p _ _).not.mpr (by decide))
    ((act_fst_iff p _ _).not.mpr (by decide))
    ((act_fst_iff p _ _).not.mpr (by decide))
  exact eq_of_images t.1 t.2.1 t.2.2

theorem normalX (p : S) : normal (sx * p) = stepX (normal p) := by
  have h : actual (stepX (normal p)) = sx * p :=
    (signed_laws.leftX _).trans (congrArg (sx * ·) (actual_normal p))
  rw [← h, normal_actual]

theorem normalY (p : S) : normal (sy * p) = stepY (normal p) := by
  have h : actual (stepY (normal p)) = sy * p :=
    (signed_laws.leftY _).trans (congrArg (sy * ·) (actual_normal p))
  rw [← h, normal_actual]

theorem normalZ (p : S) : normal (sz * p) = stepZ (normal p) := by
  have h : actual (stepZ (normal p)) = sz * p :=
    (signed_laws.leftZ _).trans (congrArg (sz * ·) (actual_normal p))
  rw [← h, normal_actual]

/-- Left induction with the two swaps and final sign change. -/
theorem induction_on {P : S → Prop} (p : S) (h1 : P 1)
    (hX : ∀ q, P q → P (sx * q)) (hY : ∀ q, P q → P (sy * q))
    (hZ : ∀ q, P q → P (sz * q)) : P p := by
  have ht (t : Tail) : P (tail sy sz t) := by
    have hf : P (if t.2 then sz else 1) := by
      split
      · simpa only [mul_one] using hZ 1 h1
      · exact h1
    unfold tail middle
    split
    · exact hf
    · exact hY _ hf
    · exact hZ _ (hY _ hf)
    · exact hY _ (hZ _ (hY _ hf))
  rw [← actual_normal p]
  unfold actual nval head
  split
  · exact ht _
  · exact hX _ (ht _)
  · exact hY _ (hX _ (ht _))
  · exact hZ _ (hY _ (hX _ (ht _)))
  · exact hY _ (hZ _ (hY _ (hX _ (ht _))))
  · exact hX _ (hY _ (hZ _ (hY _ (hX _ (ht _)))))

namespace Laws
variable {G : Type} [Group G] {X Y Z : G} (h : Laws X Y Z)

def extend : S →* G where
  toFun p := nval X Y Z (normal p)
  map_one' := by
    rw [show normal 1 = (0, 0, false) by decide +kernel]
    rfl
  map_mul' := by
    intro p q
    induction p using induction_on with
    | h1 =>
      rw [one_mul, show normal 1 = (0, 0, false) by decide +kernel]
      exact (one_mul _).symm
    | hX p ih => rw [mul_assoc, normalX, normalX, h.leftX, h.leftX, ih, mul_assoc]
    | hY p ih => rw [mul_assoc, normalY, normalY, h.leftY, h.leftY, ih, mul_assoc]
    | hZ p ih => rw [mul_assoc, normalZ, normalZ, h.leftZ, h.leftZ, ih, mul_assoc]

theorem extend_x : h.extend sx = X := by
  change nval X Y Z (normal sx) = X
  rw [show normal sx = (1, 0, false) by decide +kernel]
  exact mul_one _

theorem extend_y : h.extend sy = Y := by
  change nval X Y Z (normal sy) = Y
  rw [show normal sy = (0, 1, false) by decide +kernel]
  exact mul_one _

theorem extend_z : h.extend sz = Z := by
  change nval X Y Z (normal sz) = Z
  rw [show normal sz = (0, 0, true) by decide +kernel]
  rfl

end Laws
end OutF3.Cube.Signed
