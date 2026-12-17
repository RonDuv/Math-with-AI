import Problem

/-!
The core quandle of the rank-three free group, with the relation on tuples
induced by simultaneous conjugation in the wreath product with a swap.
The two equations on each tuple record the two components of the product.
-/

set_option autoImplicit false

namespace OutF3.CubeLift

abbrev Tuple := Fin 8 → F

/-- Product one for eight involutions of the form (u,u⁻¹,swap). -/
structure Good (v : Tuple) : Prop where
  first : v 0 * (v 1)⁻¹ * v 2 * (v 3)⁻¹ * v 4 * (v 5)⁻¹ * v 6 * (v 7)⁻¹ = 1
  second : (v 0)⁻¹ * v 1 * (v 2)⁻¹ * v 3 * (v 4)⁻¹ * v 5 * (v 6)⁻¹ * v 7 = 1

/-- Simultaneous conjugation, with an optional swap of the two factors. -/
def Rel (v w : Tuple) : Prop :=
  ∃ g h : F, (∀ i, w i = g * v i * h) ∨ (∀ i, w i = g * (v i)⁻¹ * h)

@[refl] theorem Rel.refl (v : Tuple) : Rel v v :=
  ⟨1, 1, .inl fun _ => by simp⟩

@[symm] theorem Rel.symm {v w : Tuple} (p : Rel v w) : Rel w v := by
  obtain ⟨g, h, p | p⟩ := p
  · exact ⟨g⁻¹, h⁻¹, .inl fun i => by simp [p, mul_assoc]⟩
  · exact ⟨h, g, .inr fun i => by simp [p, mul_assoc]⟩

theorem Rel.trans {v w u : Tuple} (p : Rel v w) (q : Rel w u) : Rel v u := by
  obtain ⟨g, h, p | p⟩ := p <;> obtain ⟨x, y, q | q⟩ := q
  · exact ⟨x * g, h * y, .inl fun i => by simp [p, q, mul_assoc]⟩
  · exact ⟨x * h⁻¹, g⁻¹ * y, .inr fun i => by simp [p, q, mul_assoc]⟩
  · exact ⟨x * g, h * y, .inr fun i => by simp [p, q, mul_assoc]⟩
  · exact ⟨x * h⁻¹, g⁻¹ * y, .inl fun i => by simp [p, q, mul_assoc]⟩

/-- Positive crossing, with zero-based index of the first strand. -/
def pos (j : Fin 7) (v : Tuple) : Tuple := fun i =>
  if i = j.castSucc then v j.castSucc * (v j.succ)⁻¹ * v j.castSucc
  else if i = j.succ then v j.castSucc else v i

/-- Negative crossing. -/
def neg (j : Fin 7) (v : Tuple) : Tuple := fun i =>
  if i = j.castSucc then v j.succ
  else if i = j.succ then v j.succ * (v j.castSucc)⁻¹ * v j.succ else v i

@[simp] theorem pos_neg (j : Fin 7) (v : Tuple) : pos j (neg j v) = v := by
  funext i
  have h : j.succ ≠ j.castSucc := by
    intro e
    have : j.val + 1 = j.val := congrArg Fin.val e
    omega
  by_cases h₁ : i = j.castSucc
  · simp [pos, neg, h₁, h, mul_assoc]
  by_cases h₂ : i = j.succ
  · simp [pos, neg, h₂, h]
  · simp [pos, neg, h₁, h₂]

@[simp] theorem neg_pos (j : Fin 7) (v : Tuple) : neg j (pos j v) = v := by
  funext i
  have h : j.succ ≠ j.castSucc := by
    intro e
    have : j.val + 1 = j.val := congrArg Fin.val e
    omega
  by_cases h₁ : i = j.castSucc
  · simp [pos, neg, h₁, h]
  by_cases h₂ : i = j.succ
  · simp [pos, neg, h₂, h, mul_assoc]
  · simp [pos, neg, h₁, h₂]

theorem Rel.pos {v w : Tuple} (p : Rel v w) (j : Fin 7) : Rel (pos j v) (pos j w) := by
  obtain ⟨g, h, p | p⟩ := p
  · refine ⟨g, h, .inl ?_⟩
    intro i
    unfold CubeLift.pos
    split_ifs <;> simp [p, mul_assoc]
  · refine ⟨g, h, .inr ?_⟩
    intro i
    unfold CubeLift.pos
    split_ifs <;> simp [p, mul_assoc]

theorem Rel.neg {v w : Tuple} (p : Rel v w) (j : Fin 7) : Rel (neg j v) (neg j w) := by
  obtain ⟨g, h, p | p⟩ := p
  · refine ⟨g, h, .inl ?_⟩
    intro i
    unfold CubeLift.neg
    split_ifs <;> simp [p, mul_assoc]
  · refine ⟨g, h, .inr ?_⟩
    intro i
    unfold CubeLift.neg
    split_ifs <;> simp [p, mul_assoc]

def shift (v : Tuple) : Tuple := fun i => v (i+1)
def unshift (v : Tuple) : Tuple := fun i => v (i-1)
def flip (v : Tuple) : Tuple := fun i => v (Fin.rev i)

@[simp] theorem shift_unshift (v : Tuple) : shift (unshift v) = v := by
  funext i
  simp [shift, unshift]

@[simp] theorem unshift_shift (v : Tuple) : unshift (shift v) = v := by
  funext i
  simp [shift, unshift]

@[simp] theorem flip_flip (v : Tuple) : flip (flip v) = v := by
  funext i
  simp [flip]

theorem Rel.reindex {v w : Tuple} (p : Rel v w) (f : Fin 8 → Fin 8) :
    Rel (v ∘ f) (w ∘ f) := by
  obtain ⟨g, h, p | p⟩ := p
  · exact ⟨g, h, .inl fun i => p (f i)⟩
  · exact ⟨g, h, .inr fun i => p (f i)⟩

theorem Good.pos {v : Tuple} (hv : Good v) (j : Fin 7) : Good (pos j v) := by
  obtain ⟨h₁, h₂⟩ := hv
  fin_cases j <;> constructor <;>
    simp [CubeLift.pos, mul_assoc] at * <;> assumption

theorem Good.neg {v : Tuple} (hv : Good v) (j : Fin 7) : Good (neg j v) := by
  obtain ⟨h₁, h₂⟩ := hv
  fin_cases j <;> constructor <;>
    simp [CubeLift.neg, mul_assoc] at * <;> assumption

theorem Good.shift {v : Tuple} (hv : Good v) : Good (shift v) := by
  constructor
  · have h := congrArg (fun z => v 0 * z * (v 0)⁻¹) hv.second
    change v 1 * (v 2)⁻¹ * v 3 * (v 4)⁻¹ * v 5 * (v 6)⁻¹ * v 7 * (v 0)⁻¹ = 1
    simpa [mul_assoc] using h
  · have h := congrArg (fun z => (v 0)⁻¹ * z * v 0) hv.first
    change (v 1)⁻¹ * v 2 * (v 3)⁻¹ * v 4 * (v 5)⁻¹ * v 6 * (v 7)⁻¹ * v 0 = 1
    simpa [mul_assoc] using h

theorem Good.unshift {v : Tuple} (hv : Good v) : Good (unshift v) := by
  constructor
  · have h := congrArg (fun z => v 7 * z * (v 7)⁻¹) hv.second
    change v 7 * (v 0)⁻¹ * v 1 * (v 2)⁻¹ * v 3 * (v 4)⁻¹ * v 5 * (v 6)⁻¹ = 1
    simpa [mul_assoc] using h
  · have h := congrArg (fun z => (v 7)⁻¹ * z * v 7) hv.first
    change (v 7)⁻¹ * v 0 * (v 1)⁻¹ * v 2 * (v 3)⁻¹ * v 4 * (v 5)⁻¹ * v 6 = 1
    simpa [mul_assoc] using h

theorem Good.flip {v : Tuple} (hv : Good v) : Good (flip v) := by
  constructor
  · change v 7 * (v 6)⁻¹ * v 5 * (v 4)⁻¹ * v 3 * (v 2)⁻¹ * v 1 * (v 0)⁻¹ = 1
    simpa [mul_assoc] using congrArg Inv.inv hv.first
  · change (v 7)⁻¹ * v 6 * (v 5)⁻¹ * v 4 * (v 3)⁻¹ * v 2 * (v 1)⁻¹ * v 0 = 1
    simpa [mul_assoc] using congrArg Inv.inv hv.second

abbrev V := {v : Tuple // Good v}

def tupleSetoid : Setoid V where
  r v w := Rel v.val w.val
  iseqv := ⟨fun _ => Rel.refl _, fun h => Rel.symm h, fun h₁ h₂ => Rel.trans h₁ h₂⟩

/-- The space of eight marked involutions up to conjugation. -/
def C := Quotient tupleSetoid

def mk (v : Tuple) (hv : Good v) : C := Quotient.mk tupleSetoid ⟨v, hv⟩

theorem mk_eq {v w : Tuple} {hv : Good v} {hw : Good w} :
    mk v hv = mk w hw ↔ Rel v w :=
  Quotient.eq

@[elab_as_elim] theorem inductionOn {motive : C → Prop} (q : C)
    (h : ∀ v hv, motive (mk v hv)) : motive q :=
  Quotient.inductionOn q fun v => h v.val v.property

private def descend (f : Tuple → Tuple) (hf : ∀ {v}, Good v → Good (f v))
    (rf : ∀ {v w}, Rel v w → Rel (f v) (f w)) : C → C :=
  Quotient.map (fun v : V => ⟨f v.val, hf v.property⟩) fun _ _ h => rf h

private def permOf (f g : Tuple → Tuple) (hf : ∀ {v}, Good v → Good (f v))
    (hg : ∀ {v}, Good v → Good (g v))
    (rf : ∀ {v w}, Rel v w → Rel (f v) (f w)) (rg : ∀ {v w}, Rel v w → Rel (g v) (g w))
    (lf : ∀ v, g (f v) = v) (lg : ∀ v, f (g v) = v) : Equiv.Perm C where
  toFun := descend f hf rf
  invFun := descend g hg rg
  left_inv q := by
    induction q using inductionOn with
    | h v hv =>
      change mk (g (f v)) (hg (hf hv)) = mk v hv
      exact mk_eq.mpr (by rw [lf])
  right_inv q := by
    induction q using inductionOn with
    | h v hv =>
      change mk (f (g v)) (hf (hg hv)) = mk v hv
      exact mk_eq.mpr (by rw [lg])

/-- A single positive crossing on the quotient. -/
def P (j : Fin 7) : Equiv.Perm C :=
  permOf (pos j) (neg j) (fun hv => hv.pos j) (fun hv => hv.neg j)
    (fun h => h.pos j) (fun h => h.neg j) (neg_pos j) (pos_neg j)

/-- Cyclic left shift of the tuple. -/
def rot : Equiv.Perm C :=
  permOf shift unshift Good.shift Good.unshift
    (fun h => h.reindex (fun i => i+1)) (fun h => h.reindex (fun i => i-1))
    unshift_shift shift_unshift

/-- Reverse the order of the entries. -/
def rev : Equiv.Perm C :=
  permOf flip flip Good.flip Good.flip
    (fun h => h.reindex Fin.rev) (fun h => h.reindex Fin.rev) flip_flip flip_flip

@[simp] theorem P_mk (j : Fin 7) (v : Tuple) (hv : Good v) :
    P j (mk v hv) = mk (pos j v) (hv.pos j) := rfl

@[simp] theorem P_inv_mk (j : Fin 7) (v : Tuple) (hv : Good v) :
    (P j)⁻¹ (mk v hv) = mk (neg j v) (hv.neg j) := rfl

@[simp] theorem rot_mk (v : Tuple) (hv : Good v) :
    rot (mk v hv) = mk (shift v) hv.shift := rfl

@[simp] theorem rot_inv_mk (v : Tuple) (hv : Good v) :
    rot⁻¹ (mk v hv) = mk (unshift v) hv.unshift := rfl

@[simp] theorem rev_mk (v : Tuple) (hv : Good v) :
    rev (mk v hv) = mk (flip v) hv.flip := rfl

end OutF3.CubeLift
