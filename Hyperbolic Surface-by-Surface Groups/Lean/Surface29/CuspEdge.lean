import Surface29.CuspRep
import Surface29.Projection

/-!
# All signed words in the Nielsen moves

Using the half twist normal form and integral symmetries, transport the uniform
bound on the two positive alphabets to all generator directions. This version of
the edge reduction does not require an abstract presentation of Aut(F₂).
-/
set_option autoImplicit false
namespace Surface29.Nielsen
open Certificate

def edgeConstant : ℤ := 7^20
def Good (k : K) : Prop := Uniform edgeConstant base ((rho k).act base)

theorem edge_ge : 1 ≤ edgeConstant := by decide +kernel

theorem Good.inv {k : K} (h : Good k) : Good k⁻¹ := by
  have e := Uniform.act (Uniform.symm h) (g := rho k⁻¹) (by simp)
  rw [← Mat.mul_act, ← map_mul, inv_mul_cancel, map_one, Mat.act_one] at e
  exact e

theorem Good.short {k : K} (h : (base.wedge ((rho k).act base)).norm ≤ edgeConstant) :
    Good k := by
  intro s hs
  have h₁ : 1 ≤ |s.eval base| := abs_pos.mpr (base_valid hs)
  have h₂ : 1 ≤ |s.eval ((rho k).act base)| := abs_pos.mpr (eval_valid hs k)
  apply h.trans
  exact le_trans (le_mul_of_one_le_right (by have := edge_ge; omega) h₁)
    (le_mul_of_one_le_right (by have := edge_ge; exact mul_nonneg (by omega) (abs_nonneg _)) h₂)

theorem Good.left {k g : K} {r : Eis} (h : Good k) (hr : r.norm = 1)
    (hg : (rho g).act base = base.scale r) : Good (g*k) := by
  have e := Uniform.act h (g := rho g) (by simp)
  rw [hg, ← Mat.mul_act, ← map_mul] at e
  apply (uniform_scale_iff hr (Eis.norm_one)).mp
  have one (v : Col) : v.scale 1 = v := by simp [Col.scale]
  rwa [one]

theorem Good.cl {k : K} (h : Good k) : Good (c*k) :=
  h.left (by simp : (-1 : Eis).norm = 1) c_base

theorem Good.cil {k : K} (h : Good k) : Good (c⁻¹*k) := by
  apply h.left (by simp : (-1 : Eis).norm = 1)
  rw [rho_inv, rho_c]
  decide +kernel

theorem good_half (k : K) : Good (half k) ↔ Good k := by
  have xx : X.act base.conj = base := exact_checks.2.1
  have e := uniform_act_iff (x := base.conj) (y := ((rho k).act base).conj)
    (j := edgeConstant) exact_checks.1
  rw [uniform_conj_iff, xx, Mat.conj_act, ← Mat.mul_act, half_rho, Mat.mul_act, xx] at e
  exact e

theorem Good.phi {k : K} (h : Good k) : Good (Nielsen.phi k) := by
  have tt : T.act base = base := exact_checks.2.2.1
  have e := Uniform.act h (g := T) (by decide +kernel)
  rw [tt, ← Mat.mul_act, phi_rho, Mat.mul_act, tt] at e
  exact e

theorem good_spin {g : Aut} (hg : Spin g) {k : K} (h : Good k) : Good (g k) := by
  induction hg with
  | one => exact h
  | fw _ ih => exact (good_half _).mpr ih
  | bw _ ih =>
    apply (good_half _).mp
    rw [MulAut.mul_apply, ← MulAut.mul_apply, mul_inv_cancel]
    exact ih

/-- The pullback of the A,B alphabet by the first letter. -/
def fstLetters : Bool → K
  | false => a
  | true => b * a * a
/-- The pullback of the C,D alphabet by the second letter, in reversed order. -/
def sndLetters : Bool → K
  | false => b
  | true => a * b

theorem first_alphabet (w : List Bool) :
    A * rho ((w.map fstLetters).prod) = word w * A := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have e : A * rho (fstLetters i) = letter i * A := by
      cases i <;> simp only [fstLetters, map_mul, rho_a, rho_b] <;> decide +kernel
    simp only [List.map_cons, List.prod_cons, map_mul, word_cons]
    rw [← mul_assoc, e, mul_assoc, ih, mul_assoc]

theorem second_alphabet (w : List Bool) :
    C * rho ((w.map sndLetters).prod) * (C.adj * M) = M * (word w).bar := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, word_nil]; decide +kernel
  | cons i w ih =>
    have e : C * rho (sndLetters i) = (if i then D else C) * C := by
      cases i <;> simp only [sndLetters, map_mul, rho_a, rho_b] <;> decide +kernel
    have d : (if i then D else C) * M = M * (letter i).bar := by
      cases i <;> decide +kernel
    simp only [List.map_cons, List.prod_cons, map_mul, word_cons, Mat.bar_mul]
    rw [← mul_assoc C, e]
    simp only [mul_assoc] at *
    rw [ih, ← mul_assoc, d]
    simp only [mul_assoc]

theorem word_good (w : List Bool) :
    Uniform edgeConstant cusp ((word w).act cusp) :=
  fun s hs => projection_bound s hs w

theorem first_good (w : List Bool) : Good ((w.map fstLetters).prod) := by
  apply (uniform_act_iff (g := A) (by decide +kernel)).mp
  rw [← Mat.mul_act, first_alphabet, Mat.mul_act, exact_checks.2.2.2.1, Mat.act_scale]
  apply (uniform_scale_iff (by decide +kernel) (by decide +kernel)).mpr
  exact word_good w

theorem second_good (w : List Bool) : Good ((w.map sndLetters).prod) := by
  have hv : C.act base = M.act cusp.conj := exact_checks.2.2.2.2.1
  have hw : (C.adj * M).act cusp.conj = base := by
    rw [Mat.mul_act, ← hv, Mat.adj_act_cancel (by decide +kernel)]
  have hh := (word_good w).conj.act (g := M) (by decide +kernel)
  rw [Mat.conj_act, ← Mat.mul_act, ← second_alphabet, Mat.mul_act, hw, ← hv, Mat.mul_act] at hh
  exact (uniform_act_iff (by decide +kernel : C.det.norm = 1)).mp hh

inductive PosWord : K → Prop
  | first : PosWord a
  | second : PosWord b
  | prod {g h} : PosWord g → PosWord h → PosWord (g*h)

theorem PosWord.image {g : Aut} (ha : PosWord (g a)) (hb : PosWord (g b))
    {k : K} (hk : PosWord k) : PosWord (g k) := by
  induction hk with
  | first => exact ha
  | second => exact hb
  | prod _ _ ih jh => rw [map_mul]; exact .prod ih jh

theorem positive_pos (w : List Bool) : PosWord (positive w a) ∧ PosWord (positive w b) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨.first,.second⟩
  | append_singleton w i ih =>
    cases i <;> simp only [pos_snoc, MulAut.mul_apply, move, R_a, R_b, S_a, S_b, map_mul]
    · exact ⟨ih.1,.prod ih.2 ih.1⟩
    · exact ⟨.prod ih.1 ih.2,ih.2⟩

theorem PosWord.factor {g : Aut} (f : Bool → K) {i j : Bool}
    (ha : g a = f i) (hb : g b = f j) {k : K} (hk : PosWord k) :
    ∃ w : List Bool, g k = (w.map f).prod := by
  induction hk with
  | first => exact ⟨[i],by simpa using ha⟩
  | second => exact ⟨[j],by simpa using hb⟩
  | prod _ _ ih jh =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := jh
    exact ⟨v++w, by simp [map_mul, hv, hw]⟩

theorem PosWord.goodRR {k : K} (hk : PosWord k) : Good ((R*R) k) := by
  obtain ⟨w,e⟩ := hk.factor (g := R*R) fstLetters (i := false) (j := true)
    (by simp [MulAut.mul_apply, fstLetters]) (by simp [MulAut.mul_apply, fstLetters])
  rw [e]
  exact first_good _

theorem PosWord.goodS {k : K} (hk : PosWord k) : Good (S k) := by
  obtain ⟨w,e⟩ := hk.factor (g := S) sndLetters (i := true) (j := false)
    (by simp [sndLetters]) (by simp [sndLetters])
  rw [e]
  exact second_good _

def Edges (g : Aut) : Prop := Good (g a) ∧ Good (g b)

theorem good_Spos (w : List Bool) : Edges (S * positive w) :=
  ⟨(positive_pos w).1.goodS, (positive_pos w).2.goodS⟩

theorem positive_edges (w : List Bool) : Edges (positive w) := by
  match w with
  | [] =>
    change Good a ∧ Good b
    constructor <;> apply Good.short <;> simp only [rho_a,rho_b] <;> decide +kernel
  | [false] =>
    simp only [Edges, pos_cons, pos_nil, mul_one, move, R_a, R_b]
    constructor <;> apply Good.short <;> simp only [map_mul, rho_a,rho_b] <;> decide +kernel
  | true :: v => exact good_Spos v
  | false :: false :: v =>
    simp only [pos_cons, move, ← mul_assoc]
    exact ⟨(positive_pos v).1.goodRR, (positive_pos v).2.goodRR⟩
  | false :: true :: v =>
    simp only [pos_cons, move, ← mul_assoc]
    exact ⟨(positive_edges v).1.phi, (positive_edges v).2.phi⟩

@[simp] theorem half_c : half c = c := by simp only [half, MulAut.mul_apply, R_c, Si_c]
@[simp] theorem halfi_c : half⁻¹ c = c := by
  simp only [half, mul_inv_rev, inv_inv, MulAut.mul_apply, Ri_c, S_c]

theorem positive_c (w : List Bool) : positive w c = c := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [move, MulAut.mul_apply, ih]

theorem Edges.trailing {g f : Aut} (h : Edges g) (hc : g c = c) (hf : Spin f) :
    Edges (g*f) := by
  induction hf generalizing g with
  | one => simpa using h
  | fw _ ih =>
    rw [← mul_assoc]
    apply ih
    · have e : half b = c⁻¹*a := by rw [half_b, c]; group
      simp only [Edges, MulAut.mul_apply, half_a, e, map_mul, map_inv, hc]
      exact ⟨h.2.inv, h.1.cil⟩
    · simp only [MulAut.mul_apply, half_c, hc]
  | bw _ ih =>
    rw [← mul_assoc]
    apply ih
    · have e : half⁻¹ a = c*b := by rw [halfi_a, c]; group
      simp only [Edges, MulAut.mul_apply, halfi_b, e, map_mul, map_inv, hc]
      exact ⟨h.2.cl, h.1.inv⟩
    · simp only [MulAut.mul_apply, halfi_c, hc]

theorem Normal.edges {g : Aut} (hg : Normal g) : Edges g := by
  obtain ⟨x,w,y,hx,hy,rfl⟩ := hg
  have e := (positive_edges w).trailing (positive_c w) hy
  rw [mul_assoc]
  exact ⟨good_spin hx e.1, good_spin hx e.2⟩

end Surface29.Nielsen
