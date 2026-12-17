import Surface29.CertificateBase

/-! The pullbacks used in the search, with their inverses on normalized forms. -/
set_option autoImplicit false
namespace Surface29.Certificate

def Form.flip (s : Form) : Form := ⟨-s.a,-s.x,-s.y,-s.d⟩

def Form.canon (s : Form) : Form := if 0 < s.a then s else s.flip

def forwardRaw (s : Form) : Bool → Form
  | false => ⟨3 * s.a + 3 * s.x + 3 * s.y + s.d, -2 * s.a - s.x - s.y,
              s.a + s.y, s.a⟩
  | true => ⟨4 * s.a + 2 * s.x + 4 * s.y + s.d, 2 * s.a + s.x + 3 * s.y + s.d,
              -2 * s.a - 2 * s.x - 3 * s.y - s.d, s.a + s.x + 2 * s.y + s.d⟩

def backwardRaw (s : Form) : Bool → Form
  | false => ⟨s.d, -s.x - s.y - s.d, s.y - s.d, s.a + 3 * s.x + 3 * s.d⟩
  | true => ⟨s.a - s.x + s.y + s.d, -s.x - s.y,
              -s.a + 2 * s.x - s.y - 2 * s.d, s.a - 2 * s.x + 2 * s.y + 4 * s.d⟩

def forward (s : Form) (i : Bool) : Form := (forwardRaw s i).canon
def backward (s : Form) (i : Bool) : Form := (backwardRaw s i).canon

private theorem mat_mul (g h : Mat) : g * h = Mat.mul g h := rfl
private theorem eis_add (g h : Eis) : g + h = Eis.add g h := rfl
private theorem eis_mul (g h : Eis) : g * h = Eis.mul g h := rfl

theorem forward_matrix (s : Form) (i : Bool) :
    (forwardRaw s i).mat = (letter i).star * (s.mat * letter i) := by
  cases i <;>
    simp [forwardRaw, Form.mat, letter, A, B, Mat.star, mat_mul, Mat.mul, eis_mul, eis_add,
      Eis.mul, Eis.add, Eis.bar, Eis.const] <;>
    repeat' first | constructor | ring

theorem backward_matrix (s : Form) (i : Bool) :
    (backwardRaw s i).mat = (letter i).adj.star * (s.mat * (letter i).adj) := by
  have neg (r : Eis) : -r = r.neg := rfl
  cases i <;>
    simp [backwardRaw, Form.mat, letter, A, B, Mat.star, Mat.adj, mat_mul, Mat.mul, eis_mul,
      eis_add, neg, Eis.neg, Eis.mul, Eis.add, Eis.bar, Eis.const] <;>
    repeat' first | constructor | ring

theorem normalize_mat (s : Form) : Form.normalize s.mat = s.canon := by
  simp [Form.normalize, Form.mat, Form.canon, Form.flip, Eis.const]

theorem forward_pull (s : Form) (i : Bool) : forward s i = pull s (letter i) := by
  unfold forward pull
  rw [← forward_matrix, normalize_mat]

theorem backward_pull (s : Form) (i : Bool) : backward s i = pull s (letter i).adj := by
  unfold backward pull
  rw [← backward_matrix, normalize_mat]

theorem inverse_raw (s : Form) (i : Bool) : backwardRaw (forwardRaw s i) i = s := by
  cases s
  cases i <;> simp [forwardRaw, backwardRaw] <;> repeat' first | constructor | ring

theorem inverse_flip (s : Form) (i : Bool) :
    backwardRaw (forwardRaw s i).flip i = s.flip := by
  cases i <;> simp [forwardRaw, backwardRaw, Form.flip] <;> repeat' first | constructor | ring

theorem reverse_forward {s : Form} (hs : 0 < s.a) (i : Bool) :
    backward (forward s i) i = s := by
  unfold forward backward
  by_cases h : 0 < (forwardRaw s i).a
  · simp [Form.canon, h, inverse_raw, hs]
  · simp only [Form.canon, h, ↓reduceIte, inverse_flip]
    simp [Form.flip, not_lt.mpr hs.le]

end Surface29.Certificate
