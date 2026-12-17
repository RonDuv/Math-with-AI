import OrderT.Words
import OrderT.Packing
import OrderT.Kazhdan

/-! Applying the slot theorem to the entire word list. All group elements,
including the conjugated generators, are words in the same alphabet. -/
set_option autoImplicit false
noncomputable section
namespace OrderT
open Words

private theorem choose_shift (y : ℝ) : ∃ j : ℤ, |y - (j : ℝ)/8| ≤ 1/8 := by
  refine ⟨⌊8*y⌋,abs_le.mpr ?_⟩
  constructor <;> linarith [Int.floor_le (8*y),Int.lt_floor_add_one (8*y)]

namespace Slots
variable {A : Type} [LinearOrder A] {e : A} {s : Fin 4 → Equiv.Perm A} (D : Slots e s)

/-- One pair of auxiliary maps for each of the five fixed support intervals. -/
def Recovery (k c : Fin 5 → Lift) : Prop :=
  ∀ i, ∀ F : Input → Lift, Admissible F → (∀ X, Supported (F X) (dl i) (dr i)) →
    ∃ p : Recipe, ∀ (X : Input) (B : Lift),
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → B (D.pt e t) = D.pt e (p.val X t)) →
      F X = c i * (B * k i * B⁻¹ * (k i)⁻¹) * (c i)⁻¹

/-- Every prescribed support factor, evaluated at the solution of the fixed
point problem, is exactly an extractable commutator in the line group. -/
theorem all_fragments (hr : Relations s) (F : Input)
    (hb : ∀ i, D.Acts (fun _ => 1) (F.val i) (s i))
    (k c : Fin 5 → Lift)
    (hk : ∀ i, ∃ L, Bi L (k i)) (hc : ∀ i, ∃ L, Bi L (c i))
    (recov : D.Recovery k c) :
    ∃ Y : Input, Relations Y.val ∧
      ∀ (w : Word) (j : ℤ) (i : Fin 5), ∃ n : ℕ,
        frag (eval F k c w) j i Y = extractWord F.val Y.val k c i n := by
  have a (w : Word) := eval_admissible F k c hk hc w
  choose p hp using fun (w : Word) (j : ℤ) (i : Fin 5) =>
    recov i _ (frag_admissible (a w) j i) (frag_support (a w) j i)
  obtain ⟨enum,he⟩ := exists_surjective_nat Job
  let inputs : ℕ → Recipe := fun m => p (enum m).1 (enum m).2.1 (enum m).2.2
  obtain ⟨Y,hY,hw⟩ := D.pack hr F hb inputs
  refine ⟨Y,hY,?_⟩
  intro w j i
  obtain ⟨m,hm⟩ := he (w,j,i)
  obtain ⟨n,hn⟩ := hw m
  have eq : inputs m = p w j i := by unfold inputs; rw [hm]
  rw [eq] at hn
  exact ⟨n,hp w j i Y _ hn⟩

theorem witness (hr : Relations s) (k c : Fin 5 → Lift)
    (hk : ∀ i, ∃ L, Bi L (k i)) (hc : ∀ i, ∃ L, Bi L (c i))
    (recov : D.Recovery k c) : Question := by
  obtain ⟨F,hF⟩ := D.basic
  have relF : Relations F.val := D.transfer hF (fun _ => rfl) hr
  obtain ⟨Y,hY,hf⟩ := D.all_fragments hr F hF k c hk hc recov
  let K := subgroup F k c Y
  have base (i : Fin 4) : F.val i ∈ K := letter_mem F k c Y (.inl (.inl i))
  have second (i : Fin 4) : Y.val i ∈ K := letter_mem F k c Y (.inl (.inr i))
  have shift (i : Fin 5) : k i ∈ K := letter_mem F k c Y (.inr (.inl (.inl i)))
  have trans (i : Fin 5) : c i ∈ K := letter_mem F k c Y (.inr (.inl (.inr i)))
  have move : eighth ∈ K := letter_mem F k c Y (.inr (.inr ()))
  have good (g : Lift) (hg : g ∈ K) (j : ℤ) (hj : |g 0 - j/8| ≤ 1/8) :
      Packed F.val Y.val k c eighth g j := by
    obtain ⟨w,rfl⟩ := hg
    exact ⟨fun i => frag (eval F k c w) j i Y,hf w j,
      frag_eq (eval_admissible F k c hk hc w) j Y hj⟩
  refine ⟨K, inferInstance, eighth_infinite K move, lift_order K, ?_⟩
  apply packed_property F.val Y.val k c eighth K base second shift trans move
      relF hY eighth_central
  · intro g hg
    obtain ⟨j,hj⟩ := choose_shift (g 0)
    exact ⟨j,good g hg j hj⟩
  · exact good eighth move 0 (by norm_num [eighth])

end Slots
end OrderT
