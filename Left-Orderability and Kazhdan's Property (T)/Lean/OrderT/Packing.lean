import OrderT.Fixed
import OrderT.SlotAction
import OrderT.Schedule

/-! Solve the feedback equations and recover all prescribed maps on one slot. -/
set_option autoImplicit false
noncomputable section
namespace OrderT
namespace Slots
variable {A : Type} [LinearOrder A] {e : A} {s : Fin 4 → Equiv.Perm A} (D : Slots e s)

theorem pack (hr : Relations s) (F : Input)
    (base : ∀ i, D.Acts (fun _ => 1) (F.val i) (s i))
    (p : ℕ → Recipe) :
    ∃ Y : Input, Relations Y.val ∧
      ∀ j, ∃ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (((F.val 0 ^ n)⁻¹ * Y.val 0 ^ n : Lift) (D.pt e t)) = D.pt e ((p j).val Y t) := by
  obtain ⟨u,hbase,hzero,_,hratio,hnear,hreach⟩ := schedule D p
  let v : Input → A → Lift := fun X q => u X (D.d q)
  have vz (X : Input) (q : A) : v X q 0 = 0 := hzero _ _
  choose Φ hΦ using fun X => D.transports (v X) (vz X) (hratio X)
  have contract : ∀ X Y ε, 0 ≤ ε → Near X Y ε → Near (Φ X) (Φ Y) (ε/2) := by
    intro X Y ε he hxy i
    apply D.src_full.near ((Φ X).property i).1 ((Φ Y).property i).1
    rintro ⟨q,t,ht,ht'⟩
    change |(Φ X).val i (D.pt q t) - (Φ Y).val i (D.pt q t)| ≤ _
    rw [(hΦ X i).raw (vz X) q t ht ht', (hΦ Y i).raw (vz Y) q t ht ht',
      pt_sub,abs_mul,abs_of_nonneg (D.l_nonneg _)]
    exact hnear X Y ε he hxy i q t
  obtain ⟨Y,hY⟩ := fixed Φ contract
  have hy : ∀ i, D.Acts (v Y) (Y.val i) (s i) := by
    have a := hΦ Y
    rw [hY] at a
    exact a
  refine ⟨Y,D.transfer hy (vz Y) hr,?_⟩
  intro j
  obtain ⟨m,hm⟩ := hreach j
  obtain ⟨n,hn⟩ := D.reach m
  refine ⟨n,?_⟩
  intro t ht ht'
  have a := ((hy 0).pow n).map e t ht ht'
  have b0 : v Y e = 1 := by unfold v; rw [D.d_base,hbase]
  have b1 : v Y ((s 0^n) e) = (p j).val Y := by unfold v; rw [hn,hm]
  rw [b0,Lift.one_apply,b1] at a
  have hp := Lift.on_unit ((p j).property.2 Y) ht ht'
  have b := ((base 0).pow n).map e _ hp.1 hp.2
  simp only [Lift.one_apply] at b
  rw [Lift.mul_apply,a,← b,Lift.inv_apply]

end Slots
end OrderT
