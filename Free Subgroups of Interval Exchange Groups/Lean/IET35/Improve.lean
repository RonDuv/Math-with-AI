import IET35.Parts
import IET35.Descent
import IET35.Tree
import IET35.Local

/-!
Uniformity in the starting word matters here. Every threshold below is
chosen before the word u. The mass gain then persists over dyadic blocks.
-/
set_option autoImplicit false
namespace IET35

theorem no_gap {ρ : Action} {μ : Mean} (B : Book ρ) (hi : Invariant μ ρ)
    (hg : Gap μ ρ) : False := by
  obtain ⟨a, ha⟩ := parts B hi hg
  obtain ⟨b, hb⟩ := combine hi
  obtain ⟨c, hc⟩ := localize hi
  apply impossible_descent (μ := μ) (ρ := ρ)
  refine ⟨a+b+c, ?_⟩
  intro t ht u hu hw
  let N : ℕ := 2^((t+1)^4 - t^2)
  obtain ⟨E, H, hsub, hm, he, hh⟩ := ha t (by omega) N rfl u hu hw
  obtain ⟨h, hn, hl, hfix⟩ := hb t (by omega) N rfl u hu E H hh
  exact hc t (by omega) N rfl u h hn hw hl _ hsub hm he hfix

end IET35
