/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Separator

/-! # A blue neighbour outside a block -/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {A : X → Prop}

/-- No block contains the entire blue past or future of a point. -/
theorem blueOutside {d : ℕ} (blue : d = 3 ∨ d = 4) (p : Block M A) (x : X) :
    ∃ y, M.L x y = d ∧ ¬ A y := by
  have dl : d < code.k := by rcases blue with rfl | rfl <;> decide
  obtain ⟨u,xu,_⟩ := M.wit x x d (code.conv d) dl (sound.lawful.conv_lt dl)
    (by rw [M.L_self]; exact sound.lawful.cyc_conv_self dl)
  by_cases au : A u
  · obtain ⟨b,rb,miss⟩ := p u au
    obtain ⟨y,uy,yx⟩ := M.wit u x b (code.conv d)
      (by rcases rb with rfl | rfl <;> decide) (sound.lawful.conv_lt dl)
      (by rw [M.L_conv sound.lawful x u,xu]
          rcases blue with rfl | rfl <;> rcases rb with rfl | rfl <;> decide)
    exact ⟨y,by rw [M.L_conv sound.lawful y x,yx,sound.lawful.conv_conv dl],
      fun ay ↦ miss y ay uy⟩
  · exact ⟨u,xu,au⟩

end RACatalog.S0N2.RA79
