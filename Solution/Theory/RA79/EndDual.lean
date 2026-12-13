/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup
public import Solution.Theory.RA79.Opposite

/-! # Reversing the two blue directions at finite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.BlueDual
open Deletion PageCover

variable {X : Type*} {M : code.Rep X} {a b : ℕ} {x y : X}

theorem label : (dual M).L x y = b ↔ M.L x y = swap b :=
  ⟨fun e ↦ (invol _).symm.trans (congrArg swap e),
    fun e ↦ (congrArg swap e).trans (invol _)⟩

theorem forward : (dual M).L x y = 3 ↔ M.L y x = 3 := by
  rw [label]
  exact ⟨fun e ↦ flip M (.inr rfl) e,fun e ↦ flip M (.inl rfl) e⟩

theorem blue (h : Blue b) : Blue (swap b) := by
  rcases h with rfl | rfl <;> decide

theorem blueChain {s : ℕ → X} (h : BlueChain (dual M) s) : BlueChain M s := by
  obtain ⟨d,r,f⟩ := h
  exact ⟨_,blue r,fun i j ij ↦ label.mp (f i j ij)⟩

theorem redLabel (r : Red a) : (dual M).L x y = a ↔ M.L x y = a := by
  rw [label,fixed r]

theorem noHalfGraph (free : ∀ x y c e, ¬ HalfGraph M x y c e) :
    ∀ x y c e, ¬ HalfGraph (dual M) x y c e := by
  intro s t c e h
  exact free s t c (swap e) ⟨blueChain h.left,blueChain h.right,h.red,blue h.blue,
    fun i j ij ↦ (redLabel h.red).mp (h.early i j ij),
    fun i j ij ↦ label.mp (h.late i j ij)⟩

theorem noStaircase (straight : ∀ x y d, ¬ Staircase M x y d) :
    ∀ x y d, ¬ Staircase (dual M) x y d := by
  intro s t d h
  exact straight s t d ⟨blueChain h.left,blueChain h.right,h.red,
    fun i j ij ↦ (redLabel h.red).mp (h.earlier i j ij),
    fun i j ij ↦ (redLabel h.red).mp (h.later i j ij)⟩

variable {A B C : X → Prop}

theorem limit : Limit (dual M) A ↔ Limit M A := by
  simp only [Limit,dual,red]

theorem from_iff : From (dual M) A B ↔ From M A B := by
  simp only [From,dual,red]

theorem endLimit : EndLimit (dual M) A b ↔ EndLimit M A (swap b) := by
  simp only [EndLimit,label]
  simp only [dual,red]

def vertex (M : code.Rep X) : Vertex M ≃ Vertex (dual M) where
  toFun v := ⟨v.val,limit.mpr v.property⟩
  invFun v := ⟨v.val,limit.mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem centre : Centre (dual M) A B C ↔ Centre M A B C := by
  constructor <;> intro h
  · exact ⟨h.cover,from_iff.mp h.centre,from_iff.mp h.left,from_iff.mp h.right⟩
  · exact ⟨h.cover,from_iff.mpr h.centre,from_iff.mpr h.left,from_iff.mpr h.right⟩

theorem holes : Holes (dual M) A C ↔ Holes M A C := by
  simp only [Holes,dual,red]

theorem sampling {first : Bool} (h : Sampling M B A C (!first)) :
    Sampling (dual M) A B C first := by
  obtain ⟨middle,excl,ordered,gaps,star⟩ := h
  refine ⟨fun u v bu cu av cv ↦ ?_,fun x a b ↦ excl x b a,
    fun u v bu cu av cv e ↦ ordered v u av cv bu cu (forward.mp e),holes.mpr ?_,?_⟩
  · simp only [from_iff,forward]
    simpa only [and_comm] using middle v u av cv bu cu
  · cases first <;> exact gaps
  · cases first <;> exact centre.mpr star

/-- Swapping ends also swaps the order of the two adjacent supports.
Absence of half-graphs makes their contact symmetric. -/
theorem endSetup (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : EndSetup M) :
    EndSetup (dual M) := by
  refine ⟨fun b r ↦ ?_,?_⟩
  · apply ((fin.finite _ (blue r)).image (vertex M)).subset
    intro v h
    exact ⟨(vertex M).symm v,endLimit.mp h,rfl⟩
  · intro A B low high adj first
    have a : EndLimit M A 3 := endLimit.mp low
    have b : EndLimit M B 4 := endLimit.mp high
    obtain ⟨C,h⟩ := fin.sample b a ((contact free a.limit b.limit).mp (from_iff.mp adj)) (!first)
    exact ⟨C,sampling h⟩

end RACatalog.S0N2.RA79.BlueDual
