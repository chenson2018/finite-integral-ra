/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutFive
public import Solution.Theory.RA79.LimitCut

/-! # Six colours force a finite cover by cyclic completions -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra IndependentCut Deletion
variable {X : Type*} {M : code.Rep X} {W : X → Prop}

/-- The independent-limit alternative is impossible for six colours. -/
theorem pageCoverOfSix [Nonempty X] (s : ExactPalette M 6) : PageCover M := by
  apply PageCover.iff_no_independent_limit.mpr
  rintro ⟨W,lim,ind⟩
  obtain ⟨_,_,cov,cut,low,high,_,_,_,lx,hz,wy⟩ := lim.partition ind s
  exact noSix (.inl rfl) cov cut ind low high wy hz lx s

theorem fiveOrPages [Nonempty X] (M : code.Rep X) : Colourable M 5 ∨ PageCover M := by
  apply or_iff_not_imp_left.mpr
  intro n
  exact pageCoverOfSix ⟨six M,finitePalette M _ fun f g ↦ n ⟨f,g⟩⟩

theorem catalogSixPages [Nonempty X] {N : AtomicNetwork ra79 X} (sat : N.Saturated) :
    let R := sound.repOfNetwork sat
    ExactPalette R 6 → PageCover R :=
  fun s ↦ pageCoverOfSix s

theorem representable_iff_fiveOrPages : Representable (ComplexAlgebra ra79) ↔
    ∃ (Y : Type) (_ : Infinite Y) (R : code.Rep Y),
      ExactPalette R 4 ∨ ExactPalette R 5 ∨ (ExactPalette R 6 ∧ PageCover R) := by
  rw [representable_iff_palette]
  constructor
  · rintro ⟨Y,inf,R,h⟩
    exact ⟨Y,inf,R,h.imp_right (Or.imp_right fun s ↦ ⟨s,pageCoverOfSix s⟩)⟩
  rintro ⟨Y,inf,R,h⟩
  exact ⟨Y,inf,R,h.imp_right (Or.imp_right And.left)⟩

end RACatalog.S0N2.RA79
