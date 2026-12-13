/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Cones
public import Solution.Theory.RA79.Symmetry

/-!
# Moving finite samples above a red edge in 79₈₃

In any representation some red edge has a five-colourable upper extreme
set. If arbitrary finite samples can be copied into that set, five colours
suffice everywhere. Abelian translations give such copies.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

private theorem fiveOn {A B S : X → Prop} (a : Block M A) (b : Block M B)
    (ind : Independent M (fun x ↦ S x ∧ ¬ A x ∧ ¬ B x)) : ColoursOn M S 5 := by
  obtain ⟨k,rule⟩ := palette M a b (fun _ ↦ (0 : Fin 1))
  refine ⟨k,fun x y sx sy r e ↦ ?_⟩
  obtain ⟨ax,bx,ay,by',_⟩ := rule x y r e
  exact ind x y ⟨sx,ax,bx⟩ ⟨sy,ay,by'⟩ r

namespace Partition

variable {M} (P : Partition M)

open Classical in
/-- High points on the lower side must complete every red edge
on the upper side whose endpoints they are high over. -/
theorem highChain {x y : X} (hx : P.H x) (hy : P.H y) (xy : M.L x y = 1) :
    Independent M (fun z ↦ P.L z ∧ Extreme M {x,y} 3 z) := by
  have hit (z) (a : P.L z ∧ Extreme M {x,y} 3 z) : M.L y z = 1 :=
    (redTriangle M xy ((a.2 x (by simp)).resolve_right (P.cut x z hx a.1))
      ((a.2 y (by simp)).resolve_right (P.cut y z hy a.1))).1
  exact fun z w az aw ↦ comparable M (.inl rfl) (hit z az) (hit w aw)

open Classical in
theorem fiveHigh {x y : X} (hx : P.H x) (hy : P.H y) (xy : M.L x y = 1) :
    ColoursOn M (Extreme M {x,y} 3) 5 := by
  apply fiveOn M P.high P.wall
  have side (z) (nz : ¬ P.H z ∧ ¬ P.W z) := (P.cover z).resolve_right (not_or.mpr nz)
  exact fun z w az aw ↦ P.highChain hx hy xy z w ⟨side z az.2,az.1⟩ ⟨side w aw.2,aw.1⟩

end Partition

open Classical in
theorem upperFive [Nonempty X] :
    ∃ x y, M.L x y = 1 ∧ ColoursOn M (Extreme M {x,y} 3) 5 := by
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w ret _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨Q,_⟩ := frameOfReturns M l h w ret
  let P := Q.forward
  by_cases ind : Independent M P.H
  · obtain ⟨y,ry,_⟩ := M.wit root root 1 2 (by decide) (by decide)
      (by rw [M.L_self]; decide)
    refine ⟨_,_,ry,fiveOn M P.low P.wall ?_⟩
    have side (z) (n : ¬ P.L z ∧ ¬ P.W z) :=
      ((P.cover z).resolve_left n.1).resolve_right n.2
    exact fun z w az aw ↦ ind z w (side z az.2) (side w aw.2)
  unfold Independent at ind
  push Not at ind
  obtain ⟨x,y,hx,hy,r⟩ := ind
  rcases r with e | e
  · exact ⟨x,y,e,P.fiveHigh hx hy e⟩
  · have yx : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,e]; rfl
    exact ⟨y,x,yx,P.fiveHigh hy hx yx⟩

open Classical in
/-- It suffices to preserve the red graph of each finite sample. -/
def Spread :=
  ∀ (F : Finset X) (x y : X), M.L x y = 1 → ∃ f : X → X,
    (∀ z ∈ F, Extreme M {x,y} 3 (f z)) ∧
    ∀ z ∈ F, ∀ w ∈ F, Red (M.L z w) → Red (M.L (f z) (f w))

theorem fiveOfSpread [Nonempty X] (s : Spread M) : Colourable M 5 := by
  obtain ⟨x,y,xy,k,hk⟩ := upperFive M
  by_contra no
  obtain ⟨F,test⟩ := finitePalette M 5 fun c p ↦ no ⟨c,p⟩
  obtain ⟨f,hi,r⟩ := s F x y xy
  obtain ⟨z,fz,w,fw,zw,e⟩ := test (k ∘ f)
  exact hk _ _ (hi z fz) (hi w fw) (r z fz w fw zw) e

section Abelian

variable [AddCommGroup X]

theorem translateHigh (tr : TranslationInvariant M) (F E : Finset X) :
    ∃ t, ∀ z ∈ F, Extreme M E 3 (z+t) := by
  classical
  obtain ⟨t,_,h⟩ := extreme M (.inl rfl) (.inl rfl) 0
    (F.biUnion fun z ↦ E.image fun x ↦ x-z)
  refine ⟨t,fun z fz x ex ↦ ?_⟩
  have a := h (x-z) (Finset.mem_biUnion.mpr ⟨z,fz,Finset.mem_image_of_mem _ ex⟩)
  rwa [add_comm z t,← sub_add_cancel x z,tr]

theorem abelianSpread (tr : TranslationInvariant M) : Spread M := by
  classical
  intro F x y _
  obtain ⟨t,h⟩ := translateHigh M tr F {x,y}
  exact ⟨fun z ↦ z+t,h,fun z _ w _ r ↦ by rwa [tr]⟩

theorem catalogAbelianPalette {N : AtomicNetwork ra79 X} (sat : N.Saturated) :
    let R := sound.repOfNetwork sat
    TranslationInvariant R → ExactPalette R 4 ∨ ExactPalette R 5 := by
  intro R tr
  have top := fiveOfSpread R (abelianSpread R tr)
  rcases rangeOfColours R with h | h | ⟨_,F,test⟩
  · exact .inl h
  · exact .inr h
  obtain ⟨k,hk⟩ := top
  obtain ⟨x,_,y,_,r,e⟩ := test k
  exact (hk x y r e).elim

end Abelian

end RACatalog.S0N2.RA79
