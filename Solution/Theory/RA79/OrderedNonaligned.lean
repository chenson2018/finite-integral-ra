/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedNonaligned

/-! # Normalizing the first chain and prescribing its order -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion
universe u v
variable {X : Type u} {I : Type v} [LinearOrder I] {M : code.Rep X}

/-- Interchange the chains and read both in reverse index order. -/
theorem OrderedHalfGraph.turn {x y : Iᵒᵈ → X} {a b c d : ℕ}
    (o : OrderedHalfGraph M x y a b c d) :
    OrderedHalfGraph M (y ∘ OrderDual.toDual) (x ∘ OrderDual.toDual)
      (3 - a) (7 - b) (7 - d) (7 - c) := by
  refine ⟨rr o.red,br o.blue,br o.second,br o.first,?_,?_,?_⟩
  · intro i j ij
    obtain ⟨f,g⟩ := o.chains (OrderDual.toDual j) (OrderDual.toDual i) ij
    exact ⟨flip M o.second g,flip M o.first f⟩
  · exact fun i j ij ↦ rev o.red (o.early (OrderDual.toDual j) (OrderDual.toDual i) ij)
  exact fun i j ij ↦ flip M o.blue (o.late (OrderDual.toDual j) (OrderDual.toDual i) ij)

/-- The order can be chosen freely and the first chain can always
be made to run against the blue cross label, in a single extension. -/
theorem extendNonaligned [Nonempty X] (M : code.Rep X) (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ (x y : I → Y) (a b d : ℕ),
        OrderedHalfGraph R x y a b (7 - b) d ∧ UniformOver R e x ∧ UniformOver R e y := by
  obtain ⟨x,y,a,b,c,d,h,n⟩ := forcedNonaligned M
  have k := h.blue
  rcases n with n|n
  · have j := h.first
    obtain rfl : c = 7 - b := by omega
    obtain ⟨Y,R,e,inj,old,x',y',o⟩ := h.extend I
    exact ⟨Y,R,e,inj,old,x',y',a,b,d,o⟩
  have j := h.second
  obtain rfl : d = 7 - b := by omega
  obtain ⟨Y,R,e,inj,old,x',y',o,f,g⟩ := h.extend Iᵒᵈ
  exact ⟨Y,R,e,inj,old,_,_,_,_,_,o.turn,g,f⟩

theorem representable_iff_orderedNonaligned (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y) (x y : I → Y) (a b d : ℕ),
        OrderedHalfGraph R x y a b (7 - b) d := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,e,_,_,x,y,a,b,d,t,_⟩ := extendNonaligned M I
    exact ⟨Y,⟨e (Classical.choice h)⟩,R,x,y,a,b,d,t⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
