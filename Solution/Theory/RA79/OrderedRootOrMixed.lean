/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootOrMixed
public import Solution.Theory.RA79.OrderedNonaligned

/-! # Rooted or mixed half-graphs of prescribed order -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion
universe u v
variable {X : Type u} {I : Type v} [LinearOrder I] {M : code.Rep X}

/-- A common red neighbour, or opposite blue directions with the second
chain following the blue cross label. -/
def OrderedRootOrMixed (M : code.Rep X) (x y : I → X) (a b c d : ℕ) :=
  OrderedHalfGraph M x y a b c d ∧
    ((∃ p, ∀ i, Page M (x i) (y i) p) ∨ (c = 7 - b ∧ d = b))

theorem extendRootOrMixed [Nonempty X] (M : code.Rep X) (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ (x y : I → Y) (a b c d : ℕ),
        OrderedRootOrMixed R x y a b c d ∧ UniformOver R e x ∧ UniformOver R e y := by
  rcases rootOrMixed M with ⟨Z,S,f,inj,old,_,p,x,y,a,b,h,t⟩ | ⟨x,y,a,b,c,d,o,ne⟩
  · obtain ⟨c,k,u⟩ := h.left
    obtain ⟨d,l,v⟩ := h.right
    have o : OrderedHalfGraph S x y a b c d :=
      ⟨h.red,h.blue,k,l,fun i j ij ↦ ⟨u i j ij,v i j ij⟩,h.early,h.late⟩
    obtain ⟨Y,R,e,m,s,x',y',g,r,w,q⟩ := o.extendWith
      (fun z i j ↦ z = p → Red i ∧ Red j) (by rintro _ i rfl; exact t i) I
    exact ⟨Y,R,e ∘ f,m.comp inj,fun i j ↦ (s _ _).trans (old i j),x',y',a,b,c,d,
      ⟨g,.inl ⟨e p,fun i ↦ q p i rfl⟩⟩,fun z ↦ r (f z),fun z ↦ w (f z)⟩
  have k := o.blue
  have l := o.first
  have m := o.second
  by_cases eq : d = b
  · obtain ⟨Y,R,e,inj,old,x',y',g,r,w⟩ := o.extend I
    exact ⟨Y,R,e,inj,old,x',y',a,b,c,d,⟨g,.inr ⟨by omega,eq⟩⟩,r,w⟩
  obtain ⟨Y,R,e,inj,old,x',y',g,r,w⟩ := o.extend Iᵒᵈ
  exact ⟨Y,R,e,inj,old,_,_,_,_,_,_,⟨g.turn,.inr ⟨by omega,by omega⟩⟩,w,r⟩

theorem representable_iff_orderedRootOrMixed (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y) (x y : I → Y) (a b c d : ℕ),
        OrderedRootOrMixed R x y a b c d := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,e,_,_,x,y,a,b,c,d,t,_⟩ := extendRootOrMixed M I
    exact ⟨Y,⟨e (Classical.choice h)⟩,R,x,y,a,b,c,d,t⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
