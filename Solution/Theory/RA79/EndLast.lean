/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndPair

/-! # The last middle on a path of returns -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- The last middle contacts at least one of the first two ends.
Otherwise a sample in the last middle belongs to all three earlier middles. -/
theorem last {B C D E H Q R S T : Vertex M} (n : EndReturn B C Q 4 1)
    (o : EndReturn C D R 3 1) (p : EndReturn D E S 4 1) (q : EndReturn E H T 3 1)
    (all : SeparatedEnds M) : T.Adj B ∨ T.Adj C := by
  classical
  by_contra! bad
  obtain ⟨F,f⟩ := (forcesNotOfNotFrom bad.1).both (forcesNotOfNotFrom bad.2)
  obtain ⟨t,u,⟨et,st⟩,v⟩ := q.shared p.reverse all F
  obtain ⟨bt,ct⟩ := f t u v
  have dt : ¬ D.val t := fun h ↦ p.noThree t h et st
  exact o.noThreeMiddles n.reverse all p t
    (((o.cover t).resolve_left ct).resolve_left dt)
    (((n.cover t).resolve_left bt).resolve_left ct) st

/-- A point of the previous middle cannot have internal sign two in
the last middle. Its edge to a later sample would have both red signs. -/
theorem noInternal {D E H S T : Vertex M} (p : EndReturn D E S 4 1)
    (q : EndReturn E H T 3 1) (all : SeparatedEnds M)
    {z : X} (sz : S.val z) (tz : T.InternalAt 2 z) : False := by
  classical
  obtain ⟨hz,w,hw,zw⟩ := tz
  obtain ⟨t,_,⟨et,st⟩,v⟩ := q.shared p.reverse all {z,w}
  have zt := (v z (by simp)).mp hz
  have wt := (v w (by simp)).mp hw
  have := (cyc (.inr rfl) zw zt wt).1
  have := p.reverse.sign all sz et st zt
  omega

end RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
