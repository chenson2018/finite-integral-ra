/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossPartners
public import Solution.Theory.RA79.TurnConflict0
public import Solution.Theory.RA79.TurnConflict1
public import Solution.Theory.RA79.TurnConflict2
public import Solution.Theory.RA79.IncomingConflict

/-!
# Reciprocal partners forced by successive crossings

The conflict proofs apply with either choice of positive red sign and
either orientation of the blue order. Here the negations of the desired
partner statements supply their final premises.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {A B C H L N W : Ultrafilter X}

theorem noPartner (k : Blue b) (l : AtEnd M (7 - b) L)
    (no : ¬ HasPartner M (7 - b) L) (Q) (h : AtEnd M b Q)
    (a : first M L Q ≠ b) (c : first M Q L ≠ 7 - b) : False :=
  no ⟨Q,by rwa [bd k],(h.colour L).resolve_right a,(l.colour Q).resolve_right c⟩

theorem turnOpposite (k : Blue b) (r : Red d) (a : OneWay M A B (7 - b) (3 - d))
    (c : OneWay M B C b d) :
    ∃ Q, AtEnd M (7 - b) Q ∧ Red (first M B Q) ∧ first M Q B = d := by
  by_contra no
  apply turnConflict0 k r c.hi c.lo a.hi c.forward a.forward a.backward c.backward
  exact fun Q h f g ↦ no ⟨Q,h,(h.colour B).resolve_right f,g⟩

theorem turnOppositeStrong (k : Blue b) (r : Red d) (a : OneWay M A B (7 - b) (3 - d))
    (c : OneWay M B C b d) (no : ¬ HasPartner M (7 - b) C) :
    ∃ Q, AtEnd M (7 - b) Q ∧ first M B Q = d ∧ first M Q B = d := by
  by_contra bad
  exact turnConflict1 k r c.hi c.lo a.hi c.forward a.forward a.backward c.backward
    (fun Q h f g ↦ bad ⟨Q,h,f,g⟩) (noPartner k c.lo no)

theorem turnSame (k : Blue b) (r : Red d) (a : OneWay M A B (7 - b) d)
    (c : OneWay M B C b d) (no : ¬ HasPartner M (7 - b) C) :
    ∃ Q, AtEnd M b Q ∧ first M A Q = 3 - d ∧ first M Q A = d := by
  by_contra bad
  exact turnConflict2 k r c.hi c.lo a.hi c.forward a.forward a.backward c.backward
    (fun Q h f g ↦ bad ⟨Q,h,f,g⟩) (noPartner k c.lo no)

theorem turnIncoming (k : Blue b) (r : Red d) (o : OneWay M H L b d)
    (no : ¬ HasPartner M (7 - b) L) (c : Mixed M H N W b (3 - d))
    (m : first M H N = 7 - b) :
    ∃ A, AtEnd M (7 - b) A ∧ Red (first M A H) := by
  by_contra bad
  refine incomingConflict k r o.hi o.lo c o.forward m
    (fun Q h v u ↦ noPartner k o.lo no Q h u v) ?_ ?_
  · intro Q h e
    have y : first M Q L = 7 - b := by
      apply (o.lo.colour Q).resolve_left
      intro t
      exact no ⟨Q,by rwa [bd k],e.symm ▸ rr r,t⟩
    have a : OneWay M H L (7 - (7 - b)) (3 - (3 - d)) := by rwa [bd k,rd r]
    have p : OneWay M L Q (7 - b) (3 - d) := ⟨o.lo,by rwa [bd k],e,y⟩
    obtain ⟨T,t,u,v⟩ := turnOpposite (br k) (rr r) a p
    exact no ⟨T,t,u,v.symm ▸ rr r⟩
  exact fun Q h ↦ (o.hi.colour Q).resolve_left fun t ↦ bad ⟨Q,h,t⟩

theorem TurnTests.checked (M : code.Rep X) : TurnTests M where
  opposite k r a c := by
    obtain ⟨Q,h,u,v⟩ := turnOpposite k r a c
    exact ⟨Q,h,u,v.symm ▸ r⟩
  same k r a c no := turnSame k r a c no
  incoming k r o no c m := turnIncoming k r o no c.mixed m

end RACatalog.S0N2.RA79.PairSamples
