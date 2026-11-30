/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part10
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part14

/-!
# The refutation of $1803_{3013}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨6, 0o432110040114200310142002110420014440100122210, 0, 1, 4, 4, [0o00400065213,
    0o10203450621, 0o20100215064, 0o30403064215], [0, 1, 2, 3]⟩,
   ⟨6, 0o441410040141400410414001440310041130200144120, 0, 1, 4, 2, [0o40105431260,
    0o50105014362, 0o60100413562], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 1), (0, 0), (2, 0), (2, 2), (2, 4), (2, 3)])
    (imports :=
      [(6, 0o412120040214100120213002120410014140400213140),
       (7, 0o132114010421140340132102210421011340140112210404411440),
       (6, 0o422110040114400210144002110420014440100144210),
       (7, 0o221143020422110240224201220144012210420414440103124210),
       (7, 0o444121040114240410142404110322014430210222220401442140),
       (7, 0o144441010244410420112304410124044110240442220201134420),
       (7, 0o424141040114340210142304110434014440410432340301434130)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
