/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part8

/-!
# The refutation of $2627_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o412200040244000120440002440200024420, 0, 1, 1, 4, [0o00100310254, 0o10200432510,
    0o20100312450, 0o30000043215, 0o40100432150], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (1, 15), (0, 14), (2, 12), (3, 1)])
    (imports :=
      [(6, 0o442240040244200420412002440210024120100422110),
       (6, 0o413220040224400120244003220410024440200244120),
       (6, 0o424240040424200240124004210420024240100424210),
       (6, 0o244210020412100440243004120430022440400113340),
       (6, 0o412420040243400120434002440420043340100244210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
