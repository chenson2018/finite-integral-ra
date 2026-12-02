/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part8

/-!
# The refutation of $2630_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o313000030310000130300003130, 0, 1, 4, 4, [0o00100031240, 0o00100020341, 0o10100023140],
    [0, 1, 2]⟩,
   ⟨4, 0o343000030430000440400003340, 0, 1, 4, 1, [0o20000030214, 0o20000020314, 0o30400043201],
    [0, 1, 2]⟩,
   ⟨4, 0o444000040440000440100004410, 0, 1, 1, 2, [0o40300024031, 0o40300034021, 0o50100032041],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 4), (0, 4), (1, 5), (0, 7), (1, 6), (1, 7)])
    (imports :=
      [(5, 0o134300010343000330210004420400033140), (5, 0o334100030143000310430004440400013340),
       (5, 0o334400030344000330420004440100044210), (5, 0o444100040334000430340004330400014440),
       (5, 0o344400030142000410410004440400042140), (5, 0o444400040444000440110004410200044120)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
