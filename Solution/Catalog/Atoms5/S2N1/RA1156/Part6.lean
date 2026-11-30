/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1156.Base
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part5

/-!
# The refutation of $1156_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1156

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨4, 0o422000030220000220400002230, 0, 1, 1, 2, [0o00000032104, 0o10400041023, 0o20100031240],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 0), (1, 0)])
    (imports :=
      [(5, 0o422300030223000220420002230100044210), (5, 0o214300020422000130220003220300042240),
       (5, 0o244200020224000320420003230100023210)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1156
