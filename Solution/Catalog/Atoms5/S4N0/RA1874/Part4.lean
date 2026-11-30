/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1874.Base
public import Solution.Catalog.Atoms5.S4N0.RA1874.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1874.Part3

/-!
# The refutation of $1874_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1874

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o332000030220000320100002210, 0, 1, 4, 3, [0o00100013042, 0o10300014032, 0o20400042031],
    [0, 1, 2]⟩,
   ⟨4, 0o332000030220000320300002230, 0, 1, 3, 4, [0o30200020413, 0o40200020413, 0o51100003241],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 2)])
    (imports :=
      [(5, 0o313200030223000120420003240100023210), (5, 0o313200030441000140220003420300021230),
       (5, 0o242300020232000420210002320300032130), (5, 0o212300020332000130410002340300032130),
       (5, 0o222300020332000230410002340300032130), (5, 0o224400020444000240220004420300044230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1874
