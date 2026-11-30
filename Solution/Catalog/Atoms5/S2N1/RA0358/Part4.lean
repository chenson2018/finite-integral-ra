/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0358.Base
public import Solution.Catalog.Atoms5.S2N1.RA0358.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0358.Part3

/-!
# The refutation of $358_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA358

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o241000020310000340400001130, 0, 1, 4, 2, [0o00400041230, 0o10100032041], [0, 1]⟩,
   ⟨4, 0o411000030340000140200001320, 0, 1, 2, 2, [0o20400040321, 0o30400041023, 0o40400041023,
    0o50200002413], [0, 1, 2, 3]⟩,
   ⟨4, 0o414000030410000130400003130, 0, 1, 2, 3, [0o60200001432, 0o70400043210, 0o100400041320,
    0o110200003412], [0, 1, 2, 3]⟩,
   ⟨4, 0o221000020210000220200001120, 0, 1, 4, 4, [0o120300034120, 0o50300024130, 0o50300034120],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 3), (1, 5), (1, 2), (1, 4), (0, 0), (1, 7), (1, 9), (1, 8), (1, 15)])
    (imports :=
      [(5, 0o213300020434000130210004420100043110), (5, 0o213400020143000110430004330200034420),
       (5, 0o222200020132000210410002430300022140), (5, 0o222400020241000220310002340300031140),
       (5, 0o223100020241000220310004340300011140), (5, 0o322100040433000230220002420100014210),
       (5, 0o323100040413000230410004130400014130), (5, 0o313200040414000130410004130400023130),
       (5, 0o342200040134000310440002430100023310), (5, 0o323100040414000230320004140300013240),
       (5, 0o322100040443000230220002320100014210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA358
