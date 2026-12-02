/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part63
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part67
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part69

/-!
# The refutation of $2820_{3013}$, part 70
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 70. -/
def lemmas70 : List CycleCode.ChunkLemma :=
  [⟨4, 0o144000010310000430200004120, 0, 1, 3, 3, [0o00300004130, 0o10000001034, 0o20000030214,
    0o30100010342], [0, 1, 2, 0, 1, 3, 0, 1]⟩,
   ⟨4, 0o131000010440000340300001430, 0, 1, 2, 3, [0o40000003014, 0o50100010243, 0o10300004021],
    [0, 1, 2, 0, 2]⟩,
   ⟨4, 0o441000040410000440300001130, 0, 1, 1, 2, [0o60000001324, 0o60000001234, 0o70100003241],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 70 are well formed and occur in no representation. -/
theorem dead70 : ∀ p ∈ lemmas70.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas63.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (2, 0), (2, 1), (1, 2), (2, 2), (2, 3), (0, 2)])
    (imports :=
      [(4, 0o323000030420000240400003240), (4, 0o243000020430000440400003340),
       (5, 0o414100040123000110320004230300013230), (5, 0o243300020431000440110003310300031130),
       (4, 0o132000010320000330300002230), (5, 0o343300030421000440110003210300031130),
       (5, 0o311100030442000140440001440300012430), (4, 0o444000040440000440200004420)])
    (CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
