/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1259.Base
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part13

/-!
# The refutation of $1259_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1259

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨4, 0o232000020320000440100002210, 0, 1, 4, 2, [0o00200030412, 0o10100003241], [0, 1]⟩,
   ⟨4, 0o223000020310000240300004140, 0, 1, 2, 2, [0o20000001234, 0o30100021340], [0, 1]⟩,
   ⟨4, 0o241000020230000320300001440, 0, 1, 2, 2, [0o40300014320, 0o50100031240, 0o60400041320,
    0o70300014320], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 15), (1, 0), (1, 1), (1, 2), (1, 4), (1, 6), (1, 3), (1, 5)])
    (imports :=
      [(5, 0o213200020412000130210004120400022130), (5, 0o224100020223000220230003220200014420),
       (5, 0o414200030422000130210003220400022130), (5, 0o324100040223000220230003220200014420),
       (5, 0o232300020422000430210002220300042140), (5, 0o424100030223000220230003220200014420),
       (5, 0o213200020323000140210004220300024140), (5, 0o232300020432000430210002420300042140)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1259
