/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0731.Base
public import Solution.Catalog.Atoms5.S2N1.RA0731.Part3

/-!
# The refutation of $731_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA731

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o233000020210000420400004130, 0, 1, 1, 4, [0o00400043012, 0o10100031042], [0, 1]⟩,
   ⟨4, 0o123000010320000240200004220, 0, 1, 1, 1, [0o20200002431, 0o20200013420], [0, 1]⟩,
   ⟨4, 0o113000010310000140400004130, 0, 1, 1, 1, [0o30300014032, 0o40400043120], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o314200040332000140310003440200022120), (5, 0o331200040432000430110001410400022130),
       (5, 0o214200020113000110310003140200024120), (5, 0o141400010132000310410001430100032110),
       (5, 0o213100020113000110440004130100014310)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA731
