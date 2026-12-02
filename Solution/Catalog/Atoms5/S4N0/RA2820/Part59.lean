/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part58

/-!
# The refutation of $2820_{3013}$, part 59
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 59. -/
def lemmas59 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444300040441000440210004420200031120, 0, 1, 4, 4, [0o00000304215, 0o10400153240], [0,
    1]⟩,
   ⟨5, 0o324400030444000240440004440200044420, 0, 1, 2, 3, [0o20100432051, 0o30000010245,
    0o40100032051], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 59 are well formed and occur in no representation. -/
theorem dead59 : ∀ p ∈ lemmas59.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas58.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 0), (2, 2), (1, 0), (0, 0)])
    (imports :=
      [(6, 0o144430010312400430442004140210042420400342140),
       (6, 0o442420040234400420441002340410044440300241130),
       (6, 0o324140030441400240414004440220011120300444230),
       (5, 0o244300020442000440210004420400032140), (5, 0o444400040444000440220004420300044230)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead58 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
