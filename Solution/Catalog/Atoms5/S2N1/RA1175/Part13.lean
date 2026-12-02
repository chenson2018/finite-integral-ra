/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part12

/-!
# The refutation of $1175_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222400020223000220310002240200034120, 0, 1, 2, 2, [0o00400054312, 0o10300005431,
    0o20100021354], [0, 1, 2]⟩,
   ⟨4, 0o242000020220000320400002230, 0, 1, 4, 4, [0o30000013204, 0o40000023014, 0o50300014032],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 5), (0, 0), (3, 0), (2, 3), (2, 4), (3, 1)])
    (imports :=
      [(6, 0o234210020432100430222003420220022220400112230), (4, 0o222000020220000220200002220),
       (6, 0o124230010324200240222003220220023220400422230),
       (5, 0o324300040221000220210003220400041130), (5, 0o222100020243000220340002340300014340),
       (5, 0o343200040342000340220004320200022220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
