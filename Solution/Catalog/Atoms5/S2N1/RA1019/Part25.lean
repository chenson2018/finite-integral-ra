/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part24

/-!
# The refutation of $1019_{1316}$, part 25
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 25. -/
def lemmas25 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443100030211000320110004110200011120, 0, 1, 4, 1, [0o00000032105, 0o10500513240], [0,
    1]⟩,
   ⟨5, 0o221100020211000220110001110400011130, 0, 1, 1, 4, [0o20100431250, 0o30200002510], [0,
    1]⟩]

/-- The networks of the lemmas of part 25 are well formed and occur in no representation. -/
theorem dead25 : ∀ p ∈ lemmas25.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (2, 7), (0, 0)])
    (imports :=
      [(5, 0o211200020112000110210001120400022130),
       (6, 0o144230010114200310231003120310023440100421110),
       (6, 0o212210020122100110134002210210022420100113110), (4, 0o411000030410000130400001130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
