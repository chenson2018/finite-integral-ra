/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1846.Base
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part4

/-!
# The refutation of $1846_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1846

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o214110020411100140422004140220011220100112210, 0, 1, 2, 4, [0o00300006432,
    0o01300006432, 0o01300006523, 0o00300006523], [0, 0, 1, 1, 2, 3, 2, 3]⟩,
   ⟨6, 0o241420020112100410221001120410042240200211120, 0, 1, 4, 4, [0o00300006215,
    0o10300006150, 0o01300006215], [0, 0, 1, 2, 2, 1]⟩,
   ⟨6, 0o111420010214100120124001110320044230200214220, 0, 1, 4, 4, [0o00300006415,
    0o10300006150, 0o01300006415], [0, 1, 2, 1, 2, 1, 1]⟩,
   ⟨6, 0o121320010114200210224001120410034240200224120, 0, 1, 4, 4, [0o00300006214,
    0o10300006140, 0o01300006214], [0, 1, 1, 2, 1, 1, 2, 1, 1]⟩,
   ⟨6, 0o224230020114200210142004110410024440200322120, 0, 1, 4, 4, [0o00300006213,
    0o00300006214, 0o10300006130, 0o01300006213, 0o00300006314], [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3,
    3, 4, 4, 2, 2]⟩,
   ⟨6, 0o411410040442200140122001410220042220400122240, 0, 1, 4, 2, [0o00300006542,
    0o10200000621, 0o00100002065], [0, 1, 2]⟩,
   ⟨6, 0o421110040224200220413001240210014120100123110, 0, 1, 4, 4, [0o01100003061,
    0o00100002160], [0, 0, 1, 1, 1]⟩,
   ⟨6, 0o112410010214100120423002140230044220200113320, 0, 1, 4, 4, [0o10300006143,
    0o10300006152], [0, 0, 1, 1]⟩,
   ⟨6, 0o324240030213100220234004120210023320100414110, 0, 1, 4, 4, [0o00000005306,
    0o20400061254, 0o30300046132, 0o00100002160], [0, 1, 0, 2, 1, 0, 3, 0]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 4), (0, 5)])
    (imports :=
      [(4, 0o241000020410000440400001140), (4, 0o424000040420000240200004220),
       (5, 0o422300040223000220410002240300033130), (5, 0o332100030432000340320002330200012220)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1846
