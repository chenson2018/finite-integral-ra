/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part28

/-!
# The refutation of $1019_{1316}$, part 29
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 29. -/
def lemmas29 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224100020211000220110003110400011130, 0, 1, 4, 1, [0o00100321054, 0o10100001052], [0, 1,
    1]⟩,
   ⟨5, 0o113200010244000120410004330400023130, 0, 1, 1, 1, [0o20300005240, 0o30400154230,
    0o40000003105, 0o10300005210], [0, 1, 2, 3, 3]⟩,
   ⟨5, 0o114200010234000120310003440300023140, 0, 1, 1, 1, [0o20300005240, 0o50000230415,
    0o10300005413], [0, 1, 2]⟩,
   ⟨5, 0o431400030142000410210001320300032140, 0, 1, 1, 1, [0o60000302415, 0o10300005401,
    0o70000213045, 0o100200304521], [0, 1, 2, 1, 3, 1]⟩]

/-- The networks of the lemmas of part 29 are well formed and occur in no representation. -/
theorem dead29 : ∀ p ∈ lemmas29.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (1, 0), (2, 1), (0, 1), (2, 2), (2, 4), (2, 3), (2, 5)])
    (imports :=
      [(6, 0o211220020112200110413001130410022130200224120), (4, 0o411000030410000130400001130),
       (4, 0o211000020110000110200001120), (6, 0o143340010322100340112004210210042120400312130),
       (4, 0o441000030410000330100001110), (6, 0o211320020413200130241001120430044330100221410),
       (6, 0o213410020134100110423004430120033210100114210),
       (6, 0o211440020331100140231001420310031440200311120),
       (6, 0o233140020311400440231004120310011440200331120)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
