/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part5

/-!
# The refutation of $1224_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o233400020411000430110004110100031110, 0, 1, 3, 1, [0o00300025143, 0o10100143250,
    0o20500532140, 0o30100143250, 0o40500532140], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o114100010124000110410003230100013110, 0, 1, 1, 1, [0o50500504213], [0]⟩,
   ⟨5, 0o431100030244000420110001310400013130, 0, 1, 1, 4, [0o60200234510, 0o70300345210,
    0o100200432510], [0, 1, 2]⟩,
   ⟨5, 0o111100010111000110110001110400011130, 0, 1, 4, 2, [0o110100043251, 0o120500531204,
    0o130100021450, 0o120500541203, 0o130100021350, 0o120500541302, 0o130100031450,
    0o130100041350, 0o00100004351, 0o130100031250, 0o130100041250, 0o00100004251, 0o00100003251],
    [0, 1, 2, 3, 2, 4, 4, 2, 5, 6, 7, 8, 9, 9, 6, 10, 11, 7, 12, 8]⟩,
   ⟨5, 0o112100010121000110210002220300011140, 0, 1, 1, 1, [0o140000243015, 0o140000342015,
    0o140000432015, 0o150000432015], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (4, 0), (0, 3), (4, 1), (0, 4), (4, 2), (4, 3), (1, 4), (1, 5), (3, 1), (4, 4),
       (2, 0), (4, 5), (4, 6)])
    (imports :=
      [(5, 0o114300010141000110410003330200041120),
       (6, 0o411110030234400120411001430110013110400131130),
       (6, 0o131440010412100430141001110410032330400311130),
       (6, 0o411110030234400120411001430410013130400131130),
       (6, 0o331440040412100430141001110410032330400311130),
       (6, 0o111140010111300110141001110410011330200341120),
       (6, 0o241110020334400340111001410410013130400131130),
       (6, 0o332440040431100430141002410110031310400311130),
       (6, 0o434110030234400420411003430410013130400131130),
       (5, 0o112100010121000110210002220200011120),
       (6, 0o222340020111100210141002110110041310100311110),
       (5, 0o112100010124000110410002230300013140),
       (6, 0o111230010112400110124001110410022230100433110),
       (6, 0o111240010112400110124001110410022230100333110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
