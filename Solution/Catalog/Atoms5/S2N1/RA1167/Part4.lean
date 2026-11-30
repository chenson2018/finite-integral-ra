/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part3

/-!
# The refutation of $1167_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o422200030222000220220002220400022230, 0, 1, 1, 2, [0o00300215043, 0o10200012543], [0,
    1]⟩,
   ⟨5, 0o224200020234000220220003420200023220, 0, 1, 3, 2, [0o20500513402, 0o30400152304], [0,
    1]⟩,
   ⟨5, 0o422400030411000230310002140300031140, 0, 1, 1, 2, [0o40000423015, 0o50400352014,
    0o60000304215], [0, 1, 2]⟩,
   ⟨5, 0o222400020241000220310002340100031110, 0, 1, 1, 2, [0o70300005432, 0o100400051432,
    0o100200041532, 0o110500513240, 0o120100041352, 0o110200321540, 0o130200032541,
    0o140300235140], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (3, 1), (3, 3), (3, 2), (3, 5), (3, 4), (3, 6), (2, 0), (1, 0), (3, 7), (3, 8),
       (3, 9), (0, 6)])
    (imports :=
      [(6, 0o232220020242200420133002310220022420400224230),
       (6, 0o321220040222200220422001230440022230400222330),
       (6, 0o232420020432200430242002420220032320200222220),
       (6, 0o224230020314100240222003120420023230200412220),
       (6, 0o244230020313200340113003110410024130200424120),
       (6, 0o341130040212300320132001110430012430200442420),
       (6, 0o134140010314100440222003120340013240200312320), (4, 0o222000020220000220200002220),
       (5, 0o242200020234000320220002420200023220),
       (6, 0o242210020342100340221002320210022220400111130),
       (6, 0o311110040224200120324001240320013240200123220),
       (6, 0o111310010222400120423001230420042230200134220),
       (6, 0o243210020342100340221004320210022220400111130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
