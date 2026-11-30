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

/-!
# The refutation of $1167_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o232220020242200420133002310220022420400224230, 0, 1, 2, 4, [0o00300026350,
    0o10300006540, 0o20200043605], [0, 1, 2]⟩,
   ⟨6, 0o321220040222200220422001230440022230400222330, 0, 1, 2, 4, [0o00300056203,
    0o20100041560], [0, 1]⟩,
   ⟨6, 0o224230020314100240222003120420023230200412220, 0, 1, 3, 2, [0o30300326504,
    0o00400060413, 0o20300026130], [0, 1, 2, 2]⟩,
   ⟨6, 0o232420020432200430242002420220032320200222220, 0, 1, 3, 2, [0o20400063041,
    0o00200035602, 0o20300056120], [0, 1, 2]⟩,
   ⟨6, 0o341130040212300320132001110430012430200442420, 0, 1, 2, 2, [0o20000003416], [0]⟩,
   ⟨6, 0o244230020313200340113003110410024130200424120, 0, 1, 2, 2, [0o20000004516,
    0o20000015406], [0, 1]⟩,
   ⟨6, 0o134140010314100440222003120340013240200312320, 0, 1, 2, 3, [0o00300016503], [0]⟩,
   ⟨6, 0o242210020342100340221002320210022220400111130, 0, 1, 1, 3, [0o20200014632,
    0o20300046215], [0, 0, 1]⟩,
   ⟨6, 0o311110040224200120324001240320013240200123220, 0, 1, 2, 2, [0o10300006420,
    0o20400063420, 0o20100043160], [0, 0, 1, 1, 2, 2]⟩,
   ⟨6, 0o111310010222400120423001230420042230200134220, 0, 1, 2, 2, [0o10300006431,
    0o20100024160, 0o00100003561, 0o20100042061, 0o00100040561], [0, 0, 1, 2, 3, 4]⟩,
   ⟨6, 0o141410010134200310234001420220033420200123220, 0, 1, 3, 2, [0o20400064021], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (2, 0), (1, 0), (0, 4)])
    (imports :=
      [(5, 0o412200030122000110430002230200022420), (4, 0o222000020220000220200002220),
       (5, 0o242200020234000320220002420200023220),
       (6, 0o242240020132100310244002420320022340100313210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
