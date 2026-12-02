/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part66
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part68
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part73

/-!
# The refutation of $1162_{1316}$, part 74
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 74. -/
def lemmas74 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222400020242000220220002320100032210, 0, 1, 4, 3, [0o00300005243, 0o10100410352,
    0o10100301452, 0o00300005342, 0o20000431025, 0o00300005432, 0o30300005432, 0o40200032540,
    0o20000340125, 0o40200042531, 0o50300045132, 0o50300135042, 0o61100143052], [0, 1, 2, 3, 4, 5,
    6, 7, 8, 9, 10, 11, 12]⟩,
   ⟨7, 0o241212020232420320411201430212022120340131140202222320, 0, 1, 3, 2, [0o70406573042,
    0o100100034570], [0, 1]⟩,
   ⟨7, 0o414212030241220120143203310222021320220124220302222240, 0, 1, 1, 3, [0o00300007032,
    0o70300257316], [0, 0, 1, 1]⟩,
   ⟨7, 0o431222030324210440212201220322023140220222220302122240, 0, 1, 3, 1, [0o00300007162,
    0o111505746301, 0o71301367405], [0, 1, 0, 2]⟩]

/-- The networks of the lemmas of part 74 are well formed and occur in no representation. -/
theorem dead74 : ∀ p ∈ lemmas74.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas68.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas73.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 1), (4, 0), (6, 1), (2, 0), (1, 0), (6, 2), (0, 0), (6, 0), (3, 0), (4, 8)])
    (imports :=
      [(4, 0o122000010220000220200002220), (6, 0o242320020134200310242002420220043320100222210),
       (6, 0o224230020422100230124003210240022220200413320), (4, 0o222000020220000220200002220),
       (5, 0o222200020222000220430002230400022430),
       (6, 0o341220040222200320314001240320022140200223220),
       (6, 0o241320020232200320222001420320042240300222240),
       (7, 0o221242020132220210242301420232022320230322420102242410),
       (5, 0o342200040222000320220002220400022230),
       (7, 0o444212030442310330322203340122022210220142220302122240)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead68 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead73 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
