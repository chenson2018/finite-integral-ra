/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part19
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part21

/-!
# The refutation of $738_{1316}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨6, 0o312430040313300140433002130430034430300444440, 0, 1, 2, 4, [0o00100023064,
    0o10300006042], [0, 1]⟩,
   ⟨6, 0o143110010333200340424004430340014240100123310, 0, 1, 3, 4, [0o20400061324,
    0o30300006325, 0o40300046320, 0o50400063124, 0o60100023561, 0o70500613245, 0o30300006532,
    0o30000003126], [0, 1, 2, 1, 3, 4, 5, 4, 6, 7, 7, 6, 7, 7]⟩,
   ⟨6, 0o244340020441100330444003330420041330100313210, 0, 1, 4, 4, [0o100400065432,
    0o30300006215, 0o30100002063, 0o110000032056, 0o30100002065, 0o120500605432, 0o60400062430],
    [0, 1, 2, 3, 4, 5, 6, 4]⟩,
   ⟨6, 0o133230010344100440343004340420023330100414210, 0, 1, 3, 4, [0o30300006234,
    0o50400062035, 0o70500602354, 0o60100032460, 0o30300006423, 0o30000002036], [0, 0, 1, 2, 3, 3,
    4, 4, 5, 5, 5, 5]⟩,
   ⟨6, 0o244430020414100330444003130240033320100413310, 0, 1, 3, 3, [0o60000002536,
    0o30300006205, 0o30100002163, 0o110000032156, 0o30100002165, 0o120500625431, 0o60400061432],
    [0, 1, 0, 0, 1, 2, 3, 4, 5, 6, 4]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 1), (0, 0), (4, 3), (2, 0), (1, 1), (4, 4), (4, 0), (3, 4), (4, 2), (4, 5), (3, 5)])
    (imports :=
      [(5, 0o333100040334000440240004420100013310), (4, 0o244000020440000330100003310),
       (5, 0o424100030244000220440003330400013330), (4, 0o243000020430000330400004430),
       (5, 0o333200040244000420440004330400023330), (5, 0o444100030244000320440003330400013330),
       (5, 0o343300040332000340410004430400042130),
       (6, 0o444440030244100320443003330440033330100314310),
       (5, 0o113200010244000120440004330400023330), (5, 0o443400030234000320340004440100033310),
       (6, 0o331330040313200440244001120440044330400423330)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
