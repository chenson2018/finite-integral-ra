/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part15
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part19
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part20

/-!
# The refutation of $738_{1316}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨5, 0o343300040332000340410004430400042130, 0, 1, 4, 4, [0o00000231045, 0o10300005214,
    0o20200420513, 0o10100003051], [0, 1, 2, 3, 3]⟩,
   ⟨5, 0o333100040334000440240004420100013310, 0, 1, 3, 4, [0o30200132540, 0o40300005240,
    0o50400052134, 0o60300135240, 0o10000002145, 0o10000002135], [0, 1, 2, 3, 4, 5, 5, 4]⟩,
   ⟨5, 0o113200010244000120440004330400023330, 0, 1, 4, 4, [0o10000003205, 0o70000043205], [0, 0,
    1]⟩,
   ⟨5, 0o424100030244000220440003330400013330, 0, 1, 4, 4, [0o10000003205], [0, 0]⟩,
   ⟨5, 0o444100030244000320440003330400013330, 0, 1, 4, 4, [0o10000003205, 0o10100003254], [0, 0,
    1]⟩,
   ⟨5, 0o443400030234000320340004440100033310, 0, 1, 3, 2, [0o100200214530, 0o100200314520,
    0o110200314520, 0o120300035142], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (4, 0), (5, 1), (2, 1), (1, 0), (5, 2), (5, 3), (0, 3), (5, 6), (5, 7), (3, 1)])
    (imports :=
      [(6, 0o441320030324100340443001230440043330100214310), (4, 0o243000020430000330400004430),
       (6, 0o434330030134400410432003430410043430400432130),
       (6, 0o423410030334400240244004420140033310100133310), (4, 0o244000020440000330100003310),
       (6, 0o331310040444100430244001320440043330400113330),
       (6, 0o432410030334400440444002430440033330100133310),
       (5, 0o112100010244000120440002330400013330),
       (6, 0o332240040424100430244002220440023330400313330),
       (6, 0o333240040424100430244004220440023330400313330),
       (5, 0o333200040244000420440004330400023330)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
