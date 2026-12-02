/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1875.Base
public import Solution.Catalog.Atoms5.S4N0.RA1875.Part10

/-!
# The refutation of $1875_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1875

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o232100020241000320210002420100011110, 0, 1, 1, 3, [0o00200420531, 0o10200420531,
    0o20100420351, 0o10200240531, 0o30200042531], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o324100030241000220410004440100011110, 0, 1, 1, 3, [0o40100431250, 0o50400051243], [0,
    1]⟩,
   ⟨5, 0o111100010433000140330001330200013320, 0, 1, 1, 4, [0o60400451032, 0o70300105432,
    0o100100032154, 0o110300315204], [0, 1, 2, 3]⟩,
   ⟨5, 0o324100030341000230410004440100011110, 0, 1, 1, 2, [0o120100341250, 0o130400051342], [0,
    1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (0, 7), (0, 9), (0, 10),
       (0, 11)])
    (imports :=
      [(6, 0o312220030122200110111002210330022130400221340),
       (6, 0o313220030122200110111003210330022130400221340),
       (6, 0o312220030122200110111002210440022140300221430),
       (6, 0o111110010332200130322001330330012230400122340),
       (6, 0o342310030423100440431002240310033330100111110),
       (6, 0o111110010344400130444001440220014420300144230),
       (6, 0o211110020411100140233001120330011330400113340),
       (6, 0o241330020113300410311001130110033110400331140),
       (6, 0o332110030434100340341002330410014440200111120),
       (6, 0o344310030432100440413004340310032130100113110),
       (6, 0o343210030422100440421003240210022220100111110),
       (6, 0o111110010244400120444001440330014430200144320)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1875
