/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part13

/-!
# The refutation of $1019_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨7, 0o414311030131220110224403420211041220110123110201231120, 0, 1, 1, 4, [0o00300357102,
    0o10004213507], [0, 1]⟩,
   ⟨7, 0o134411010113220410221103120244034220110121310201213120, 0, 1, 1, 4, [0o00500713054,
    0o00300257104], [0, 1]⟩,
   ⟨7, 0o331122040331110440221101420211011220440211130202111320, 0, 1, 1, 4, [0o00300467103,
    0o10002314607], [0, 1]⟩,
   ⟨7, 0o111122010244330120341101340233013320110241410202414120, 0, 1, 1, 3, [0o00200031726,
    0o00200051746, 0o20300007420], [0, 1, 2]⟩,
   ⟨7, 0o411422030243110120431101330211034420110211110202111120, 0, 1, 1, 3, [0o00400176230,
    0o00400176540, 0o20300007430], [0, 1, 2]⟩,
   ⟨7, 0o411212030223140120234301220141024410320113340102341210, 0, 1, 1, 3, [0o30205230746,
    0o40607643502, 0o20100003170, 0o00200042736, 0o51607256403], [0, 1, 2, 2, 2, 2, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (1, 12), (0, 1), (1, 17), (2, 8), (1, 19)])
    (imports :=
      [(6, 0o421120030322100240412001230210012120100212110),
       (7, 0o242142020121120310122302210412011230240312120102242310),
       (4, 0o441000030410000330100001110),
       (7, 0o324223040123420210122103210142024210210232320104212110),
       (7, 0o422214030114220210223302120211023220430124130203241420),
       (7, 0o423212030323210240423204230121024210420124230102121210)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
