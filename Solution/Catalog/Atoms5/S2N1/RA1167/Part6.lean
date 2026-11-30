/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part5

/-!
# The refutation of $1167_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨6, 0o323410040342100240221004320210032220100111110, 0, 1, 1, 3, [0o00300006325,
    0o00000003216, 0o10100004162, 0o10300006253], [0, 1, 2, 2, 3]⟩,
   ⟨6, 0o234310020422100430241003220210042320400111130, 0, 1, 4, 2, [0o20300006421,
    0o00300006231, 0o00100002164, 0o00000002146, 0o00100004162, 0o30100015260, 0o00300006415,
    0o00000004126, 0o30200010625, 0o10300006154, 0o40300126354, 0o10100003261], [0, 1, 1, 2, 2, 3,
    3, 4, 5, 4, 6, 7, 8, 9, 10, 6, 7, 11, 9, 11, 8, 9]⟩,
   ⟨6, 0o111110010424300130442001230320013340200142220, 0, 1, 2, 2, [0o00300006031], [0, 0, 0, 0,
    0, 0, 0, 0]⟩,
   ⟨6, 0o311110040233200120443001430420014330200124220, 0, 1, 2, 2, [0o00300006021], [0, 0, 0, 0,
    0, 0, 0]⟩,
   ⟨6, 0o411110030233200120443001430420014330200124220, 0, 1, 2, 2, [0o00300006021], [0, 0, 0, 0,
    0]⟩,
   ⟨6, 0o212240020424100130411002230310023140300311140, 0, 1, 1, 2, [0o00300006512,
    0o10100001562, 0o00300006541, 0o10200004651], [0, 1, 2, 3]⟩,
   ⟨6, 0o212240020424100130431002230310023440300311140, 0, 1, 1, 2, [0o00100004265,
    0o00000004256, 0o10100001562, 0o10200004651, 0o00300006541], [0, 1, 2, 3, 4, 3]⟩,
   ⟨6, 0o421420030414100230132001110430033430200212420, 0, 1, 2, 2, [0o00300006013,
    0o50000423016], [0, 1]⟩,
   ⟨6, 0o212240020423100130411002230410024130300311140, 0, 1, 1, 2, [0o00300006521,
    0o10200002651, 0o60100054260, 0o00100005462, 0o10100001564], [0, 1, 2, 3, 4, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 1), (4, 0), (1, 0), (3, 2), (0, 5), (2, 10), (3, 3)])
    (imports :=
      [(4, 0o222000020220000220400002230), (4, 0o224000020420000230200003220),
       (4, 0o222000020220000220200002220), (5, 0o422400030411000230310002140300031140),
       (6, 0o223420020423200230134004210430034430200223420),
       (6, 0o141410010134200310234001420220033420200123220),
       (5, 0o222400020241000220310002340100031110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
