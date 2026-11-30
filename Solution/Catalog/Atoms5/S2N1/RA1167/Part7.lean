/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part6

/-!
# The refutation of $1167_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111100010324000140320001240200013220, 0, 1, 2, 2, [0o00300005130, 0o10200321504,
    0o20100312054, 0o21100203154], [0, 0, 0, 1, 2, 3]⟩,
   ⟨5, 0o111100010432000130320001440300012240, 0, 1, 2, 2, [0o00300005032, 0o10100210354,
    0o30400050314, 0o31400053014, 0o40200413520, 0o50400451320, 0o60400451320], [0, 0, 0, 1, 2, 3,
    4, 5, 6]⟩,
   ⟨5, 0o342100040221000320210002220100011110, 0, 1, 1, 3, [0o00000003215, 0o70100004152,
    0o10400451320], [0, 1, 2]⟩,
   ⟨5, 0o341100040221000320210001220400011130, 0, 1, 4, 2, [0o100300005321, 0o00100002153,
    0o00000002135, 0o00100003152, 0o110100134250, 0o120100134250, 0o130100342051, 0o00000003125,
    0o140100134250], [0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 7, 8]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (3, 0), (3, 1), (1, 3), (3, 2), (3, 3), (3, 4), (2, 0), (0, 0), (3, 5), (3, 6),
       (3, 7), (3, 8)])
    (imports :=
      [(4, 0o222000020220000220400002230), (6, 0o323410040342100240221004320210032220100111110),
       (6, 0o234310020422100430241003220210042320400111130),
       (5, 0o222400020241000220310002340100031110),
       (6, 0o111110010424300130442001230320013340200142220),
       (6, 0o311110040233200120443001430420014330200124220),
       (6, 0o411110030233200120443001430420014330200124220), (4, 0o224000020420000230200003220),
       (4, 0o222000020220000220200002220), (6, 0o212240020424100130411002230310023140300311140),
       (6, 0o212240020424100130431002230310023440300311140),
       (6, 0o421420030414100230132001110430033430200212420),
       (6, 0o212240020423100130411002230410024130300311140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
