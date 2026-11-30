/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part8

/-!
# The refutation of $2949_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o441100040114000410410001140300014130, 0, 1, 4, 4, [0o00200413502, 0o10300415302,
    0o20300005241, 0o30400352104, 0o40400052341, 0o00200402513, 0o10300405213, 0o20300005340,
    0o40400054123, 0o50300005241, 0o30400253014, 0o40400053240, 0o40400054032, 0o50300005340,
    0o20300005432, 0o50300005432, 0o60100103254], [0, 1, 2, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 7, 12,
    13, 14, 15, 16]⟩,
   ⟨5, 0o324100030411000240320004130400011240, 0, 1, 4, 3, [0o70500534021, 0o100400051243,
    0o50300005140, 0o110200021503], [0, 1, 2, 3, 3, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (4, 0), (2, 0), (0, 1), (1, 1), (3, 0), (4, 1), (4, 34), (5, 32), (1, 7)])
    (imports :=
      [(6, 0o141140010143400410341001430410013440100441110),
       (6, 0o124140010413400240341004130410013440100441110), (4, 0o144000010440000440100004410),
       (6, 0o411440040144100110414001440310044130100414110),
       (5, 0o143400010144000410410003440100044110), (4, 0o344000030440000440100004410),
       (6, 0o314410030414100140144004110440044440400114440),
       (6, 0o114230010314100130124004110240024220300314430),
       (6, 0o442110040322100430341002230240012420300111430),
       (5, 0o322400030341000230420002440100041210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
