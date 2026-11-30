/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part16
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part18

/-!
# The refutation of $2949_{3013}$, part 19
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 19. -/
def lemmas19 : List CycleCode.ChunkLemma :=
  [⟨4, 0o414000040410000140100004110, 0, 1, 3, 4, [0o00100023140, 0o10000021034, 0o20300004231,
    0o30200012430, 0o40100013042], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o441000040340000430100001410, 0, 1, 4, 4, [0o50300024310, 0o60100001342, 0o20300004230,
    0o70100002143, 0o100300004321, 0o110400043120], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o341000030240000420100001410, 0, 1, 4, 4, [0o10400040312, 0o120100010243], [0, 1]⟩,
   ⟨4, 0o144000010440000440400004440, 0, 1, 3, 4, [0o110200013402, 0o110200012403,
    0o70300004032], [0, 1, 2]⟩,
   ⟨4, 0o344000030440000440400004440, 0, 1, 1, 4, [0o130000001324, 0o110000010234,
    0o110000010324, 0o70100003240], [0, 1, 2, 3]⟩,
   ⟨4, 0o142000010420000440300002230, 0, 1, 4, 4, [0o140100001342, 0o140100001243], [0, 1]⟩,
   ⟨4, 0o441000040130000410400001340, 0, 1, 3, 4, [0o150200020413], [0]⟩]

/-- The networks of the lemmas of part 19 are well formed and occur in no representation. -/
theorem dead19 : ∀ p ∈ lemmas19.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (6, 0), (1, 0), (4, 0), (4, 1), (0, 1), (5, 0), (2, 0), (5, 1), (6, 1), (6, 2),
       (6, 5), (6, 6), (6, 7)])
    (imports :=
      [(5, 0o441100040114000410410001140300014130), (5, 0o414100040114000110430004140200014320),
       (4, 0o144000010440000440100004410), (5, 0o441100040441000440130001410400011340),
       (5, 0o114400010444000140310004430400044140), (5, 0o143400010144000410410003440100044110),
       (4, 0o443000040340000430100003410), (4, 0o344000030440000440100004410),
       (4, 0o344000030440000440300004430), (5, 0o444400040441000440310004430400041140),
       (5, 0o124400010441000240130004410400041340), (5, 0o444100040444000440310004430100014110),
       (5, 0o324200030444000240310004430100024110), (5, 0o321400030341000230410001440400041140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
