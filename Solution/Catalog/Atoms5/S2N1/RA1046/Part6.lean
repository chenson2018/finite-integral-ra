/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1046.Base
public import Solution.Catalog.Atoms5.S2N1.RA1046.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1046.Part5

/-!
# The refutation of $1046_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1046

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨4, 0o323000040420000230100004210, 0, 1, 4, 4, [0o00100012043, 0o10400042031, 0o20300034021,
    0o30400042031, 0o40400041230], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o244000020440000330100003310, 0, 1, 3, 3, [0o50400040321], [0]⟩,
   ⟨4, 0o331000040240000420300001340, 0, 1, 4, 2, [0o60400041203], [0]⟩,
   ⟨4, 0o244000020440000330200003320, 0, 1, 3, 3, [0o70400040321], [0]⟩,
   ⟨4, 0o243000020430000330200004420, 0, 1, 1, 4, [0o100100032140], [0]⟩,
   ⟨4, 0o333000040420000430300004240, 0, 1, 2, 3, [0o110000010234, 0o120000002134], [0, 1]⟩,
   ⟨4, 0o234000020340000440100003310, 0, 1, 3, 2, [0o130100032140, 0o140200020431,
    0o140200030421, 0o150000010324], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 10), (0, 3), (1, 12),
       (1, 16), (1, 15), (0, 6)])
    (imports :=
      [(5, 0o313200040234000120440004430100023310), (5, 0o434400030244000420410003330200033120),
       (5, 0o133200010334000440210004420400023130), (5, 0o334400040244000420410003330200033120),
       (5, 0o433300030321000440420004230300041240), (5, 0o433300030331000440240004420400041330),
       (5, 0o213100020234000120440004430100013310), (5, 0o433300030332000440240004420400042330),
       (5, 0o244300020443000330320003340100044210), (5, 0o334400040242000420410003330100032110),
       (5, 0o244200020441000330440003330400021330), (5, 0o233400020334000440210004420400033130),
       (5, 0o432300030331000440320002440300041240), (5, 0o144200010333000340240003420400024330)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1046
