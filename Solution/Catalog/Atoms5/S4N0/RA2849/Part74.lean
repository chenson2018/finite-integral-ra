/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part73

/-!
# The refutation of $2849_{3013}$, part 74
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 74. -/
def lemmas74 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010410000240100001110, 0, 1, 3, 3, [0o00100021043, 0o10100021043, 0o20200020413,
    0o30300024310, 0o40100031240, 0o50100012340], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o111000010440000140200001420, 0, 1, 2, 3, [0o60400041023, 0o70400040213, 0o100100012043,
    0o110400042013, 0o120400041023], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 74 are well formed and occur in no representation. -/
theorem dead74 : ∀ p ∈ lemmas74.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas73.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 4), (0, 1), (0, 3), (0, 5), (0, 6), (0, 9), (0, 7), (0, 8), (0, 10)])
    (imports :=
      [(5, 0o412100040132000110310002330200012120), (5, 0o412100040132000110310002330300012130),
       (5, 0o124100010311000230340004130200011420), (5, 0o414100040233000120210004320100013110),
       (5, 0o213100020431000140410003340300011130), (5, 0o423100040141000210410003440300011130),
       (5, 0o321200030241000220410001440100021110), (5, 0o213400020421000140410003240100041110),
       (5, 0o423100040441000240210003420200011120), (5, 0o423300040441000240210003420100031110),
       (5, 0o324400030241000220410004440100041110)])
    (CycleCode.dead_cons dead73 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
