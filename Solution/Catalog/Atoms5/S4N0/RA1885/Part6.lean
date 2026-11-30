/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1885.Base
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part5

/-!
# The refutation of $1885_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1885

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨4, 0o443000040430000440100003310, 0, 1, 2, 4, [0o00300004132, 0o10400041032], [0, 1]⟩,
   ⟨4, 0o134000010430000340400004340, 0, 1, 2, 2, [0o20200013402, 0o20200002413, 0o30000021304],
    [0, 1, 2]⟩,
   ⟨4, 0o344000030440000440200004420, 0, 1, 2, 4, [0o40000032104, 0o50100032041], [0, 1]⟩,
   ⟨4, 0o334000030410000340300004130, 0, 1, 4, 4, [0o60100031240, 0o70300014302], [0, 1]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (1, 4), (1, 7), (0, 6), (1, 8), (0, 7), (1, 9), (1, 10)])
    (imports :=
      [(5, 0o213300020422000140440003240400032440), (5, 0o423300040144000210330003430400034340),
       (5, 0o324400030241000220210004420300041130), (5, 0o413200040342000130420003440200022220),
       (5, 0o344200030442000440240004420200022420), (5, 0o344400030444000440220004420400044240),
       (5, 0o333400030443000340210003420400043140), (5, 0o433400040443000340430003440100043310)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1885
