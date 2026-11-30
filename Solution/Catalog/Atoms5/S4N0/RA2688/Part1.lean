/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2688.Base
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part0

/-!
# The refutation of $2688_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2688

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o312100030344000130440002440400014440, 0, 1, 2, 4, [0o00100431250], [0]⟩,
   ⟨5, 0o244100020344000430410004440300014130, 0, 1, 2, 4, [0o10100031254, 0o20300015324], [0,
    1]⟩,
   ⟨5, 0o432200040234000320410002340200024120, 0, 1, 4, 4, [0o30100423150, 0o40100423150,
    0o50100423150], [0, 1, 2]⟩,
   ⟨5, 0o432200040243000320410002440200023120, 0, 1, 4, 4, [0o60000423015, 0o70500504213,
    0o100100423051], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)])
    (imports :=
      [(6, 0o321110030434400240444001340440014440200144420),
       (6, 0o431210040434200340444001340440024440300124430),
       (6, 0o324110030444400240444004440320014430400144240),
       (6, 0o342120030242100420324002430420012240400214240),
       (6, 0o342320030242100420324002430420032240400214240),
       (6, 0o342420030242100420324002430420042240400214240),
       (6, 0o342210030214200420342002130240024420400122440),
       (6, 0o432420040212300320324002130420042240400234240),
       (6, 0o342420030212400420324002130420042240400244240)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2688
