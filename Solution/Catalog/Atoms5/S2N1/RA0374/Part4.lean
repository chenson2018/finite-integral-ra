/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0374.Base
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part3

/-!
# The refutation of $374_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA374

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o214200020121000110320003240200021220, 0, 1, 1, 1, [0o00000143025, 0o10300005412,
    0o20000413025, 0o30300005320, 0o40000140235, 0o50000412035, 0o10000003125, 0o60300035042,
    0o70100003152], [0, 1, 2, 3, 3, 3, 4, 1, 5, 6, 6, 7, 8]⟩,
   ⟨5, 0o341400040231000320410001430400031130, 0, 1, 4, 2, [0o100500512340], [0]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 0), (2, 1), (1, 1), (2, 2), (2, 3), (0, 1), (0, 2), (2, 4)])
    (imports :=
      [(6, 0o322410040221100220111002210210031120100111110), (4, 0o211000020410000130400001130),
       (6, 0o422140030224100220111002210210013120100311110), (4, 0o211000020110000110200001120),
       (6, 0o324210040212100220211003120110022110400111130),
       (6, 0o412240030422100130211002220110022110400311130),
       (5, 0o412100030113000110220002120100014210), (5, 0o121200010241000220140001310300021340),
       (6, 0o243130020341400340231004320410011430400431130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA374
