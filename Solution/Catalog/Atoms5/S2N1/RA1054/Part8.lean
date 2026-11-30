/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part7

/-!
# The refutation of $1054_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100030442000130410001330100012110, 0, 1, 2, 3, [0o00300035421, 0o10500503421], [0,
    1]⟩,
   ⟨5, 0o344200040141000310410003330100021110, 0, 1, 2, 3, [0o20300105243], [0]⟩,
   ⟨5, 0o112200010143000110430002330200024420, 0, 1, 3, 3, [0o30400451302, 0o40200034512,
    0o41200134502], [0, 1, 2]⟩,
   ⟨5, 0o431100030232000420320001440100012210, 0, 1, 1, 4, [0o50100032451, 0o60100030451], [0,
    1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 8)])
    (imports :=
      [(6, 0o221110020234400220433001430110013410400134130),
       (6, 0o223330020211100220344004140110041310400413130),
       (6, 0o143330010212100320323004140310042240300414140),
       (6, 0o121210010314100240323001140310023240400114130),
       (6, 0o423240030114100210321004140310023240300311140),
       (6, 0o221110020233300220433001430110014410400144130),
       (5, 0o233300020111000410310004140400041130)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1054
