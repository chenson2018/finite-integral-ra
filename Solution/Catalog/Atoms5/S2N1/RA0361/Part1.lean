/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0361.Base
public import Solution.Catalog.Atoms5.S2N1.RA0361.Part0

/-!
# The refutation of $361_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA361

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211200020221000120210001220100021110, 0, 1, 4, 3, [0o00100431250], [0]⟩,
   ⟨5, 0o123100010142000210310004340100012110, 0, 1, 1, 2, [0o10000142035], [0]⟩,
   ⟨5, 0o212100020121000110220002220400011230, 0, 1, 4, 1, [0o20200043521], [0]⟩,
   ⟨5, 0o421200030132000210210001420200022120, 0, 1, 1, 1, [0o30000341025, 0o40200402513,
    0o50000341025, 0o60000304125], [0, 1, 2, 3]⟩,
   ⟨5, 0o212200020122000110220002220400022230, 0, 1, 1, 4, [0o70100104352], [0]⟩,
   ⟨5, 0o123100010142000210310004340400012130, 0, 1, 1, 2, [0o100500534012], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10)])
    (imports :=
      [(6, 0o211320020223100120241001220310044340300211140),
       (6, 0o441320030211200320112001110210041120200222120),
       (6, 0o114230010211200120112003110210021120200422120),
       (6, 0o332110040122200410221002220110012210200121120),
       (6, 0o224140020112200210221003120110012210400321130),
       (6, 0o332110040122200410221002220110012210400121130),
       (6, 0o233140020221100420122004210210011220400312130),
       (6, 0o422320030221200220221002220210041220200221120),
       (6, 0o221220020124100210132001210310023440400212130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA361
