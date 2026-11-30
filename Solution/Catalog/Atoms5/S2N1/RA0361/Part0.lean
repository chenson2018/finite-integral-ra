/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0361.Base

/-!
# The refutation of $361_{1316}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA361

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211320020223100120241001220310044340300211140, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o441320030211200320112001110210041120200222120, 0, 1, 1, 1, [], []⟩,
   ⟨6, 0o432310030321100440311002240210041120200111120, 0, 1, 2, 1, [], []⟩,
   ⟨6, 0o114230010211200120112003110210021120200422120, 0, 1, 1, 1, [], []⟩,
   ⟨6, 0o242110020112200310211002120210012120400121130, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o332110040122200410221002220110012210200121120, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o224140020112200210221003120110012210400321130, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o332110040122200410221002220110012210400121130, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o233140020221100420122004210210011220400312130, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o422320030221200220221002220210041220200221120, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o221220020124100210132001210310023440400212130, 0, 1, 4, 2, [], []⟩,
   ⟨6, 0o423310030422100230421004230110042210200111120, 0, 1, 2, 1, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA361
