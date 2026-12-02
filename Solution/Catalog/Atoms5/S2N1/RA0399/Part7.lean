/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part6

/-!
# The refutation of $399_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o221120020121400210241001220410011330300231140, 0, 1, 2, 3, [0o00000453216,
    0o10103452061], [0, 1]⟩,
   ⟨6, 0o412310030441300130232002320310041440400142130, 0, 1, 1, 1, [0o20500634215,
    0o30104523061, 0o40606023451], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (3, 0), (2, 31), (0, 90), (3, 19)])
    (imports :=
      [(6, 0o212140020211400120241002120410011330400331130),
       (7, 0o122114010224410220121102210124013210240131220303113340),
       (7, 0o124131010334130240323103440413013230320414140401414230),
       (7, 0o344341040211430320214303120213041120130333110101444410),
       (7, 0o133331010124130410232304220313043440310412140301444140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
