/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part14

/-!
# The refutation of $1019_{1316}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨6, 0o124120010322100240142003210210012320100212110, 0, 1, 4, 1, [0o00606203541,
    0o10606235041, 0o20502650341], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 2)])
    (imports :=
      [(7, 0o134411010113220410221103120244034220110121310201213120),
       (7, 0o414311030131220110224403420211041220110123110201231120),
       (7, 0o331122040331110440221101420211011220440211130202111320)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
