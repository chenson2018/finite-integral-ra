/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part11

/-!
# The refutation of $1019_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨7, 0o322133040112420210213302120131012110420434430304241240, 0, 1, 3, 1, [0o00204035726,
    0o10607653204, 0o20000002137, 0o20300007013, 0o30607652340, 0o40103650274, 0o20300007214,
    0o50000005167, 0o20000005137, 0o20300007216, 0o60200001730], [0, 1, 2, 2, 3, 3, 3, 3, 4, 5, 6,
    6, 7, 8, 9, 10]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (1, 1), (0, 0), (1, 3), (2, 0), (0, 1), (0, 3)])
    (imports :=
      [(7, 0o321212040123240210121201210124024210120121210102323210),
       (7, 0o242142020321320340122102210112011210210342120402212130),
       (4, 0o411000030410000130400001130),
       (7, 0o214224020312230140211203120112022110210221120303422140),
       (7, 0o211122020331220140223101420234011220310224440202213120),
       (4, 0o441000030410000330100001110), (4, 0o143000010340000340100004310)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
