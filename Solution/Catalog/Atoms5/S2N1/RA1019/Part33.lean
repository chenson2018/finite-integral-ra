/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part30
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part32

/-!
# The refutation of $1019_{1316}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222300020221000220210002220400041130, 0, 1, 4, 3, [0o00000003205, 0o10100412053,
    0o20100412053, 0o10100413052, 0o20100413052, 0o30100432150, 0o40100432150], [0, 0, 1, 2, 3, 4,
    5, 6]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas30.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 1), (1, 0), (1, 2), (1, 3)])
    (imports :=
      [(4, 0o211000020110000110400001130), (6, 0o223320020244200220112004310410043130400222130),
       (6, 0o223420020244200220112004310410033130400222130),
       (6, 0o222330020223100220231002220440044430300411340),
       (6, 0o222430020223100220231002220440034430300411340)])
    (CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
