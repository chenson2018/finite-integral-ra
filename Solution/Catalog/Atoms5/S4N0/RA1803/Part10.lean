/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part9

/-!
# The refutation of $1803_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨6, 0o412120040214100120213002120410014140400213140, 0, 1, 4, 3, [0o00404561302], [0]⟩,
   ⟨6, 0o412130040213100120312002130210013120300312130, 0, 1, 4, 4, [0o10104132560,
    0o20105413260, 0o20104502361], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 7), (0, 6)])
    (imports :=
      [(7, 0o444211040211220420344404130144021410320124430101244210),
       (7, 0o321431030121430210312201230221041120330342230401321340),
       (7, 0o411243040321310130124301210322021230210434220403132140)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
