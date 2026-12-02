/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part15

/-!
# The refutation of $2630_{3013}$, part 19
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 19. -/
def lemmas19 : List CycleCode.ChunkLemma :=
  [⟨7, 0o424212040324210230324204230324024230420124240102124210, 0, 1, 1, 1, [0o00647126035],
    [0]⟩,
   ⟨7, 0o422211040144220210221402420214024220430121140201244320, 0, 1, 3, 1, [0o10776542031,
    0o20607314520, 0o30220365714], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 19 are well formed and occur in no representation. -/
theorem dead19 : ∀ p ∈ lemmas19.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 8), (1, 10), (0, 1), (1, 9)])
    (imports :=
      [(8, 0o442223340143141410411222440223423120244211220413423440231244120),
       (8, 0o212232120422121140142422210242122420324312430422242240111214210),
       (7, 0o212323020124240110124202210124034210420224240303424230),
       (8, 0o322424230412324240242122120421242440421232240124211210124221210)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
