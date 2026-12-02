/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part34

/-!
# The refutation of $584_{1316}$, part 35
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 35. -/
def lemmas35 : List CycleCode.ChunkLemma :=
  [⟨6, 0o233110020112300410142004110220012320100142210, 0, 1, 3, 3, [0o00102543061,
    0o10003201546, 0o20503650124], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 35 are well formed and occur in no representation. -/
theorem dead35 : ∀ p ∈ lemmas35.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1)])
    (imports :=
      [(7, 0o411212030231210120131201410214021420310121140302123140),
       (7, 0o124411010224110220114303210124033110230113220101143410),
       (7, 0o142411010343110340113202310124034110220114220101123210)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
