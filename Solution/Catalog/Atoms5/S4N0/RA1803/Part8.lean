/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part7

/-!
# The refutation of $1803_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o422110040114400210144002110420014440100144210, 0, 1, 3, 2, [0o00606143250,
    0o10002310546, 0o20606031254, 0o30302016534], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (0, 0), (1, 1)])
    (imports :=
      [(7, 0o211123020444110140114401410124014110220214220103144210),
       (7, 0o142211010442110440114202410143022110430114440101123310),
       (7, 0o312141030412140140412102140414012140210412120401414140),
       (7, 0o242211020131440410214402320244021120240144420101444410)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
