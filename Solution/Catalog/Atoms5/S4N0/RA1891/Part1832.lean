/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1768
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1816
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1824
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1831

/-!
# The refutation of $1891_{3013}$, part 1832
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1832. -/
def lemmas1832 : List CycleCode.ChunkLemma :=
  [⟨6, 0o143340010443300440131003410440033340100431410, 0, 1, 2, 4, [0o00103410562,
    0o10304506213, 0o21104153062, 0o31105132064], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1832 are well formed and occur in no representation. -/
theorem dead1832 : ∀ p ∈ lemmas1832.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1768.map (fun l => (l.n, l.code)),
       lemmas1816.map (fun l => (l.n, l.code)),
       lemmas1824.map (fun l => (l.n, l.code)),
       lemmas1831.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (2, 0), (3, 0)])
    (imports :=
      [(7, 0o431431040331140330134401310424041340430314240101444310),
       (7, 0o133434010413340340241103120143043410410331440304413130),
       (7, 0o413443040441330140333403430141041310230433420103341310),
       (7, 0o434311040431340340113304310313031130240133120401433440)])
    (CycleCode.dead_cons dead1768 <|
      CycleCode.dead_cons dead1816 <|
      CycleCode.dead_cons dead1824 <|
      CycleCode.dead_cons dead1831 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
