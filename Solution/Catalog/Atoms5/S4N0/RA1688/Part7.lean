/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part6

/-!
# The refutation of $1688_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441430040123400410324001230210043220400344140, 0, 1, 2, 2, [0o00100031265,
    0o10300506234, 0o20100000361, 0o30200004612], [0, 1, 2, 2, 3, 3]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 4), (2, 0), (0, 1), (0, 0)])
    (imports :=
      [(5, 0o232400020224000320310002230100044110),
       (6, 0o321440030214400220321001130320044230100441210), (4, 0o424000040420000240200004220),
       (4, 0o232000020240000320200002420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
