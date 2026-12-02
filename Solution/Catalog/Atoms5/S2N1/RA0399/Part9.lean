/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part8

/-!
# The refutation of $399_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨6, 0o221420020423100230121001210320034240400211230, 0, 1, 1, 1, [0o00606014532,
    0o10606014532, 0o20606041523, 0o30606051432, 0o40105304261], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (0, 5), (0, 4), (0, 6), (1, 3)])
    (imports :=
      [(7, 0o113321010312120140432404130242042420210212320101232110),
       (7, 0o113231010312120140432404130242022420210412320101232110),
       (7, 0o131313010132210410322401440342042240120122310104132210),
       (7, 0o111333010231120120422101430424041230420412230104213210),
       (7, 0o222144020131420210121302410243011220430331330103244410)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
