/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0737.Base
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part3

/-!
# The refutation of $737_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA737

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o241000020410000330100001110, 0, 1, 1, 3, [0o00100031240, 0o10100013240], [0, 1]⟩,
   ⟨4, 0o241000020410000330200001120, 0, 1, 1, 3, [0o20300034210, 0o30100031240], [0, 1]⟩,
   ⟨4, 0o241000020410000330400001130, 0, 1, 1, 3, [0o40300034210, 0o50100013240], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 0), (1, 2), (1, 3), (1, 4)])
    (imports :=
      [(5, 0o423100030341000240310004340100011110), (5, 0o334100040241000420410003330100011110),
       (5, 0o324100040431000230410003430200011120), (5, 0o424100030342000240410003330100012110),
       (5, 0o324100040431000230410003430400011130), (5, 0o334400040241000420410003330100031110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA737
