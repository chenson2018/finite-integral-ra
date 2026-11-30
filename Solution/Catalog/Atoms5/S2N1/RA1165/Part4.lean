/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1165.Base
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part3

/-!
# The refutation of $1165_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1165

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o144000010210000320100003110, 0, 1, 2, 3, [0o00200023410, 0o10300004231, 0o20200032410],
    [0, 1, 2]⟩,
   ⟨4, 0o411000030310000140400001130, 0, 1, 1, 2, [0o30300004213, 0o41200002413], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 1), (1, 1), (0, 4)])
    (imports :=
      [(5, 0o112100010244000120320002340100013210), (5, 0o213100020413000130120004110400014230),
       (5, 0o124400010321000240320003240100031210), (5, 0o113100010224000120330004240100013410),
       (5, 0o114100010344000140240003320100013310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1165
