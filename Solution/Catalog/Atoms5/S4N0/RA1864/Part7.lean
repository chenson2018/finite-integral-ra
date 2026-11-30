/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part6

/-!
# The refutation of $1864_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110300001130, 0, 1, 1, 2, [0o00300004320, 0o10100020341, 0o20100010243,
    0o10100030241, 0o30200001432, 0o20100010342, 0o30200001423], [0, 1, 2, 3, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (2, 0), (2, 1)])
    (imports :=
      [(4, 0o111000010110000110100001110), (5, 0o111100010113000110310001130200013120),
       (5, 0o312100030111000110110002110400011140), (5, 0o311100030211000120430001140100011310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
