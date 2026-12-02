/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part31
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part33

/-!
# The refutation of $739_{1316}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨5, 0o442400030113000310310002140400034130, 0, 1, 1, 1, [0o00000012345, 0o10100304251,
    0o20300205341, 0o30300405321, 0o40500510234, 0o50400053120], [0, 1, 2, 3, 4, 5, 5]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 7), (2, 18), (1, 22), (0, 18), (2, 17), (3, 0)])
    (imports :=
      [(6, 0o314310040412100130132003110320042440100112210),
       (6, 0o331210040311300440422001130230021220100142410),
       (6, 0o121330010143300210231001320310044440200441120),
       (6, 0o414420030141300110321003340110031210300241140),
       (6, 0o112330010441200130143002310130041310300424440),
       (5, 0o213100020113000110440004130100014310)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
