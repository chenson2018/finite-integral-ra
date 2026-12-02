/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part77
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part83
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part84

/-!
# The refutation of $1173_{1316}$, part 85
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 85. -/
def lemmas85 : List CycleCode.ChunkLemma :=
  [⟨4, 0o434000030410000430100003110, 0, 1, 2, 1, [0o00200031420, 0o10400042130, 0o20400042130,
    0o30400040132, 0o40000012034, 0o50200031420, 0o60200002431, 0o70300004132], [0, 1, 2, 3, 4, 5,
    6, 7]⟩,
   ⟨4, 0o443000030420000330400004230, 0, 1, 2, 2, [0o100200030421], [0]⟩]

/-- The networks of the lemmas of part 85 are well formed and occur in no representation. -/
theorem dead85 : ∀ p ∈ lemmas85.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas20.map (fun l => (l.n, l.code)),
       lemmas77.map (fun l => (l.n, l.code)),
       lemmas83.map (fun l => (l.n, l.code)),
       lemmas84.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 12), (3, 0), (3, 1), (2, 13), (1, 11), (3, 2), (3, 3), (0, 0), (3, 4)])
    (imports :=
      [(5, 0o314400040131000110120003410100031210), (5, 0o112200010431000130410002430400021130),
       (5, 0o114200010431000130410003430400021130), (5, 0o211400020131000110430001430400031430),
       (5, 0o314100040133000110320003440300014240), (5, 0o314400040131000110320003440100031210),
       (5, 0o123100010434000230210004420300013140), (4, 0o143000010430000330400004430),
       (5, 0o314400040223000120420003230400034230)])
    (CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead77 <|
      CycleCode.dead_cons dead83 <|
      CycleCode.dead_cons dead84 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
