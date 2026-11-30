/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1156.Base
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part9

/-!
# The refutation of $1156_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1156

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨6, 0o311210040213400120421001130210024220200131120, 0, 1, 2, 3, [0o00200001632,
    0o10100004162], [0, 0, 1, 1]⟩,
   ⟨6, 0o411210030242100120134001310210022420200113120, 0, 1, 2, 3, [0o00200001642,
    0o10100003162], [0, 0, 1]⟩,
   ⟨6, 0o411310030213400120421001130210044220200131120, 0, 1, 2, 3, [0o00200001632,
    0o10100004162], [0, 0, 1, 1]⟩,
   ⟨6, 0o411410030213400120421001130210034220200131120, 0, 1, 2, 3, [0o00200001632,
    0o10100004162], [0, 1, 1]⟩,
   ⟨6, 0o311410040412200130141001110240032320100121310, 0, 1, 4, 3, [0o20100014063,
    0o30100001063, 0o20100014065, 0o30100000362, 0o11200000613, 0o11200003602], [0, 0, 1, 2, 3, 4,
    4, 4, 5, 5]⟩,
   ⟨6, 0o411310030123400110421001230210044220200131120, 0, 1, 2, 3, [0o00200001632,
    0o10200005632, 0o10100004163, 0o10200003640], [0, 0, 1, 2, 1, 3, 2, 2]⟩,
   ⟨6, 0o411310030243100120143001310210044320200114120, 0, 1, 2, 4, [0o40300006120,
    0o11100003162, 0o11200002630], [0, 0, 0, 1, 2, 2]⟩,
   ⟨6, 0o341310040214300320431001130210043420200141120, 0, 1, 2, 4, [0o40300006120,
    0o11100004162, 0o11200002640], [0, 0, 1, 1, 2]⟩,
   ⟨6, 0o243220020211100320244004120330021340100213410, 0, 1, 2, 4, [0o11300006352,
    0o11300006135, 0o40200005640, 0o10200004612, 0o40300006342, 0o50200032610], [0, 1, 2, 1, 3, 1,
    4, 2, 5]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 1), (0, 7), (2, 2), (2, 3), (0, 9)])
    (imports :=
      [(4, 0o422000030220000220400002230), (4, 0o311000040420000130400001230),
       (5, 0o214300020214000120410003130100043110), (4, 0o143000010410000330100004110),
       (4, 0o422000030220000220100002210), (5, 0o234400020233000420420003430100034210)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1156
