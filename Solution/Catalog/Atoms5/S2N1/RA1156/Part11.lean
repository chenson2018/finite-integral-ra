/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1156.Base
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part10

/-!
# The refutation of $1156_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1156

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o311100040214000120410001130100013110, 0, 1, 2, 2, [0o00100432150, 0o10100432051,
    0o20200003540, 0o30100043051], [0, 1, 2, 3]⟩,
   ⟨5, 0o411100030214000120410001130100013110, 0, 1, 2, 2, [0o40100432150, 0o50100432150,
    0o60100432051, 0o70200004521], [0, 1, 2, 3]⟩,
   ⟨5, 0o114100010124000110410003230100013110, 0, 1, 2, 2, [0o21200001542, 0o70200004530,
    0o100400452310, 0o70200002530], [0, 1, 2, 3, 1]⟩,
   ⟨5, 0o214100020222000120110003210400012130, 0, 1, 1, 2, [0o60300415032, 0o70200002541,
    0o61300015432], [0, 1, 2]⟩,
   ⟨5, 0o113400010123000110210004220200034120, 0, 1, 2, 3, [0o110200001503, 0o70100004152,
    0o70200002540], [0, 1, 2, 0]⟩,
   ⟨5, 0o314100040242000120110003310400012130, 0, 1, 1, 2, [0o40300415230, 0o120200412530,
    0o130300415032, 0o140400451032], [0, 1, 2, 3]⟩,
   ⟨5, 0o414100030134000110210003420200013120, 0, 1, 2, 3, [0o150200001520, 0o70100003152,
    0o70200002530], [0, 1, 1, 2]⟩,
   ⟨5, 0o412100030341000140210002320200011120, 0, 1, 2, 3, [0o150200001520, 0o150200001540,
    0o160300105342], [0, 0, 0, 1, 2]⟩,
   ⟨5, 0o414100030341000140210003320200011120, 0, 1, 2, 3, [0o150200001520, 0o31100023450], [0,
    0, 0, 1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (1, 0), (3, 0), (2, 0), (4, 2), (4, 3), (4, 1), (3, 1), (4, 4), (0, 0), (4, 5),
       (4, 6), (4, 7), (3, 3), (4, 8)])
    (imports :=
      [(6, 0o311210040213400120421001130210024220200131120),
       (6, 0o311310040243100120124001310210044220200113120), (4, 0o244000020220000320100003210),
       (5, 0o314100040421000130210003220200011120),
       (6, 0o411310030213400120421001130210044220200131120),
       (6, 0o411410030213400120421001130210034220200131120),
       (6, 0o411210030242100120134001310210022420200113120), (4, 0o311000040420000130400001230),
       (6, 0o311410040412200130141001110240032320100121310), (4, 0o422000030220000220400002230),
       (6, 0o411310030123400110421001230210044220200131120),
       (6, 0o411310030243100120143001310210044320200114120),
       (6, 0o341310040214300320431001130210043420200141120), (4, 0o422000030220000220100002210),
       (6, 0o243220020211100320244004120330021340100213410)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1156
