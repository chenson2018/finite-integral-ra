/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part47
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part48
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part49
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part50
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part51

/-!
# The refutation of $2849_{3013}$, part 54
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 54. -/
def lemmas54 : List CycleCode.ChunkLemma :=
  [⟨7, 0o423313040442110240232103420331032330230112320403111340, 0, 1, 3, 4, [0o00400074563,
    0o10401376540, 0o20500713624, 0o30300007620], [0, 1, 2, 0, 3]⟩,
   ⟨7, 0o412313040411320140434302140431031340430134340203231320, 0, 1, 3, 3, [0o40302107356,
    0o50300057140], [0, 1]⟩,
   ⟨7, 0o341334030243210420341301430441033440140321410204131420, 0, 1, 3, 3, [0o60503756240,
    0o70500726045], [0, 1]⟩]

/-- The networks of the lemmas of part 54 are well formed and occur in no representation. -/
theorem dead54 : ∀ p ∈ lemmas54.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas15.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 60), (4, 22), (7, 0), (2, 113), (6, 1), (3, 44), (5, 1)])
    (imports :=
      [(5, 0o342200030422000440440002240300022430),
       (7, 0o341124030234210420343301330423014440410223240104133110),
       (6, 0o421330040312200230332001130320032330300322230), (4, 0o333000030330000330300003330),
       (7, 0o432413040233310320312302330332043130120132310403132240),
       (5, 0o334200030323000330420004240300023230),
       (7, 0o241431020414330440332101130344044330440332440301314430),
       (6, 0o423340040344300230443003440310034430200433120)])
    (CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
