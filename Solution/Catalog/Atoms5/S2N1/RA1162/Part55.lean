/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part27
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part50
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part52
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part53

/-!
# The refutation of $1162_{1316}$, part 55
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 55. -/
def lemmas55 : List CycleCode.ChunkLemma :=
  [⟨7, 0o224232020324120240141203210142023310420411330202222220, 0, 1, 3, 2, [0o01205014736,
    0o10100345170, 0o20100563270], [0, 1, 2]⟩,
   ⟨7, 0o431222030341220440122101310224021220430222230202213420, 0, 1, 2, 4, [0o31000064317,
    0o40304317506, 0o50204351706], [0, 1, 2, 0, 0]⟩,
   ⟨7, 0o231342020242220420311201340212042120430321130402222430, 0, 1, 4, 2, [0o61500764351,
    0o70400075641], [0, 1]⟩,
   ⟨6, 0o221240020432300230421001430210022220200341120, 0, 1, 2, 3, [0o30000532016,
    0o100304306251, 0o110303426051, 0o120501602435, 0o130501604235], [0, 1, 0, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 55 are well formed and occur in no representation. -/
theorem dead55 : ∀ p ∈ lemmas55.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas25.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 32), (2, 0), (0, 1), (1, 5), (5, 19), (5, 20), (5, 21), (3, 1), (5, 24), (2, 37),
       (3, 32), (3, 31)])
    (imports :=
      [(7, 0o214322020224220120124303210312043240120223110402242230),
       (6, 0o124220010412200230122003110220022220400222230),
       (6, 0o224220020422200230122003210220022220400222230),
       (6, 0o214220020412200130122003110220022220400222230),
       (7, 0o122414010223410220322202240123034210230132220203124420),
       (7, 0o142414010322410340212302220322032140230132220203142420),
       (7, 0o322224040222120220412302230421022130410212230203241120),
       (5, 0o222200020222000220340002240100022310),
       (7, 0o431322030124220410213201220243043120120224310202224220),
       (7, 0o342122040323220340211202220243014120320221340202224220),
       (7, 0o422222030221420220141302210431021330420231430202241220),
       (7, 0o422222030214420220411302130342023140310231340202242120)])
    (CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
