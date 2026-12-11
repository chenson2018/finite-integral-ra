/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2655
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2657
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2660
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2661

/-!
# The refutation of $1891_{3013}$, part 2662
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2662. -/
def lemmas2662 : List CycleCode.ChunkLemma :=
  [⟨7, 0o343434030411430440313103130344041130430343440304314330, 0, 1, 2, 3, [0o01162301475,
    0o11637510264, 0o20300007635, 0o20200006725, 0o30100016273, 0o20300007342, 0o30100023176,
    0o41060134257, 0o51135146270, 0o21300007624], [0, 1, 2, 3, 4, 5, 6, 7, 3, 8, 9, 9]⟩]

/-- The networks of the lemmas of part 2662 are well formed and occur in no representation. -/
theorem dead2662 : ∀ p ∈ lemmas2662.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2631.map (fun l => (l.n, l.code)),
       lemmas2655.map (fun l => (l.n, l.code)),
       lemmas2656.map (fun l => (l.n, l.code)),
       lemmas2657.map (fun l => (l.n, l.code)),
       lemmas2660.map (fun l => (l.n, l.code)),
       lemmas2661.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (5, 0), (2, 1), (3, 5), (0, 29), (4, 1)])
    (imports :=
      [(8, 0o343431430443111440334113430412443340443314140331112430441143340),
       (8, 0o113344410442123140341433430434432440431411340314244330343341130),
       (4, 0o143000010330000430100003310), (5, 0o343400030443000440330003430100043310),
       (8, 0o344334330431442440343344330441331440131343410144431310132431410),
       (8, 0o134443310334144330443444340311144430333413130443441340234413420)])
    (CycleCode.dead_cons dead2631 <|
      CycleCode.dead_cons dead2655 <|
      CycleCode.dead_cons dead2656 <|
      CycleCode.dead_cons dead2657 <|
      CycleCode.dead_cons dead2660 <|
      CycleCode.dead_cons dead2661 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
