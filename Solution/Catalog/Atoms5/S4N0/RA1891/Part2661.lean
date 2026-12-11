/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2632
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2657
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2659
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2660
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2661
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2661. -/
def lemmas2661 : List CycleCode.ChunkLemma :=
  [⟨8, 0o113344410442123140341433430434432440431411340314244330343341130, 0, 1, 2, 3,
    [0x00618043275, 0x10100007584, 0x20004123578, 0x31780146527, 0x41271654820, 0x51785174602,
    0x60546857102, 0x71035102748, 0x81100071384, 0x11300008352], [0, 1, 2, 3, 4, 5, 6, 1, 7, 1, 8,
    8, 1, 9, 9]⟩]

/-- The networks of the lemmas of part 2661 are well formed and occur in no representation. -/
theorem dead2661 : ∀ p ∈ lemmas2661.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2632.map (fun l => (l.n, l.code)),
       lemmas2656.map (fun l => (l.n, l.code)),
       lemmas2657.map (fun l => (l.n, l.code)),
       lemmas2658.map (fun l => (l.n, l.code)),
       lemmas2659.map (fun l => (l.n, l.code)),
       lemmas2660.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 17), (2, 1), (1, 9), (6, 0), (0, 18), (0, 19), (2, 0), (5, 2), (3, 5)])
    (imports :=
      [(8, 0o334334430211113320411434140433331140434311340414143340143334110),
       (4, 0o143000010330000430100003310),
       (8, 0o431134240434334340334431330414114340431334140134344310124311310),
       (8, 0o243441320434413440323433330344444230311443430111144110333341130),
       (8, 0o311433330233444120331141330411443340143341110223411420134443210),
       (8, 0o143122210314341430332443130413314340334232130412443340121434110),
       (8, 0o413344340341231130143223410143131410444423440334323430131214310),
       (8, 0o341343130341144430443341440133231410342413330413433440114422110),
       (5, 0o343400030443000440330003430100043310)])
    (CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2632 <|
      CycleCode.dead_cons dead2656 <|
      CycleCode.dead_cons dead2657 <|
      CycleCode.dead_cons dead2658 <|
      CycleCode.dead_cons dead2659 <|
      CycleCode.dead_cons dead2660 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
