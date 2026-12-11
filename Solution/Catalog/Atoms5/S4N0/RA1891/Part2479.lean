/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2478
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2479
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2479. -/
def lemmas2479 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143344410143341410313223430143133110144433410314423430341214130, 0, 1, 4, 3,
    [0x00001654378, 0x10542817653, 0x20130651487, 0x30145173682], [0, 1, 2, 3, 0, 2]⟩,
   ⟨8, 0o343144230341441430141313410433311440133441310224433320421133240, 0, 1, 3, 4,
    [0x01001526348, 0x21130521684, 0x11567814523, 0x31162143587], [0, 0, 1, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2479 are well formed and occur in no representation. -/
theorem dead2479 : ∀ p ∈ lemmas2479.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2466.map (fun l => (l.n, l.code)),
       lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2478.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (2, 15), (1, 12), (0, 18)])
    (imports :=
      [(8, 0o312144430423443140143142210314113430131443110334414330143411310),
       (8, 0o413343140134331110314233330442434140143434410133322410111343310),
       (8, 0o431413340123144310144411210231443420334114330233441320134144310),
       (8, 0o333142430241123320444333440311411430331414130432231340143341310)])
    (CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2466 <|
      CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2478 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
