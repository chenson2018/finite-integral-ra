/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2476
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2483
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2484
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2485
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2485. -/
def lemmas2485 : List CycleCode.ChunkLemma :=
  [⟨8, 0o341442330113434410311141130413343140344441130432313440134434310, 0, 1, 4, 2,
    [0x00306248315, 0x10628130674, 0x20150163482, 0x30536824051, 0x41141350286, 0x51305218436,
    0x60064302518, 0x71035402618], [0, 1, 2, 3, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2485 are well formed and occur in no representation. -/
theorem dead2485 : ∀ p ∈ lemmas2485.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2471.map (fun l => (l.n, l.code)),
       lemmas2476.map (fun l => (l.n, l.code)),
       lemmas2483.map (fun l => (l.n, l.code)),
       lemmas2484.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (0, 19), (1, 5), (2, 2), (3, 0), (2, 4), (3, 1), (3, 2)])
    (imports :=
      [(8, 0o433441440411331340113413110343341130122433410411343240141132110),
       (8, 0o143344110214143420413233140434434140433413340314424330113343110),
       (8, 0o411132140144343110343241430312414430413333140312422130113443110),
       (8, 0o313441430341413130134223410131441310333444330411121340143243110),
       (8, 0o434411140311324330134144110314141330433134140331214330214413320),
       (8, 0o341343330112411410331431130243432320411441440313143130431341140),
       (8, 0o134413210431333340431414340341441330144131410123341410223144220),
       (8, 0o133443110431112340411443340431341140333411330443141340212433420)])
    (CycleCode.dead_cons dead2471 <|
      CycleCode.dead_cons dead2476 <|
      CycleCode.dead_cons dead2483 <|
      CycleCode.dead_cons dead2484 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
