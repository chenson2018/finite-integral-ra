/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2521
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2544
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2545
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2554

/-!
# The refutation of $1891_{3013}$, part 2555
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2555. -/
def lemmas2555 : List CycleCode.ChunkLemma :=
  [⟨7, 0o344334030444130440231104420331034330130311310404311340, 0, 1, 2, 1, [0o01236452710,
    0o11445276310, 0o21116023475, 0o30425674310, 0o40136041572, 0o50530751462, 0o61060354127,
    0o70770345126], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2555 are well formed and occur in no representation. -/
theorem dead2555 : ∀ p ∈ lemmas2555.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2521.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2544.map (fun l => (l.n, l.code)),
       lemmas2545.map (fun l => (l.n, l.code)),
       lemmas2551.map (fun l => (l.n, l.code)),
       lemmas2554.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (5, 1), (0, 9), (5, 2), (1, 8), (3, 2), (2, 5), (4, 0)])
    (imports :=
      [(8, 0o323414130344143230342113430321444430214112220124411110313144230),
       (8, 0o342321130324314430244142220211234420343234130411111440314423130),
       (8, 0o431411140343314330411241440442343140223131420231122220214433320),
       (8, 0o432331340324413330244342220221234420211344220311131130433421140),
       (8, 0o412341340443313140143232410144333410111433410341124130333331430),
       (8, 0o114324310234143120314234330143434110131214410434423340333341330),
       (8, 0o334344130141342310324434430313431230143434110114443410412343140),
       (8, 0o244313220113434410243344120413433440143143110133333410324443330)])
    (CycleCode.dead_cons dead2521 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2544 <|
      CycleCode.dead_cons dead2545 <|
      CycleCode.dead_cons dead2551 <|
      CycleCode.dead_cons dead2554 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
