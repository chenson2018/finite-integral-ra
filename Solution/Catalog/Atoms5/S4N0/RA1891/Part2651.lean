/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1520
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2624
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2650
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2651
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2651. -/
def lemmas2651 : List CycleCode.ChunkLemma :=
  [⟨8, 0o341433130143242410434331440313443330341324130413433440112341110, 0, 1, 3, 2,
    [0x00173214580, 0x10304268175, 0x20025714308, 0x31154271380, 0x41031572408, 0x50447581620],
    [0, 1, 2, 2, 3, 4, 4, 5]⟩]

/-- The networks of the lemmas of part 2651 are well formed and occur in no representation. -/
theorem dead2651 : ∀ p ∈ lemmas2651.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1520.map (fun l => (l.n, l.code)),
       lemmas1522.map (fun l => (l.n, l.code)),
       lemmas2624.map (fun l => (l.n, l.code)),
       lemmas2650.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 31), (3, 0), (1, 1), (1, 2), (1, 3), (2, 10)])
    (imports :=
      [(8, 0o433142140343311330414213440332113130414434340132122110311114330),
       (8, 0o412311340141314110224342420243131220231134420331133330434411340),
       (8, 0o434131240434332340314124330341214130341334430111311410322221130),
       (8, 0o333441430114413310434213140432144340321444330211122220443111140),
       (8, 0o343441230443412440333423430411243340112443110311141130422222140),
       (8, 0o141341410433331440131431310224333320441431240221344420141331210)])
    (CycleCode.dead_cons dead1520 <|
      CycleCode.dead_cons dead1522 <|
      CycleCode.dead_cons dead2624 <|
      CycleCode.dead_cons dead2650 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
