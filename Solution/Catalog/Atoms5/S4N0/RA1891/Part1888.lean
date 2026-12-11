/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part73
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1033
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1336
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1461
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1661
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1746
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1879
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1884
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1886
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1887
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1888
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1888. -/
def lemmas1888 : List CycleCode.ChunkLemma :=
  [⟨8, 0o243311320131423410133343310413431340211143120231233120333441330, 0, 1, 4, 4,
    [0x00457184230, 0x10561857340, 0x20357128403, 0x31785274103, 0x41503845671, 0x51470584213,
    0x60264517803, 0x70204635817, 0x80638106754, 0x91243517806, 0xa0206534871, 0xb1507816354], [0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 4]⟩]

/-- The networks of the lemmas of part 1888 are well formed and occur in no representation. -/
theorem dead1888 : ∀ p ∈ lemmas1888.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas73.map (fun l => (l.n, l.code)),
       lemmas1033.map (fun l => (l.n, l.code)),
       lemmas1078.map (fun l => (l.n, l.code)),
       lemmas1336.map (fun l => (l.n, l.code)),
       lemmas1461.map (fun l => (l.n, l.code)),
       lemmas1661.map (fun l => (l.n, l.code)),
       lemmas1746.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1879.map (fun l => (l.n, l.code)),
       lemmas1884.map (fun l => (l.n, l.code)),
       lemmas1886.map (fun l => (l.n, l.code)),
       lemmas1887.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 10), (10, 0), (0, 25), (2, 0), (7, 18), (8, 9), (11, 0), (9, 4), (5, 22), (6, 29),
       (3, 24), (4, 13)])
    (imports :=
      [(8, 0o431133440143133310432131440311413330144312110233311420143344310),
       (8, 0o241213320431133440341341330431421440333111330413331340433443140),
       (8, 0o433114340114333310243313120113214410343133130444333440133123410),
       (8, 0o113433310431434140112423310414441140433342140413344340134243110),
       (8, 0o133344410334141330441333340144434410134411410224434320141344210),
       (8, 0o433411440333441330414443340413343140143144110221443420141433210),
       (8, 0o312213130133144110343432330143123410133113410423443340114313210),
       (8, 0o431443340341133330111221410321341130334411230433321340133234310),
       (8, 0o411133440441131140321331430334411230213311320433334140141343310),
       (8, 0o314413430414311140434314140134244310442134340313134430441122140),
       (8, 0o341443330113122410313431130443143140133413410443243340132313410),
       (8, 0o434413340112434310313444130214442120114143110433344140134444310)])
    (CycleCode.dead_cons dead73 <|
      CycleCode.dead_cons dead1033 <|
      CycleCode.dead_cons dead1078 <|
      CycleCode.dead_cons dead1336 <|
      CycleCode.dead_cons dead1461 <|
      CycleCode.dead_cons dead1661 <|
      CycleCode.dead_cons dead1746 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1879 <|
      CycleCode.dead_cons dead1884 <|
      CycleCode.dead_cons dead1886 <|
      CycleCode.dead_cons dead1887 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
