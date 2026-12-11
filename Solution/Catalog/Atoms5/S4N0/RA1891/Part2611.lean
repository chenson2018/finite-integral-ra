/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part80
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2354
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2366
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2518
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2586
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2605
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2610
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2611
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2611. -/
def lemmas2611 : List CycleCode.ChunkLemma :=
  [⟨7, 0o143333010331430430433403340142031310440343440103342410, 0, 1, 2, 3, [0x00052301647,
    0x11001526347, 0x20554701632, 0x30125410673, 0x40010653247], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o314314430134234110224134320411334240133124110244311320144333410, 0, 1, 3, 4,
    [0x51527843601, 0x60200036810, 0x70400683701, 0x80002417638, 0x61200076801, 0x90153671084],
    [0, 1, 1, 2, 0, 1, 3, 1, 1, 2, 3, 4, 5, 4]⟩]

/-- The networks of the lemmas of part 2611 are well formed and occur in no representation. -/
theorem dead2611 : ∀ p ∈ lemmas2611.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas80.map (fun l => (l.n, l.code)),
       lemmas2354.map (fun l => (l.n, l.code)),
       lemmas2363.map (fun l => (l.n, l.code)),
       lemmas2366.map (fun l => (l.n, l.code)),
       lemmas2518.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2586.map (fun l => (l.n, l.code)),
       lemmas2605.map (fun l => (l.n, l.code)),
       lemmas2610.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 9), (3, 17), (6, 1), (8, 2), (0, 14), (1, 24), (5, 6), (7, 0), (4, 12), (8, 3)])
    (imports :=
      [(8, 0o133413310144331310243443420134244410333133330413344340131423110),
       (8, 0o143423210334344430114443310414144140431234140333444330224411320),
       (8, 0o333413130143443310231143420132443310344141330333412430113444310),
       (8, 0o134434110343133330344444430133443410322314330134343210113442310),
       (8, 0o134443310332442330133414310313342330144443110343443430132134410),
       (8, 0o131123210434433340113431310344114130344243430343344430123314410),
       (5, 0o413300040134000110430003340100034310),
       (6, 0o443430040113400410333003130440043340100343410),
       (8, 0o431443340121214310143441210433441440333423330443143340134443410),
       (8, 0o211132220433344140334131330443413340141334410332413430124341310)])
    (CycleCode.dead_cons dead80 <|
      CycleCode.dead_cons dead2354 <|
      CycleCode.dead_cons dead2363 <|
      CycleCode.dead_cons dead2366 <|
      CycleCode.dead_cons dead2518 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2586 <|
      CycleCode.dead_cons dead2605 <|
      CycleCode.dead_cons dead2610 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
