/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part21
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part25
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part27

/-!
# The refutation of $584_{1316}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨7, 0o214212020311220140421403130122021210440121230302232340, 0, 1, 4, 2, [0o00453471620,
    0o10235614720, 0o20453471620, 0o30235416720, 0o40200000765, 0o50200000743, 0o60100006570,
    0o50200000745], [0, 1, 2, 3, 4, 5, 5, 6, 7, 6]⟩,
   ⟨7, 0o321421040224240220411401230231033120120221410201331220, 0, 1, 4, 2, [0o70637024156,
    0o100000124637, 0o50200000752, 0o110667204135, 0o120667024135, 0o131607642013, 0o140125016374,
    0o150000005627], [0, 1, 2, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 6), (6, 5), (6, 7), (6, 8), (1, 1), (1, 3), (0, 0), (3, 24), (2, 0), (6, 10), (4, 13),
       (5, 2), (6, 9), (0, 1)])
    (imports :=
      [(8, 0o131221210312312440311241140221322120133241210221121420422344230),
       (8, 0o132311210223112420114222210123344110324113240131124210422243430),
       (8, 0o131221210312312440411241130221322120133241210221121420422344230),
       (8, 0o132311210322112440114242210123342110422113230131124210422342430),
       (4, 0o422000030220000220200002220), (4, 0o432000030320000440400002230),
       (4, 0o242000020420000330300002240),
       (8, 0o212332120323212140232312220113344410122422110222144220412142230),
       (7, 0o223114020112420210132204110244012420140132310203223320),
       (8, 0o241221320234241320211231420321323140142221210421321330241442220),
       (8, 0o214221320323241140232133220112324410142222110421312330241442220),
       (7, 0o442423030231210320131302410212031420210221120304142140),
       (8, 0o321324140424212230211431220242143120142221310233132320312412440),
       (4, 0o444000030440000330400003330)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
