/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part37
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part40
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part41
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part42
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part44

/-!
# The refutation of $739_{1316}$, part 45
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 45. -/
def lemmas45 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324400040431000230410003430100031110, 0, 1, 4, 4, [0o00400250413, 0o10300025413], [0,
    1]⟩,
   ⟨5, 0o142100010344000340310002340400013130, 0, 1, 4, 1, [0o20000041325, 0o30300005012,
    0o40300035210, 0o50400253140, 0o60200013504, 0o70200012534], [0, 1, 2, 2, 2, 3, 4, 5]⟩,
   ⟨5, 0o313100040432000130430004430400012430, 0, 1, 3, 4, [0o100400451203, 0o110100004051,
    0o120000031425, 0o30300005234, 0o130200341502], [0, 1, 2, 3, 4, 1]⟩,
   ⟨5, 0o313100040134000110320004440100013210, 0, 1, 3, 4, [0o110100004053, 0o140200431520,
    0o110000004035, 0o150500531420, 0o30100004150, 0o110100003251, 0o160200412530], [0, 1, 2, 3,
    4, 0, 5, 4, 2, 6]⟩,
   ⟨5, 0o131400010441000430410001330200031120, 0, 1, 4, 3, [0o30300005124, 0o170300135204,
    0o200000013245], [0, 1, 2]⟩,
   ⟨5, 0o341400040124000310410001230200033120, 0, 1, 4, 3, [0o30300005042, 0o210100304152,
    0o220100314250], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 45 are well formed and occur in no representation. -/
theorem dead45 : ∀ p ∈ lemmas45.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (5, 0), (3, 0), (4, 0), (1, 1), (5, 1), (3, 1), (5, 2), (5, 3), (4, 2), (5, 4),
       (5, 5), (5, 7), (5, 8), (5, 6), (0, 23), (5, 9), (5, 10), (5, 11)])
    (imports :=
      [(6, 0o212430020334100140311002440430033130400411430),
       (6, 0o143110010324300340444004230430013330400143430),
       (5, 0o214200020341000140310003340100021110), (4, 0o311000040310000140400001130),
       (5, 0o434400030113000410310003140400034130),
       (6, 0o243310020112300310414004130240042120100143310),
       (5, 0o314200040341000140310003340100021110),
       (6, 0o314310040413200130243003120420044330100124210),
       (6, 0o131130010444400430344001340330013340200433420), (4, 0o133000010330000440400004430),
       (6, 0o231430020344300440433001330140033410300444340),
       (6, 0o433240030311100440343004140430021330400314430),
       (6, 0o334110040331400440341003440140011310200131320),
       (6, 0o343140040341400340441004330110011310200331120),
       (6, 0o314310040434100130312003440340043140400112330),
       (6, 0o343210040341100340431004330140021410300111340),
       (6, 0o211340020331400140413001430430041130300334440),
       (6, 0o442410030324100340134002210430033430100113410),
       (6, 0o241440020134200310434001430310033440300323140)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
