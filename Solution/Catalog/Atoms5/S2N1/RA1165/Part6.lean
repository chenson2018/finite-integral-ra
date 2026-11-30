/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1165.Base
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part5

/-!
# The refutation of $1165_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1165

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111100010422000130220001220400012230, 0, 1, 1, 2, [0o00300005024, 0o10400451032,
    0o01300005034, 0o20400453210], [0, 1, 0, 2, 3, 2]⟩,
   ⟨5, 0o111100010422000130420001230400012230, 0, 1, 2, 1, [0o00300005134, 0o30300405312,
    0o40300305412, 0o01300005134, 0o50100402351], [0, 1, 2, 3, 4, 3]⟩,
   ⟨5, 0o342100040431000330210002420100011110, 0, 1, 2, 4, [0o60300305142, 0o00100004052,
    0o70400053142, 0o100400052134, 0o110300305142], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o243100020341000340210004320100011110, 0, 1, 2, 3, [0o00100001054, 0o120300105423,
    0o00100004052, 0o131400250341, 0o130400350214, 0o131400350124], [0, 1, 2, 0, 3, 0, 4, 5]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 1), (1, 0), (1, 4), (1, 2), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
       (1, 10)])
    (imports :=
      [(4, 0o144000010210000320100003110), (6, 0o411110030214400120422001130220013220400132230),
       (6, 0o311110040332100140422001430220012220400112230),
       (6, 0o141110010223200320414001230240014120300123340),
       (6, 0o241240020213200320414001130110024110300323140),
       (6, 0o111310010222300120344001240420042330100143210),
       (6, 0o113440010211100120411004130220031120400311230),
       (6, 0o211110020441100130344001340220011320400113230),
       (6, 0o211110020341100140233001320420011430400114230),
       (6, 0o113440010211100120433004130220031420400314230),
       (6, 0o144230010211100320411003130420021130400411230),
       (6, 0o113420010243400120111004310230034120400231430)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1165
