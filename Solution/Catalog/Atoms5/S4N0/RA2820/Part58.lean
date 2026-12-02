/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part52
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part53
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part55
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part56
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part57

/-!
# The refutation of $2820_{3013}$, part 58
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 58. -/
def lemmas58 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442420040234400420441002340410044440300241130, 0, 1, 1, 2, [0o00300056012,
    0o10400463152, 0o20504631520, 0o30500641325], [0, 1, 2, 3]⟩,
   ⟨6, 0o144430010312400430442004140210042420400342140, 0, 1, 4, 4, [0o40000135246,
    0o50202451603], [0, 1]⟩,
   ⟨6, 0o324140030441400240414004440220011120300444230, 0, 1, 4, 2, [0o60000045106,
    0o70000053206, 0o70000035206, 0o60000054106, 0o100100203461, 0o100100204361, 0o110300006430],
    [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o444220040423400440443004240410023440200243120, 0, 1, 4, 4, [0o120606302541,
    0o130606035214, 0o140101204563, 0o150100053462, 0o110300006543], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o124340010424300240444004240440034440200434420, 0, 1, 2, 3, [0o160606431250,
    0o100000012346, 0o150100032061], [0, 1, 1, 2]⟩,
   ⟨6, 0o143420010242400420434003440130042310400244340, 0, 1, 4, 4, [0o170305316042,
    0o70400063504, 0o71400065132, 0o200300036150, 0o150400060431], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o122410010343400230134002410430043340200144320, 0, 1, 4, 4, [0o211300526013,
    0o220504615023, 0o231203204651, 0o241204320651, 0o250200425613], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 58 are well formed and occur in no representation. -/
theorem dead58 : ∀ p ∈ lemmas58.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (5, 0), (13, 0), (13, 1), (9, 1), (13, 2), (12, 0), (1, 0), (11, 1), (2, 0),
       (13, 4), (13, 5), (13, 6), (0, 0), (8, 4), (13, 7), (3, 0), (7, 1), (13, 9), (4, 14),
       (4, 15), (6, 3)])
    (imports :=
      [(5, 0o324200030123000210310004230400023140),
       (6, 0o324430030424300240444004240440044440200334420),
       (7, 0o124434010321410230444104240443041440220344420104113210),
       (7, 0o143112010124430410423403240444014240440143440202344420),
       (6, 0o442240040443300440412002440110023110300432130),
       (7, 0o142314010124430410423402240444034240440143440204344420),
       (5, 0o314300030142000110320004430400032240), (5, 0o244300020442000440210004420400032140),
       (6, 0o244320020444300440421004440410034240200231120), (4, 0o444000040440000440400004440),
       (7, 0o442324040344440430124202410424034240420244240304424230),
       (7, 0o444242040321240430444404240424021440420424240302444230),
       (7, 0o423244040124340210424303240444024240440434440204434420),
       (5, 0o444400040444000440220004420300044230),
       (7, 0o113132010442130140442403440432012440440312340402342440),
       (7, 0o443213040324240430442103240431024440430122340403411340),
       (5, 0o434400040444000340440004440200044420),
       (6, 0o331430030324100330443001240340044430200313420),
       (7, 0o431443040434220340424301340122044210340424230103232410),
       (7, 0o142432010243340420441302440412043440240331120402432440),
       (7, 0o244312020143320410243404420413033440240133120402243440),
       (6, 0o414330040244100120342004430420034440300312230)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
