/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part32
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40

/-!
# The refutation of $2820_{3013}$, part 41
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 41. -/
def lemmas41 : List CycleCode.ChunkLemma :=
  [⟨6, 0o143220010314300430443003140340024430200233420, 0, 1, 4, 4, [0o00300156402,
    0o10403562140, 0o21400561243, 0o30500643215, 0o40300036514, 0o51400063251], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o331430030324100330443001240340044430200313420, 0, 1, 4, 4, [0o60500601542,
    0o70505614203, 0o101300056314], [0, 1, 2]⟩,
   ⟨6, 0o134320010422300340434004240130032310400234340, 0, 1, 4, 4, [0o110204320615], [0]⟩,
   ⟨6, 0o324130030244300220314004430340014130200334420, 0, 1, 4, 4, [0o120200052643,
    0o130500612543], [0, 1]⟩,
   ⟨6, 0o314430030124300110123004210320044230400333240, 0, 1, 4, 4, [0o141400364215,
    0o151302506413, 0o160302406531], [0, 1, 2]⟩,
   ⟨6, 0o143210010233200420443003340310023430200123120, 0, 1, 4, 4, [0o171100203165,
    0o200004025316, 0o211100243560], [0, 1, 2]⟩,
   ⟨6, 0o243320020424300440421003240110034210200231120, 0, 1, 1, 4, [0o60000413526,
    0o221200023651, 0o231400063452, 0o241500602314, 0o40400064132, 0o250400062534], [0, 1, 2, 3,
    3, 4, 5]⟩]

/-- The networks of the lemmas of part 41 are well formed and occur in no representation. -/
theorem dead41 : ∀ p ∈ lemmas41.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (13, 0), (4, 3), (7, 5), (1, 0), (0, 0), (12, 0), (13, 1), (9, 0), (13, 2), (8, 2),
       (12, 1), (12, 4), (13, 5), (13, 6), (7, 26), (10, 11), (6, 13), (5, 0), (11, 0), (3, 2),
       (8, 1)])
    (imports :=
      [(6, 0o244230020312300430242004120310022430400332140),
       (7, 0o444433040432120440242404320314042430420312140303244230),
       (6, 0o232140020434400340244002320140014410200444420),
       (6, 0o224410020314100230444004140330044430200114320),
       (5, 0o244300020442000440210004420400032140), (5, 0o444400040444000440220004420300044230),
       (6, 0o442220040231400420443002340310021430200243120),
       (7, 0o443133040422440440432403240213012320440342140303443430),
       (5, 0o324200030342000230420004440400022240),
       (7, 0o423421040442330240311403430442042140410231440301342130),
       (5, 0o413200040243000120430003440200023320),
       (6, 0o442220040314100430443002140320024430200213220),
       (6, 0o411310040314300130342001130240034420400132440),
       (7, 0o434321040232410320424204340441032240410244440301121130),
       (7, 0o224413020343140230433404440414043340140113110203444420),
       (6, 0o142120010234100420434002340430014340200214320),
       (7, 0o231231020113240310343201130423023440440323240401423440),
       (6, 0o242310020314300430442002140210034420400132140),
       (5, 0o432100040243000320340002430200013420), (5, 0o433300040444000340330003430200034320),
       (6, 0o134420010113200310413004140340043130400223440),
       (5, 0o324300030342000230420004440400032240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
