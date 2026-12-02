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
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part16
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part34
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part37

/-!
# The refutation of $2820_{3013}$, part 38
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 38. -/
def lemmas38 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442220040231400420443002340310021430200243120, 0, 1, 4, 4, [0o01100453061,
    0o10201403625, 0o20200015632, 0o30300126350], [0, 1, 2, 3, 2]⟩,
   ⟨6, 0o442220040314100430443002140320024430200213220, 0, 1, 4, 4, [0o41200530614,
    0o51300146530, 0o20200015632, 0o61500601423, 0o70400562103, 0o20100015462, 0o101500601423,
    0o110100021563, 0o120000042156, 0o130400063521], [0, 1, 2, 3, 2, 4, 1, 5, 6, 7, 8, 9]⟩,
   ⟨6, 0o313120030113200110424003140420013240400224240, 0, 1, 4, 4, [0o140200213604,
    0o150300246150], [0, 0, 1, 1]⟩,
   ⟨6, 0o321210030241400220424001440120021210300144230, 0, 1, 4, 4, [0o20000034206,
    0o160301546320], [0, 1]⟩,
   ⟨6, 0o411310040314300130342001130240034420400132440, 0, 1, 4, 4, [0o171606514023,
    0o200305416023], [0, 1]⟩,
   ⟨6, 0o213110020312100130444003140440012440200114420, 0, 1, 3, 2, [0o210100210365,
    0o220100210365, 0o150100042361, 0o130100032160], [0, 1, 0, 1, 2, 3, 3, 3, 3]⟩,
   ⟨6, 0o332440030214400320444002140330044430200444320, 0, 1, 3, 4, [0o230000040356,
    0o240606340125, 0o251606130425], [0, 1, 2]⟩,
   ⟨6, 0o311210030443400140412001440140023110200142420, 0, 1, 4, 4, [0o260405164230,
    0o270505614230], [0, 1]⟩]

/-- The networks of the lemmas of part 38 are well formed and occur in no representation. -/
theorem dead38 : ∀ p ∈ lemmas38.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (11, 0), (1, 0), (5, 8), (7, 11), (2, 9), (5, 2), (5, 7), (2, 8), (1, 1), (10, 0),
       (0, 0), (9, 2), (10, 1), (11, 1), (11, 6), (11, 5), (2, 22), (2, 23), (6, 0), (8, 21),
       (11, 10), (4, 26), (11, 11)])
    (imports :=
      [(6, 0o434310040431300340234004320430031340400134340),
       (7, 0o124432010422340240341204230244042420130331410202424320),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o344220030142100410214004420430022140200214320),
       (6, 0o431340040234200320431001340430034340400421340),
       (6, 0o443430040342100430234003420430042340200314320),
       (6, 0o442130040313200430424002140120013210400324240),
       (6, 0o122240010444200240324002430240024220300424430),
       (6, 0o442430040313200430424002140120043210400324240),
       (5, 0o324400030244000220440004440200044420),
       (6, 0o122240010144200210324002430240024220300424430),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o443210040244300420441003440410024440200131120),
       (6, 0o144320010133200410414004340140033110200224420),
       (7, 0o214213020332110130324404330314022230440114140203144420),
       (7, 0o143422010241110420443403440212041420430213140202142320),
       (7, 0o431111040423130340442401240444013440420112440301344230),
       (6, 0o444130040242100420431004440110012310200311120),
       (6, 0o444130040242100420431004440110012310300311130),
       (5, 0o423200040443000240320003430200023220),
       (7, 0o223414020244430220441303440234044420340141330204334420),
       (7, 0o442433040434240440434202340424044340120324210303424230),
       (7, 0o213111020431120140423403340444011240440113440201244420),
       (7, 0o323111030423140240311203230444013140440111440201424420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
