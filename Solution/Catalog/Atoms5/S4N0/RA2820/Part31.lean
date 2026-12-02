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
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30

/-!
# The refutation of $2820_{3013}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨6, 0o414220040334100130341004330430024440200211320, 0, 1, 4, 4, [0o01300516320,
    0o11300146520, 0o20300026513, 0o31300036214, 0o31300046213, 0o40200042651, 0o50100432561,
    0o60300316254, 0o70102543160, 0o20300046513], [0, 1, 2, 3, 2, 4, 4, 5, 6, 7, 8, 9]⟩,
   ⟨6, 0o433310040444200340324003430310034230300124130, 0, 1, 1, 4, [0o100300516324,
    0o21200015643, 0o31300056243, 0o110400563214, 0o21200012643], [0, 1, 2, 3, 4, 1]⟩,
   ⟨6, 0o434340040422300340432004240230032320400432340, 0, 1, 4, 4, [0o121606130542,
    0o130301306542, 0o141400065042], [0, 1, 2]⟩,
   ⟨6, 0o414330040244100120342004430420034440300312230, 0, 1, 4, 4, [0o150505613420,
    0o160100201365, 0o171204123605], [0, 1, 2]⟩,
   ⟨6, 0o344220030224100420234004220340024330200214420, 0, 1, 4, 4, [0o200500632415,
    0o210303146520, 0o220500601245, 0o231400061245, 0o241303506421, 0o250400460532], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨6, 0o131320010443400340414001440120033110200244220, 0, 1, 4, 4, [0o260606143250], [0]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 5), (2, 9), (1, 0), (12, 0), (1, 1), (11, 2), (7, 8), (13, 0), (13, 1), (9, 6),
       (8, 12), (13, 5), (0, 0), (13, 8), (5, 12), (6, 29), (6, 34), (13, 10), (3, 1), (4, 0),
       (10, 8), (5, 1), (13, 13)])
    (imports :=
      [(6, 0o311430030444300140334001430210044320200334120),
       (6, 0o443430040342100430234003420430042340200314320),
       (5, 0o244300020442000440210004420400032140), (5, 0o324200030342000230420004440400022240),
       (5, 0o324400030244000220440004440200044420),
       (6, 0o334340030313400330424004140120033210400444240),
       (6, 0o433130040442400340243003420430012440400343340),
       (7, 0o433443040412320340342103130421042440420432240403211240),
       (7, 0o131412010323340330423401240123043210340133230402443440),
       (6, 0o433340040144200310324003430340034230400424440),
       (7, 0o414311040242330120324404430422032240440134240301342430),
       (7, 0o344322030243440420443304440244033420440243440202434420),
       (5, 0o444400040444000440220004420300044230),
       (7, 0o131443010432340340444301340232042420410434340203432120),
       (6, 0o243340020324300430443003240310034430400433140),
       (7, 0o443214040444220440243403420431024440430123340204241320),
       (7, 0o444122040222410420223404220234012220430243340202144320),
       (7, 0o322424030442320240232102420324042330420232240404214240),
       (6, 0o442240040241200420342002430240021420300422430),
       (5, 0o432100040243000320340002430200013420),
       (7, 0o443332040322430430414303240234032120340344330202334420),
       (6, 0o313220030434400140244003320440024440200244420),
       (7, 0o442314040311320430441402140434031440120131310204244220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
