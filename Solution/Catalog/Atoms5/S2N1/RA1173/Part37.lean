/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part34
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part35

/-!
# The refutation of $1173_{1316}$, part 37
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 37. -/
def lemmas37 : List CycleCode.ChunkLemma :=
  [⟨6, 0o233410020441400430114004310310031140300133140, 0, 1, 3, 3, [0o00200025610,
    0o10300006251, 0o20400061253, 0o30100251360, 0o40200305614, 0o50100015463, 0o20300026015,
    0o10000005016, 0o60000025016, 0o70300126350, 0o10000003256, 0o100100251360, 0o20400062510,
    0o111400065124, 0o120100104562, 0o10100003264], [0, 1, 2, 0, 3, 2, 0, 3, 1, 0, 1, 4, 0, 5, 0,
    1, 6, 7, 8, 6, 9, 8, 6, 9, 7, 6, 7, 10, 6, 11, 10, 6, 11, 7, 6, 7, 8, 6, 8, 6, 7, 12, 7, 13,
    12, 14, 12, 7, 12, 7, 13, 12, 14, 12, 7, 12, 7, 13, 15, 15, 12, 7]⟩,
   ⟨6, 0o233140020443100430113004310410014130400314130, 0, 1, 4, 4, [0o00300006412,
    0o10000005106, 0o20300036105, 0o70300036251, 0o60000035106, 0o10100004061, 0o31100241360,
    0o20400063501, 0o21400061243, 0o00200035601, 0o20400060352, 0o30100350261, 0o10000003256,
    0o100100350261, 0o21400062410, 0o130100014563, 0o21300026014, 0o71300126340, 0o60100042061,
    0o101100241360, 0o10100003264], [0, 1, 0, 2, 3, 4, 5, 5, 1, 0, 1, 0, 1, 6, 7, 8, 5, 1, 9, 1,
    10, 9, 11, 10, 5, 5, 1, 2, 1, 12, 2, 13, 12, 5, 5, 1, 7, 1, 14, 7, 15, 5, 1, 9, 1, 16, 1, 17,
    9, 18, 5, 1, 2, 1, 16, 2, 4, 5, 1, 7, 1, 16, 1, 19, 20, 20, 5, 1]⟩,
   ⟨7, 0o111433010243120120214401320432034130320413440104232210, 0, 1, 3, 3, [0o141000534217,
    0o41200610742, 0o150400673025, 0o161200104762, 0o170500753621, 0o200400675023, 0o210500753621,
    0o220200103742, 0o231200354716, 0o240000065027, 0o251000465027, 0o241400073026,
    0o260100264570, 0o271100140276, 0o300504715023, 0o310100264370, 0o320303507624,
    0o330000263417, 0o51100140276], [0, 0, 1, 2, 1, 3, 4, 5, 6, 2, 7, 7, 8, 7, 7, 7, 7, 7, 9, 10,
    11, 12, 9, 13, 11, 13, 9, 14, 9, 15, 16, 12, 9, 13, 17, 18, 13]⟩]

/-- The networks of the lemmas of part 37 are well formed and occur in no representation. -/
theorem dead37 : ∀ p ∈ lemmas37.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 5), (13, 0), (8, 4), (12, 4), (10, 44), (7, 5), (14, 19), (16, 47), (9, 21), (10, 15),
       (5, 8), (11, 3), (7, 6), (6, 31), (10, 45), (3, 36), (17, 0), (3, 37), (8, 38), (2, 35),
       (4, 0), (15, 17), (0, 43), (5, 22), (17, 5), (1, 21), (17, 6), (3, 35)])
    (imports :=
      [(5, 0o413100030141000110340004340300011340), (4, 0o143000010430000330400004430),
       (5, 0o313400040431000130410004430300031140),
       (6, 0o431110030432100430143001410340012340400114330),
       (6, 0o444130030134300310442003430310013340100442110),
       (6, 0o413330030314100140243004120340043340300414340),
       (5, 0o413300030144000110430004330400043430),
       (6, 0o441330030314100340124001110440043230100413310),
       (6, 0o431310030432100430143001410340042340400114330),
       (6, 0o413140030444100130342004340310013340400312130),
       (6, 0o313440040313100140234004120430034430300313440),
       (6, 0o313440040413100130234004120430034430300313440),
       (6, 0o324110040234100220134003410410013430300113140),
       (6, 0o413410030141200110243004320220031320400124230),
       (6, 0o143330010443200330411004330410044130300421140),
       (6, 0o114130010413100130143003110430014330300414440),
       (6, 0o413410030141100110234004320220031420300113240),
       (6, 0o214130020413100130143003110430014330300414440),
       (6, 0o144340010233200320424003430410044230100323110),
       (6, 0o423410030221100220431004230410031430300111140),
       (5, 0o134300010231000420230003420400041430),
       (6, 0o123110010143300210241004320240014320300141340),
       (6, 0o314420040114300110214003120420033130400243230),
       (6, 0o413330030314100140243004120340043340400414330),
       (7, 0o442412030314310340114402110234033120220143420302133240),
       (6, 0o313420040114300110214004120420033130400243230),
       (7, 0o324142040241320220342303340431011330410342430102241110),
       (6, 0o331340040113100410234001120430044430400313430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
