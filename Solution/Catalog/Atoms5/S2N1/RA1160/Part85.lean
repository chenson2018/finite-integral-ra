/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part47
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part58
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part67
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part75
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part78
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part80
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part82

/-!
# The refutation of $1160_{1316}$, part 85
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 85. -/
def lemmas85 : List CycleCode.ChunkLemma :=
  [⟨6, 0o432120030243100420213002320310014140300214140, 0, 1, 2, 2, [0o00300056042], [0]⟩,
   ⟨6, 0o141330010334400340122001410220043220400432230, 0, 1, 2, 4, [0o10200531604,
    0o21000051436, 0o30500615340, 0o40102035461, 0o51200050631, 0o60000001356, 0o01100010362,
    0o51300046503], [0, 1, 2, 3, 4, 5, 4, 5, 6, 6, 6, 6, 6, 4, 5, 4, 7, 5]⟩,
   ⟨6, 0o431130030242100420214001320410012130300413140, 0, 1, 2, 2, [0o70300126453,
    0o01300046153, 0o100200124635], [0, 1, 2]⟩,
   ⟨6, 0o432120030243100420213002320310014140400214130, 0, 1, 2, 2, [0o00300056042], [0]⟩,
   ⟨6, 0o214340020324200140213003220310043140100324110, 0, 1, 2, 2, [0o110200134620,
    0o00300046012, 0o120300106543], [0, 1, 1, 2]⟩,
   ⟨6, 0o312420040222300120334002240310032440100243110, 0, 1, 2, 2, [0o130303426015,
    0o00300056012], [0, 1, 1, 1]⟩,
   ⟨6, 0o441330030324200340213001220310043140100424110, 0, 1, 2, 2, [0o110200134620,
    0o00300046012, 0o141300536041, 0o151300536041], [0, 0, 1, 2, 3]⟩,
   ⟨5, 0o342400040431000330410002430100031110, 0, 1, 2, 2, [0o160300325140, 0o170300215043,
    0o201500523140], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 85 are well formed and occur in no representation. -/
theorem dead85 : ∀ p ∈ lemmas85.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas58.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas75.map (fun l => (l.n, l.code)),
       lemmas78.map (fun l => (l.n, l.code)),
       lemmas80.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas82.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 0), (2, 21), (7, 30), (7, 24), (9, 16), (1, 3), (5, 1), (8, 1), (8, 2), (6, 33),
       (4, 17), (9, 19), (5, 45), (6, 37), (0, 28), (9, 24), (3, 27)])
    (imports :=
      [(5, 0o324200040222000220110003210400022130),
       (6, 0o431310030212400420343001140210042320300134140),
       (5, 0o413300030424000130410004230100043110),
       (6, 0o411420030423400130413001230420034130400234230),
       (7, 0o211412020243230120341201340143034310340121340402424330),
       (5, 0o413400030224000120430004230200033420), (5, 0o324200040243000220340003340400024330),
       (7, 0o412143030322110140331202240432012430320311440304122240),
       (7, 0o411234030322110140332101240423022430230412220403114430),
       (6, 0o132410010442300430122002310220032220100142210),
       (6, 0o124310010232400220212003420210042120300132140),
       (7, 0o231431020243240420213201320221034120120424210301321240),
       (6, 0o314340040243100120212003320210044120300312140),
       (6, 0o324340040243100220212003320210044120300312140),
       (6, 0o423410030243100220212004320210034120400112130),
       (6, 0o431330030212400420213001120310042140300434140),
       (6, 0o342320040434100330431002430210043420300211140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead58 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead75 <|
      CycleCode.dead_cons dead78 <|
      CycleCode.dead_cons dead80 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead82 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
