/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part46
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part47
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part48
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part49
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part51

/-!
# The refutation of $2820_{3013}$, part 52
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 52. -/
def lemmas52 : List CycleCode.ChunkLemma :=
  [⟨6, 0o234310020444300340421004440410034240200131120, 0, 1, 4, 4, [0o01300306541,
    0o10105204361, 0o20005230416], [0, 1, 2]⟩,
   ⟨6, 0o442240040443300440412002440110023110300432130, 0, 1, 4, 1, [0o30101540362,
    0o41400062541, 0o51400063415, 0o60100043265, 0o70000215046, 0o100202043615, 0o60100043562,
    0o61200043652, 0o110300006543], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨6, 0o444430040233100420344004330210043420200314120, 0, 1, 1, 4, [0o120302406351,
    0o131400064352, 0o140606132450, 0o150204023615], [0, 1, 2, 3]⟩,
   ⟨6, 0o131210010423400340444001240440023440200144420, 0, 1, 1, 4, [0o160505603421,
    0o170101230465, 0o200102450361, 0o210004203516], [0, 1, 2, 3]⟩,
   ⟨6, 0o444410040243100420442004440230043420300112330, 0, 1, 4, 4, [0o220606135420], [0]⟩,
   ⟨6, 0o321320030423400240413001240340033130400243440, 0, 1, 4, 4, [0o231200230645,
    0o240300436520, 0o61400060142], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 52 are well formed and occur in no representation. -/
theorem dead52 : ∀ p ∈ lemmas52.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code))])
    (refs :=
      [(11, 0), (14, 0), (14, 1), (14, 2), (7, 0), (2, 4), (0, 0), (13, 1), (4, 7), (1, 0),
       (10, 2), (5, 0), (9, 5), (14, 4), (6, 9), (12, 2), (3, 36), (14, 5), (14, 6), (8, 3),
       (13, 2)])
    (imports :=
      [(6, 0o122430010412300240144002110320042430400334240),
       (7, 0o412313040144340110314202430424034140120134210403424240),
       (7, 0o431232040414430340142101110324024430420342240402314240),
       (7, 0o233111020444220340341403430241014420340121430201241420),
       (6, 0o414220040334100130341004330430024440200211320),
       (6, 0o432240040441300340414002440240021120300434430),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o121430010233100220443001340340043430200313420),
       (7, 0o144312010324340430423404240414034240140133110202444420),
       (4, 0o444000040440000440400004440),
       (7, 0o313342030122430110143203210244032420440443440402324440),
       (5, 0o324200030342000230420004440400022240),
       (7, 0o424231040423420240324404230341023230410344440301241130),
       (7, 0o132234010141230310342402430244021420440322440404344440),
       (7, 0o313112030131240110444203340444011440230124420402424340),
       (7, 0o442342040442210440443302440411032440210423120302131130),
       (7, 0o214434020144130110133204410412044340240313120404322440),
       (7, 0o244131020441430440412104440342011130240342420401312440),
       (7, 0o432114040443230340424202440441013240410124440304321130),
       (6, 0o443310040214300420443003140310034430200133120),
       (6, 0o423240040124300210424003240120024210400434240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
