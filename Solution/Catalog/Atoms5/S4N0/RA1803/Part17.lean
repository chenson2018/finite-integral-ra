/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part15
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part16

/-!
# The refutation of $1803_{3013}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨7, 0o143121010421410440141403210414011440410241140201144120, 0, 1, 3, 2, [0o00103562471],
    [0]⟩,
   ⟨7, 0o114413010144130110321204430143044210340111430303323430, 0, 1, 4, 4, [0o11400173265,
    0o20404576312, 0o20404675312, 0o30206132745, 0o01202146703, 0o01202145703, 0o40500765342,
    0o51300007520, 0o51300007620, 0o51100002170], [0, 1, 2, 3, 0, 4, 5, 6, 7, 7, 8, 9]⟩,
   ⟨7, 0o214113020314210130411404140421014140140121210303141430, 0, 1, 3, 4, [0o01105462370],
    [0]⟩,
   ⟨7, 0o142414010443130440114302410144043110430114440304334330, 0, 1, 2, 3, [0o60607215463,
    0o70003524167, 0o101607643125, 0o111200542761, 0o121300007052], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o141213010413140440412101140414023140210112120403414140, 0, 1, 3, 4, [0o01102563470],
    [0]⟩,
   ⟨7, 0o411341040441140140122101410441031240120412410301411230, 0, 1, 4, 3, [0o01100125376],
    [0]⟩,
   ⟨7, 0o444311040223220420114404210144033110220124420101244210, 0, 1, 3, 4, [0o40100143076,
    0o30504760123, 0o130304167532], [0, 1, 2]⟩,
   ⟨7, 0o413421040411220140342103130122041410440222240301212430, 0, 1, 3, 4, [0o140100362470,
    0o00607406215, 0o00607604215, 0o40200264705], [0, 1, 2, 3]⟩,
   ⟨7, 0o414321040211240120423104140144031210330223430201414320, 0, 1, 2, 4, [0o140100263074,
    0o00607046315, 0o10400473560, 0o151002563407], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (4, 0), (2, 28), (6, 2), (5, 1), (0, 0), (2, 31), (6, 3), (2, 1), (3, 0), (1, 0),
       (6, 1), (4, 1), (2, 29)])
    (imports :=
      [(7, 0o234141020114240310143204110424014440410423240201424120),
       (6, 0o442110040112200410144002110440012440100124410),
       (7, 0o121312010314140230414101140414034140410114140302414130),
       (7, 0o144411010434110440113404310124044110240113220101144410),
       (6, 0o441410040141400410414001440310041130200144120), (4, 0o224000020420000240400004240),
       (7, 0o132121010431410340141402310414011440410241140201144120),
       (7, 0o411421040341120130144101410441041440130214410401211340),
       (7, 0o311212030431410140141401310414021440410141140202144120),
       (6, 0o422110040114400210144002110420014440100144210), (4, 0o322000030220000220200002220),
       (7, 0o443211040142420410344303430132022410230144320101232310),
       (6, 0o313120030412100140414003140210012120300214130),
       (7, 0o121321010413410240411401140441033140140241410301141430)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
