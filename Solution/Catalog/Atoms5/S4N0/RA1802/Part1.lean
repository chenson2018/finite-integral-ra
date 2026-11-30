/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1802.Base
public import Solution.Catalog.Atoms5.S4N0.RA1802.Part0

/-!
# The refutation of $1802_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1802

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324400030243000220420004440100043210, 0, 1, 3, 3, [0o00100134052, 0o10400053214,
    0o20100140253], [0, 1, 2]⟩,
   ⟨5, 0o423200040432000240320003330100022210, 0, 1, 4, 4, [0o30500542130], [0]⟩,
   ⟨5, 0o244200020442000440310004430200022120, 0, 1, 3, 3, [0o40000231045, 0o40000241035,
    0o50100241053], [0, 1, 2]⟩,
   ⟨5, 0o444100040333000430220004320400013240, 0, 1, 4, 3, [0o60100430152, 0o21300315240], [0,
    1]⟩,
   ⟨5, 0o323300030344000230330003430100034310, 0, 1, 2, 3, [0o70000421305], [0]⟩,
   ⟨5, 0o324300030344000230430004440100034310, 0, 1, 4, 2, [0o100300425130], [0]⟩,
   ⟨5, 0o423300040433000240330003330100033310, 0, 1, 3, 4, [0o110100423051], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)])
    (imports :=
      [(6, 0o441340040334200430432001340320034330100422210),
       (6, 0o332140030413400340243002120420013440400443240),
       (6, 0o414340040423300140233004220320033330100433210),
       (6, 0o444140040234200420342004330310014430200422120),
       (6, 0o431440040422100340243001220230042420300413330),
       (6, 0o431440040423200340234001220320043330300424230),
       (6, 0o414340040334300130442004340320034430100432210),
       (6, 0o233320020333200330413003340410033140200223120),
       (6, 0o244330020443300440214004420410033140400334140),
       (6, 0o243430020434300440313003330310044130400333140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1802
