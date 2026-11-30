/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1802.Base

/-!
# The refutation of $1802_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1802

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o441340040334200430432001340320034330100422210, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o332140030413400340243002120420013440400443240, 0, 1, 1, 3, [], []⟩,
   ⟨6, 0o414340040423300140233004220320033330100433210, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o444140040234200420342004330310014430200422120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o431440040422100340243001220230042420300413330, 0, 1, 4, 1, [], []⟩,
   ⟨6, 0o431440040423200340234001220320043330300424230, 0, 1, 1, 4, [], []⟩,
   ⟨6, 0o414340040334300130442004340320034430100432210, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o233320020333200330413003340410033140200223120, 0, 1, 3, 3, [], []⟩,
   ⟨6, 0o244330020443300440214004420410033140400334140, 0, 1, 2, 4, [], []⟩,
   ⟨6, 0o243430020434300440313003330310044130400333140, 0, 1, 3, 3, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1802
