/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part19

/-!
# The refutation of $1267_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322420040223400220213002220320034140200234220, 0, 1, 2, 2, [0o00300006520,
    0o10405360214], [0, 1]⟩,
   ⟨6, 0o423230030224300220223004220310023240200444120, 0, 1, 2, 2, [0o20405263104,
    0o00300006531, 0o30300416530], [0, 1, 2]⟩,
   ⟨6, 0o322220040232300220322002440230022220400242430, 0, 1, 2, 3, [0o40102543061,
    0o00300006530], [0, 1]⟩,
   ⟨6, 0o223220020322200240223004220230022220400224430, 0, 1, 2, 3, [0o50105403261,
    0o00300006540], [0, 1]⟩,
   ⟨6, 0o223340020244300220232004320120043410400342230, 0, 1, 2, 2, [0o60100030261,
    0o70400562013, 0o00300006543, 0o100300406315, 0o110505603241], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (6, 0), (6, 1), (2, 3), (6, 2), (6, 3), (0, 2), (1, 11), (4, 5), (3, 19)])
    (imports :=
      [(4, 0o222000020220000220200002220),
       (7, 0o232243020132120410232102420223022420320312240404214230),
       (7, 0o322234040123120210322102240232024220230412420403212430),
       (6, 0o423230030222200220322004240230022220300422440),
       (7, 0o244312020322320340231203220232042420230141420302222440),
       (7, 0o222332020232320220442302430212042320120442110302242240),
       (5, 0o222300020223000220310002240200044120),
       (6, 0o134320010422300430212003220320042140400242230),
       (6, 0o322420040223300220223002220320034240400244230),
       (7, 0o242323020223320320224302220223044220310243240404244130)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
