/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part45
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part47
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part48

/-!
# The refutation of $2820_{3013}$, part 49
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 49. -/
def lemmas49 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211430020244300120331001430310044330200331120, 0, 1, 1, 4, [0o00400064510,
    0o01200054613, 0o10400560341, 0o20300416305, 0o31300536014, 0o40200413605, 0o00400065410,
    0o51300046215, 0o61300406215], [0, 1, 2, 0, 3, 4, 5, 6, 0, 7, 0, 7, 8]⟩,
   ⟨6, 0o121430010233100220443001340340043430200313420, 0, 1, 1, 4, [0o40200314605,
    0o00400065310, 0o00400063510, 0o01200053614, 0o10400560431, 0o70300216534, 0o20300316405,
    0o31300546013], [0, 1, 2, 3, 4, 2, 5, 2, 3, 4, 2, 6, 7]⟩,
   ⟨6, 0o423240040124300210424003240120024210400434240, 0, 1, 4, 4, [0o100200234605,
    0o110000025146, 0o51300056403, 0o120300046051, 0o131100214365], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o112130010423100140442002240240013420300312430, 0, 1, 4, 4, [0o140005213406,
    0o151500645120], [0, 1]⟩,
   ⟨6, 0o321210030414300240324001130240024220400134440, 0, 1, 4, 4, [0o160405460123,
    0o170305126430, 0o111200053640, 0o200400060132], [0, 1, 2, 3, 3]⟩]

/-- The networks of the lemmas of part 49 are well formed and occur in no representation. -/
theorem dead49 : ∀ p ∈ lemmas49.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (2, 1), (12, 2), (12, 0), (12, 1), (3, 0), (4, 0), (6, 5), (7, 9), (10, 0), (5, 0),
       (11, 1), (13, 4), (0, 20), (13, 6), (9, 16), (1, 0)])
    (imports :=
      [(5, 0o324100030243000220430004440200013320),
       (6, 0o431240040123400310132001210230023320400442340),
       (6, 0o432320040432400340413002340110032110300243130),
       (6, 0o122430010412300240144002110320042430400334240),
       (6, 0o422320040342400230211002420120032110300241230),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o244430020113200410442004140210043420400322140),
       (6, 0o311430030444300140334001430210044320200334120),
       (6, 0o421230040134200210234001320430024340400324340),
       (5, 0o312100030244000120440002440200014420), (5, 0o434400040444000340440004440200044420),
       (6, 0o134220010434300340134004310430024340200234320),
       (7, 0o211131020242430120433401440424012340120343210401344240),
       (6, 0o334240030123100310132004210320023330400412240),
       (7, 0o311212030234140120443301340444024440220113420302434230),
       (7, 0o213321020244240120313403430234034120430223340401444340),
       (5, 0o444400040444000440220004420300044230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
