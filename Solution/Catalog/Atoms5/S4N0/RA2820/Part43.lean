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
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part42

/-!
# The refutation of $2820_{3013}$, part 43
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 43. -/
def lemmas43 : List CycleCode.ChunkLemma :=
  [⟨6, 0o231420020113200310442001140210043420400222140, 0, 1, 4, 4, [0o01405163240,
    0o10400061053], [0, 1]⟩,
   ⟨6, 0o441330040222400420214001220240032120300344430, 0, 1, 4, 4, [0o20300046203,
    0o31300046502, 0o40200541603, 0o50300036541, 0o60000520316, 0o31300036502, 0o71100214563], [0,
    1, 2, 3, 1, 4, 5, 2, 3, 6]⟩]

/-- The networks of the lemmas of part 43 are well formed and occur in no representation. -/
theorem dead43 : ∀ p ∈ lemmas43.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (0, 0), (4, 0), (1, 0), (3, 11), (2, 9), (5, 2), (5, 1)])
    (imports :=
      [(7, 0o422133040443240240214402420413013140110324110303443130),
       (5, 0o444400040444000440220004420300044230), (5, 0o324200030342000230420004440400022240),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o431340040234200320431001340430034340400421340),
       (6, 0o443430040342100430234003420430042340200314320),
       (6, 0o134320010422300340434004240130032310400234340),
       (6, 0o331430030324100330443001240340044430200313420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
