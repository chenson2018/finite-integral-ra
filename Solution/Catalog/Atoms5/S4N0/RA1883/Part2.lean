/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1883.Base
public import Solution.Catalog.Atoms5.S4N0.RA1883.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1883.Part1

/-!
# The refutation of $1883_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1883

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442420040324400430241002220410044440200241120, 0, 1, 1, 3, [0o00000235416,
    0o10000523416], [0, 1]⟩,
   ⟨6, 0o242440020214400420444002140220044420300444230, 0, 1, 3, 4, [0o20000043256,
    0o30100230461], [0, 1]⟩,
   ⟨6, 0o242220020413300440244002120440023440400234440, 0, 1, 3, 4, [0o21200041605,
    0o40000034216], [0, 1]⟩,
   ⟨6, 0o143330010224200420444003240440034440200324420, 0, 1, 4, 1, [0o40300206135,
    0o21400063524], [0, 1, 0]⟩,
   ⟨6, 0o242440020444400440243002420220044420400443240, 0, 1, 2, 4, [0o50200030651,
    0o50200030641], [0, 0, 1, 0]⟩,
   ⟨6, 0o134330010424200340444004240440034440200324420, 0, 1, 4, 1, [0o40300306125], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (1, 0), (0, 2), (0, 6), (1, 1)])
    (imports :=
      [(6, 0o222430020434300240441002340410044440300331130),
       (6, 0o244430020224300420343004230410044440300333130),
       (5, 0o212300020443000140210002420300033130),
       (6, 0o421220040424400240433001240440024340400243440),
       (6, 0o434430040424300340134004210430044340400334340),
       (5, 0o324400030244000220440004440400044440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1883
