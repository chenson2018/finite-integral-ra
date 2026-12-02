/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part82
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part91

/-!
# The refutation of $1160_{1316}$, part 92
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 92. -/
def lemmas92 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220200001120, 0, 1, 2, 3, [0o00300014032, 0o10400041032, 0o20100031042],
    [0, 1, 2]⟩,
   ⟨4, 0o134000010210000420200003120, 0, 1, 4, 2, [0o30000021304, 0o40000021304, 0o50100030241,
    0o60300024130, 0o70100010243, 0o100100010243, 0o110400043210, 0o120100021340], [0, 1, 2, 3, 4,
    5, 6, 7]⟩]

/-- The networks of the lemmas of part 92 are well formed and occur in no representation. -/
theorem dead92 : ∀ p ∈ lemmas92.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas82.map (fun l => (l.n, l.code)),
       lemmas91.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9)])
    (imports :=
      [(5, 0o422200030222000220110002210400022130), (5, 0o324200040222000220110003210400022130),
       (5, 0o213400020242000120210004320400032130), (5, 0o211100020422000130410001230400012130),
       (5, 0o211100020422000130440001230400012330), (5, 0o411300030142000110320001340200042220),
       (5, 0o321100040223000220420001230400014230), (5, 0o222400020143000210310002340300034140),
       (5, 0o222400020143000210410002330100034110), (5, 0o232300020134000410210002420200043120),
       (5, 0o214100020422000130440003230300012340)])
    (CycleCode.dead_cons dead82 <|
      CycleCode.dead_cons dead91 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
