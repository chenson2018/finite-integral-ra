/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part123
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part126

/-!
# The refutation of $1162_{1316}$, part 127
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 127. -/
def lemmas127 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220200001120, 0, 1, 2, 3, [0o00000032014, 0o10100010342, 0o20200003412],
    [0, 1, 2]⟩,
   ⟨4, 0o321000040310000240200001120, 0, 1, 2, 2, [0o30100003041, 0o40400042013, 0o50400041023,
    0o60400040213], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 127 are well formed and occur in no representation. -/
theorem dead127 : ∀ p ∈ lemmas127.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas69.map (fun l => (l.n, l.code)),
       lemmas123.map (fun l => (l.n, l.code)),
       lemmas126.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 0), (2, 1), (0, 1), (2, 3), (2, 2), (2, 4)])
    (imports :=
      [(5, 0o412200030122000110220002220400022230), (5, 0o224200020121000210340003240200021320),
       (5, 0o122100010324000240340002240200013320), (4, 0o122000010220000220200002220),
       (5, 0o222300020134000210210002420200043120), (5, 0o223400020242000220110004310400032130),
       (5, 0o232300020121000410340002240200041320)])
    (CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead123 <|
      CycleCode.dead_cons dead126 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
