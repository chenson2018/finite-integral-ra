/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2988.Base
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part236
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part237
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part285
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part286

/-!
# The refutation of $2988_{3013}$, part 293
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2988

open Cslib.RelationAlgebra

/-- The lemmas of part 293. -/
def lemmas293 : List CycleCode.ChunkLemma :=
  [⟨5, 0o232300020233000320320002330100033210, 0, 1, 1, 3, [0o00300005140, 0o10300325041,
    0o20100034150], [0, 1, 2]⟩,
   ⟨5, 0o232300020133000310310002330100033110, 0, 1, 2, 3, [0o30300005140, 0o10400352041,
    0o40100034150], [0, 1, 2]⟩,
   ⟨5, 0o132300010233000320310002330100033110, 0, 1, 2, 3, [0o30300005140, 0o50400352041,
    0o60400050143], [0, 1, 2]⟩,
   ⟨5, 0o131300010133000310310001330100033110, 0, 1, 2, 3, [0o00100004051, 0o70400352041,
    0o20300035041], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 293 are well formed and occur in no representation. -/
theorem dead293 : ∀ p ∈ lemmas293.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas236.map (fun l => (l.n, l.code)),
       lemmas237.map (fun l => (l.n, l.code)),
       lemmas285.map (fun l => (l.n, l.code)),
       lemmas286.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (2, 52), (0, 3), (1, 2), (0, 19), (2, 89), (0, 8), (3, 2)])
    (imports :=
      [(4, 0o321000030210000220300001130), (6, 0o213230020223300120133003210310023330200333120),
       (5, 0o231300020243000320310001430100033110), (4, 0o312000030210000120300002130),
       (5, 0o232300020243000320310002430200033120),
       (6, 0o123130010223300220133003210310013330200333120),
       (5, 0o234100020133000310230004320100013310),
       (6, 0o213130020223300120133003210310013330100333110)])
    (CycleCode.dead_cons dead236 <|
      CycleCode.dead_cons dead237 <|
      CycleCode.dead_cons dead285 <|
      CycleCode.dead_cons dead286 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2988
