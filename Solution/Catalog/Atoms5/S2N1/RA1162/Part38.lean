/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part27
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part35
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36

/-!
# The refutation of $1162_{1316}$, part 38
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 38. -/
def lemmas38 : List CycleCode.ChunkLemma :=
  [⟨7, 0o121342010242220220311201340212042120430321130202222420, 0, 1, 4, 2, [0o00404573160,
    0o10000634107, 0o20503720465], [0, 1, 2]⟩,
   ⟨7, 0o412322030122220110322202240222042220110222210302222140, 0, 1, 2, 1, [0o30300007530,
    0o30300007630, 0o40200030765, 0o50400072134, 0o60006501237, 0o70300037165, 0o100300037165,
    0o10300027134], [0, 0, 1, 2, 3, 0, 0, 1, 2, 4, 5, 6, 0, 7, 7]⟩]

/-- The networks of the lemmas of part 38 are well formed and occur in no representation. -/
theorem dead38 : ∀ p ∈ lemmas38.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 4), (4, 0), (0, 38), (6, 0), (2, 0), (3, 5), (5, 27), (1, 1), (3, 35)])
    (imports :=
      [(7, 0o223122020142120210224304320112012210320213140202242220),
       (6, 0o124220010412200230122003110220022220400222230),
       (7, 0o222413020432420230314202440222032120220133220104222210),
       (4, 0o222000020220000220200002220), (5, 0o222200020222000220430002230400022430),
       (6, 0o214220020412200130122003110220022220400222230),
       (7, 0o422324030222240220412202230121042110230222220203321420),
       (6, 0o224220020422200230122003210220022220400222230),
       (6, 0o224220020422200230142003210220022320400222230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
