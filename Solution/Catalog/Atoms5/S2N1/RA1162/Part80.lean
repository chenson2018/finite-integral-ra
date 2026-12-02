/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part74
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part78
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part79

/-!
# The refutation of $1162_{1316}$, part 80
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 80. -/
def lemmas80 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222100020423000230240002220200014320, 0, 1, 2, 2, [0o00300005241, 0o11200412503,
    0o10200413502, 0o20300005431, 0o30500503214, 0o40100034152, 0o50500513420, 0o20300005421,
    0o40300025140, 0o30000432015, 0o60400051320, 0o00300005341, 0o51500512430, 0o00100004051], [0,
    1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 3, 10, 10, 11, 12, 13]⟩]

/-- The networks of the lemmas of part 80 are well formed and occur in no representation. -/
theorem dead80 : ∀ p ∈ lemmas80.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas74.map (fun l => (l.n, l.code)),
       lemmas78.map (fun l => (l.n, l.code)),
       lemmas79.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (4, 4), (1, 0), (5, 0), (3, 0), (5, 1), (0, 0)])
    (imports :=
      [(4, 0o122000010220000220200002220), (6, 0o224120020222200220134003210210012420300223140),
       (4, 0o222000020220000220200002220), (6, 0o221240020432100230422001430220022220200312220),
       (5, 0o222400020242000220220002320100032210),
       (6, 0o234120020222200420243003220210012320400224130),
       (5, 0o222200020222000220430002230400022430)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead74 <|
      CycleCode.dead_cons dead78 <|
      CycleCode.dead_cons dead79 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
