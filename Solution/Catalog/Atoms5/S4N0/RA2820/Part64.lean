/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part49
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part59
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part61
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part62
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part63

/-!
# The refutation of $2820_{3013}$, part 64
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 64. -/
def lemmas64 : List CycleCode.ChunkLemma :=
  [⟨7, 0o244322020344220430423404440443034240310223430202243120, 0, 1, 4, 4, [0o00000425137,
    0o10100014673, 0o20200005704, 0o20100004571], [0, 1, 2, 2, 3, 3]⟩,
   ⟨7, 0o334242030244130320431404440424024340120411210302344230, 0, 1, 4, 4, [0o30400074536,
    0o20100005670, 0o20200002704, 0o21200005704], [0, 1, 2, 1, 3]⟩,
   ⟨7, 0o314422030242140120134304410434042340430214340202434320, 0, 1, 4, 4, [0o20200006705,
    0o40300007261, 0o21200002705, 0o21200004705, 0o21100005472], [0, 1, 2, 3, 4, 3]⟩,
   ⟨7, 0o144223010312210430243104120344022430210223420303114130, 0, 1, 1, 4, [0o20200002713,
    0o21200004713, 0o20200005724, 0o20100004571], [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3]⟩,
   ⟨7, 0o413244040324330130442103240411024440110432110204311120, 0, 1, 1, 4, [0o50000602417,
    0o60200050716, 0o20200003756, 0o41300007651, 0o70100430671, 0o20100005471], [0, 1, 2, 3, 4, 1,
    5]⟩,
   ⟨7, 0o314422030112140110324104130443042240340214430202413420, 0, 1, 4, 4, [0o20200006705,
    0o40300007260, 0o100300437520, 0o20200004723], [0, 1, 2, 3]⟩,
   ⟨7, 0o432311040142310310132402410442032340310132430401142140, 0, 1, 4, 4, [0o110200051732,
    0o30400075231, 0o20300007653, 0o120300007041, 0o30400072531, 0o130000263157, 0o20100002471,
    0o120300007130, 0o20200006732], [0, 0, 0, 1, 2, 3, 3, 3, 4, 4, 4, 5, 2, 6, 6, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 64 are well formed and occur in no representation. -/
theorem dead64 : ∀ p ∈ lemmas64.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas49.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code)),
       lemmas61.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 10), (1, 1), (4, 0), (3, 4), (4, 1), (2, 23), (3, 8), (2, 22), (0, 4), (3, 7), (4, 2),
       (2, 12)])
    (imports :=
      [(6, 0o233440020434100340241003320440044440200411420),
       (5, 0o324400030444000240440004440200044420), (4, 0o323000030420000240400003240),
       (5, 0o213400020243000120430003440400043340), (4, 0o244000020440000440200004420),
       (6, 0o421420040112100210412001140240042120400212440),
       (5, 0o313400030124000110430003240400044340),
       (6, 0o411420040132100110412001340240042120400212440),
       (6, 0o321210030414300240324001130240024220400134440),
       (5, 0o314200030443000140310004430400023140), (4, 0o444000040440000440200004420),
       (6, 0o343220030214100420443003140340024430200213420)])
    (CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead61 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
