/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1767
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1884
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1885
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1889

/-!
# The refutation of $1891_{3013}$, part 1890
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1890. -/
def lemmas1890 : List CycleCode.ChunkLemma :=
  [⟨6, 0o414140040314300130444004140330014430100434310, 0, 1, 4, 2, [0o00101205463,
    0o11100413562, 0o20003045126, 0o30005201436], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1890 are well formed and occur in no representation. -/
theorem dead1890 : ∀ p ∈ lemmas1890.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1767.map (fun l => (l.n, l.code)),
       lemmas1884.map (fun l => (l.n, l.code)),
       lemmas1885.map (fun l => (l.n, l.code)),
       lemmas1889.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (0, 22), (2, 1), (1, 5)])
    (imports :=
      [(7, 0o311424030341140130434401440421041340430214240104441310),
       (7, 0o413334040343310130312403430113033110430332140104143310),
       (7, 0o431441040341340330441101440143041410320431430301413230),
       (7, 0o441413040331430430134401310442041340340144430103342410)])
    (CycleCode.dead_cons dead1767 <|
      CycleCode.dead_cons dead1884 <|
      CycleCode.dead_cons dead1885 <|
      CycleCode.dead_cons dead1889 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
