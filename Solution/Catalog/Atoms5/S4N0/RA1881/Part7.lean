/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1881.Base
public import Solution.Catalog.Atoms5.S4N0.RA1881.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1881.Part6

/-!
# The refutation of $1881_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1881

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o422000040410000240300002130, 0, 1, 4, 4, [0o00200032410, 0o10100002043, 0o20100012043,
    0o30200002413, 0o40100001342], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 2), (1, 1), (1, 3)])
    (imports :=
      [(5, 0o412200040241000120440002440300021430), (4, 0o124000010420000240200004220),
       (5, 0o434200040124000310420004240400024240), (5, 0o143200010344000430410003440200024120),
       (5, 0o324100030244000220440004440300014430)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1881
