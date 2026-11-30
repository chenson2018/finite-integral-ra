/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part10

/-!
# The refutation of $1854_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224400020344000230440004440400044440, 0, 1, 2, 4, [0o00000032415, 0o10500534210,
    0o20000043215, 0o30500532410, 0o40500534210, 0o50500534210, 0o60500532410, 0o70500534210,
    0o100500534210, 0o30500523410, 0o40500524310, 0o50500524310, 0o110000010325, 0o60500523410,
    0o70500524310, 0o100500524310, 0o120000431205, 0o110300015324, 0o130100321450], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 12, 13, 14, 15, 16, 17, 18]⟩,
   ⟨5, 0o444200040444000440440004440200024420, 0, 1, 2, 3, [0o140000341025, 0o110200034510,
    0o140000241035, 0o110200024510, 0o150200410532, 0o160300415032], [0, 1, 2, 3, 4, 5, 1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (5, 0), (0, 0), (0, 1), (0, 2), (3, 0), (1, 2), (3, 1), (2, 0), (5, 1),
       (4, 0), (5, 5), (1, 5), (1, 12)])
    (imports :=
      [(6, 0o444420040324100430241004220410044440400211140),
       (6, 0o121420010234400220244001320440044440400244440),
       (6, 0o444420040224400420341004230410044440400241140),
       (6, 0o211420020324400130244001220440044440400244440),
       (6, 0o221420020234400220244001320440044440400244440),
       (6, 0o241420020234400420244001320440044440400244440),
       (6, 0o411420040324400130244001220440044440400244440),
       (6, 0o421420040234400220244001320440044440400244440),
       (6, 0o441420040234400420244001320440044440400244440),
       (5, 0o444400040442000440320004430200042220),
       (6, 0o242410020434400440444002340440044440200144420),
       (6, 0o342440030424400440444002240440044440200444420),
       (6, 0o444440040424300440243004220420044440100433210),
       (6, 0o421440040234400220244001320440044440400444440),
       (6, 0o432440040324400330244002220440044440400444440)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
