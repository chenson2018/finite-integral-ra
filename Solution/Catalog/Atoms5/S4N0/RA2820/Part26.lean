/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25

/-!
# The refutation of $2820_{3013}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324100030243000220430004440200013320, 0, 1, 4, 4, [0o00100240351, 0o10100340251], [0,
    1]⟩,
   ⟨5, 0o324300030342000230420004440400032240, 0, 1, 4, 3, [0o20500520341, 0o31000203145,
    0o41200004513, 0o51500543201, 0o60300045321, 0o41200043512, 0o70200201543, 0o41200023514,
    0o101100042351], [0, 1, 2, 3, 4, 5, 6, 2, 7, 8]⟩,
   ⟨5, 0o413200040243000120430003440200023320, 0, 1, 4, 4, [0o111500503421, 0o121300305412], [0,
    1]⟩,
   ⟨5, 0o443200040243000420430003440200023320, 0, 1, 4, 4, [0o131300345012, 0o140400450312,
    0o150300045132], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 1), (6, 2), (3, 3), (6, 3), (0, 0), (4, 4), (5, 2), (5, 7), (0, 1), (6, 7), (5, 14),
       (6, 8), (2, 4), (1, 0)])
    (imports :=
      [(6, 0o232240020132400310342002330240022420400442440),
       (6, 0o332240030123400310342002230240023420400442440),
       (6, 0o141130010232400420234001320340012330400344440),
       (6, 0o324310030342400230421004440420032240300141230),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o141420010232400420234001320340042330400244440),
       (6, 0o342240030232400420413002340340022130400443440),
       (6, 0o244230020443200440344004430110023410300324130),
       (5, 0o324400030244000220440004440200044420),
       (6, 0o431340040232300320434001340120032310400434240),
       (6, 0o234430020433200340443004340210043420400323140),
       (6, 0o432430040132400310443002340320042430400343240),
       (6, 0o424340040424200240323004230420034240400423240),
       (5, 0o434400040444000340440004440200044420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
