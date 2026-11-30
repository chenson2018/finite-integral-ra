/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part3

/-!
# The refutation of $1803_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o322200030222000220210002220400022140, 0, 1, 1, 4, [0o00300425013, 0o10100041350], [0,
    1]⟩,
   ⟨5, 0o322400030224000220210002220400044140, 0, 1, 1, 4, [0o10000041305, 0o20300425031], [0,
    1]⟩,
   ⟨5, 0o233200020224000320320003230100024210, 0, 1, 3, 4, [0o30100041253], [0]⟩,
   ⟨5, 0o342300030423000440410002240200033120, 0, 1, 2, 4, [0o40300005421, 0o40300005321], [0, 1,
    0]⟩,
   ⟨5, 0o233200020234000320320003330100024210, 0, 1, 4, 4, [0o10100040253], [0]⟩,
   ⟨5, 0o433200040144000310330003430200024320, 0, 1, 4, 2, [0o10000040135, 0o40300005130], [0, 1,
    1]⟩,
   ⟨5, 0o342400030324000430210002220400044140, 0, 1, 1, 4, [0o10000041305, 0o50400450231], [0,
    1]⟩,
   ⟨5, 0o222300020442000240310002430200032120, 0, 1, 4, 4, [0o10100041053, 0o40100003051], [0, 1,
    1]⟩,
   ⟨5, 0o432100040423000340230002220300013330, 0, 1, 4, 4, [0o40100004153, 0o60100042153], [0,
    1]⟩,
   ⟨5, 0o422200040224000220320002230100024210, 0, 1, 3, 4, [0o40100004153, 0o70300035241], [0,
    1]⟩,
   ⟨5, 0o423200040234000220320003330100024210, 0, 1, 4, 4, [0o41100003154, 0o100100040253], [0,
    1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 2), (2, 1), (2, 2), (1, 0), (2, 3), (0, 3), (2, 4), (0, 4)])
    (imports :=
      [(6, 0o222230020112200210142002110420022440200322220),
       (5, 0o234200020244000320420004440100024210),
       (6, 0o244320020112200410144004110440032440200224420),
       (6, 0o212340020333200130342002330320033430100422210), (4, 0o224000020420000240400004240),
       (6, 0o444320040114400410144004110320034430200244220),
       (5, 0o324400030244000220420004440100044210),
       (6, 0o432210040124200310324002230230024220200124320),
       (5, 0o224400020244000220420004440100044210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
