/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part7

/-!
# The refutation of $739_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o412240030133300110313002440320024140200344220, 0, 1, 3, 1, [0o00000014236,
    0o10400263045, 0o20400060354, 0o20100050463], [0, 0, 1, 2, 3]⟩,
   ⟨6, 0o244210020144200310131003310320023440100121210, 0, 1, 4, 4, [0o10400563124,
    0o30400561324, 0o20100041263, 0o40500651324], [0, 1, 2, 3]⟩,
   ⟨6, 0o421420030313200240422001130310034240100222110, 0, 1, 4, 4, [0o40500631245,
    0o10400362145, 0o20100051462], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 14), (3, 1), (2, 0), (1, 17), (1, 3)])
    (imports :=
      [(6, 0o242430020441100330311002340410031130400411130),
       (6, 0o242420020441200330311002340430031130300221440),
       (5, 0o444100030434000330110003410400013130),
       (6, 0o324420040441200230443003330110031310300224140),
       (6, 0o141330010244200320443001330110043310300424140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
