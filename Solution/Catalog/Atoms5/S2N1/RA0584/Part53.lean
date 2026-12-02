/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part52

/-!
# The refutation of $584_{1316}$, part 53
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 53. -/
def lemmas53 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322110040114200210124002110420013230100123210, 0, 1, 4, 3, [0o00004210356,
    0o11606541230, 0o20606524130, 0o30001324056, 0o40004315026], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 53 are well formed and occur in no representation. -/
theorem dead53 : ∀ p ∈ lemmas53.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 3), (1, 3), (1, 1), (1, 2)])
    (imports :=
      [(7, 0o142141010421210330121402210314011240210321120201133120),
       (7, 0o314114040412210130311203140421012130120121210303121240),
       (7, 0o311313040231210120141201410412041330210121120404122130),
       (7, 0o233114020114240410122404110244013220140122310203333320),
       (7, 0o144214010224140320113403210124023110240114220403333330)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
