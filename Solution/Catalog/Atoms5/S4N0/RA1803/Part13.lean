/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part9
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part12

/-!
# The refutation of $1803_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442110040112200410144002110440012440100124410, 0, 1, 2, 4, [0o00200532610,
    0o10004302516, 0o00300036451, 0o20001453206, 0o30000352416, 0o40101452360], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o313120030412100140414003140210012120300214130, 0, 1, 3, 4, [0o50405063142,
    0o60205013642, 0o70401063542], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 11), (2, 1), (3, 0), (2, 0), (3, 5), (3, 7), (3, 6)])
    (imports :=
      [(6, 0o422110040114400210144002110420014440100144210),
       (7, 0o121421010414410240411201140241044120130241410401121340),
       (7, 0o214414020411220140421204140142041210420121440204222220),
       (7, 0o414212040411420140241404120142021410220141420402242240),
       (7, 0o214441020411420140242104120124041410240442220201214420),
       (7, 0o221133020343110230442201440144013410220312420103124210),
       (7, 0o211333020343110130142201410444033440220312420103124210),
       (7, 0o341122030342110430334401430144012310330214430102144310)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
