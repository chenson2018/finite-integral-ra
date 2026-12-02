/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part11

/-!
# The refutation of $739_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨6, 0o331130040241200420443001330410011330400424130, 0, 1, 1, 3, [0o00100435062,
    0o10500652304, 0o20500652304, 0o30500653204, 0o40000405326, 0o50500652304, 0o60500653204], [0,
    1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o444220030113300310432003130130024410200242420, 0, 1, 3, 1, [0o70200204635], [0]⟩,
   ⟨6, 0o412330030133300110313002440320044140200444220, 0, 1, 3, 1, [0o40000014236,
    0o00200203654, 0o100200043652], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (1, 55), (2, 7), (2, 6), (0, 14), (2, 5), (2, 4), (4, 1), (3, 0)])
    (imports :=
      [(6, 0o242240020434400330311002440110023110400331130),
       (6, 0o243120020133300310313004440320014140200244220),
       (6, 0o131110010133300410313001440320014140200144220),
       (6, 0o213110020313300140432004130130014410200142420),
       (6, 0o242430020441100330311002340410031130400411130),
       (6, 0o133110010133300410313004440320014140200144220),
       (6, 0o233110020313300440432004130130014410200142420),
       (6, 0o313330040432200130113004410220042120300424240),
       (6, 0o443420030113300310313004140320034140200244220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
