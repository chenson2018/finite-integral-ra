/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part51
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part53

/-!
# The refutation of $758_{1316}$, part 54
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 54. -/
def lemmas54 : List CycleCode.ChunkLemma :=
  [⟨5, 0o133400010443000430110004310400034130, 0, 1, 2, 1, [0o00000302145, 0o10400052304,
    0o20500540231, 0o31000023145, 0o40500510243, 0o50000420135, 0o60000024135, 0o71300005231], [0,
    1, 2, 3, 4, 5, 6, 7, 7, 7]⟩]

/-- The networks of the lemmas of part 54 are well formed and occur in no representation. -/
theorem dead54 : ∀ p ∈ lemmas54.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 7), (4, 1), (2, 20), (1, 62), (0, 28), (6, 8), (3, 20), (4, 0)])
    (imports :=
      [(6, 0o344110040133200310143003410410014330100124110),
       (5, 0o412300030314000140310002140300043140),
       (6, 0o324210040431300230143003410310021340400144130),
       (6, 0o134420010413400430314003140310034140100233110),
       (6, 0o124340010414300230134003110430043430100343410),
       (6, 0o343110040113400310342004140310014340100132110),
       (6, 0o133420010413400430314004140310034140100233110),
       (5, 0o213400020431000130410004430300031140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
