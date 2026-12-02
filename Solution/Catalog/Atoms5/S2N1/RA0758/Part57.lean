/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part53
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part56

/-!
# The refutation of $758_{1316}$, part 57
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 57. -/
def lemmas57 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443300030244000320440004330200043320, 0, 1, 2, 3, [0o01400052413, 0o11500504213,
    0o01400053412, 0o11500504312, 0o20200132504, 0o30400153240], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o343400040123000310410004230300034140, 0, 1, 2, 2, [0o41500521340, 0o50000002435,
    0o61100004253], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 57 are well formed and occur in no representation. -/
theorem dead57 : ∀ p ∈ lemmas57.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas23.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 3), (3, 4), (2, 4), (3, 5), (3, 13), (1, 0), (0, 1)])
    (imports :=
      [(6, 0o243240020114400310432004130430023430400332430),
       (6, 0o231440020342400440343001340320032340400334230),
       (6, 0o334240040244300420443003330210023320400344130),
       (6, 0o433420030334200440234004420340033440300223340),
       (6, 0o223120020314100240234004120340013440300213340),
       (5, 0o134200010314000440310003140100023110), (5, 0o412300030314000140310002140300043140)])
    (CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
