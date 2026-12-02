/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part19
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part31
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33

/-!
# The refutation of $758_{1316}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨7, 0o413324030111210110412104130321041140430222230403111430, 0, 1, 2, 3, [0o00000005627,
    0o11400471620, 0o20300407562, 0o31100060472, 0o41100006572], [0, 0, 1, 2, 3, 4, 3]⟩,
   ⟨7, 0o234442020141110410334403340241031420130313310102131410, 0, 1, 2, 2, [0o51200065734,
    0o60301307245, 0o71400672045, 0o101500742530, 0o110504720315, 0o01300067245, 0o20300507142],
    [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o142213010222120320132102210443022430210112320404214130, 0, 1, 2, 3, [0o120103460572,
    0o130302537064], [0, 1]⟩,
   ⟨7, 0o423324030314110240214104120243043120230213320103114410, 0, 1, 2, 3, [0o140000132657,
    0o51200064752, 0o00000005637, 0o40300017563], [0, 1, 2, 2, 3]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(11, 0), (1, 53), (10, 1), (7, 0), (6, 1), (6, 0), (5, 3), (4, 4), (3, 2), (8, 3), (9, 2),
       (2, 58), (0, 30)])
    (imports :=
      [(5, 0o134200010314000440310003140100023110),
       (6, 0o321110040441200230243001320430011330400124430),
       (6, 0o141110010213400320214001120310014140300133140),
       (5, 0o313400040123000110310004240300034140), (5, 0o412300030314000140310002140300043140),
       (5, 0o213400020431000130410004430300031140),
       (7, 0o312131040142430110243102320213012320410434130101414110),
       (6, 0o332420040221400420431002230410031430100231110),
       (6, 0o223420020414300230124004110310033240100243110),
       (7, 0o234341020223230420321103240111044210430321130101411410),
       (7, 0o123234010312230240311204140221022120120421210303421240),
       (7, 0o234124020212120420332103140213012420410212130403214130),
       (6, 0o322140040241300220431002330410011430300341140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
