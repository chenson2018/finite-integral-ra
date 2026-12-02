/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part34
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35

/-!
# The refutation of $758_{1316}$, part 37
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 37. -/
def lemmas37 : List CycleCode.ChunkLemma :=
  [⟨7, 0o411344030224210120311401240214043120340321140303133340, 0, 1, 4, 2, [0o00000002657,
    0o10300017402, 0o21400475162, 0o30400071624, 0o41400475162, 0o20400475126, 0o50100021476,
    0o40400475126, 0o61300057264, 0o10100032674], [0, 1, 1, 1, 0, 2, 0, 1, 0, 2, 3, 4, 5, 6, 7, 6,
    8, 9]⟩,
   ⟨7, 0o123221010314310240143204110243023320430244330401124430, 0, 1, 2, 2, [0o70400173520],
    [0]⟩,
   ⟨7, 0o332113040323120440412202230221014120320112240404221230, 0, 1, 1, 4, [0o100100510276,
    0o111300057106, 0o120003520167, 0o130103521076, 0o140100510276, 0o150100362571,
    0o160400072561, 0o170000321067, 0o10100014672], [0, 0, 1, 2, 3, 4, 0, 4, 0, 5, 6, 7, 7, 8, 7,
    8]⟩,
   ⟨7, 0o133234010212340420412104130221022120340442240303311340, 0, 1, 2, 4, [0o70300147605],
    [0]⟩]

/-- The networks of the lemmas of part 37 are well formed and occur in no representation. -/
theorem dead37 : ∀ p ∈ lemmas37.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (5, 0), (2, 27), (9, 14), (2, 15), (6, 0), (7, 0), (9, 16), (1, 32), (5, 1),
       (3, 56), (3, 57), (1, 31), (8, 2), (7, 1), (0, 50)])
    (imports :=
      [(5, 0o331400040431000430410001430100031110), (5, 0o213400020431000130410004430300031140),
       (6, 0o321110040124100210243001220430013330400114430),
       (6, 0o443330030211300320341004140310041340100441110),
       (6, 0o321110040424100230243001220430013330400114430),
       (5, 0o313400040123000110310004240300034140), (5, 0o134200010314000440310003140100023110),
       (6, 0o234340020241200420123003310410041230300324140),
       (6, 0o123340010443100230214004320310044140400313130),
       (5, 0o412300030314000140310002140300043140),
       (7, 0o221221020321440240231301220341021440130231310301341440),
       (7, 0o222112020312440240323102140431012230140134410302311340),
       (6, 0o123340010443100230214004320310044140100313110),
       (7, 0o142213010222120320132102210443022430210112320404214130),
       (5, 0o324400040413000230410003130100034110),
       (6, 0o221210020321400240413001230410021130300134140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
