/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part28
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part30
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part31
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part33
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part34
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part35

/-!
# The refutation of $1267_{1316}$, part 36
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 36. -/
def lemmas36 : List CycleCode.ChunkLemma :=
  [⟨6, 0o423220030224200220322004240120023210400222230, 0, 1, 4, 2, [0o00505630241,
    0o10400563041, 0o20000053406, 0o30100125360, 0o40300006531, 0o50000453206, 0o60500615302,
    0o70100345162, 0o100300126450, 0o110100054163, 0o120004205316], [0, 1, 2, 3, 4, 5, 6, 7, 2, 8,
    9, 10]⟩,
   ⟨6, 0o222420020421300230232002220130031410200242420, 0, 1, 2, 2, [0o130400064250,
    0o140103420165, 0o10000013526], [0, 1, 2]⟩,
   ⟨6, 0o322240040223400220231002220230024420200331420, 0, 1, 2, 2, [0o40300006521,
    0o140205431602], [0, 1]⟩,
   ⟨6, 0o322220040234200220322002440220023220400222230, 0, 1, 4, 2, [0o40300006521,
    0o40300006531, 0o150606540123, 0o160400065124, 0o170100405261, 0o110200210645, 0o200500601354,
    0o210102405361], [0, 1, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 36 are well formed and occur in no representation. -/
theorem dead36 : ∀ p ∈ lemmas36.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (6, 1), (5, 1), (6, 0), (0, 0), (1, 2), (6, 3), (4, 1), (2, 1), (6, 2), (8, 1),
       (7, 0), (8, 2), (3, 22), (5, 0), (2, 6), (6, 8), (8, 3)])
    (imports :=
      [(7, 0o322342040231420220232202420223041420210332220402224130),
       (6, 0o222420020431200230222002420230031220400222430),
       (5, 0o242300020223000320210002220400044130),
       (6, 0o122240010441200230232002320320021440300322240), (4, 0o222000020220000220200002220),
       (6, 0o322220040232300220322002440230022220400242430),
       (6, 0o242340020224100320223002220230043220200314420),
       (6, 0o222330020341200240223002320210041220400424130),
       (6, 0o123240010324200240223004220320023240200324220),
       (6, 0o223420020423200230422004230220034220400222230),
       (7, 0o223243020244130220223404320223023220230314220204434420),
       (5, 0o114200010223000120230003220200024420),
       (7, 0o322342040231420220311202440222041120230331220402222430),
       (7, 0o443242030322220340243204220322022340220324220402222230),
       (5, 0o224100020223000220230003220400014430),
       (6, 0o243140020224300320232004220320013440200342220),
       (6, 0o324240040322200240223003220220022220300324240),
       (7, 0o422432030242340220224302320232032220320443440202342220)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
