/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part7
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part18
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part25

/-!
# The refutation of $758_{1316}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨5, 0o313400040123000110310004240300034140, 0, 1, 1, 1, [0o00400253140, 0o10000231045,
    0o20100013452, 0o30100401352, 0o40400251340, 0o50000231045, 0o61200413520, 0o70400153402,
    0o100400153402, 0o110500513402, 0o120100231054, 0o130100013452, 0o141200143520,
    0o151400154302, 0o160400251340, 0o170400053402, 0o200000324105, 0o211400154302,
    0o221100341250, 0o230000321405, 0o171400054302, 0o241100014352, 0o141100341250,
    0o251400154302, 0o261100431250, 0o271100431250], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 2), (9, 4), (0, 31), (5, 3), (8, 3), (10, 0), (1, 13), (1, 34), (1, 41), (2, 35),
       (8, 4), (0, 35), (2, 36), (6, 9), (8, 5), (7, 0), (3, 9), (1, 33), (4, 0), (3, 12),
       (0, 36), (1, 42), (4, 1), (2, 37)])
    (imports :=
      [(6, 0o113110010411100130243004120430011330400114430),
       (6, 0o131110010234300420341001440310013340300141140),
       (6, 0o443110030241400320431004330410011430100131110),
       (6, 0o433110030441100430214004320410011130100113110),
       (6, 0o131110010134100410243001420430013330400114430),
       (6, 0o131110010234400420341001440310013340400131130),
       (6, 0o441130030213400320214001120310014140100433110),
       (6, 0o124340010221400220431003230410041430100331110),
       (6, 0o124340010241400220431003330410041430100331110),
       (6, 0o141140010243400320431001330410014430100331110),
       (6, 0o131310010233400420314001440130044110400133430),
       (6, 0o443110030241400320431004330410011430400131130),
       (6, 0o321340040411300230314001140310041140100343110),
       (6, 0o132430010241300420431002330410031430100441110),
       (6, 0o331110040134100410243001420430013330400114430),
       (5, 0o331400040431000430410001430100031110),
       (6, 0o142320010131400310341002440310041340100231110),
       (6, 0o132430010221400420431002230410031430100431110),
       (6, 0o321240040414300230314001140310023140100343110),
       (6, 0o124330010311400240431003130410041430100431110),
       (6, 0o343110040321300340431004230410011430400141130),
       (6, 0o132430010241400420431002330410031430100431110),
       (6, 0o441430030213400320314001140310034140100433110),
       (6, 0o441330030213400320314001140310044140100433110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
