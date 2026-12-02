/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part29
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part41
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43

/-!
# The refutation of $758_{1316}$, part 44
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 44. -/
def lemmas44 : List CycleCode.ChunkLemma :=
  [⟨7, 0o241233020133210310133401410241024420130424310404131430, 0, 1, 2, 2, [0o01503726450,
    0o11400076043, 0o20406172430], [0, 1, 2]⟩,
   ⟨7, 0o341412040321340340232101220314031440130142110402313430, 0, 1, 2, 2, [0o31400074502,
    0o40502753146], [0, 0, 1]⟩,
   ⟨7, 0o114332010123430110231303220143044410120431310402444230, 0, 1, 3, 2, [0o50100056273,
    0o60000025367, 0o71400071504, 0o30100016273, 0o100200231765], [0, 1, 0, 1, 2, 2, 3, 4]⟩,
   ⟨7, 0o213331020333120140213404420234044120220414420301233240, 0, 1, 4, 2, [0o110005012437,
    0o120300047610, 0o130304037162], [0, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 44 are well formed and occur in no representation. -/
theorem dead44 : ∀ p ∈ lemmas44.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 3), (8, 0), (1, 6), (2, 1), (7, 6), (6, 0), (0, 17), (2, 0), (7, 4), (7, 3), (3, 0),
       (4, 6)])
    (imports :=
      [(7, 0o321131040211320220233401120324011440130444210101233410),
       (5, 0o321400040431000230410001430100031110),
       (7, 0o312413040214340120223202120423033230140144210104324310),
       (5, 0o412300030314000140310002140300043140),
       (7, 0o314143040232340120233403420121012410210344220304331140),
       (5, 0o134200010314000440310003140100023110),
       (6, 0o244230020414300330214003120310023140300443140),
       (5, 0o213400020431000130410004430300031140),
       (7, 0o243324020113440310443204130243044320430234330103324410),
       (7, 0o213334020423340130244204220121044310210443220303321140),
       (5, 0o313400040123000110310004240300034140),
       (7, 0o423311030344120240134204310223043420420113230301224240)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
