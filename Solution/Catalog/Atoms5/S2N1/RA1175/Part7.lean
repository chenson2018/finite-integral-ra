/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part6

/-!
# The refutation of $1175_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o232130020243200420223002320310014240200424120, 0, 1, 2, 2, [0o00500625431,
    0o00501652340], [0, 1]⟩,
   ⟨6, 0o222230020432400230441002430310022340100431110, 0, 1, 1, 2, [0o10300006541,
    0o20100043265, 0o20000043256, 0o30404162350, 0o40204321650, 0o50400063250], [0, 1, 2, 3, 4, 5,
    5]⟩,
   ⟨7, 0o213412020142420110233404320242032420120134310402232230, 0, 1, 2, 2, [0o60607563420],
    [0]⟩,
   ⟨7, 0o134212010231340420234203420212021420120143110402322230, 0, 1, 2, 2, [0o60607264530],
    [0]⟩,
   ⟨7, 0o323431040243410220222304320242034220220432320401142230, 0, 1, 1, 2, [0o70200632714,
    0o50300067540], [0, 1]⟩,
   ⟨6, 0o234210020432100430222003420220022220400112230, 0, 1, 4, 2, [0o10300006321,
    0o70100345261, 0o100104513260, 0o70100254361, 0o100105412360], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o222230020342400240224002320410022230200433120, 0, 1, 2, 2, [0o70200035641,
    0o101500613542], [0, 1]⟩,
   ⟨6, 0o222230020344100240322002340310023240400412130, 0, 1, 1, 2, [0o110606120345,
    0o60502643015, 0o50400064250], [0, 1, 2, 2]⟩,
   ⟨6, 0o232240020423200430234002220430024430200323420, 0, 1, 2, 2, [0o120200034651,
    0o10300006542], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 2), (0, 0), (1, 0), (2, 5), (2, 4), (3, 0), (3, 1), (2, 7), (3, 5), (3, 8), (3, 4)])
    (imports :=
      [(7, 0o214242020132320110232303420231022420230342420202241420),
       (4, 0o222000020220000220200002220), (5, 0o432200030422000430220002220400022230),
       (7, 0o243424020243210320242104320321034340210222220303111140),
       (7, 0o432324030442210430342102340221042320210222220303111140),
       (5, 0o432100030421000430210002220300011140),
       (7, 0o434132030241220420314203340222011120340423240202222320),
       (6, 0o342320040234200320422002430220043220200222220),
       (7, 0o224341020234310220222403420232043220220342420301132240),
       (7, 0o221342020442320230143201310214042320420344130202223220),
       (6, 0o322320040314300240423002130420043230200244220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
