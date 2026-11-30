/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part8
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part15

/-!
# The refutation of $1803_{3013}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨7, 0o234141020114240310143204110424014440410423240201424120, 0, 1, 2, 2, [0o00000426037,
    0o10400673520, 0o20100004170, 0o30200001752, 0o30200001732, 0o40200635720, 0o50005340217,
    0o61100006174, 0o71200006714], [0, 1, 2, 3, 4, 3, 5, 6, 2, 7, 8]⟩,
   ⟨7, 0o443211040142420410344303430132022410230144320101232310, 0, 1, 4, 4, [0o100300367120,
    0o110500761405, 0o30100005271], [0, 1, 2]⟩,
   ⟨7, 0o144411010434110440113404310124044110240113220101144410, 0, 1, 4, 4, [0o10500710632,
    0o110100042675, 0o110500760412, 0o41500706523, 0o110500750412], [0, 1, 2, 0, 3, 2, 0, 4, 2]⟩,
   ⟨7, 0o411421040341120130144101410441041440130214410401211340, 0, 1, 4, 2, [0o120102653471],
    [0]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (3, 0), (1, 0), (0, 0), (2, 0), (4, 5), (1, 3), (1, 4), (3, 1), (5, 1), (4, 6)])
    (imports :=
      [(6, 0o432110040114200310142002110420014440100122210),
       (6, 0o442110040112200410144002110440012440100124410), (4, 0o322000030220000220200002220),
       (4, 0o224000020420000240400004240), (6, 0o422110040114400210144002110420014440100144210),
       (7, 0o114421010144210110243104420122044410440223240201112420),
       (4, 0o432000040320000330200002220), (4, 0o442000040320000430200002220),
       (6, 0o313120030412100140414003140210012120300214130),
       (6, 0o441410040141400410414001440310041130200144120),
       (7, 0o414441040411220140432104140124041310240422220201214420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
