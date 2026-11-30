/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part13
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part19

/-!
# The refutation of $1803_{3013}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442140040114200410142002110420014440200422220, 0, 1, 4, 4, [0o00004253106,
    0o10004215306, 0o20300006350], [0, 1, 2]⟩,
   ⟨6, 0o414140040413100140314004130210013120200414120, 0, 1, 2, 4, [0o30002453106], [0]⟩,
   ⟨6, 0o441410040141300410312001430410041140400132140, 0, 1, 4, 2, [0o40105413260], [0]⟩,
   ⟨6, 0o443310040114400410144003110440034440200144420, 0, 1, 4, 2, [0o50002435016,
    0o60004350216, 0o20300006120], [0, 1, 2]⟩,
   ⟨6, 0o144210010442100440122004410240022220200112420, 0, 1, 4, 4, [0o70400062354,
    0o100503645021, 0o100503654021, 0o110503654021, 0o20100002160], [0, 1, 2, 3, 4, 4, 4, 4, 4]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 0), (0, 0), (2, 3), (2, 4), (2, 5), (2, 6), (1, 0), (2, 11), (2, 10)])
    (imports :=
      [(7, 0o141421010214210420414201140421044140240224220401121440),
       (7, 0o144121010421210440142404210443011440210222420401143140),
       (4, 0o224000020420000240400004240),
       (7, 0o143212010443140440114203410142023110240114420202422420),
       (7, 0o444121040114430410142404110322014430210242220401342140),
       (7, 0o113441010144410110444103440132044410240444320201112420),
       (7, 0o144141010441410440133304410424011340410443240201134120),
       (6, 0o442110040112200410144002110440012440100124410),
       (7, 0o144212010244140420114204410142024110420114440202422220),
       (7, 0o144212010444140440114204410142024110420114440202422220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
