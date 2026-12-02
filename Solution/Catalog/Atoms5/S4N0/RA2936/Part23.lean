/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part22

/-!
# The refutation of $2936_{3013}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334200030342000330420004440100022210, 0, 1, 2, 3, [0o00500543210, 0o00500542310,
    0o00500532410, 0o10100043251], [0, 1, 2, 3]⟩,
   ⟨5, 0o334400030344000330440004440400044440, 0, 1, 3, 4, [0o20300045312, 0o20300045213,
    0o20300035214, 0o10100043250], [0, 1, 2, 3]⟩,
   ⟨5, 0o334300030343000330430004440400033340, 0, 1, 1, 4, [0o30100413250, 0o40000432015], [0,
    1]⟩,
   ⟨5, 0o444100040334000430340004330100014410, 0, 1, 4, 4, [0o50500513204, 0o60400052134,
    0o70500532041, 0o50500512304, 0o60400053124, 0o70500523041, 0o100100032154, 0o10100032154,
    0o110100032154], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨5, 0o334200030342000330420004440300022230, 0, 1, 2, 3, [0o120000143205, 0o120000142305,
    0o120000132405, 0o10100043251], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 0), (2, 1), (2, 2), (2, 3), (2, 12), (2, 13), (0, 20), (1, 1), (2, 14),
       (2, 17)])
    (imports :=
      [(6, 0o441320040334200430342001330420034440100222210),
       (5, 0o334400030344000330440004440300044430),
       (6, 0o434440040434300340441004340430044440400431340),
       (6, 0o433330040444400340333003430330034330100343310),
       (6, 0o333440030334400330344003330410044440400444140),
       (6, 0o441410040331400430344001330440041440100144410),
       (6, 0o441410040144300410334001430340044330400134440),
       (6, 0o414440040344300130443004440110044410400433140),
       (5, 0o334400030344000330440004440100044410),
       (6, 0o441410040334400430344001330440044440400144440),
       (6, 0o444330040332400430324004330210032220200344120)])
    (CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
