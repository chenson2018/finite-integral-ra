/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1618
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1728
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1823

/-!
# The refutation of $1891_{3013}$, part 1824
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1824. -/
def lemmas1824 : List CycleCode.ChunkLemma :=
  [⟨7, 0o413443040441330140333403430141041310230433420103341310, 0, 1, 2, 4, [0o00135042176,
    0o10525734061, 0o20146103275, 0o30552731064], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1824 are well formed and occur in no representation. -/
theorem dead1824 : ∀ p ∈ lemmas1824.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1618.map (fun l => (l.n, l.code)),
       lemmas1712.map (fun l => (l.n, l.code)),
       lemmas1728.map (fun l => (l.n, l.code)),
       lemmas1823.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 10), (1, 25), (0, 31), (3, 0)])
    (imports :=
      [(8, 0o413143340341334130431233440334111330214431320443324140134314410),
       (8, 0o121334210144343210112241410313434130413332140314423130423443140),
       (8, 0o134331410433424340142434310132333410124342310211242220144334110),
       (8, 0o114334410212343120342214130413332440143332110344423430143133410)])
    (CycleCode.dead_cons dead1618 <|
      CycleCode.dead_cons dead1712 <|
      CycleCode.dead_cons dead1728 <|
      CycleCode.dead_cons dead1823 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
