/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part19

/-!
# The refutation of $2690_{3013}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211100020434000140430001340200014320, 0, 1, 4, 4, [0o00300405231, 0o10300305214,
    0o20300145320, 0o30100002054, 0o40100002054], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o414300040234000120310004330200034120, 0, 1, 4, 4, [0o50300025413, 0o30100004052,
    0o60300125340], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 2), (2, 1), (1, 0), (0, 0), (2, 3), (2, 4)])
    (imports :=
      [(6, 0o111210010434200140244001320440024440300124430),
       (6, 0o444320040432100440243004320410032440100213110),
       (6, 0o143420010221100420244003220440041440300214430), (4, 0o341000030410000440100001110),
       (4, 0o341000030410000440300001130), (6, 0o143240010113200410244003120440023440300424430),
       (6, 0o343420030221100420244003220440041440300214430)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
