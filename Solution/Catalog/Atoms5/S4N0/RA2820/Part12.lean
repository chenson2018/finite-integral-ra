/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part11

/-!
# The refutation of $2820_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨6, 0o324420030322300230442004240310042430300232130, 0, 1, 1, 4, [0o01500602143,
    0o11000415326, 0o01500602145, 0o20400561234, 0o30500652431, 0o40200501643, 0o50500641032,
    0o60400264513, 0o40200301645, 0o71200053621, 0o21400265314, 0o50500641052, 0o21400263514,
    0o100300026153], [0, 0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11, 9, 12, 13, 13]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 7), (6, 0), (3, 3), (5, 5), (0, 9), (5, 3), (5, 4), (2, 1), (4, 0)])
    (imports :=
      [(6, 0o134120010122300310234004220340012330200234420),
       (6, 0o322320030442400240342002430420032440300242230),
       (6, 0o444230040424100440342004230420024440300312230),
       (6, 0o241240020432400440243001320320022430400443240),
       (6, 0o243320020313200430424003140120033210300224230),
       (6, 0o341240030233200420343001330210023420400423140),
       (6, 0o424340040424200240323004230420034240400423240),
       (5, 0o324400030244000220440004440200044420), (5, 0o434400040444000340440004440200044420)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
