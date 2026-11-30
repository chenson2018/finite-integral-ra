/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part1

/-!
# The refutation of $738_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211210020243400120434001330440024430400133330, 0, 1, 3, 2, [0o00400264305,
    0o10300546320], [0, 1]⟩,
   ⟨6, 0o211210020243400120434001330440024430100133310, 0, 1, 3, 2, [0o00400264305,
    0o10300546320], [0, 1]⟩,
   ⟨6, 0o321220040234400220344001440430023330300233440, 0, 1, 2, 4, [0o20200504612], [0]⟩,
   ⟨6, 0o442210030233400320334002440330024440400133430, 0, 1, 3, 2, [0o30100154362], [0]⟩,
   ⟨6, 0o121220010424300230344001240430023330300243440, 0, 1, 2, 4, [0o40300546213], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (1, 0), (1, 3), (1, 9), (1, 11)])
    (imports :=
      [(6, 0o433410030444100430242004320410033330100112110),
       (6, 0o231110020324400440434001230440013430400133330),
       (6, 0o231210020324400440443001230440023330300134340),
       (6, 0o244240020443200330233003320330024440400324430),
       (6, 0o111220010324400140443001230440023330300234340)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
