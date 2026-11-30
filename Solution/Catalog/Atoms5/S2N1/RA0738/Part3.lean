/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part2

/-!
# The refutation of $738_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o344440040443300330233003320330034440200344420, 0, 1, 1, 2, [0o00000451026,
    0o10500610452, 0o20500615042, 0o30000451026, 0o40000541026, 0o00000451036, 0o10500610453,
    0o20500615043, 0o30000451036, 0o40000541036], [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
   ⟨6, 0o211110020243400120434001330440014430100133310, 0, 1, 3, 2, [0o50400462135,
    0o10100543260, 0o20300546320], [0, 1, 2]⟩,
   ⟨6, 0o221110020324400240434001230440013430100133310, 0, 1, 3, 2, [0o10200542630,
    0o40400364205], [0, 1]⟩,
   ⟨6, 0o221210020324400240434001230440023430100133310, 0, 1, 3, 2, [0o10200542630], [0]⟩,
   ⟨6, 0o424120030324100240431003230410013430100211110, 0, 1, 4, 4, [0o60100542361], [0]⟩,
   ⟨6, 0o121420010423400230344001240340034340100233310, 0, 1, 3, 2, [0o70300546203,
    0o100000543206], [0, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (2, 0), (1, 0), (0, 4), (0, 5), (0, 0), (2, 3), (1, 11), (2, 4)])
    (imports :=
      [(6, 0o433410030444100430242004320410033330100112110),
       (6, 0o211210020243400120434001330440024430400133330),
       (6, 0o231110020324400440434001230440013430400133330),
       (6, 0o433420030444100430242004320410033330100212110),
       (6, 0o344420040334200340242003420410033330100222110),
       (6, 0o343220040324100340431004230410023430100211110),
       (6, 0o442210030233400320334002440330024440400133430),
       (6, 0o111220010324400140443001230440023330300234340),
       (6, 0o121220010424300230344001240430023330300243440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
