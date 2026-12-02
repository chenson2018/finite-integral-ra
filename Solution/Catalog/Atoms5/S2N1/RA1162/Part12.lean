/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part9

/-!
# The refutation of $1162_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨7, 0o311222040122310110322401240324022240230242220202133420, 0, 1, 2, 1, [0o00100430271,
    0o11002056417, 0o20104205671], [0, 0, 0, 0, 0, 0, 0, 1, 2]⟩,
   ⟨7, 0o242122020214330320422202130422013230220242220302422240, 0, 1, 1, 3, [0o30106534270],
    [0]⟩,
   ⟨7, 0o123322010232220220413204430122042110220224220302222240, 0, 1, 3, 3, [0o40201045726,
    0o00300417065], [0, 1]⟩,
   ⟨7, 0o314122040213220120342203140222014320220222220402222230, 0, 1, 1, 3, [0o50106542370],
    [0]⟩,
   ⟨7, 0o412312030412220130341202140222042320220121220302222240, 0, 1, 1, 4, [0o60100625470,
    0o70500721635, 0o100301267053], [0, 1, 2, 2]⟩,
   ⟨7, 0o224221020123220210312403240122024110220222220301232240, 0, 1, 3, 3, [0o110500736145],
    [0]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 7), (1, 24), (1, 35), (3, 24), (0, 33), (3, 25), (3, 10), (2, 39), (2, 37), (3, 26)])
    (imports :=
      [(6, 0o342220040432200330422002430220022220100222210),
       (7, 0o422223030124220210314202240122023110220223220104222210),
       (7, 0o241132020322420340122201210423012230220432220102224210),
       (7, 0o224122020124330210342203240222013320220242220102422210),
       (7, 0o342422040223220320211202220221034120120221210402221230),
       (7, 0o311422040231220120432201430222031420220222220102222210),
       (6, 0o341220040232200320422001430220022220100222210),
       (7, 0o124222010242330220242203320122022310240242220102422310),
       (7, 0o213322020442220130324204340122042210220223220102222210),
       (6, 0o123420010324200240222004220220033220100222210)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
