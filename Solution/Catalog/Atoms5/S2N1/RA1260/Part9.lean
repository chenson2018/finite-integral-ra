/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1260.Base
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part8

/-!
# The refutation of $1260_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1260

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220200002220, 0, 1, 2, 3, [0o00000032014, 0o10100023041, 0o10100032041,
    0o20100003241], [0, 1, 2, 3]⟩,
   ⟨4, 0o232000020320000440400002230, 0, 1, 4, 2, [0o30200032401, 0o40400040312], [0, 1]⟩,
   ⟨7, 0o243242020244320320322204340422023230220342220402222230, 0, 1, 1, 2, [0o50000042017,
    0o60200620731, 0o70300627013, 0o100200540731, 0o110000254017], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    2, 3, 3, 4, 4]⟩,
   ⟨6, 0o222240020443200230231002320210024420300321140, 0, 1, 2, 2, [0o50000052316,
    0o120500652014, 0o130200014650, 0o140000514326], [0, 1, 2, 3, 2]⟩,
   ⟨6, 0o332420040432200430224002420320032240200223220, 0, 1, 4, 2, [0o120300016243,
    0o150100543062, 0o160000254106], [0, 1, 2]⟩,
   ⟨6, 0o432420030322400440322002240320032240200232220, 0, 1, 4, 2, [0o120300016234,
    0o160000253106], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 25), (6, 5), (6, 6), (6, 8), (2, 23), (3, 19), (5, 29), (6, 3), (1, 9), (4, 9), (6, 4),
       (5, 2), (0, 2), (6, 1), (4, 24)])
    (imports :=
      [(5, 0o222200020222000220220002220400022230), (5, 0o222200020232000220220002420300022240),
       (5, 0o222200020232000220320002440300022240), (5, 0o212300020123000110320002240300044240),
       (5, 0o322200040232000220320002440400022230), (5, 0o222300020223000220310002240200044120),
       (6, 0o221340020233200220123001410320044240200324220),
       (6, 0o242430020322300340123002210320032240200444220),
       (6, 0o221430020233200220123001410320034240200424220),
       (6, 0o322240040223400220223002220310024240200334120),
       (6, 0o242230020242200320123002310420022230400424230),
       (5, 0o422300030422000230420002230400042230),
       (6, 0o222230020442200230442002330210022320400422130),
       (6, 0o332220040422300430422002230420022230200242220),
       (6, 0o243220020342200340222004320220022220400222230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1260
