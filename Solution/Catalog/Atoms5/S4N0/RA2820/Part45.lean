/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44

/-!
# The refutation of $2820_{3013}$, part 45
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 45. -/
def lemmas45 : List CycleCode.ChunkLemma :=
  [⟨6, 0o132120010233100320442002340210013420400212140, 0, 1, 4, 4, [0o00606125043,
    0o10400061234], [0, 1, 1]⟩,
   ⟨6, 0o134220010434300340134004310430024340200234320, 0, 1, 4, 4, [0o20400563120,
    0o30100030562, 0o41200451620, 0o50300026514, 0o60305216430, 0o70404065123], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 45 are well formed and occur in no representation. -/
theorem dead45 : ∀ p ∈ lemmas45.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 0), (4, 2), (2, 20), (1, 0), (5, 0), (0, 0), (3, 11), (6, 1)])
    (imports :=
      [(7, 0o413413040214340120213403120213044120120133110203443220),
       (5, 0o413200040243000120430003440200023320),
       (6, 0o132420010242400320314002430420042140300244230),
       (5, 0o432100040243000320340002430200013420),
       (6, 0o143220010314300430443003140340024430200233420),
       (5, 0o244300020442000440210004420400032140),
       (7, 0o421132040423130240443201240444013440430313440402324340),
       (7, 0o341434030422340440344201230243042420430334440104423310)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
