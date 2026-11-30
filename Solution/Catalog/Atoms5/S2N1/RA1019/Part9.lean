/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part7

/-!
# The refutation of $1019_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨7, 0o231122020311220440223101120231011220140224410202211320, 0, 1, 1, 1, [0o00301047265,
    0o10401673054, 0o20500752631, 0o10401573064, 0o30201023765, 0o40500732456, 0o20500762531,
    0o40500732465, 0o50607043265], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨7, 0o121121010122340210312301240213012120140242110101344310, 0, 1, 1, 4, [0o60300007150,
    0o60200006750, 0o70405472316, 0o100607261435, 0o111607246153, 0o110607216435], [0, 0, 1, 0, 2,
    3, 4, 5]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 2), (1, 3), (1, 8), (3, 1), (2, 3), (2, 4), (0, 0), (2, 6), (3, 2), (3, 3)])
    (imports :=
      [(7, 0o241122020113220310224401120211014220110223110202231120),
       (7, 0o214224020312230140211203120112022110210221120303422140),
       (7, 0o123212010123210210121204210121024210120121210302121240),
       (7, 0o214122020311220140221103120211011220440221130202211320),
       (7, 0o113122010222430120221104220211012220440231130202411320),
       (7, 0o122233010113220210224402120211024220110423110204231120),
       (4, 0o411000030410000130400001130),
       (7, 0o122231010113220210224402120211024220110423110201231120),
       (7, 0o234122020111220410221103120214011220310221140202213120),
       (7, 0o243322020111220310221404120211041220310221140202231120)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
