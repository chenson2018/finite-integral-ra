/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part11

/-!
# The refutation of $399_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨6, 0o112420010314200140212002120110033110200222120, 0, 1, 1, 2, [0o00606310524], [0]⟩,
   ⟨6, 0o122410010321400240411002230410031130300131140, 0, 1, 2, 3, [0o10606523410], [0]⟩,
   ⟨6, 0o132140010213400420231002120210014420100331110, 0, 1, 4, 4, [0o20606042315,
    0o30400165243], [0, 1]⟩,
   ⟨6, 0o232410020211400420211002120410031130300131140, 0, 1, 2, 3, [0o40606532401], [0]⟩,
   ⟨6, 0o241120020121400310144001210410011330300233140, 0, 1, 2, 3, [0o50100543261,
    0o21501642305], [0, 1]⟩,
   ⟨6, 0o214310020413200130112003110210044120200122120, 0, 1, 1, 1, [0o60606542013,
    0o70005314206], [0, 1]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 3), (2, 6), (2, 5), (2, 7), (1, 8), (2, 8), (0, 14)])
    (imports :=
      [(7, 0o221242020121240210231301220212021420210321120102342110),
       (7, 0o111332010221410120324101240411041230140433110302111340),
       (7, 0o324442040311130240123103110222031220340314240102412310),
       (7, 0o143131010312440340331104140213012420120431110201314220),
       (7, 0o111323010322140140221101220114042210410211130404313130),
       (7, 0o233124020241410420124104310144011210140233310303113340),
       (7, 0o313113040241310120123404310121011210220144220104131210),
       (7, 0o132414010131240410422102430124031210140122210103313310)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
