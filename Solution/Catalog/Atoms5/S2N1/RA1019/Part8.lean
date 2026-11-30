/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part7

/-!
# The refutation of $1019_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o413220030224400120243004220330023340200234420, 0, 1, 1, 3, [0o00606453120,
    0o10102451063, 0o20303126045, 0o30500643215, 0o40606034251, 0o50503601524, 0o60501624350,
    0o70401462350], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 27), (2, 5), (0, 28), (1, 12), (1, 10), (1, 11), (1, 9), (1, 13)])
    (imports :=
      [(7, 0o212321020324240140123202210423043230420224230301324240),
       (7, 0o243322020344220340223104320243043220140224310202214320),
       (7, 0o422321030442320230232402320123042410320242240301234240),
       (7, 0o134422010113340410224303120241034220340243340202341320),
       (7, 0o114343010434220130221403420234043220430321430204233420),
       (7, 0o134122010133340410224303420243014220340243340202344320),
       (7, 0o443322030313410340224304120234044220130233410202143420),
       (7, 0o344322040322340340334103240243042420130243310202314420)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
