/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part10

/-!
# The refutation of $1019_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨7, 0o211122020331220140223101420234011220310224440202213120, 0, 1, 1, 1, [0o00201546730,
    0o10205032716, 0o20400672054, 0o30401572603, 0o40001206547, 0o50607043652, 0o61204520763,
    0o70607046352, 0o31607306245], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (2, 0), (3, 0), (0, 3), (1, 1), (0, 4), (0, 2), (0, 5)])
    (imports :=
      [(7, 0o242142020321320340122102210112011210210342120402212130),
       (7, 0o231122020311220440223101120231011220140224410202211320),
       (6, 0o412210030211200120112002110210021120300122140),
       (7, 0o214224020312230140211203120112022110210221120303422140),
       (7, 0o422241030111220210221102120213021220330321140201214420),
       (7, 0o122342010132210210214202420142042110210323320102122110),
       (7, 0o321212040123240210121201210124024210120121210102323210),
       (7, 0o124232010123210210124203210121024210420423230102121210)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
