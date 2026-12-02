/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part36

/-!
# The refutation of $584_{1316}$, part 37
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 37. -/
def lemmas37 : List CycleCode.ChunkLemma :=
  [⟨7, 0o333311040133330410232304420133044410230142420101444410, 0, 1, 3, 4, [0o00145210376,
    0o10145201376, 0o20145130276, 0o30054203167, 0o40123150476, 0o50123415076, 0o60300007024,
    0o70123401576, 0o100123415076], [0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 7, 8]⟩,
   ⟨7, 0o322411040123220210222302220142034210220122320101242210, 0, 1, 3, 3, [0o111054620317,
    0o110023651407], [0, 1]⟩]

/-- The networks of the lemmas of part 37 are well formed and occur in no representation. -/
theorem dead37 : ∀ p ∈ lemmas37.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 10), (2, 8), (2, 9), (2, 7), (1, 10), (1, 8), (0, 1), (1, 9), (1, 11), (2, 70)])
    (imports :=
      [(8, 0o132323410333334440231142420143144410431241330144414410433311330),
       (8, 0o133223410333334440321144440143124210431241330144414410333311340),
       (8, 0o122333410333344240412312430311444140431442130144341410433131330),
       (8, 0o133334410332243440312414440411342130341422140133331310434141430),
       (8, 0o124343410343234240412313330311444140431322130144441410433131330),
       (8, 0o142433410234334320213142420413133130314444140314414140333313140),
       (4, 0o444000030440000330400003330),
       (8, 0o143243410233444320321144440143124210431331330144314410433311330),
       (8, 0o142433410234344320213142420413133130314444140314314140333313140),
       (8, 0o134222210224223420312123240212123120214222120312212140324213140)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
