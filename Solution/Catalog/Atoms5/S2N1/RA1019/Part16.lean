/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part15

/-!
# The refutation of $1019_{1316}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨7, 0o211322020133220110221101420241044220340221340202211320, 0, 1, 3, 1, [0o00500753014,
    0o10300357064, 0o00300367104, 0o20607526314, 0o31202541736, 0o40607352014], [0, 0, 0, 1, 2, 3,
    4, 2, 5]⟩,
   ⟨7, 0o214131020131140110124203410121011210420413230101321210, 0, 1, 1, 4, [0o00300547026,
    0o50300007630, 0o60500761342], [0, 1, 2]⟩,
   ⟨7, 0o211122020111220110343101140231011320140224410202211320, 0, 1, 1, 1, [0o70200205731,
    0o70500756231, 0o00300267053, 0o100401472365, 0o50100003470], [0, 0, 1, 2, 3, 4]⟩,
   ⟨7, 0o241331020114310310214201120142043110210443320101122110, 0, 1, 1, 4, [0o60500751243,
    0o50300007520, 0o10300647305, 0o50100005270], [0, 1, 2, 3]⟩,
   ⟨7, 0o313141040321230140123204210121011210320324240101421210, 0, 1, 1, 3, [0o61500761342,
    0o50100006170], [0, 1, 0, 1]⟩,
   ⟨7, 0o131141010134220410221101420233013220130321410201214420, 0, 1, 1, 3, [0o01500752104,
    0o110607031245, 0o120400374165], [0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (3, 0), (1, 19), (1, 17), (1, 20), (0, 1), (4, 3), (2, 0), (4, 4), (1, 25), (4, 5)])
    (imports :=
      [(6, 0o124120010322100240142003210210012320100212110),
       (6, 0o421120030322100240412001230210012120100212110),
       (7, 0o423212030323210240423204230121024210420124230102121210),
       (7, 0o324223040123420210122103210142024210210232320104212110),
       (7, 0o232412020421420430322102240432031230210132420102212110),
       (4, 0o441000030410000330100001110),
       (7, 0o111122010244330120341101340233013320110241410202414120),
       (6, 0o412210030211200120112002110210021120300122140),
       (7, 0o411422030243110120431101330211034420110211110202111120),
       (7, 0o123224010424120230322404240112023210230212120103232410),
       (7, 0o411212030223140120234301220141024410320113340102341210)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
