/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part11

/-!
# The refutation of $1175_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨6, 0o124230010324200240222003220220023220400422230, 0, 1, 4, 4, [0o00005132406,
    0o01004023516, 0o10101543260], [0, 1, 2]⟩,
   ⟨5, 0o343200040342000340220004320200022220, 0, 1, 3, 2, [0o20400053402, 0o31200042503,
    0o31200023504, 0o40100034250, 0o50000003425, 0o60000032415, 0o70200410523], [0, 1, 2, 3, 4, 5,
    6]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (2, 3), (3, 1), (3, 0), (0, 0), (1, 0), (4, 1), (4, 2)])
    (imports :=
      [(7, 0o224134020223430220242103220221014320210432220403411130),
       (7, 0o232234020124430410323202240212023220120434110303422240),
       (5, 0o114200010423000130240003220200024320), (5, 0o322400040223000220310002240200034120),
       (5, 0o432200030422000430220002220400022230), (5, 0o222300020431000230410002430400041130),
       (6, 0o222230020344100240324002340320023240200413220),
       (6, 0o324430040222300220322003240310032240400442130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
