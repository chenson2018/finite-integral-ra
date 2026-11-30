/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0434.Base
public import Solution.Catalog.Atoms5.S2N1.RA0434.Part1

/-!
# The refutation of $434_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA434

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o131230010114300410113001110410023130300444140, 0, 1, 1, 2, [0o00203152640,
    0o10100531264], [0, 1]⟩,
   ⟨6, 0o131240010113400410114001110310024140400333130, 0, 1, 1, 2, [0o20205132640,
    0o30303156204, 0o40100153264], [0, 1, 2]⟩,
   ⟨6, 0o124420010214300220213003120410033130300244140, 0, 1, 1, 1, [0o50200523641], [0]⟩,
   ⟨6, 0o124230010214300220241003120130023310300441440, 0, 1, 1, 1, [0o60305126340,
    0o70305126304], [0, 1]⟩,
   ⟨6, 0o223310020213400220214004120310044140400133130, 0, 1, 1, 1, [0o100205023641], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 4), (0, 3), (0, 2), (0, 5), (0, 6), (0, 7), (0, 8)])
    (imports :=
      [(7, 0o141313010232330320131301410111042410110141110304441140),
       (7, 0o444114030321210340112103210323011140410122230203114120),
       (7, 0o231114020142440410141401310111012310110131110403331130),
       (7, 0o144141010224440320414103230111013110110333110301311140),
       (7, 0o333113040214240420312104140121013110310122240204311120),
       (7, 0o214144020424140130241403220121013310210311220403331130),
       (7, 0o242213020113330310321302140121024210210141220304441140),
       (7, 0o243231020113330310323104140112024210120444110401412230),
       (7, 0o132323010131330410231302420121041410210241220304441140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA434
