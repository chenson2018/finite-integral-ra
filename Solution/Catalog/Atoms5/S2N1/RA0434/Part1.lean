/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0434.Base
public import Solution.Catalog.Atoms5.S2N1.RA0434.Part0

/-!
# The refutation of $434_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA434

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨7, 0o141313010232330320131301410111042410110141110304441140, 0, 1, 2, 1, [0o00100632175],
    [0]⟩,
   ⟨7, 0o444114030321210340112103210323011140410122230203114120, 0, 1, 1, 3, [0o10002053167,
    0o20102431076], [0, 1, 1]⟩,
   ⟨7, 0o333113040214240420312104140121013110310122240204311120, 0, 1, 1, 4, [0o11002045167,
    0o21102351076], [0, 0, 1]⟩,
   ⟨7, 0o144141010224440320414103230111013110110333110301311140, 0, 1, 1, 2, [0o01101623075],
    [0]⟩,
   ⟨7, 0o231114020142440410141401310111012310110131110403331130, 0, 1, 2, 1, [0o01607416305,
    0o01100432175], [0, 1]⟩,
   ⟨7, 0o214144020424140130241403220121013310210311220403331130, 0, 1, 1, 1, [0o30100342176],
    [0]⟩,
   ⟨7, 0o242213020113330310321302140121024210210141220304441140, 0, 1, 1, 1, [0o31607651304,
    0o31100243175], [0, 1]⟩,
   ⟨7, 0o243231020113330310323104140112024210120444110401412230, 0, 1, 1, 1, [0o31101243075],
    [0]⟩,
   ⟨7, 0o132323010131330410231302420121041410210241220304441140, 0, 1, 1, 1, [0o10100236175],
    [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 1), (0, 3)])
    (imports :=
      [(7, 0o411424030131310110113401410132031110140244410403132330),
       (7, 0o114414010142310110223403320231032220140144410403131330),
       (7, 0o144141010121430310232303220241011420130332310301441440),
       (7, 0o131313010212430420414101130241042120130133310304411440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA434
