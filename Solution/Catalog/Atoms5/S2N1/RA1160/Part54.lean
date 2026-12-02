/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part52

/-!
# The refutation of $1160_{1316}$, part 54
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 54. -/
def lemmas54 : List CycleCode.ChunkLemma :=
  [⟨6, 0o311410040413400130124001110310034240100133110, 0, 1, 2, 2, [0o00400065214,
    0o11400361540], [0, 1, 0]⟩,
   ⟨6, 0o311310040134200110434001430410043430100123110, 0, 1, 2, 2, [0o21400462103,
    0o00400062513], [0, 1, 1]⟩,
   ⟨6, 0o411310030312400140434001130410042430100133110, 0, 1, 2, 2, [0o11400461230,
    0o00400062513], [0, 1, 1]⟩,
   ⟨6, 0o113410010423100130143004210430034330100114410, 0, 1, 2, 2, [0o31400261403,
    0o01400064513], [0, 1]⟩,
   ⟨7, 0o421432030223310220414301230412034130310443140302142140, 0, 1, 2, 2, [0o40500743012],
    [0]⟩,
   ⟨7, 0o431232030431310430223101420312021240430444130302112440, 0, 1, 2, 2, [0o40500723015],
    [0]⟩,
   ⟨6, 0o412430030421200130431002230310031440300421140, 0, 1, 2, 2, [0o40500654013], [0]⟩,
   ⟨6, 0o423120030413400230441004130410014330400231130, 0, 1, 2, 2, [0o41500645012], [0]⟩]

/-- The networks of the lemmas of part 54 are well formed and occur in no representation. -/
theorem dead54 : ∀ p ∈ lemmas54.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 14), (0, 0), (0, 36), (0, 33), (1, 22)])
    (imports :=
      [(6, 0o211130020432100130143001410310012340400414130),
       (6, 0o421430030221200220431001230410031430300421140),
       (6, 0o143210010222100320314004240130022110400113430),
       (6, 0o132410010222100420314002240130032110300113440),
       (6, 0o142230010434100330214002420410023130400413130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
