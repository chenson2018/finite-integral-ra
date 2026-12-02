/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base

/-!
# The refutation of $1162_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨7, 0o244222020124220310312403240122023110220222220102232210, 0, 1, 3, 3, [], []⟩,
   ⟨7, 0o323222040231320220431104430332021440320241440302212240, 0, 1, 1, 2, [], []⟩,
   ⟨7, 0o234411020422220430242103220134032310210122420301213140, 0, 1, 2, 3, [], []⟩,
   ⟨7, 0o422422030443110230124302310312034240120213110402142230, 0, 1, 4, 2, [], []⟩,
   ⟨7, 0o341411040224220320312401240211033120240122120301231340, 0, 1, 2, 1, [], []⟩,
   ⟨7, 0o244222020214110320312403140211023120240212120302131340, 0, 1, 2, 1, [], []⟩,
   ⟨7, 0o212322020342110140432302330423042430230212220402144430, 0, 1, 2, 1, [], []⟩,
   ⟨7, 0o432111030422220430124202210342012240110123310401222130, 0, 1, 1, 2, [], []⟩,
   ⟨7, 0o243144020242220320213404320421012130210324220303231140, 0, 1, 2, 3, [], []⟩,
   ⟨7, 0o331444040422220430421201230112032210430321130403222430, 0, 1, 4, 2, [], []⟩,
   ⟨7, 0o233144020223220420123404210412014230120324110303232240, 0, 1, 3, 2, [], []⟩,
   ⟨7, 0o132222010133440410321202440112024210340231140302322340, 0, 1, 3, 2, [], []⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
