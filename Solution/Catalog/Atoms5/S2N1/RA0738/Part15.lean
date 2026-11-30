/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part13
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part14

/-!
# The refutation of $738_{1316}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨6, 0o244440020444400330243003320430033330400334430, 0, 1, 1, 4, [0o00100005460,
    0o10400063254], [0, 0, 1, 0]⟩,
   ⟨6, 0o423410030334400240244004420140033310100133310, 0, 1, 3, 3, [0o00300006250,
    0o20300526310, 0o30400063204], [0, 1, 2, 2]⟩,
   ⟨6, 0o433320030444100430244004320440043330400213330, 0, 1, 4, 4, [0o40400063204,
    0o10400065032, 0o30000043216], [0, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (0, 0), (1, 6), (0, 1), (2, 1)])
    (imports :=
      [(4, 0o244000020440000330100003310), (5, 0o334400040233000420330003440200034420),
       (6, 0o332410040321400440434002230440031430100133310),
       (5, 0o444300030244000320440003330300043340), (5, 0o443200030243000320430004330100024410)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
