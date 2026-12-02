/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part9

/-!
# The refutation of $739_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨6, 0o443420030113300310313004140320034140200244220, 0, 1, 3, 1, [0o00500634520,
    0o10500634502, 0o20200523640], [0, 1, 2]⟩,
   ⟨6, 0o431330030313300440432001130130044410200442420, 0, 1, 3, 1, [0o30300306254,
    0o40000014326], [0, 1]⟩,
   ⟨6, 0o122110010133300210313002440320014140200144220, 0, 1, 3, 1, [0o40000014236,
    0o50500632405, 0o60300036542], [0, 0, 1, 2]⟩,
   ⟨6, 0o423210030241400220244004320440021330100133310, 0, 1, 3, 3, [0o20200240613], [0]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 15), (3, 0), (3, 1), (0, 14), (2, 2), (3, 2)])
    (imports :=
      [(6, 0o412240030133300110313002440320024140200344220),
       (6, 0o414420030133300110331003440230034420200241420),
       (6, 0o343420040421200330313004240340031140300224340),
       (6, 0o224440020344400240411003330110033110400331130),
       (6, 0o242430020441100330311002340410031130400411130),
       (6, 0o421420030313200240422001130310034240100222110),
       (6, 0o431420030321300440412001230120031110300242240)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
