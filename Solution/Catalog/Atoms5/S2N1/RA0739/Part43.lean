/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part28
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part30
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part42

/-!
# The refutation of $739_{1316}$, part 43
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 43. -/
def lemmas43 : List CycleCode.ChunkLemma :=
  [⟨7, 0o211132020432130130424101430242012220430413330102412410, 0, 1, 3, 4, [0o00100005071,
    0o10100005173, 0o20100006370], [0, 0, 0, 0, 1, 2, 0, 0, 0, 0]⟩,
   ⟨7, 0o124132010324410240231303220243013420420431330102144210, 0, 1, 3, 4, [0o00100004071,
    0o20100006270], [0, 0, 0, 0, 0, 0, 1]⟩,
   ⟨7, 0o431223030413130430442301130334024340230212420304443440, 0, 1, 3, 4, [0o00300007325,
    0o10100005170, 0o30500710364, 0o10100006374], [0, 1, 2, 3, 1]⟩,
   ⟨7, 0o433431030344110440412304330124033110420412230201143220, 0, 1, 4, 3, [0o40100003176,
    0o00300007352, 0o50500753602, 0o60400374601, 0o00300007253], [0, 1, 1, 2, 3, 4, 4]⟩]

/-- The networks of the lemmas of part 43 are well formed and occur in no representation. -/
theorem dead43 : ∀ p ∈ lemmas43.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas28.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (4, 2), (4, 1), (2, 20), (3, 0), (1, 2), (0, 31)])
    (imports :=
      [(4, 0o311000040310000140400001130), (4, 0o133000010330000440400004430),
       (4, 0o132000010320000440400002230), (6, 0o444140030342200340344003340130012310300323440),
       (4, 0o244000020440000330100003310), (6, 0o432310030431400430441002430140041310200131320),
       (6, 0o434420030343300440432003330130034410200242420)])
    (CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
