/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0706.Base
public import Solution.Catalog.Atoms5.S2N1.RA0706.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0706.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0706.Part4

/-!
# The refutation of $706_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA706

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o431110030112400410332001140320012440400132230, 0, 1, 4, 3, [0o00400260354,
    0o10100123065, 0o20500632015, 0o31100004160, 0o30300006312, 0o40100002061], [0, 1, 2, 3, 3, 4,
    4, 4, 5, 5]⟩,
   ⟨6, 0o413320030411100130224004120320041240400213230, 0, 1, 3, 3, [0o31000003106,
    0o30000002016], [0, 0, 1]⟩,
   ⟨6, 0o433320030411100430224004120320041240400213230, 0, 1, 3, 3, [0o31000003106,
    0o30000002016], [0, 0, 1]⟩,
   ⟨6, 0o131410010442400430213001320320032140400134230, 0, 1, 4, 3, [0o31100004160,
    0o40100002061], [0, 0, 1, 1, 0, 0]⟩,
   ⟨6, 0o233210020133100410223004420420024230300114240, 0, 1, 4, 4, [0o30000003106,
    0o31000002016], [0, 0, 1, 1]⟩,
   ⟨6, 0o433320030311200440224004120410041230400223130, 0, 1, 3, 4, [0o40000003106,
    0o30100005061], [0, 1, 1]⟩,
   ⟨6, 0o424420030322100240223003220310032240300214140, 0, 1, 4, 3, [0o31100005061], [0]⟩,
   ⟨6, 0o233210020333100440223004420420024230300114240, 0, 1, 4, 4, [0o30000003106,
    0o31000002016], [0, 0, 0, 0, 1, 1]⟩,
   ⟨6, 0o344140040311100340223003120420011230300314240, 0, 1, 4, 4, [0o30000003106,
    0o31000002016], [0, 1, 1, 1]⟩,
   ⟨6, 0o431210030441400430223001320420021230300134240, 0, 1, 4, 4, [0o30000003106,
    0o31000002016], [0, 0, 1, 1, 1, 1, 1]⟩,
   ⟨6, 0o313320040324100140443004230210043320400214130, 0, 1, 3, 4, [0o30100005061], [0]⟩,
   ⟨6, 0o343320040324100340443004230210043320400214130, 0, 1, 3, 4, [0o30100005061], [0]⟩,
   ⟨6, 0o344140040113100310223003120420014230300314240, 0, 1, 4, 4, [0o30000003106,
    0o31000002016], [0, 1, 1, 1, 1]⟩,
   ⟨6, 0o431310030441400430223001320420041230300134240, 0, 1, 4, 4, [0o30000003106,
    0o31000002016], [0, 0, 1, 1, 1, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 10), (1, 6), (0, 7), (2, 1), (2, 0)])
    (imports :=
      [(6, 0o224110020321100240213003220410011130400114130),
       (6, 0o444410030422100330224003220410032230200113120),
       (6, 0o223340020323400240231004220310044440100331110), (4, 0o233000020330000440400004430),
       (4, 0o243000020430000330300004440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA706
