/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part62
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part71
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part72
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part81

/-!
# The refutation of $1162_{1316}$, part 89
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 89. -/
def lemmas89 : List CycleCode.ChunkLemma :=
  [⟨7, 0o224341020112320210341203140312042340120341110201222220, 0, 1, 4, 2, [0o00000005207,
    0o10100005476, 0o20005643207], [0, 1, 2]⟩,
   ⟨7, 0o132242010224320420224302220314023240310343140202243120, 0, 1, 2, 2, [0o10100006570,
    0o10300007453, 0o10300007543, 0o30300007543, 0o40607246503, 0o00300007061, 0o50406473205,
    0o60402475630], [0, 1, 2, 3, 0, 4, 5, 6, 0, 7, 5]⟩,
   ⟨7, 0o132242010224320420324202240113023210340343140102224310, 0, 1, 2, 2, [0o70607246503,
    0o10100006570, 0o00100005074, 0o10300007450, 0o10300007540, 0o30300007540, 0o100607245603,
    0o110607245603], [0, 1, 2, 1, 3, 4, 5, 1, 3, 6, 7, 1, 2]⟩,
   ⟨7, 0o122232010322240240122402210423022230410422230202334120, 0, 1, 2, 2, [0o10300007351,
    0o10300007462, 0o120607203165, 0o10100002076, 0o10300007531, 0o30300007531, 0o00300007103,
    0o00300007150, 0o00300007140], [0, 0, 1, 2, 0, 0, 3, 2, 4, 4, 5, 5, 4, 4, 5, 5, 6, 3, 6, 0, 0,
    7, 8, 7]⟩,
   ⟨7, 0o224124020424320230232103220113013410340242140203214320, 0, 1, 2, 2, [0o10100004071,
    0o30300007641, 0o00300007160, 0o40102563174, 0o00300007503], [0, 0, 0, 1, 0, 1, 0, 2, 3, 2, 4,
    1, 0, 1, 0]⟩]

/-- The networks of the lemmas of part 89 are well formed and occur in no representation. -/
theorem dead89 : ∀ p ∈ lemmas89.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code)),
       lemmas72.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (2, 1), (1, 40), (0, 0), (4, 28), (3, 14), (4, 27), (4, 31), (4, 29), (4, 30),
       (4, 32)])
    (imports :=
      [(4, 0o222000020220000220400002230), (4, 0o122000010220000220200002220),
       (7, 0o211222020243110120342301340323024340230212220402144430),
       (4, 0o222000020220000220200002220),
       (7, 0o311324040223140120423201230122044210220214220303322240),
       (7, 0o312221040222320120432102230342022440130242310201212420),
       (7, 0o243241020224230320314204240122023110220323220401422230),
       (7, 0o144123010223410320422303230122014210220232220404142230),
       (7, 0o241123020232410320242301420122012310220232220404142230),
       (7, 0o241423020232410320242301420122032310220232220404142230),
       (7, 0o221234020134220210422301430222023220420422230103242210)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_cons dead72 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
