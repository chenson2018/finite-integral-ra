/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part13

/-!
# The refutation of $1162_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222200020222000220220002220400022230, 0, 1, 1, 4, [0o00100432150, 0o10100321450,
    0o10100421350, 0o10100431250], [0, 1, 2, 3]⟩,
   ⟨5, 0o222200020222000220340002240200022320, 0, 1, 2, 3, [0o20000204315, 0o30100130452,
    0o30100140352, 0o40500521043, 0o40500521034, 0o50000204315], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o222200020222000220220002220100022210, 0, 1, 3, 3, [0o60300215043, 0o60300315042,
    0o60300415032, 0o00200432510], [0, 1, 2, 3]⟩,
   ⟨6, 0o221220020421200230222001220320021240200222220, 0, 1, 1, 3, [0o70103145062,
    0o100103254061, 0o70003140526, 0o110103254061, 0o120101435062, 0o130001430526], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨7, 0o242223020242220320122402310224022220420222230104233210, 0, 1, 3, 4, [0o140401274056,
    0o150501725360], [0, 1]⟩,
   ⟨7, 0o144232010232220320143203410222022320220424220302222240, 0, 1, 3, 3, [0o160205360712],
    [0]⟩,
   ⟨7, 0o432312030421320430232202220422041430220142220302222240, 0, 1, 1, 3, [0o170403275406],
    [0]⟩,
   ⟨7, 0o132222010332240440122202410324022240220222220302323240, 0, 1, 3, 3, [0o141204650721],
    [0]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (5, 0), (5, 1), (1, 3), (2, 26), (5, 2), (5, 3), (4, 14), (5, 5), (5, 4), (4, 15),
       (4, 13), (5, 8), (0, 46), (5, 11), (5, 13)])
    (imports :=
      [(6, 0o222220020222200220222002220340022240100222310),
       (6, 0o222220020222200220234002220420022430100223210),
       (6, 0o422310030222200220222002220220042220400122230),
       (6, 0o222440020222200220223002220320032240100324210),
       (6, 0o432210030342200440222002320220022220200122220),
       (6, 0o422330030222200220222002220220042220400422230),
       (6, 0o212220020412200130422002130220022220200222220),
       (7, 0o232222020122440410222202220221022220120232210402321230),
       (7, 0o223222020122330210223204220221022220120244210302421240),
       (7, 0o223222020122430210223204220221022220120234210302421240),
       (7, 0o122244010422320230222202220221022220120342210303221240),
       (7, 0o122244010422230230222302220221022220120322210403441230),
       (7, 0o332122040122220410342202240423012330240222220202224320),
       (7, 0o332221040321240440222202220422021230240222220301322340),
       (7, 0o312222040321220140243202220342021340320224340202222220),
       (7, 0o422222030214240220421302130423023230240221220202344320)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
