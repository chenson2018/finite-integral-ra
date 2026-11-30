/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part9

/-!
# The refutation of $1017_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨7, 0o213322020411220130141404110231041320140221410202231320, 0, 1, 3, 3, [0o00300017325,
    0o01300007235, 0o11400070614], [0, 0, 1, 1, 2]⟩,
   ⟨7, 0o231122020441220430313101340243011120430224330202214420, 0, 1, 1, 1, [0o01000045107,
    0o21400071625, 0o20400070625, 0o00300057326, 0o10000035017], [0, 0, 1, 2, 3, 4]⟩,
   ⟨7, 0o234322020144220410131303310241043420130221310202241420, 0, 1, 1, 1, [0o00100053271,
    0o01000025017, 0o20400070541], [0, 0, 1, 1, 2, 2]⟩,
   ⟨7, 0o231122020433220430133401410213014420340224140202234320, 0, 1, 1, 1, [0o10000045107,
    0o01100052371, 0o20400070631, 0o11000025017], [0, 1, 2, 3, 2]⟩,
   ⟨7, 0o243322020144220310311404340214043120430221130202233420, 0, 1, 1, 1, [0o21400070541,
    0o00100052371, 0o10000025017, 0o00000036017], [0, 1, 1, 2, 3]⟩,
   ⟨7, 0o234122020413220430114303110214014120310223140202243120, 0, 1, 1, 1, [0o20000053207,
    0o21400070531, 0o10000045017], [0, 0, 1, 1, 2]⟩,
   ⟨7, 0o214322020341220140113403310241041120130224310202231420, 0, 1, 1, 1, [0o21000052307,
    0o20400070521, 0o11000045017], [0, 0, 1, 1, 2, 2]⟩,
   ⟨7, 0o234122020134220410111303410234013120410221430202243120, 0, 1, 1, 1, [0o21400071620,
    0o20400075620, 0o00200063720, 0o20400070541], [0, 1, 0, 2, 3]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 2)])
    (imports :=
      [(5, 0o441200030224000320210001220100023110), (5, 0o334200040224000420210003220100023110),
       (5, 0o132100010242000420120002310100012210)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
