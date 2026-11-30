/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0803.Base
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0803.Part1

/-!
# The refutation of $803_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA803

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o313440040324200140423004230420033230100324210, 0, 1, 3, 3, [0o00300426503], [0]⟩,
   ⟨6, 0o413340030422100130432004230240042420400312330, 0, 1, 4, 1, [0o10100543061,
    0o20100005361], [0, 1]⟩,
   ⟨6, 0o414340030422100130432003230240042420400312330, 0, 1, 4, 1, [0o22100002465,
    0o20100005361], [0, 1]⟩,
   ⟨6, 0o414340030322100140432003230240042420400312330, 0, 1, 4, 1, [0o13500605314,
    0o20100005361, 0o22100002465], [0, 1, 2, 1]⟩,
   ⟨6, 0o413340030322100140432004230240042420400312330, 0, 1, 4, 1, [0o13500605314,
    0o20100005361, 0o30100543061], [0, 1, 2, 1]⟩,
   ⟨6, 0o413320030423100130324004240140044210300213340, 0, 1, 4, 1, [0o20100003562], [0]⟩,
   ⟨6, 0o413420030423100130324004240140034210300213340, 0, 1, 4, 1, [0o20100003562], [0]⟩,
   ⟨6, 0o413420030424100130324004240140033210300213340, 0, 1, 4, 1, [0o20100003562], [0]⟩,
   ⟨6, 0o432310030143200410424002330140044210400123330, 0, 1, 4, 2, [0o22100002563], [0]⟩,
   ⟨6, 0o314240040341200140233003320310021440400324130, 0, 1, 1, 4, [0o20000054126], [0]⟩,
   ⟨6, 0o433210030133200410244004420140024310300123340, 0, 1, 4, 1, [0o20300056143,
    0o21300056134, 0o20100045062], [0, 1, 2]⟩,
   ⟨6, 0o443130030432100330143004410420012330300414240, 0, 1, 2, 3, [0o23000054126], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (1, 0), (0, 2)])
    (imports :=
      [(6, 0o244230020442300330141003310410022330400441130),
       (6, 0o414230030414200130243003120430023330100424410),
       (5, 0o324300040143000210430003330100044410),
       (6, 0o414230030314200140243003120430023330100424410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA803
