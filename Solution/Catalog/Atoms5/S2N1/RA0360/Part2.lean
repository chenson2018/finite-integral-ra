/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0360.Base
public import Solution.Catalog.Atoms5.S2N1.RA0360.Part0

/-!
# The refutation of $360_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA360

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨5, 0o344400040212000320210003120100032110, 0, 1, 4, 3, [0o00000103245, 0o10500523041,
    0o20100321054, 0o30400253041, 0o40100231054, 0o50100231054], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o213400020143000110430004330400034430, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o213400020143000110430004330300034440, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o441300030241000320310001340400041130, 0, 1, 2, 2, [0o60400354012], [0]⟩,
   ⟨5, 0o213400020143000110430004330100034410, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o431300030241000420310001340300041140, 0, 1, 2, 2, [0o70500513240], [0]⟩,
   ⟨5, 0o431400030241000420310001340400031130, 0, 1, 2, 2, [0o100500513240], [0]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 13), (0, 27), (0, 61)])
    (imports :=
      [(6, 0o112340010213400120241002120310044340100331110),
       (6, 0o113430010213200120241004120310034340400421130),
       (6, 0o212140020211300120143002110430011330300344440),
       (6, 0o321320040431300230241001420310041340400241130),
       (6, 0o221330020123400210143001210430044330400434430),
       (6, 0o221330020123400210143001210430044330300434440),
       (6, 0o231420020222100420314001240310032140400213130),
       (6, 0o242120020341300340231002320410011430300241140),
       (6, 0o221420020341400240231001320410031430400231130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA360
