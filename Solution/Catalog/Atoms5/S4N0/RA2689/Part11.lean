/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2689.Base
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part10

/-!
# The refutation of $2689_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2689

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨6, 0o234410020433100340241004320310043430200111120, 0, 1, 4, 4, [0o00300006042,
    0o10404062351, 0o10402064531], [0, 1, 2]⟩,
   ⟨6, 0o231440020414300340244001120110044410200434120, 0, 1, 4, 1, [0o20606241035,
    0o00100004162, 0o30606241035], [0, 1, 2]⟩,
   ⟨6, 0o241330020434100440241001320410034440200311120, 0, 1, 4, 4, [0o40300126543,
    0o50500653210, 0o60004032156], [0, 1, 2]⟩,
   ⟨6, 0o111320010432400140244001320440032440300244430, 0, 1, 4, 1, [0o70205021634,
    0o100606410523, 0o110606130524, 0o120205031642, 0o130606415032], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (2, 0), (2, 1), (2, 2), (2, 4), (1, 3), (2, 3), (2, 6), (2, 5), (2, 9), (2, 7),
       (2, 8)])
    (imports :=
      [(4, 0o411000040110000110300001130),
       (7, 0o123423010411120240132403110243041320340212430403243440),
       (7, 0o211423020111210110434201140244041320440224440303124430),
       (7, 0o321432030111210210434201140244041320440324440302124430),
       (7, 0o214311020443440140213204420132033110240143320401422440),
       (6, 0o422440040413300240241002120410043440200431120),
       (7, 0o143422010112340410244303120413042440340234130202433420),
       (7, 0o213111020434440140422303340142014210230142420401432340),
       (7, 0o314322030241340120334404430244031320110234410202444120),
       (7, 0o124423010433420240412404340244043120110242410303244130),
       (7, 0o213111020434440140424203340124014210420144240301424230),
       (7, 0o413422040214430120334403130211044320440244140202341420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2689
