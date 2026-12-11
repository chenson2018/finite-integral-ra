/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1004
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2568
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2657
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2657. -/
def lemmas2657 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134340010433400340143004310430033440100443310, 0, 1, 3, 3, [0x00200002610,
    0x00200003610], [0, 1]⟩,
   ⟨8, 0o114344310443132140241324420433433440341411330114333410332241130, 0, 1, 4, 4,
    [0x00300008412, 0x01200003821], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]⟩,
   ⟨8, 0o413344440134133110134233310414134340334414130134324310143314310, 0, 1, 3, 4,
    [0x01300008701, 0x01200003856, 0x00300008610, 0x01200003826], [0, 1, 0, 0, 2, 0, 2, 1, 2, 2,
    2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 3, 3, 2, 2, 2, 3, 2, 0, 2, 0]⟩,
   ⟨8, 0o243144420434144440411333340334314130432411340324434330144332210, 0, 1, 4, 3,
    [0x10781605243, 0x01200004835, 0x00300008501, 0x01300008610, 0x01200004825], [0, 1, 1, 2, 3,
    2, 3, 2, 2, 1, 1, 2, 3, 4, 4, 2, 2, 4, 4, 2, 3]⟩,
   ⟨8, 0o212123220443233140331342430411313340144221110213331420123434110, 0, 1, 3, 4,
    [0x00300008610, 0x01300008301], [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]⟩,
   ⟨5, 0o343400030443000440330003430100043310, 0, 1, 4, 4, [0x01200003501, 0x01200004510], [0, 0,
    1, 0, 0, 1, 0, 0, 1]⟩,
   ⟨8, 0o233314420133241310144333310424133440134124210414434340141314110, 0, 1, 1, 3,
    [0x21326578314, 0x01200005872, 0x30638765041], [0, 1, 2]⟩,
   ⟨8, 0o412343140113344110312122130122333110443432240333412430114233310, 0, 1, 4, 3,
    [0x00300008201], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
   ⟨8, 0o141421410144433410232221420213344320133242110341323330443233440, 0, 1, 3, 4,
    [0x01100007683, 0x01200003817], [0, 1, 1]⟩,
   ⟨8, 0o412441440412233140414332140213442120322424130331333230443342340, 0, 1, 3, 4,
    [0x41410587342, 0x01100007582, 0x51678162453, 0x01200002817], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2657 are well formed and occur in no representation. -/
theorem dead2657 : ∀ p ∈ lemmas2657.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1004.map (fun l => (l.n, l.code)),
       lemmas2432.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2568.map (fun l => (l.n, l.code)),
       lemmas2656.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 1), (0, 22), (1, 30), (3, 0), (2, 26), (0, 26)])
    (imports :=
      [(4, 0o143000010330000430100003310),
       (8, 0o334411130413343340441344140323243430141131210341433430313421430),
       (8, 0o231313220123434310413411240143433110143143410433343440324143330),
       (8, 0o133444310142143310234343420113442310313414130114433110433443140),
       (8, 0o343124430443234440311333430114113110323221130244334220144313410),
       (8, 0o113321310311432130444423140213231420134244110321343330132224210)])
    (CycleCode.dead_cons dead1004 <|
      CycleCode.dead_cons dead2432 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2568 <|
      CycleCode.dead_cons dead2656 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
