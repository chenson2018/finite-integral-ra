/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part23
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part620
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1072
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1730
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1791
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1799
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1801
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1804
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1805
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1806
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1806. -/
def lemmas1806 : List CycleCode.ChunkLemma :=
  [⟨8, 0o132143410313444330143412110213213420433443140333443330144123310, 0, 1, 3, 4,
    [0x01462583410, 0x11678346501, 0x21304738601, 0x30353028167], [0, 1, 2, 3, 2, 1]⟩,
   ⟨8, 0o113443310222142120314433230344442130344414430313444430132344110, 0, 1, 4, 3,
    [0x20306538701, 0x10658367201, 0x31323048175, 0x41457483601, 0x51176340581], [0, 1, 2, 0, 2,
    3, 4]⟩,
   ⟨7, 0o311243030113340110344401130133023410230434320103443310, 0, 1, 2, 4, [0x60065123047,
    0x71415276340, 0x81607245361, 0x91772654310, 0xa0005361247, 0xb0526741053, 0xc0160312475,
    0xd0121403675, 0xe1013620457], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 1806 are well formed and occur in no representation. -/
theorem dead1806 : ∀ p ∈ lemmas1806.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas23.map (fun l => (l.n, l.code)),
       lemmas620.map (fun l => (l.n, l.code)),
       lemmas1072.map (fun l => (l.n, l.code)),
       lemmas1375.map (fun l => (l.n, l.code)),
       lemmas1730.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1791.map (fun l => (l.n, l.code)),
       lemmas1799.map (fun l => (l.n, l.code)),
       lemmas1801.map (fun l => (l.n, l.code)),
       lemmas1804.map (fun l => (l.n, l.code)),
       lemmas1805.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 22), (2, 5), (11, 0), (0, 14), (4, 28), (3, 3), (10, 1), (7, 9), (5, 20), (11, 1),
       (6, 31), (8, 4), (9, 1), (9, 2), (9, 3)])
    (imports :=
      [(8, 0o341413330413144440131311110143443310244111420423433440134144210),
       (8, 0o412143440144143110243442420112414410433413140133442310143443310),
       (7, 0o224124020141340210144404410143011410330234430104443310),
       (8, 0o413243340341331130331443430134421310433431340433344340131443310),
       (8, 0o141124310433144440142331310413413440233212120234433320134343310),
       (8, 0o134413410222213320431434240341342330431121440333141330443331340),
       (8, 0o342131330331414430231442320134111310333341330421144340134413210),
       (8, 0o423343140414113240121343110142234210114411410443132140313424430),
       (8, 0o243344120121423410341223230141331410144441410144221410313234430),
       (8, 0o141243210243124420411341440114323110433411140443234340124433410),
       (8, 0o433134240133314310131333310421113340244331220414131440224314120),
       (8, 0o214233120314331130242434120441324440133332410433341340111333310),
       (8, 0o314211330313424130313314130244323120423143440211234220134133110),
       (8, 0o243122320413443440431213140332413330131241310232422320133141310),
       (8, 0o432134340114414310241442120434214440332341330124144310134422210)])
    (CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead620 <|
      CycleCode.dead_cons dead1072 <|
      CycleCode.dead_cons dead1375 <|
      CycleCode.dead_cons dead1730 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1791 <|
      CycleCode.dead_cons dead1799 <|
      CycleCode.dead_cons dead1801 <|
      CycleCode.dead_cons dead1804 <|
      CycleCode.dead_cons dead1805 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
