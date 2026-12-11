/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part7
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part205
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part211
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part409
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1069
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1295
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1719
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1761
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1765
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1783
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1819
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1820
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1820. -/
def lemmas1820 : List CycleCode.ChunkLemma :=
  [⟨8, 0o431231440432431340421311340134422210134341310331334330141144310, 0, 1, 3, 2,
    [0x00787425361, 0x11016052748, 0x21340678152, 0x31330258674, 0x41536850274, 0x50648753261,
    0x61785324761], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o444143340131231410331444330414311340334421130133344310131434310, 0, 1, 2, 4,
    [0x71571823450, 0x81105324187, 0x91075432108, 0xa1131724580], [0, 1, 2, 3]⟩,
   ⟨8, 0o334414230114132310433124140133144310432113340114313310222212120, 0, 1, 4, 4,
    [0xb0073014628, 0xc1046130728, 0xd1426783415, 0xe0010234758, 0xf0004317628, 0x101024710538,
    0x111075160348, 0x121030641728], [0, 1, 2, 3, 1, 4, 5, 6, 7]⟩,
   ⟨8, 0o314334430341444130314444430313331130144344110134443410144434310, 0, 1, 4, 3,
    [0x130241026875, 0x140100105384, 0x150041052768, 0x160343258701], [0, 1, 2, 1, 3]⟩,
   ⟨8, 0o333141430411443340241333120443311440344441430311433430143334110, 0, 1, 4, 2,
    [0x171435780261, 0x180264371802, 0x190370128365, 0x1a0638270561], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1820 are well formed and occur in no representation. -/
theorem dead1820 : ∀ p ∈ lemmas1820.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas175.map (fun l => (l.n, l.code)),
       lemmas205.map (fun l => (l.n, l.code)),
       lemmas211.map (fun l => (l.n, l.code)),
       lemmas220.map (fun l => (l.n, l.code)),
       lemmas409.map (fun l => (l.n, l.code)),
       lemmas786.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1069.map (fun l => (l.n, l.code)),
       lemmas1295.map (fun l => (l.n, l.code)),
       lemmas1596.map (fun l => (l.n, l.code)),
       lemmas1644.map (fun l => (l.n, l.code)),
       lemmas1719.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1761.map (fun l => (l.n, l.code)),
       lemmas1765.map (fun l => (l.n, l.code)),
       lemmas1783.map (fun l => (l.n, l.code)),
       lemmas1819.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 3), (17, 0), (13, 24), (1, 19), (0, 2), (3, 25), (3, 26), (15, 4), (12, 19), (16, 22),
       (17, 1), (4, 0), (4, 12), (8, 10), (17, 2), (4, 14), (10, 13), (5, 11), (4, 15), (14, 2),
       (7, 16), (9, 22), (17, 5), (11, 29), (6, 13), (17, 8), (17, 7)])
    (imports :=
      [(8, 0o311231230133241110341341330114323410243321120231434420321433330),
       (8, 0o414413240133341110143344310143243410441133440113433410321421130),
       (8, 0o341333430134114410314331330414434140221314120443134240144341410),
       (8, 0o312422130414133140113442110434344140113213310342344130113433410),
       (8, 0o242312120431334440441132340114331410433131140442314340114333410),
       (8, 0o114133410313212130323414130214313220123323110433144240342133330),
       (8, 0o242141220213434420112242110443413140143442410311323430424443140),
       (8, 0o443133440314331430411123140411414140343331130443311440341243430),
       (8, 0o334412430414313340434314140114344310313134130342134130143133410),
       (8, 0o331344430441331340313411430443331140144433410134343410241134320),
       (8, 0o414343340413331140333144130114433310424433140133314210231444320),
       (8, 0o424431140231441220212144320331441130133342310141411310211443420),
       (8, 0o141134310432413440423131340233112220213343320114113110433313140),
       (8, 0o114341410413141140133344110133233310144413310431433440141424310),
       (8, 0o213341420121224110431333240143131310444421440321233430244314220),
       (8, 0o122221410134133210344412330431424440311214330141341110443141440),
       (8, 0o411143340341314130324311430214311220223434120433134240134133310),
       (8, 0o434233140112433310424434140231322220213344320113341110413333140),
       (8, 0o231433120212213320144131110434342440313324330113114110313333130),
       (8, 0o331444330114344310344441130413444440133434110134443310134443310),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o333144430141443310434443440413311340343444130314443430143433110),
       (8, 0o313443330113344110443313140314443430143433110443434440134143410),
       (8, 0o312341330414134140133412110323234330141413210341343430334121430),
       (8, 0o113443410433134140141433310134443410213411320433344140144343310),
       (8, 0o414113340114433110324434130334114230241144320143344410433311440),
       (8, 0o231441420334142330411431340433144140331411330431443340442311340)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead175 <|
      CycleCode.dead_cons dead205 <|
      CycleCode.dead_cons dead211 <|
      CycleCode.dead_cons dead220 <|
      CycleCode.dead_cons dead409 <|
      CycleCode.dead_cons dead786 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1069 <|
      CycleCode.dead_cons dead1295 <|
      CycleCode.dead_cons dead1596 <|
      CycleCode.dead_cons dead1644 <|
      CycleCode.dead_cons dead1719 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1761 <|
      CycleCode.dead_cons dead1765 <|
      CycleCode.dead_cons dead1783 <|
      CycleCode.dead_cons dead1819 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
