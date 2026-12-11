/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c2.Part0

/-!
# The board 63c2 of $2997_{3013}$, part 1

The rows 2671 to 2732 of the refutation of the board.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The rows 2671 to 2732 of the refutation of the board 63c2. -/
def rows63c2_1 : List Row :=
  [.learned 2671
      (words [0x103203503603b073, 0x2602702902b02c03, 0xc00d00e00f0240, 0x998b001772419a18,
      0x9e7279fc00872a98, 0x44d38142a28f3691, 0x759a0741da3b341, 0x3941f6cd9d99da9f,
      0x1b33111b537a31a4, 0x778578978aa1b273, 0xde2c37b72825a28e, 0x83e34fa2751d3491,
      0x70fe7363788e3a0d, 0xb99c027b6ee96427, 0x1c06831]),
   .learned 2672 0x4201b434219f00600599102702a02c03c,
   .learned 2673
       (words [0x31034035039075, 0x8d01102602902d03, 0x38342c36b00172c9, 0xb9f277a9af291002,
       0x3b31100941fa3d6f, 0x441600a12e1934, 0xe9aa5768ee19278b, 0x9e10177f7938e027,
       0x13d3153141a527b5, 0x27da4d9667e41df, 0x1d]),
   .learned 2674
       (words [0xe03303603a03b03e, 0xa101302702902c02, 0x3448738749832811, 0x31b637a42235ba1a,
       0xdc577a4e2d91e094, 0x33898957e01e8e11]),
   .learned 2675
       (words [0x702902a02b03605e, 0x7799b99d34502602, 0xa6533123542378d8, 0x96ce6d19dd9de43d,
       0x1531013aa4013187, 0x2774072969211703, 0xf1387bb9427c17be, 0x7c]),
   .learned 2676
       (words [0x703803a03b03d040, 0x2902b02e03003503, 0x72ca010030140150, 0xd4244250013461a3,
       0x758769859871b827, 0xa5035d1e22870028, 0xf2db2793d13f19e6, 0x805a18e37df57929,
       0x40d98b9d533a6bd5, 0x9a20a211400206ce, 0x2c1ed9ea28028a96, 0x1d27ada]),
   .learned 2677 0x43d001,
   .learned 2678 0xa70001,
   .learned 2679 0xa70002,
   .learned 2680 0x1c100303e,
   .learned 2681 0x22f00307e,
   .learned 2682 0x976001,
   .learned 2683 0x3fa002,
   .learned 2684 0x3f1003,
   .learned 2685 0x320003008039,
   .learned 2686 0x7f0001,
   .learned 2687
       (words [0x504604704906a084, 0x3703803e04204304, 0xb00e01e0340360, 0x579aa2ba2c001008,
       0x3f99099232328831, 0x9969f536831b295a, 0x72d42601f890e418, 0xd63cb7b87c767da3,
       0x1f32b77496d92d82, 0x12bb2bc2bda0844d, 0x2d1c746b6e69ee30, 0x1456da6dd9e69e75,
       0xe83b142283a25321, 0xf4a61a382380cc45, 0x17084a0]),
   .learned 2688
       (words [0x104204404904c084, 0xf02103a03d03e04, 0x28900400500800a0, 0x736902c882991001,
       0xe75858ef58c34699, 0xa28a293875ce9512, 0xca011fe2fd28f018, 0x713dd43d42fa76a5,
       0x36045e5811604a13, 0x22c]),
   .learned 2689 0x9a9001,
   .learned 2690 0x9a8002,
   .learned 2691 0x887003,
   .learned 2692 0x79e004,
   .learned 2693 0x24700203b048070,
   .learned 2694 0x450002,
   .learned 2695 0x9f1002,
   .learned 2696 0x16800300c,
   .learned 2697 0xa55003,
   .learned 2698 0x7ff00404d,
   .learned 2699 0x152004,
   .learned 2700 0x32900500b03f,
   .learned 2701 0x421001,
   .learned 2702 0x759002003,
   .learned 2703 0x95e002,
   .learned 2704 0x40c001,
   .learned 2705 0x99e001,
   .learned 2706 0x429001,
   .learned 2707 0x9e4001,
   .learned 2708 0x6aa00101b,
   .learned 2709
       (words [0x3604f05805b05c, 0x700b00c01301f02, 0x9b0375a4d0020030, 0xd2ad9c61b546f909,
       0xaa29b29ca0943c3f, 0xa11a2838c39e7647, 0x7b329f45075e]),
   .learned 2710
       (words [0x104d04f05105f062, 0xa00c00e01402002, 0x33f4510030040080, 0xe4707b673e0019b1,
       0x13fe2709c71a27d, 0x76582029c2f0a0a8, 0x7601a0a2916b]),
   .learned 2711
       (words [0xd01502102204e063, 0x300400500900b00, 0x4710010024319b20, 0xb3ff9d89c87b57df,
       0xb975da2a76629da0, 0x2f2f1a188213a91, 0x271802]),
   .learned 2712 0x392001,
   .learned 2713 0x2b9002010,
   .learned 2714 0x9d8002,
   .learned 2715 0x9d8003,
   .learned 2716 0x9be003,
   .learned 2717 0x351001017055,
   .learned 2718 0x760001,
   .learned 2719 0x21300102b08a,
   .learned 2720 0x76a001,
   .learned 2721 0x1c3002007,
   .learned 2722 0x2f9002,
   .learned 2723 0xa73002,
   .learned 2724 0x12c00200d01e03005c08f,
   .learned 2725 0x15200200a,
   .learned 2726 0x399002,
   .learned 2727 0x76f002008,
   .learned 2728 0x12f00202805c05e06b093,
   .learned 2729 0x3bb002,
   .learned 2730 0x60d002022,
   .learned 2731 0x753002,
   .learned 2732 0x2f9001002031]

/-- The rows 2671 to 2732 are correct. -/
theorem part63c2_1 :
    partOk Bounded2997.C board63c2 db63c2 13 12 rows63c2_1 2671 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
