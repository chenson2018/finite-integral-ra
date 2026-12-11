/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# A point of $2963_{3013}$ has no four neighbours

For each of the three ways to colour the edges between four neighbours of a point, the types of
points over the frame of the point and its neighbours (`Solution.Theory.StarTypes`) lead to a
contradiction.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded Bounded2963

/-- A part of `words0`. -/
def words0_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2340) (.leaf 2739)) (.leaf 1832)) (.fork
      (.leaf 1111) (.leaf 1672))) (.fork (.fork (.fork (.leaf 1831) (.leaf 999)) (.leaf 1112))
      (.fork (.leaf 1671) (.leaf 984)))) (.fork (.fork (.fork (.fork (.leaf 163) (.leaf 1799))
      (.leaf 2412)) (.fork (.leaf 1191) (.leaf 972))) (.fork (.fork (.leaf 2411) (.leaf 1192))
      (.fork (.leaf 971) (.leaf 2789))))) (.fork (.fork (.fork (.fork (.fork (.leaf 883)
      (.leaf 1424)) (.leaf 1732)) (.fork (.leaf 1791) (.leaf 1072))) (.fork (.fork (.leaf 1731)
      (.leaf 1792)) (.fork (.leaf 1071) (.leaf 2859)))) (.fork (.fork (.fork (.fork (.leaf 2431)
      (.leaf 1199)) (.leaf 1212)) (.fork (.leaf 991) (.leaf 1809))) (.fork (.fork (.leaf 1211)
      (.leaf 992)) (.fork (.leaf 2432) (.leaf 2689)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 1403) (.leaf 989)) (.leaf 2232)) (.fork (.leaf 2791) (.leaf 2072))) (.fork (.fork
      (.leaf 2231) (.leaf 2792)) (.fork (.leaf 2071) (.leaf 1609)))) (.fork (.fork (.fork (.fork
      (.leaf 2931) (.leaf 1449)) (.leaf 2712)) (.fork (.leaf 1491) (.leaf 1184))) (.fork (.fork
      (.leaf 2711) (.leaf 1492)) (.fork (.leaf 2932) (.leaf 3039))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 683) (.leaf 1549)) (.leaf 2912)) (.fork (.leaf 2691) (.leaf 1472))) (.fork
      (.fork (.leaf 2911) (.leaf 2692)) (.fork (.leaf 1471) (.leaf 2664)))) (.fork (.fork (.fork
      (.fork (.leaf 2831) (.leaf 1499)) (.leaf 2112)) (.fork (.leaf 2171) (.leaf 3059))) (.fork
      (.fork (.leaf 2111) (.leaf 2172)) (.fork (.leaf 2832) (.leaf 1189))))))

/-- A part of `picks0`. -/
def picks0_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 42)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 30)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 39)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 51)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 53)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 35)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 46) (.leaf 0)) (.leaf 0))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 31)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 66)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 50) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 48))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 32)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 44)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 59)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 41)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 49)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 37)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 40)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 56) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 33))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_2 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 43)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 34))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 45)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 29)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 52) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 36)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 38)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 47)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_3 : Bank ℕ :=
  .fork picks0_1 picks0_2

/-- A part of `picks0`. -/
def picks0_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_5 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_6 : Bank ℕ :=
  .fork picks0_4 picks0_5

/-- A part of `picks0`. -/
def picks0_7 : Bank ℕ :=
  .fork picks0_3 picks0_6

/-- A part of `picks0`. -/
def picks0_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 62)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 54)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 57))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 69)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_9 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 63)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 60)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 67))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 65) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_10 : Bank ℕ :=
  .fork picks0_8 picks0_9

/-- A part of `picks0`. -/
def picks0_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 19)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 10))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 4)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 64)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 2) (.leaf 5)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 55))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 28) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 58)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 3) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 12)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 71)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 14)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 23)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 1)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_12 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 68)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 24))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 8)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 20)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 17)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 72) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 25)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 13)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 9)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 7)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 26) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 70)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 11))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 22) (.leaf 61)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 15)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 27)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 6))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 18))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks0`. -/
def picks0_13 : Bank ℕ :=
  .fork picks0_11 picks0_12

/-- A part of `picks0`. -/
def picks0_14 : Bank ℕ :=
  .fork picks0_10 picks0_13

/-- A part of `picks0`. -/
def picks0_15 : Bank ℕ :=
  .fork picks0_7 picks0_14

/-- A part of `table0_0`. -/
def table0_0_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x15ab7f5d75ff5d75fe8))
      (.leaf 0x1fe837d01451d014510)) (.fork (.fork (.leaf 0x1e8e03d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1ac070000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x18f1f19e3ae99e3ae84) (.leaf 0x1ffffe7ff9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.fork (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x63ae8063ae84)) (.leaf 0xf00796f007968))))
      (.fork (.fork (.fork (.fork (.leaf 0xa5480a28a00a28a012) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x1ac0707ea0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x1e3c7fe79e7fe79e7e4))
      (.leaf 0x3ffe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x1fe8365750405750410)
      (.leaf 0x35d000000004baab1)) (.leaf 0x1e3c7fe79e7fe79e7e4)) (.fork
      (.leaf 0x74e8ef1c796f1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7e00007e0001) (.leaf 0x7ea0627ea0622)) (.leaf 0x15ab7f5d75fe0000009)) (.fork (.fork
      (.leaf 0x1ac071fea06bfea06a2) (.leaf 0x1ffffe7ff9e67ff9e60)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x14287f45147f45147ec)) (.leaf 0x1fe8365750405750410))
      (.fork (.fork (.leaf 0x74e8ef00796f007968) (.leaf 0x1000000000000000000))
      (.leaf 0x74e8e000000f1c7969)))) (.fork (.fork (.fork (.fork (.leaf 0x17c800a28a00a28a0)
      (.leaf 0x100000000000000)) (.leaf 0x18f1f00000019e3ae85)) (.fork (.fork
      (.leaf 0x3ffe0016da0016da2) (.leaf 0xf4006000000f34054b)) (.leaf 0x15ab7f5d75ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x19e40719e40706))
      (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000) (.leaf 0x1fe837d01451d014510)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ffffe0000000000000) (.leaf 0x10000000000000))
      (.leaf 0x33f0067ff8067ff84)) (.fork (.fork (.leaf 0x7cf8e51e08251e0824)
      (.leaf 0x33d0000000043fa95)) (.leaf 0x15ab7f5d75ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1fff81ffff800000003) (.leaf 0xf14514f145148)) (.leaf 0x7359447359448)) (.fork (.fork
      (.leaf 0x100000) (.leaf 0x15ab7f5d75ff5d75fe8)) (.leaf 0x3ffe0019e60019e62)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10) (.leaf 0x1fff81ffff81ffff802)) (.leaf 0x1af5f186a20986a2088))
      (.fork (.fork (.leaf 0x33f0066f38066f384) (.leaf 0x100000000000000000))
      (.leaf 0x1035d00000016cbaab1))) (.fork (.fork (.fork (.leaf 0x40f8b69a78f69a78f0)
      (.leaf 0x1fffff87e61987e6180)) (.leaf 0x1000000000)) (.fork (.leaf 0x1e3c7fe79e7e0000005)
      (.leaf 0x1af4035af40342))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x60c0e6180066180068)
      (.leaf 0x1fffffafef3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x5bfae05bfaf0)) (.leaf 0x66f38066f384))) (.fork (.fork
      (.fork (.leaf 0xf48067359447359448) (.leaf 0x1000000000000000)) (.leaf 0x40f8a00000169a78f1))
      (.fork (.fork (.leaf 0x3ffe0019e60019e62) (.leaf 0x18c0700000019e20687))
      (.leaf 0x1e3c7fe79e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1af5f186a20986a2088)
      (.leaf 0x18f1f00000019e3ae85)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0x1035d16cbaab6cbaab0) (.leaf 0x1ffffff81ffff81ffe0)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0xbd7ecbaebfebaebff0)) (.leaf 0x7cf8e51e08251e0824))
      (.fork (.leaf 0x1fc037af4035af40342) (.leaf 0x33f0000000067ff85))))))

/-- A part of `table0_0`. -/
def table0_0_17 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0000000)
      (.leaf 0x7cf8e7801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x15ab7f5d75fe0000009)
      (.leaf 0x1f94015f940142)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x74e8ed1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x1035d00000016cbaab1)) (.fork
      (.fork (.leaf 0x3ffe0016da0016da2) (.leaf 0x7400e000000f1c016b))
      (.leaf 0x15ab7f5d75ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x74806000000f145149)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0x7c00ff9e01ff9e01e2) (.leaf 0x1ffffff81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x1e3c7fe79e7fe79e7e4)) (.leaf 0x1af5f186a20986a2088))
      (.fork (.leaf 0x18f1f1981ae9981ae84) (.leaf 0x3fda00000005bfaf1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4) (.leaf 0xbd780baeb80baeb812)) (.leaf 0x7cf8e7801867801864)) (.fork
      (.fork (.leaf 0x1e8e03d9c603d9c68) (.leaf 0x40000000000000000))
      (.leaf 0x7c00e000001f9e01e3))) (.fork (.fork (.fork (.leaf 0x1035d16cbaab6cbaab0)
      (.leaf 0x1fffffd7f6dbd7f6da0)) (.leaf 0x400000000)) (.fork (.fork
      (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x1c79601c7968)) (.leaf 0x1981ae9981ae84)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003) (.leaf 0xf1c796f1c7968))
      (.leaf 0xd1c692d1c6928)) (.fork (.fork (.leaf 0x40000) (.leaf 0x15ab7f5d75ff5d75fe8))
      (.leaf 0x3ffe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x1af5f186a20986a2088)
      (.leaf 0xf8a00000001a78f1)) (.leaf 0x15ab7f5d75ff5d75fe8)) (.fork (.leaf 0x3fda05bfae05bfaf0)
      (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7e00007e00007ec) (.leaf 0x1e8e00000003dfd69)) (.leaf 0x7c00fa9e01da9e01c2)) (.fork
      (.fork (.leaf 0x4000) (.leaf 0xbd7ecbaebfebaebff0)) (.leaf 0x1fe8365750405750410))) (.fork
      (.fork (.fork (.leaf 0x7cf8e51e08251e0824) (.leaf 0x1031d00000010c3aa95))
      (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork (.leaf 0x18f1f19e3ae99e3ae84)
      (.leaf 0x1ffffe7819e67819e60)) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xbc0249240509240502) (.leaf 0x1fffff87e61987e6180)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x4baaa04baab0)) (.leaf 0xf01d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x19e0318e4d318e4d304) (.leaf 0x4000000000000000))
      (.leaf 0x1ac070000001fea06a3)) (.fork (.leaf 0x1fe837d01451d014510)
      (.leaf 0x15ab7f5d75ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1830700618600618600) (.leaf 0x40000000000000)) (.leaf 0x1e8e03dfd603dfd68)) (.fork
      (.fork (.leaf 0x1fe8365750405750410) (.leaf 0x1fc036000001ff40743))
      (.leaf 0x1e3c7fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003)
      (.leaf 0xf34054f34054a)) (.leaf 0x18e4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1fe837d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x1fff81ffff81ffff802)) (.leaf 0x7cf8e51e08251e0824)) (.fork (.fork
      (.leaf 0xf4806f01d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x18f1f00000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x1ac071fea06bfea06a2) (.leaf 0x1fffffafef3dafef3c0))
      (.leaf 0x4000000000)) (.fork (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x1a9e01da9e01c2))))))

/-- A part of `table0_0`. -/
def table0_0_18 : Bank ℕ :=
  .fork table0_0_16 table0_0_17

/-- A part of `table0_0`. -/
def table0_0_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x3fda00000005bfaf1))
      (.leaf 0x7c00fd1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x15ab7f5d75ff5d75fe8))
      (.leaf 0x7cf8e29e10429e1044))) (.fork (.fork (.fork (.leaf 0x1fe8378744118744110)
      (.leaf 0x18e0300000019e18605)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0x19e0319e5d719e5d704) (.leaf 0x1fffffa80f3da80f3c0)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x10a1710c20290c20284) (.leaf 0x1fffffafef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xbd7ecbaebfe0000011) (.leaf 0x19f86019f878))
      (.leaf 0x1681aab681aab0))) (.fork (.fork (.fork (.leaf 0x18f1f19632c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x3ffe0019e60019e62)
      (.leaf 0x1e3c7fe79e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fc001f80001f800000) (.leaf 0x20000000000000)) (.leaf 0x3fda05bfae05bfaf0)) (.fork
      (.fork (.leaf 0x7cf8e29e10429e1044) (.leaf 0x31f0000000063ae85))
      (.leaf 0xbd7ecbaebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003)
      (.leaf 0x1ff4075ff40742)) (.leaf 0x19632c99632c84)) (.fork (.fork (.leaf 0x200000)
      (.leaf 0xbd7ecbaebfebaebff0)) (.leaf 0x3ffe0019e60019e62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20) (.leaf 0xbd780baeb80baeb812)) (.leaf 0x1fe8378744118744110)) (.fork (.fork
      (.leaf 0x1035d1681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x19e0300000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x1fc037ff4075ff40742) (.leaf 0x1fffffd7f6dbd7f6da0))
      (.leaf 0x2000000000)) (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x1d1e01bd1e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0xbd7ecbaebfebaebff0))
      (.leaf 0x1af5f1a80a29a80a288)) (.fork (.fork (.leaf 0x3fda05b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x7c00e000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0xf4806f35d54f35d548) (.leaf 0x1ffffe57f0c257f0c20)) (.leaf 0x200000000)) (.fork
      (.fork (.leaf 0xbd7ecbaebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x1981d71981d704))))
      (.fork (.fork (.fork (.fork (.leaf 0x142813451401451400c) (.leaf 0x19e18619e18604))
      (.leaf 0x129a70d29a70d0)) (.fork (.fork (.leaf 0x20000) (.leaf 0x1e3c7fe79e7fe79e7e4))
      (.leaf 0x3ffe000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x1af5f02ea8202ea8208)
      (.leaf 0x1e8a000000019f879)) (.leaf 0x1e3c7fe79e7fe79e7e4)) (.fork
      (.leaf 0x1e8e03dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x18006198006181) (.leaf 0x74e8e000000f1c7969)) (.leaf 0xbd7ecbaebfe0000011)) (.fork
      (.fork (.leaf 0x7c00ff9e01ff9e01e2) (.leaf 0x1ffffff81ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x1e3c7fe79e7fe79e7e4))
      (.leaf 0x1af5f02ea8202ea8208)) (.fork (.leaf 0x19e031981d71981d704)
      (.leaf 0x1e8e00000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x40f8b29a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0xf4806000000f35d549)) (.fork (.fork
      (.leaf 0x3ffe000f3c000f3c2) (.leaf 0x7c006000001f940143)) (.leaf 0xbd7ecbaebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x19e20699e20686))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x1af5f1a80a29a80a288))))))

/-- A part of `table0_0`. -/
def table0_0_20 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7f40647f40642))
      (.leaf 0xbd7ecbaebfe0000011)) (.fork (.fork (.leaf 0x1fc037ff4075ff40742)
      (.leaf 0x1ffffe57f0c257f0c20)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1fff81ffff81ffff802)) (.leaf 0x7cf8e29e10429e1044)) (.fork (.fork
      (.leaf 0x40f8b68078f68078f0) (.leaf 0x800000000000000000)) (.leaf 0x40f8a00000169a78f1))))
      (.fork (.fork (.fork (.fork (.leaf 0x50a0e0145140145140) (.leaf 0x80000000000000))
      (.leaf 0x19e0300000019e5d705)) (.fork (.fork (.leaf 0x1af5f02ea8202ea8208)
      (.leaf 0x1ac030000001fe00603)) (.leaf 0x1e3c7fe79e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1fff81ffff800000003) (.leaf 0x1fe0061fe00602)) (.leaf 0x5af2c05af2d0)) (.fork
      (.leaf 0x800000) (.leaf 0x1af5f1a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c3801861801861812) (.leaf 0x19e3ae99e3ae84)) (.leaf 0x1fc0367f40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x14287f45147f45147ec)) (.leaf 0x1af5f02ea8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x7cf8e29e10429e1044) (.leaf 0x3fda00000005bfaf1))
      (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork (.leaf 0x40f8b69a78f69a78f0)
      (.leaf 0x1ffffe7819e67819e60)) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e0319e5d719e5d704) (.leaf 0x1ffffe7ff9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x43fa8043fa94)) (.leaf 0x168078f68078f0)))
      (.fork (.fork (.fork (.leaf 0x3fda05af2c05af2d0) (.leaf 0x8000000000000000))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x1af5f1a80a29a80a288)
      (.leaf 0xbd7ecbaebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f80001f80001f810) (.leaf 0x7cf8e7801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xbd7ecbaebfe0000011) (.leaf 0xf1c016f1c016a)) (.leaf 0x676d80676d84))) (.fork (.fork
      (.fork (.leaf 0x1035d06cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x74e8e000000f1c7969))
      (.fork (.fork (.leaf 0x3ffe000f3c000f3c2) (.leaf 0x19c0300000019e40707))
      (.leaf 0xbd7ecbaebfebaebff0)))) (.fork (.fork (.fork (.fork (.leaf 0x2809242809241)
      (.leaf 0x40e8a0000006187879)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0xf4806f35d54f35d548) (.leaf 0x1fffffa80f3da80f3c0)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x15ab7f5d75ff5d75fe8)) (.leaf 0x1fe8378744118744110))
      (.fork (.leaf 0x1ac071d6a04bd6a04a2) (.leaf 0x33f0000000067ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0x1fff81ffff81ffff802)) (.leaf 0x7cf8e7801867801864)) (.fork
      (.fork (.leaf 0x33f00676d80676d84) (.leaf 0x80000000000000000))
      (.leaf 0xf4806000000f35d549))) (.fork (.fork (.fork (.leaf 0x74e8ef1c796f1c7968)
      (.leaf 0x1fffffd7f6dbd7f6da0)) (.leaf 0x800000000)) (.fork (.leaf 0xbd7ecbaebfe0000011)
      (.leaf 0x1d6a04bd6a04a2)))) (.fork (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003)
      (.leaf 0x6187866187878)) (.leaf 0x6cb8a26cb8a30)) (.fork (.fork (.leaf 0x80000)
      (.leaf 0xbd7ecbaebfebaebff0)) (.leaf 0x3ffe000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x1fe8378744118744110) (.leaf 0xe8e00000001c7969)) (.leaf 0xbd7ecbaebfebaebff0))
      (.fork (.leaf 0x33f0067ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table0_0`. -/
def table0_0_21 : Bank ℕ :=
  .fork table0_0_19 table0_0_20

/-- A part of `table0_0`. -/
def table0_0_22 : Bank ℕ :=
  .fork table0_0_18 table0_0_21

/-- A part of `table0_1`. -/
def table0_1_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x15ab7f5d75ff5d75fe8))
      (.leaf 0x1fe837d01451d014510)) (.fork (.fork (.leaf 0x1e8e03d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1ac070000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x18f1f19e3ae99e3ae84) (.leaf 0x7f3d67ff9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.fork (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x63ae8063ae84)) (.leaf 0xf00796f007968))))
      (.fork (.fork (.fork (.fork (.leaf 0xa5480a28a00a28a012) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x1ac0707ea0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x6307fe79e7fe79e7e4))
      (.leaf 0x3ffe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x1fe8365750405750410)
      (.leaf 0x35d000000004baab1)) (.leaf 0x1e3c7fe79e7fe79e7e4)) (.fork
      (.leaf 0x74e8ef1c796f1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7e00007e0001) (.leaf 0x7ea0627ea0622)) (.leaf 0x15ab7f5d75fe0000009)) (.fork (.fork
      (.leaf 0x1ac071fea06bfea06a2) (.leaf 0x19cfba7ff9e67ff9e60)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x14287f45147f45147ec)) (.leaf 0x1fe8365750405750410))
      (.fork (.fork (.leaf 0x74e8ef00796f007968) (.leaf 0x1000000000000000000))
      (.leaf 0x74e8e000000f1c7969)))) (.fork (.fork (.fork (.fork (.leaf 0x17c800a28a00a28a0)
      (.leaf 0x100000000000000)) (.leaf 0x18f1f00000019e3ae85)) (.fork (.fork
      (.leaf 0x3ffe0016da0016da2) (.leaf 0xf4006000000f34054b)) (.leaf 0x15ab7f5d75ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x19e40719e40706))
      (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000) (.leaf 0x1fe837d01451d014510)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ffffe0000000000000) (.leaf 0x10000000000000))
      (.leaf 0x33f0067ff8067ff84)) (.fork (.fork (.leaf 0x7cf8e51e08251e0824)
      (.leaf 0x33d0000000043fa95)) (.leaf 0x15ab7f5d75ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1fff81ffff800000003) (.leaf 0xf14514f145148)) (.leaf 0x7359447359448)) (.fork (.fork
      (.leaf 0x100000) (.leaf 0x1529575d75ff5d75fe8)) (.leaf 0x3ffe0019e60019e62)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10) (.leaf 0x7f381ffff81ffff802)) (.leaf 0x1af5f186a20986a2088))
      (.fork (.fork (.leaf 0x33f0066f38066f384) (.leaf 0x100000000000000000))
      (.leaf 0x1035d00000016cbaab1))) (.fork (.fork (.fork (.leaf 0x40f8b69a78f69a78f0)
      (.leaf 0x771ff87e61987e6180)) (.leaf 0x1000000000)) (.fork (.leaf 0x1e3c7fe79e7e0000005)
      (.leaf 0x1af4035af40342))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x60c0e6180066180068)
      (.leaf 0x1fbf7fafef3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x5bfae05bfaf0)) (.leaf 0x66f38066f384))) (.fork (.fork
      (.fork (.leaf 0xf48067359447359448) (.leaf 0x1000000000000000)) (.leaf 0x40f8a00000169a78f1))
      (.fork (.fork (.leaf 0x3ffe0019e60019e62) (.leaf 0x18c0700000019e20687))
      (.leaf 0x1e3c7fe79e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1af5f186a20986a2088)
      (.leaf 0x18b1700000019e3ae85)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0x1035d16cbaab6cbaab0) (.leaf 0x18cefff81ffff81ffe0)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0xb55c4baebfebaebff0)) (.leaf 0x7cf8e51e08251e0824))
      (.fork (.leaf 0x1fc037af4035af40342) (.leaf 0x33f0000000067ff85))))))

/-- A part of `table0_1`. -/
def table0_1_24 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0000000)
      (.leaf 0x7cf8e7801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x15ab7f5d75fe0000009)
      (.leaf 0x1f94015f940142)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x74e8ed1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x1035d00000016cbaab1)) (.fork
      (.fork (.leaf 0x3ffe0016da0016da2) (.leaf 0x7400e000000f1c016b))
      (.leaf 0x15ab7f5d75ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x74806000000f145149)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0x7c00ff9e01ff9e01e2) (.leaf 0x771fff81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x6307fe79e7fe79e7e4)) (.leaf 0x1af5f186a20986a2088))
      (.fork (.leaf 0x18f1f1981ae9981ae84) (.leaf 0x3fda00000005bfaf1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4) (.leaf 0xbd780baeb80baeb812)) (.leaf 0x7cf8e7801867801864)) (.fork
      (.fork (.leaf 0x1e8e03d9c603d9c68) (.leaf 0x40000000000000000))
      (.leaf 0x7c00e000001f9e01e3))) (.fork (.fork (.fork (.leaf 0x1035d16cbaab6cbaab0)
      (.leaf 0x1fffedd7f6dbd7f6da0)) (.leaf 0x400000000)) (.fork (.fork
      (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x1c79601c7968)) (.leaf 0x1981ae9981ae84)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003) (.leaf 0xf1c796f1c7968))
      (.leaf 0xd1c692d1c6928)) (.fork (.fork (.leaf 0x40000) (.leaf 0x108a7f5d75ff5d75fe8))
      (.leaf 0x3ffe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x1af5f186a20986a2088)
      (.leaf 0xf8a00000001a78f1)) (.leaf 0x15ab7f5d75ff5d75fe8)) (.fork (.leaf 0x3fda05bfae05bfaf0)
      (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7e00007e00007ec) (.leaf 0x1e8e00000003dfd69)) (.leaf 0x7c00fa9e01da9e01c2)) (.fork
      (.fork (.leaf 0x4000) (.leaf 0x9c7a8baebfebaebff0)) (.leaf 0x1fe8365750405750410))) (.fork
      (.fork (.fork (.leaf 0x7cf8e51e08251e0824) (.leaf 0x1031d00000010c3aa95))
      (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork (.leaf 0x18f1f19e3ae99e3ae84)
      (.leaf 0x1779d67819e67819e60)) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xbc0249240509240502) (.leaf 0x7f3d787e61987e6180)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x4baaa04baab0)) (.leaf 0xf01d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x19e0318e4d318e4d304) (.leaf 0x4000000000000000))
      (.leaf 0x1ac070000001fea06a3)) (.fork (.leaf 0x1fe837d01451d014510)
      (.leaf 0x15ab7f5d75ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1830700618600618600) (.leaf 0x40000000000000)) (.leaf 0x1e8e03dfd603dfd68)) (.fork
      (.fork (.leaf 0x1fe8365750405750410) (.leaf 0x1fc024000001ff40743))
      (.leaf 0x1e3c7fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003)
      (.leaf 0xf34054f34054a)) (.leaf 0x18e4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1fe837d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x7f381ffff81ffff802)) (.leaf 0x7cf8e51e08251e0824)) (.fork (.fork
      (.leaf 0xf4806f01d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x18f1f00000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x1ac071fea06bfea06a2) (.leaf 0xf75d7afef3dafef3c0))
      (.leaf 0x4000000000)) (.fork (.leaf 0x15ab7f5d75fe0000009) (.leaf 0x1a9e01da9e01c2))))))

/-- A part of `table0_1`. -/
def table0_1_25 : Bank ℕ :=
  .fork table0_1_23 table0_1_24

/-- A part of `table0_1`. -/
def table0_1_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x3fda00000005bfaf1))
      (.leaf 0x7c00fd1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x108a7f5d75ff5d75fe8))
      (.leaf 0x7cf8e29e10429e1044))) (.fork (.fork (.fork (.leaf 0x1fe8378744118744110)
      (.leaf 0x18e0300000019e18605)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0x19e0319e5d719e5d704) (.leaf 0x19cfbba80f3da80f3c0)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x10a1710c20290c20284) (.leaf 0x1adebbafef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xbd7ecbaebfe0000011) (.leaf 0x19f86019f878))
      (.leaf 0x1681aab681aab0))) (.fork (.fork (.fork (.leaf 0x18f1f19632c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x3ffe0019e60019e62)
      (.leaf 0x1e3c7fe79e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fc001f80001f800000) (.leaf 0x20000000000000)) (.leaf 0x3fda05bfae05bfaf0)) (.fork
      (.fork (.leaf 0x7cf8e29e10429e1044) (.leaf 0x31f0000000063ae85))
      (.leaf 0xbd7ecbaebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003)
      (.leaf 0x1ff4075ff40742)) (.leaf 0x19632c99632c84)) (.fork (.fork (.leaf 0x200000)
      (.leaf 0xb55c4baebfebaebff0)) (.leaf 0x3ffe0019e60019e62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20) (.leaf 0xbd780baeb80baeb812)) (.leaf 0x1fe8378744118744110)) (.fork (.fork
      (.leaf 0x1035d1681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x19e0300000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x1fc037ff4075ff40742) (.leaf 0x1779d7d7f6dbd7f6da0))
      (.leaf 0x2000000000)) (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x1d1e01bd1e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0xbd7ecbaebfebaebff0))
      (.leaf 0x1af5f1a80a29a80a288)) (.fork (.fork (.leaf 0x3fda05b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x7c00e000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0xf4806f35d54f35d548) (.leaf 0x1adeba57f0c257f0c20)) (.leaf 0x200000000)) (.fork
      (.fork (.leaf 0xbd7ecbaebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x1981d71981d704))))
      (.fork (.fork (.fork (.fork (.leaf 0x142813451401451400c) (.leaf 0x19e18619e18604))
      (.leaf 0x129a70d29a70d0)) (.fork (.fork (.leaf 0x20000) (.leaf 0x1c2c3be79e7fe79e7e4))
      (.leaf 0x3ffe000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x1af5f02ea8202ea8208)
      (.leaf 0x1e8a000000019f879)) (.leaf 0x1e3c7fe79e7fe79e7e4)) (.fork
      (.leaf 0x1e8e03dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x18006198006181) (.leaf 0x70e0e000000f1c7969)) (.leaf 0xbd7ecbaebfe0000011)) (.fork
      (.fork (.leaf 0x7c00ff9e01ff9e01e2) (.leaf 0x1fffedf81ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x1c2c3be79e7fe79e7e4))
      (.leaf 0x1af5f02ea8202ea8208)) (.fork (.leaf 0x19e031981d71981d704)
      (.leaf 0x1e8e00000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x40f8b29a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0xf4806000000f35d549)) (.fork (.fork
      (.leaf 0x3ffe000f3c000f3c2) (.leaf 0x7c006000001f940143)) (.leaf 0xbd7ecbaebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x19e20699e20686))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x1af5f1a80a29a80a288))))))

/-- A part of `table0_1`. -/
def table0_1_27 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7f40647f40642))
      (.leaf 0xbd7ecbaebfe0000011)) (.fork (.fork (.leaf 0x1fc037ff4075ff40742)
      (.leaf 0x18cefe57f0c257f0c20)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1ade81ffff81ffff802)) (.leaf 0x7cf8e29e10429e1044)) (.fork (.fork
      (.leaf 0x40f8b68078f68078f0) (.leaf 0x800000000000000000)) (.leaf 0x40f8a00000169a78f1))))
      (.fork (.fork (.fork (.fork (.leaf 0x50a0e0145140145140) (.leaf 0x80000000000000))
      (.leaf 0x19e0300000019e5d705)) (.fork (.fork (.leaf 0x1af5f02ea8202ea8208)
      (.leaf 0x1ac030000001fe00603)) (.leaf 0x1e3c7fe79e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1fff81ffff800000003) (.leaf 0x1fe0061fe00602)) (.leaf 0x5af2c05af2d0)) (.fork
      (.leaf 0x800000) (.leaf 0x1af5f1a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c3801861801861812) (.leaf 0x19e3ae99e3ae84)) (.leaf 0x1fc0367f40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x14287f45147f45147ec)) (.leaf 0x1af5f02ea8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x7cf8e29e10429e1044) (.leaf 0x3fc800000005bfaf1))
      (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork (.leaf 0x40f8b69a78f69a78f0)
      (.leaf 0xf75d67819e67819e60)) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e0319e5d719e5d704) (.leaf 0x1fbf7e7ff9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.fork (.leaf 0x1e3c7fe79e7e0000005) (.leaf 0x43fa8043fa94)) (.leaf 0x168078f68078f0)))
      (.fork (.fork (.fork (.leaf 0x3fda05af2c05af2d0) (.leaf 0x8000000000000000))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x1af5f1a80a29a80a288)
      (.leaf 0xbd7ecbaebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3f80001f80001f810) (.leaf 0x7cf8e7801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xbd7ecbaebfe0000011) (.leaf 0xf1c016f1c016a)) (.leaf 0x676d80676d84))) (.fork (.fork
      (.fork (.leaf 0x1035d06cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x74e8e000000f1c7969))
      (.fork (.fork (.leaf 0x3ffe000f3c000f3c2) (.leaf 0x19c0300000019e40707))
      (.leaf 0xbd7ecbaebfebaebff0)))) (.fork (.fork (.fork (.fork (.leaf 0x2809242809241)
      (.leaf 0x40e8a0000006187879)) (.leaf 0x1fff81ffff81ffff802)) (.fork (.fork
      (.leaf 0xf4806f35d54f35d548) (.leaf 0x1ceebba80f3da80f3c0)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x1529575d75ff5d75fe8)) (.leaf 0x1fe8378744118744110))
      (.fork (.leaf 0x1ac071d6a04bd6a04a2) (.leaf 0x33f0000000067ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0x1ade81ffff81ffff802)) (.leaf 0x7cf8e7801867801864)) (.fork
      (.fork (.leaf 0x33f00676d80676d84) (.leaf 0x80000000000000000))
      (.leaf 0xf4806000000f35d549))) (.fork (.fork (.fork (.leaf 0x74e8ef1c796f1c7968)
      (.leaf 0x1ceebbd7f6dbd7f6da0)) (.leaf 0x800000000)) (.fork (.leaf 0xbd7ecbaebfe0000011)
      (.leaf 0x1d6a04bd6a04a2)))) (.fork (.fork (.fork (.fork (.leaf 0x1fff81ffff800000003)
      (.leaf 0x6187866187878)) (.leaf 0x6cb8a26cb8a30)) (.fork (.fork (.leaf 0x80000)
      (.leaf 0x9c7a8baebfebaebff0)) (.leaf 0x3ffe000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x1fe8378744118744110) (.leaf 0xe8e00000001c7969)) (.leaf 0xbd7ecbaebfebaebff0))
      (.fork (.leaf 0x33f0067ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table0_1`. -/
def table0_1_28 : Bank ℕ :=
  .fork table0_1_26 table0_1_27

/-- A part of `table0_1`. -/
def table0_1_29 : Bank ℕ :=
  .fork table0_1_25 table0_1_28

/-- A part of `table0_2`. -/
def table0_2_30 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x1fe837501451d014510)) (.fork (.fork (.leaf 0x188601d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1ac070000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x18f1f11c3ae99e3ae84) (.leaf 0x7f1d67df9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x43ae8063ae84)) (.leaf 0x700796f007968))))
      (.fork (.fork (.fork (.fork (.leaf 0xa5080208a00a28a012) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x1ac0707ca0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x63077659e7fe79e7e4))
      (.leaf 0x39f60016da0016da2))) (.fork (.fork (.fork (.leaf 0x1fe8365550405750410)
      (.leaf 0x31d000000004baab1)) (.leaf 0x1e3877659e7fe79e7e4)) (.fork
      (.leaf 0x7488671c796f1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5e00007e0001) (.leaf 0x7ca0627ea0622)) (.leaf 0x15a9775d75fe0000009)) (.fork (.fork
      (.leaf 0x1ac0717ca06bfea06a2) (.leaf 0x19c9b27df9e67ff9e60)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x14287745147f45147ec)) (.leaf 0x1fe8365550405750410))
      (.fork (.fork (.leaf 0x74886700796f007968) (.leaf 0x1000000000000000000))
      (.leaf 0x74886000000f1c7969)))) (.fork (.fork (.fork (.fork (.leaf 0x11c000a28a00a28a0)
      (.leaf 0x100000000000000)) (.leaf 0x18f1f00000019e3ae85)) (.fork (.fork
      (.leaf 0x39f60016da0016da2) (.leaf 0xf4006000000f34054b)) (.leaf 0x15a9775d75ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1e3877659e7e0000005) (.leaf 0x0)) (.leaf 0x1d6d203d6d28))
      (.fork (.leaf 0x1000000) (.leaf 0x1fe837501451d014510)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1ff9f60000000000000) (.leaf 0x10000000000000))
      (.leaf 0x31f0047ff8067ff84)) (.fork (.fork (.leaf 0x7c98651e08251e0824)
      (.leaf 0x31d0000000043fa95)) (.leaf 0x15a9775d75ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1ff9817dff800000003) (.leaf 0x714514f145148)) (.leaf 0x7159447359448)) (.fork (.fork
      (.leaf 0x100000) (.leaf 0x1529575d75ff5d75fe8)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10) (.leaf 0x0)) (.leaf 0x1af1f104a20986a2088)) (.fork (.fork
      (.leaf 0x31f0046f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x1031d00000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x4098369a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x1e3877659e7e0000005) (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x608066180066180068) (.leaf 0x1fb9772def3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x15a9775d75fe0000009) (.leaf 0x5bfae05bfaf0)) (.leaf 0x46f38066f384))) (.fork (.fork
      (.fork (.leaf 0xf48067159447359448) (.leaf 0x1000000000000000)) (.leaf 0x4098200000169a78f1))
      (.fork (.fork (.leaf 0x39f60019e60019e62) (.leaf 0x18c0700000019e20687))
      (.leaf 0x1e3877659e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1af1f104a20986a2088)
      (.leaf 0x18b1700000019e3ae85)) (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork
      (.leaf 0x1031d16cbaab6cbaab0) (.leaf 0x18c8f7781ffff81ffe0)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0xb51c438ebfebaebff0)) (.leaf 0x7c98651e08251e0824))
      (.fork (.leaf 0x1fc0372d4035af40342) (.leaf 0x31f0000000067ff85))))))

/-- A part of `table0_2`. -/
def table0_2_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17dfffe0000000) (.leaf 0x0))
      (.leaf 0x4000000)) (.fork (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x1794015f940142))
      (.leaf 0x1d9c603d9c68))) (.fork (.fork (.fork (.leaf 0x7488651c692d1c6928)
      (.leaf 0x400000000000000)) (.leaf 0x1031d00000016cbaab1)) (.fork (.fork
      (.leaf 0x39f60016da0016da2) (.leaf 0x74006000000f1c016b)) (.leaf 0x0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5010c25010c21) (.leaf 0x74806000000f145149)) (.leaf 0x1ff9817dff81ffff802))
      (.fork (.fork (.leaf 0x7c00779e01ff9e01e2) (.leaf 0x771f7781ffff81ffe0))
      (.leaf 0x40000000000))) (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x0))
      (.leaf 0x1af1f104a20986a2088)) (.fork (.leaf 0x18f1f1181ae9981ae84)
      (.leaf 0x39d200000005bfaf1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4)
      (.leaf 0xbd18038eb80baeb812)) (.leaf 0x7c9867801867801864)) (.fork (.fork
      (.leaf 0x188601d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7c006000001f9e01e3)))
      (.fork (.fork (.fork (.leaf 0x1031d16cbaab6cbaab0) (.leaf 0x1ff9e555f6dbd7f6da0))
      (.leaf 0x400000000)) (.fork (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x1c79601c7968))
      (.leaf 0x1181ae9981ae84)))) (.fork (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x71c796f1c7968)) (.leaf 0x51c692d1c6928)) (.fork (.fork (.leaf 0x40000)
      (.leaf 0x1088775d75ff5d75fe8)) (.leaf 0x39f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1af1f104a20986a2088) (.leaf 0x0)) (.leaf 0x15a9775d75ff5d75fe8)) (.fork
      (.leaf 0x39d205bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7600007e00007ec) (.leaf 0x188600000003dfd69)) (.leaf 0x7c00729e01da9e01c2))
      (.fork (.fork (.leaf 0x4000) (.leaf 0x9c1a038ebfebaebff0)) (.leaf 0x1fe8365550405750410)))
      (.fork (.fork (.fork (.leaf 0x7c98651e08251e0824) (.leaf 0x1031d00000010c3aa95))
      (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork (.leaf 0x18f1f11c3ae99e3ae84)
      (.leaf 0x1779d67819e67819e60)) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xbc0241040509240502) (.leaf 0x0)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x1e3877659e7e0000005) (.leaf 0x4baaa04baab0)) (.leaf 0x701d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x19e0310c4d318e4d304) (.leaf 0x0)) (.leaf 0x1ac070000001fea06a3)) (.fork
      (.leaf 0x1fe837501451d014510) (.leaf 0x15a9775d75ff5d75fe8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1830700418600618600) (.leaf 0x40000000000000)) (.leaf 0x188601dfd603dfd68))
      (.fork (.fork (.leaf 0x1fe8365550405750410) (.leaf 0x1fc024000001ff40743))
      (.leaf 0x1e3877659e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x714054f34054a)) (.leaf 0x10c4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1fe837501451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x7f1817dff81ffff802)) (.leaf 0x7c98651e08251e0824)) (.fork (.fork
      (.leaf 0xf4806701d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x18f1f00000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x1ac0717ca06bfea06a2) (.leaf 0xf71d72def3dafef3c0))
      (.leaf 0x4000000000)) (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x129e01da9e01c2))))))

/-- A part of `table0_2`. -/
def table0_2_32 : Bank ℕ :=
  .fork table0_2_30 table0_2_31

/-- A part of `table0_2`. -/
def table0_2_33 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x0))
      (.leaf 0x7c00751e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1088775d75ff5d75fe8))
      (.leaf 0x7c98629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1fe8370544118744110)
      (.leaf 0x18e0300000019e18605)) (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork
      (.leaf 0x19e0311c5d719e5d704) (.leaf 0x19c9b3280f3da80f3c0)) (.leaf 0x0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10a1710c20290c20284) (.leaf 0x1ad8b32def3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xbd1e438ebfe0000011) (.leaf 0x19f86019f878))
      (.leaf 0x1681aab681aab0))) (.fork (.fork (.fork (.leaf 0x18f1f11432c99632c84) (.leaf 0x0))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x39f60019e60019e62)
      (.leaf 0x1e3877659e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fc001780001f800000) (.leaf 0x20000000000000)) (.leaf 0x39d205bfae05bfaf0)) (.fork
      (.fork (.leaf 0x7c98629e10429e1044) (.leaf 0x31f0000000063ae85))
      (.leaf 0xbd1e438ebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x17d4075ff40742)) (.leaf 0x11432c99632c84)) (.fork (.fork (.leaf 0x200000)
      (.leaf 0xb51c438ebfebaebff0)) (.leaf 0x39f60019e60019e62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20) (.leaf 0xbd18038eb80baeb812)) (.leaf 0x1fe8370544118744110)) (.fork (.fork
      (.leaf 0x1031d1681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x19e0300000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x1fc0377d4075ff40742) (.leaf 0x0)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x1e3877659e7e0000005) (.leaf 0x151e01bd1e01a2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2) (.leaf 0xbd1e438ebfebaebff0)) (.leaf 0x1af1f1280a29a80a288)) (.fork
      (.fork (.leaf 0x39d205b9a605b9a70) (.leaf 0x20000000000000000))
      (.leaf 0x7c006000001f9e01e3))) (.fork (.fork (.fork (.leaf 0xf4806715d54f35d548)
      (.leaf 0x1ad8b255f0c257f0c20)) (.leaf 0x200000000)) (.fork (.fork
      (.leaf 0xbd1e438ebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x142813451401451400c) (.leaf 0x0)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x1c2833659e7fe79e7e4)) (.leaf 0x39f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1af1f02ca8202ea8208) (.leaf 0x0)) (.leaf 0x1e3877659e7fe79e7e4)) (.fork
      (.leaf 0x188601dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10006198006181) (.leaf 0x70806000000f1c7969)) (.leaf 0xbd1e438ebfe0000011)) (.fork
      (.fork (.leaf 0x7c00779e01ff9e01e2) (.leaf 0x1ff9e5781ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x1c2833659e7fe79e7e4))
      (.leaf 0x1af1f02ca8202ea8208)) (.fork (.leaf 0x19e031181d71981d704)
      (.leaf 0x188600000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x4098329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0xf4806000000f35d549)) (.fork (.fork
      (.leaf 0x39f6000f3c000f3c2) (.leaf 0x7c006000001f940143)) (.leaf 0xbd1e438ebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x1e3877659e7e0000005) (.leaf 0x11c20699e20686))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x1af1f1280a29a80a288))))))

/-- A part of `table0_2`. -/
def table0_2_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0))
      (.leaf 0xbd1e438ebfe0000011)) (.fork (.fork (.leaf 0x1fc0377d4075ff40742)
      (.leaf 0x18c8f655f0c257f0c20)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1ad8817dff81ffff802)) (.leaf 0x7c98629e10429e1044)) (.fork (.fork
      (.leaf 0x4098368078f68078f0) (.leaf 0x800000000000000000)) (.leaf 0x0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x508060145140145140) (.leaf 0x0)) (.leaf 0x19e0300000019e5d705)) (.fork
      (.fork (.leaf 0x1af1f02ca8202ea8208) (.leaf 0x1ac030000001fe00603))
      (.leaf 0x1e3877659e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x0)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1af1f1280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c1801861801861812) (.leaf 0x11c3ae99e3ae84)) (.leaf 0x1fc0367d40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x14287745147f45147ec)) (.leaf 0x1af1f02ca8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x7c98629e10429e1044) (.leaf 0x39c000000005bfaf1))
      (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork (.leaf 0x4098369a78f69a78f0)
      (.leaf 0xf71d67819e67819e60)) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e0311c5d719e5d704) (.leaf 0x1fb9767df9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.fork (.leaf 0x1e3877659e7e0000005) (.leaf 0x43fa8043fa94)) (.leaf 0x168078f68078f0)))
      (.fork (.fork (.fork (.leaf 0x39d205af2c05af2d0) (.leaf 0x8000000000000000))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x1af1f1280a29a80a288)
      (.leaf 0xbd1e438ebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3980001f80001f810) (.leaf 0x7c9867801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xbd1e438ebfe0000011) (.leaf 0x71c016f1c016a)) (.leaf 0x476d80676d84))) (.fork (.fork
      (.fork (.leaf 0x1031d06cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x74886000000f1c7969))
      (.fork (.fork (.leaf 0x39f6000f3c000f3c2) (.leaf 0x19c0300000019e40707))
      (.leaf 0xbd1e438ebfebaebff0)))) (.fork (.fork (.fork (.fork (.leaf 0x2809242809241)
      (.leaf 0x0)) (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork (.leaf 0xf4806715d54f35d548)
      (.leaf 0x1ce8b3280f3da80f3c0)) (.leaf 0x80000000000))) (.fork (.fork (.fork (.leaf 0x800)
      (.leaf 0x0)) (.leaf 0x1fe8370544118744110)) (.fork (.leaf 0x1ac07154a04bd6a04a2)
      (.leaf 0x31f0000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0x1ad8817dff81ffff802)) (.leaf 0x7c9867801867801864)) (.fork (.fork
      (.leaf 0x31f00476d80676d84) (.leaf 0x80000000000000000)) (.leaf 0xf4806000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x7488671c796f1c7968) (.leaf 0x1ce8b355f6dbd7f6da0))
      (.leaf 0x800000000)) (.fork (.leaf 0xbd1e438ebfe0000011) (.leaf 0x154a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003) (.leaf 0x6187866187878))
      (.leaf 0x6cb8a26cb8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x9c1a038ebfebaebff0))
      (.leaf 0x39f6000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x1fe8370544118744110)
      (.leaf 0x88600000001c7969)) (.leaf 0xbd1e438ebfebaebff0)) (.fork (.leaf 0x31f0047ff8067ff84)
      (.leaf 0x0))))))

/-- A part of `table0_2`. -/
def table0_2_35 : Bank ℕ :=
  .fork table0_2_33 table0_2_34

/-- A part of `table0_2`. -/
def table0_2_36 : Bank ℕ :=
  .fork table0_2_32 table0_2_35

/-- A part of `table0_3`. -/
def table0_3_37 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x1fe837501451d014510)) (.fork (.fork (.leaf 0x188601d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1ac070000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x18f1f11c3ae99e3ae84) (.leaf 0x7f1d67df9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x43ae8063ae84)) (.leaf 0x700796f007968))))
      (.fork (.fork (.fork (.fork (.leaf 0xa5080208a00a28a002) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x1ac0707ca0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x63077659e7fe79e7e4))
      (.leaf 0x39f60016da0016da2))) (.fork (.fork (.fork (.leaf 0x1fe8365550405750410)
      (.leaf 0x31d000000004baab1)) (.leaf 0x1e3877659e7fe79e7e4)) (.fork
      (.leaf 0x7488671c796f1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5e00007e0001) (.leaf 0x7ca0627ea0622)) (.leaf 0x15a9775d75fe0000009)) (.fork (.fork
      (.leaf 0x1ac0717ca06bfea06a2) (.leaf 0x19c9b27df9e67ff9e60)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x14287745147f45147ec)) (.leaf 0x1fe8365550405750410))
      (.fork (.fork (.leaf 0x74886700796f007968) (.leaf 0x1000000000000000000))
      (.leaf 0x74886000000f1c7969)))) (.fork (.fork (.fork (.fork (.leaf 0x11c000a28a00a28a0)
      (.leaf 0x100000000000000)) (.leaf 0x18f1f00000019e3ae85)) (.fork (.fork
      (.leaf 0x39f60016da0016da2) (.leaf 0xf4006000000f34054b)) (.leaf 0x15a9775d75ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1e3877659e7e0000005) (.leaf 0x0)) (.leaf 0x1d6d203d6d28))
      (.fork (.leaf 0x1000000) (.leaf 0x1fe837501451d014510)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1ff9f60000000000000) (.leaf 0x10000000000000))
      (.leaf 0x31f0047ff8067ff84)) (.fork (.fork (.leaf 0x7c98651e08251e0824)
      (.leaf 0x31d0000000043fa95)) (.leaf 0x15a9775d75ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1ff9817dff800000003) (.leaf 0x714514f145148)) (.leaf 0x7159447359448)) (.fork (.fork
      (.leaf 0x100000) (.leaf 0x1529575d75ff5d75fe8)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10) (.leaf 0x0)) (.leaf 0x1af1f104a20986a2088)) (.fork (.fork
      (.leaf 0x31f0046f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x1031d00000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x4098369a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x1e3877659e7e0000005) (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x608066180066180068) (.leaf 0x1fb9772def3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x15a9775d75fe0000009) (.leaf 0x5bfae05bfaf0)) (.leaf 0x46f38066f384))) (.fork (.fork
      (.fork (.leaf 0xf48067159447359448) (.leaf 0x1000000000000000)) (.leaf 0x4098200000169a78f1))
      (.fork (.fork (.leaf 0x39f60019e60019e62) (.leaf 0x18c0700000019e20687))
      (.leaf 0x1e3877659e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1af1f104a20986a2088)
      (.leaf 0x18b1700000019e3ae85)) (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork
      (.leaf 0x1031d16cbaab6cbaab0) (.leaf 0x18c8f7781ffff81ffe0)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0xb51c438ebfebaebff0)) (.leaf 0x7c98651e08251e0824))
      (.fork (.leaf 0x1fc0372d4035af40342) (.leaf 0x31f0000000067ff85))))))

/-- A part of `table0_3`. -/
def table0_3_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17dfffe0000000) (.leaf 0x0))
      (.leaf 0x4000000)) (.fork (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x1794015f940142))
      (.leaf 0x1d9c603d9c68))) (.fork (.fork (.fork (.leaf 0x7488651c692d1c6928)
      (.leaf 0x400000000000000)) (.leaf 0x1031d00000016cbaab1)) (.fork (.fork
      (.leaf 0x39f60016da0016da2) (.leaf 0x74006000000f1c016b)) (.leaf 0x0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5010c25010c21) (.leaf 0x74806000000f145149)) (.leaf 0x1ff9817dff81ffff802))
      (.fork (.fork (.leaf 0x7c00779e01ff9e01e2) (.leaf 0x771f7781ffff81ffe0))
      (.leaf 0x40000000000))) (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x0))
      (.leaf 0x1af1f104a20986a2088)) (.fork (.leaf 0x18f1f1181ae9981ae84)
      (.leaf 0x39d200000005bfaf1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4)
      (.leaf 0xbd18038eb80baeb812)) (.leaf 0x7c9867801867801864)) (.fork (.fork
      (.leaf 0x188601d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7c006000001f9e01e3)))
      (.fork (.fork (.fork (.leaf 0x1031d16cbaab6cbaab0) (.leaf 0x1ff9e555f6dbd7f6da0))
      (.leaf 0x400000000)) (.fork (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x1c79601c7968))
      (.leaf 0x1181ae9981ae84)))) (.fork (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x71c796f1c7968)) (.leaf 0x51c692d1c6928)) (.fork (.fork (.leaf 0x40000)
      (.leaf 0x1088775d75ff5d75fe8)) (.leaf 0x39f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1af1f104a20986a2088) (.leaf 0x0)) (.leaf 0x15a9775d75ff5d75fe8)) (.fork
      (.leaf 0x39d205bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7600007e00007ec) (.leaf 0x188600000003dfd69)) (.leaf 0x7c00729e01da9e01c2))
      (.fork (.fork (.leaf 0x4000) (.leaf 0x9c1a038ebfebaebff0)) (.leaf 0x1fe8365550405750410)))
      (.fork (.fork (.fork (.leaf 0x7c98651e08251e0824) (.leaf 0x1031d00000010c3aa95))
      (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork (.leaf 0x18f1f11c3ae99e3ae84)
      (.leaf 0x1779d67819e67819e60)) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xbc0241040509240502) (.leaf 0x0)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x1e3877659e7e0000005) (.leaf 0x4baaa04baab0)) (.leaf 0x701d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x19e0310c4d318e4d304) (.leaf 0x0)) (.leaf 0x1ac070000001fea06a3)) (.fork
      (.leaf 0x1fe837501451d014510) (.leaf 0x15a9775d75ff5d75fe8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1830700418600618600) (.leaf 0x40000000000000)) (.leaf 0x188601dfd603dfd68))
      (.fork (.fork (.leaf 0x1fe8365550405750410) (.leaf 0x1fc024000001ff40743))
      (.leaf 0x1e3877659e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x714054f34054a)) (.leaf 0x10c4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1fe837501451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x7f1817dff81ffff802)) (.leaf 0x7c98651e08251e0824)) (.fork (.fork
      (.leaf 0xf4806701d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x18f1f00000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x1ac0717ca06bfea06a2) (.leaf 0xf71d72def3dafef3c0))
      (.leaf 0x4000000000)) (.fork (.leaf 0x15a9775d75fe0000009) (.leaf 0x129e01da9e01c2))))))

/-- A part of `table0_3`. -/
def table0_3_39 : Bank ℕ :=
  .fork table0_3_37 table0_3_38

/-- A part of `table0_3`. -/
def table0_3_40 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x0))
      (.leaf 0x7c00751e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1088775d75ff5d75fe8))
      (.leaf 0x7c98629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1fe8370544118744110)
      (.leaf 0x18e0300000019e18605)) (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork
      (.leaf 0x19e0311c5d719e5d704) (.leaf 0x19c9b3280f3da80f3c0)) (.leaf 0x0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10a1710c20290c20284) (.leaf 0x1ad8b32def3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xbd1e438ebfe0000011) (.leaf 0x19f86019f878))
      (.leaf 0x1681aab681aab0))) (.fork (.fork (.fork (.leaf 0x18f1f11432c99632c84) (.leaf 0x0))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x39f60019e60019e62)
      (.leaf 0x1e3877659e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fc001780001f800000) (.leaf 0x20000000000000)) (.leaf 0x39d205bfae05bfaf0)) (.fork
      (.fork (.leaf 0x7c98629e10429e1044) (.leaf 0x31f0000000063ae85))
      (.leaf 0xbd1e438ebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x17d4075ff40742)) (.leaf 0x11432c99632c84)) (.fork (.fork (.leaf 0x200000)
      (.leaf 0xb51c438ebfebaebff0)) (.leaf 0x39f60019e60019e62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20) (.leaf 0xbd18038eb80baeb812)) (.leaf 0x1fe8370544118744110)) (.fork (.fork
      (.leaf 0x1031d1681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x19e0300000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x1fc0377d4075ff40742) (.leaf 0x0)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x1e3877659e7e0000005) (.leaf 0x151e01bd1e01a2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2) (.leaf 0xbd1e438ebfebaebff0)) (.leaf 0x1af1f1280a29a80a288)) (.fork
      (.fork (.leaf 0x39d205b9a605b9a70) (.leaf 0x20000000000000000))
      (.leaf 0x7c006000001f9e01e3))) (.fork (.fork (.fork (.leaf 0xf4806715d54f35d548)
      (.leaf 0x1ad8b255f0c257f0c20)) (.leaf 0x200000000)) (.fork (.fork
      (.leaf 0xbd1e438ebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1428134514014514004) (.leaf 0x0)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x1c2833659e7fe79e7e4)) (.leaf 0x39f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1af1f02ca8202ea8208) (.leaf 0x0)) (.leaf 0x1e3877659e7fe79e7e4)) (.fork
      (.leaf 0x188601dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10006198006181) (.leaf 0x70806000000f1c7969)) (.leaf 0xbd1e438ebfe0000011)) (.fork
      (.fork (.leaf 0x7c00779e01ff9e01e2) (.leaf 0x1ff9e5781ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x1c2833659e7fe79e7e4))
      (.leaf 0x1af1f02ca8202ea8208)) (.fork (.leaf 0x19e031181d71981d704)
      (.leaf 0x188600000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x4098329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0xf4806000000f35d549)) (.fork (.fork
      (.leaf 0x39f6000f3c000f3c2) (.leaf 0x7c006000001f940143)) (.leaf 0xbd1e438ebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x1e3877659e7e0000005) (.leaf 0x11c20699e20686))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x1af1f1280a29a80a288))))))

/-- A part of `table0_3`. -/
def table0_3_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0))
      (.leaf 0xbd1e438ebfe0000011)) (.fork (.fork (.leaf 0x1fc0377d4075ff40742)
      (.leaf 0x18c8f655f0c257f0c20)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1ad8817dff81ffff802)) (.leaf 0x7c98629e10429e1044)) (.fork (.fork
      (.leaf 0x4098368078f68078f0) (.leaf 0x800000000000000000)) (.leaf 0x0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x508060145140145140) (.leaf 0x0)) (.leaf 0x19e0300000019e5d705)) (.fork
      (.fork (.leaf 0x1af1f02ca8202ea8208) (.leaf 0x1ac030000001fe00603))
      (.leaf 0x1e3877659e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003)
      (.leaf 0x0)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1af1f1280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c1801861801861812) (.leaf 0x11c3ae99e3ae84)) (.leaf 0x1fc0367d40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x14287745147f45147ec)) (.leaf 0x1af1f02ca8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x7c98629e10429e1044) (.leaf 0x39c000000005bfaf1))
      (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork (.leaf 0x4098369a78f69a78f0)
      (.leaf 0xf71d67819e67819e60)) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e0311c5d719e5d704) (.leaf 0x1fb9767df9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.fork (.leaf 0x1e3877659e7e0000005) (.leaf 0x43fa8043fa94)) (.leaf 0x168078f68078f0)))
      (.fork (.fork (.fork (.leaf 0x39d205af2c05af2d0) (.leaf 0x8000000000000000))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x1af1f1280a29a80a288)
      (.leaf 0xbd1e438ebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3980001f80001f810) (.leaf 0x7c9867801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xbd1e438ebfe0000011) (.leaf 0x71c016f1c016a)) (.leaf 0x476d80676d84))) (.fork (.fork
      (.fork (.leaf 0x1031d06cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x74886000000f1c7969))
      (.fork (.fork (.leaf 0x39f6000f3c000f3c2) (.leaf 0x19c0300000019e40707))
      (.leaf 0xbd1e438ebfebaebff0)))) (.fork (.fork (.fork (.fork (.leaf 0x2809242809241)
      (.leaf 0x0)) (.leaf 0x1ff9817dff81ffff802)) (.fork (.fork (.leaf 0xf4806715d54f35d548)
      (.leaf 0x1ce8b3280f3da80f3c0)) (.leaf 0x80000000000))) (.fork (.fork (.fork (.leaf 0x800)
      (.leaf 0x0)) (.leaf 0x1fe8370544118744110)) (.fork (.leaf 0x1ac07154a04bd6a04a2)
      (.leaf 0x31f0000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0x1ad8817dff81ffff802)) (.leaf 0x7c9867801867801864)) (.fork (.fork
      (.leaf 0x31f00476d80676d84) (.leaf 0x80000000000000000)) (.leaf 0xf4806000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x7488671c796f1c7968) (.leaf 0x1ce8b355f6dbd7f6da0))
      (.leaf 0x800000000)) (.fork (.leaf 0xbd1e438ebfe0000011) (.leaf 0x154a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ff9817dff800000003) (.leaf 0x6187866187878))
      (.leaf 0x6cb8a26cb8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x9c1a038ebfebaebff0))
      (.leaf 0x39f6000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x1fe8370544118744110)
      (.leaf 0x88600000001c7969)) (.leaf 0xbd1e438ebfebaebff0)) (.fork (.leaf 0x31f0047ff8067ff84)
      (.leaf 0x0))))))

/-- A part of `table0_3`. -/
def table0_3_42 : Bank ℕ :=
  .fork table0_3_40 table0_3_41

/-- A part of `table0_3`. -/
def table0_3_43 : Bank ℕ :=
  .fork table0_3_39 table0_3_42

/-- A part of `table0_4`. -/
def table0_4_44 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x15a1765975ff5d75fe8))
      (.leaf 0x1fe036d01451d014510)) (.fork (.fork (.leaf 0x148603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1ac070000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x18f1f09a3ae99e3ae84) (.leaf 0x7f1d67bf9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.fork (.leaf 0x15a1765975fe0000009) (.leaf 0x23ae8063ae84)) (.leaf 0xf00796f007968))))
      (.fork (.fork (.fork (.fork (.leaf 0xa5480a28a00a28a012) (.leaf 0x83aa90c3aa94))
      (.leaf 0x1ac0707aa0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x63076e39e7fe79e7e4))
      (.leaf 0x35f60016da0016da2))) (.fork (.fork (.fork (.leaf 0x1fe0365350405750410)
      (.leaf 0x35d000000004baab1)) (.leaf 0x1e3476e39e7fe79e7e4)) (.fork
      (.leaf 0x74486f1c796f1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e00007e0001) (.leaf 0x0)) (.leaf 0x15a1765975fe0000009)) (.fork (.fork
      (.leaf 0x1ac070faa06bfea06a2) (.leaf 0x19c5b27bf9e67ff9e60)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x14207641147f45147ec)) (.leaf 0x1fe0365350405750410))
      (.fork (.fork (.leaf 0x74486f00796f007968) (.leaf 0x1000000000000000000)) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x15c000a28a00a28a0) (.leaf 0x100000000000000))
      (.leaf 0x18f1f00000019e3ae85)) (.fork (.fork (.leaf 0x35f60016da0016da2)
      (.leaf 0xf4006000000f34054b)) (.leaf 0x15a1765975ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1e3476e39e7e0000005) (.leaf 0x9a40719e40706)) (.leaf 0x3d6d203d6d28)) (.fork
      (.leaf 0x1000000) (.leaf 0x1fe036d01451d014510)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1ff5f60000000000000) (.leaf 0x0)) (.leaf 0x31f0027ff8067ff84)) (.fork (.fork
      (.leaf 0x7c58651e08251e0824) (.leaf 0x31d0000000043fa95)) (.leaf 0x15a1765975ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003) (.leaf 0xf14514f145148))
      (.leaf 0x7359447359448)) (.fork (.fork (.leaf 0x100000) (.leaf 0x1521565975ff5d75fe8))
      (.leaf 0x35f60019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x0))
      (.leaf 0x1af5f082a20986a2088)) (.fork (.fork (.leaf 0x31f0026f38066f384)
      (.leaf 0x100000000000000000)) (.leaf 0x1035d00000016cbaab1))) (.fork (.fork (.fork
      (.leaf 0x4058269a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x1e3476e39e7e0000005) (.leaf 0xab4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x604066180066180068) (.leaf 0x1fb576abef3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x15a1765975fe0000009) (.leaf 0x1bfae05bfaf0)) (.leaf 0x26f38066f384))) (.fork (.fork
      (.fork (.leaf 0xf40067359447359448) (.leaf 0x1000000000000000)) (.leaf 0x4058200000169a78f1))
      (.fork (.fork (.leaf 0x35f60019e60019e62) (.leaf 0x18c0700000019e20687))
      (.leaf 0x1e3476e39e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1af5f082a20986a2088)
      (.leaf 0x18b1700000019e3ae85)) (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork
      (.leaf 0x1035d068baab6cbaab0) (.leaf 0x18c4f6f81ffff81ffe0)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0x0)) (.leaf 0x7c58651e08251e0824)) (.fork
      (.leaf 0x1fc036ab4035af40342) (.leaf 0x31f0000000067ff85))))))

/-- A part of `table0_4`. -/
def table0_4_45 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbfffe0000000)
      (.leaf 0x7c5867801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x15a1765975fe0000009)
      (.leaf 0xf94015f940142)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x74486d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x1035d00000016cbaab1)) (.fork
      (.fork (.leaf 0x35f60016da0016da2) (.leaf 0x74006000000f1c016b))
      (.leaf 0x15a1765975ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x74006000000f145149)) (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork
      (.leaf 0x7c006f9e01ff9e01e2) (.leaf 0x771f6f81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x0)) (.leaf 0x1af5f082a20986a2088)) (.fork
      (.leaf 0x18f1f0981ae9981ae84) (.leaf 0x35d200000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0xbd580baeb80baeb812)) (.leaf 0x7c5867801867801864)) (.fork (.fork
      (.leaf 0x148603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7c006000001f9e01e3)))
      (.fork (.fork (.fork (.leaf 0x1035d068baab6cbaab0) (.leaf 0x1ff5e4d3f6dbd7f6da0))
      (.leaf 0x400000000)) (.fork (.fork (.leaf 0x15a1765975fe0000009) (.leaf 0x1c79601c7968))
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003)
      (.leaf 0xf1c796f1c7968)) (.leaf 0xd1c692d1c6928)) (.fork (.fork (.leaf 0x40000)
      (.leaf 0x1080765975ff5d75fe8)) (.leaf 0x35f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1af5f082a20986a2088) (.leaf 0x58200000001a78f1)) (.leaf 0x15a1765975ff5d75fe8))
      (.fork (.leaf 0x35d201bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x7600007e00007ec) (.leaf 0x0)) (.leaf 0x7c006a9e01da9e01c2)) (.fork
      (.fork (.leaf 0x4000) (.leaf 0x9c5a0baebfebaebff0)) (.leaf 0x1fe0365350405750410))) (.fork
      (.fork (.fork (.leaf 0x7c58651e08251e0824) (.leaf 0x1031d00000010c3aa95))
      (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork (.leaf 0x18f1f09a3ae99e3ae84)
      (.leaf 0x1771d67819e67819e60)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0xbc0249240509240502) (.leaf 0x0)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x1e3476e39e7e0000005) (.leaf 0xbaaa04baab0)) (.leaf 0xf01d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x19e0308a4d318e4d304) (.leaf 0x4000000000000000))
      (.leaf 0x1ac070000001fea06a3)) (.fork (.leaf 0x1fe036d01451d014510)
      (.leaf 0x15a1765975ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1830700218600618600) (.leaf 0x40000000000000)) (.leaf 0x148603dfd603dfd68)) (.fork
      (.fork (.leaf 0x1fe0365350405750410) (.leaf 0x1fc024000001ff40743))
      (.leaf 0x1e3476e39e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003)
      (.leaf 0xf34054f34054a)) (.leaf 0x8a4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1fe036d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x7f180fbff81ffff802)) (.leaf 0x7c58651e08251e0824)) (.fork (.fork
      (.leaf 0xf4006f01d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x18f1f00000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x1ac070faa06bfea06a2) (.leaf 0x0)) (.leaf 0x4000000000)) (.fork
      (.leaf 0x15a1765975fe0000009) (.leaf 0xa9e01da9e01c2))))))

/-- A part of `table0_4`. -/
def table0_4_46 : Bank ℕ :=
  .fork table0_4_44 table0_4_45

/-- A part of `table0_4`. -/
def table0_4_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x35d200000005bfaf1))
      (.leaf 0x7c006d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1080765975ff5d75fe8))
      (.leaf 0x7c58629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1fe0368344118744110)
      (.leaf 0x18e0300000019e18605)) (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork
      (.leaf 0x19e0309a5d719e5d704) (.leaf 0x19c5b2a80f3da80f3c0)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x10a1700820290c20284) (.leaf 0x1ad4b2abef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xbd5e4baebfe0000011) (.leaf 0x19f86019f878))
      (.leaf 0x681aab681aab0))) (.fork (.fork (.fork (.leaf 0x18f1f09232c99632c84) (.leaf 0x0))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x35f60019e60019e62)
      (.leaf 0x1e3476e39e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fc000f80001f800000) (.leaf 0x20000000000000)) (.leaf 0x35d201bfae05bfaf0)) (.fork
      (.fork (.leaf 0x7c58629e10429e1044) (.leaf 0x31f0000000063ae85))
      (.leaf 0xbd5e4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003)
      (.leaf 0xfb4075ff40742)) (.leaf 0x9232c99632c84)) (.fork (.fork (.leaf 0x200000)
      (.leaf 0xb55c4baebfebaebff0)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0xbd580baeb80baeb812)) (.leaf 0x1fe0368344118744110)) (.fork (.fork
      (.leaf 0x1035d0681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x19e0300000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x1fc036fb4075ff40742) (.leaf 0x1771d6d3f6dbd7f6da0))
      (.leaf 0x2000000000)) (.fork (.leaf 0x1e3476e39e7e0000005) (.leaf 0xd1e01bd1e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x0))
      (.leaf 0x1af5f0a80a29a80a288)) (.fork (.fork (.leaf 0x35d201b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x7c006000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0xf4006f35d54f35d548) (.leaf 0x1ad4b253f0c257f0c20)) (.leaf 0x200000000)) (.fork
      (.fork (.leaf 0xbd5e4baebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x981d71981d704)))) (.fork
      (.fork (.fork (.fork (.leaf 0x142012411401451400c) (.leaf 0x0)) (.leaf 0x29a70d29a70d0))
      (.fork (.fork (.leaf 0x20000) (.leaf 0x1c2432e39e7fe79e7e4)) (.leaf 0x35f6000f3c000f3c2)))
      (.fork (.fork (.fork (.leaf 0x1af5f02aa8202ea8208) (.leaf 0x0))
      (.leaf 0x1e3476e39e7fe79e7e4)) (.fork (.leaf 0x148603dfd603dfd68) (.leaf 0x2000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x8006198006181) (.leaf 0x70406000000f1c7969))
      (.leaf 0xbd5e4baebfe0000011)) (.fork (.fork (.leaf 0x7c006f9e01ff9e01e2)
      (.leaf 0x1ff5e4f81ffff81ffe0)) (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200)
      (.leaf 0x1c2432e39e7fe79e7e4)) (.leaf 0x1af5f02aa8202ea8208)) (.fork
      (.leaf 0x19e030981d71981d704) (.leaf 0x148600000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4058229a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0xf4006000000f35d549)) (.fork
      (.fork (.leaf 0x35f6000f3c000f3c2) (.leaf 0x7c006000001f940143))
      (.leaf 0xbd5e4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1e3476e39e7e0000005)
      (.leaf 0x0)) (.leaf 0x1b9a605b9a70)) (.fork (.leaf 0x2000000)
      (.leaf 0x1af5f0a80a29a80a288))))))

/-- A part of `table0_4`. -/
def table0_4_48 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7b40647f40642))
      (.leaf 0xbd5e4baebfe0000011)) (.fork (.fork (.leaf 0x1fc036fb4075ff40742)
      (.leaf 0x18c4f653f0c257f0c20)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1ad480fbff81ffff802)) (.leaf 0x7c58629e10429e1044)) (.fork (.fork
      (.leaf 0x4058268078f68078f0) (.leaf 0x800000000000000000)) (.leaf 0x4058200000169a78f1))))
      (.fork (.fork (.fork (.fork (.leaf 0x500060145140145140) (.leaf 0x0))
      (.leaf 0x19e0300000019e5d705)) (.fork (.fork (.leaf 0x1af5f02aa8202ea8208)
      (.leaf 0x1ac030000001fe00603)) (.leaf 0x1e3476e39e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1ff580fbff800000003) (.leaf 0x0)) (.leaf 0x1af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1af5f0a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c1801861801861812) (.leaf 0x9a3ae99e3ae84)) (.leaf 0x1fc0367b40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x14207641147f45147ec)) (.leaf 0x1af5f02aa8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x7c58629e10429e1044) (.leaf 0x35c000000005bfaf1))
      (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork (.leaf 0x4058269a78f69a78f0)
      (.leaf 0xf75d67819e67819e60)) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e0309a5d719e5d704) (.leaf 0x1fb5767bf9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.fork (.leaf 0x1e3476e39e7e0000005) (.leaf 0x3fa8043fa94)) (.leaf 0x68078f68078f0))) (.fork
      (.fork (.fork (.leaf 0x35d201af2c05af2d0) (.leaf 0x0)) (.leaf 0x1fc036000001ff40743)) (.fork
      (.leaf 0x1af5f0a80a29a80a288) (.leaf 0xbd5e4baebfebaebff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3580001f80001f810) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xbd5e4baebfe0000011) (.leaf 0xf1c016f1c016a)) (.leaf 0x276d80676d84))) (.fork (.fork
      (.fork (.leaf 0x1035d068b8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x74486000000f1c7969))
      (.fork (.fork (.leaf 0x35f6000f3c000f3c2) (.leaf 0x19c0300000019e40707)) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x2809242809241) (.leaf 0x0))
      (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork (.leaf 0xf4006f35d54f35d548)
      (.leaf 0x1ce4b2a80f3da80f3c0)) (.leaf 0x80000000000))) (.fork (.fork (.fork (.leaf 0x800)
      (.leaf 0x1521565975ff5d75fe8)) (.leaf 0x1fe0368344118744110)) (.fork
      (.leaf 0x1ac070d2a04bd6a04a2) (.leaf 0x31f0000000067ff85))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x8) (.leaf 0x1ad480fbff81ffff802)) (.leaf 0x7c5867801867801864)) (.fork (.fork
      (.leaf 0x31f00276d80676d84) (.leaf 0x80000000000000000)) (.leaf 0xf4006000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x74486f1c796f1c7968) (.leaf 0x1ce4b2d3f6dbd7f6da0))
      (.leaf 0x800000000)) (.fork (.leaf 0xbd5e4baebfe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003) (.leaf 0x6187866187878))
      (.leaf 0x68b8a26cb8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x9c5a0baebfebaebff0))
      (.leaf 0x35f6000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x1fe0368344118744110) (.leaf 0x0))
      (.leaf 0xbd5e4baebfebaebff0)) (.fork (.leaf 0x31f0027ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table0_4`. -/
def table0_4_49 : Bank ℕ :=
  .fork table0_4_47 table0_4_48

/-- A part of `table0_4`. -/
def table0_4_50 : Bank ℕ :=
  .fork table0_4_46 table0_4_49

/-- A part of `table0_5`. -/
def table0_5_51 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x15a1765975ff5d75fe8))
      (.leaf 0x1fe036d01451d014510)) (.fork (.fork (.leaf 0x148603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1ac070000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x18f1f09a3ae99e3ae84) (.leaf 0x7f1d67bf9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.fork (.leaf 0x15a1765975fe0000009) (.leaf 0x23ae8063ae84)) (.leaf 0xf00796f007968))))
      (.fork (.fork (.fork (.fork (.leaf 0xa5480a28a00a28a002) (.leaf 0x83aa90c3aa94))
      (.leaf 0x1ac0707aa0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x63076e39e7fe79e7e4))
      (.leaf 0x35f60016da0016da2))) (.fork (.fork (.fork (.leaf 0x1fe0365350405750410)
      (.leaf 0x35d000000004baab1)) (.leaf 0x1e3476e39e7fe79e7e4)) (.fork
      (.leaf 0x74486f1c796f1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e00007e0001) (.leaf 0x0)) (.leaf 0x15a1765975fe0000009)) (.fork (.fork
      (.leaf 0x1ac070faa06bfea06a2) (.leaf 0x19c5b27bf9e67ff9e60)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x14207641147f45147ec)) (.leaf 0x1fe0365350405750410))
      (.fork (.fork (.leaf 0x74486f00796f007968) (.leaf 0x1000000000000000000)) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x15c000a28a00a28a0) (.leaf 0x100000000000000))
      (.leaf 0x18f1f00000019e3ae85)) (.fork (.fork (.leaf 0x35f60016da0016da2)
      (.leaf 0xf4006000000f34054b)) (.leaf 0x15a1765975ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1e3476e39e7e0000005) (.leaf 0x9a40719e40706)) (.leaf 0x3d6d203d6d28)) (.fork
      (.leaf 0x1000000) (.leaf 0x1fe036d01451d014510)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1ff5f60000000000000) (.leaf 0x0)) (.leaf 0x31f0027ff8067ff84)) (.fork (.fork
      (.leaf 0x7c58651e08251e0824) (.leaf 0x31d0000000043fa95)) (.leaf 0x15a1765975ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003) (.leaf 0xf14514f145148))
      (.leaf 0x7359447359448)) (.fork (.fork (.leaf 0x100000) (.leaf 0x1521565975ff5d75fe8))
      (.leaf 0x35f60019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x0))
      (.leaf 0x1af5f082a20986a2088)) (.fork (.fork (.leaf 0x31f0026f38066f384)
      (.leaf 0x100000000000000000)) (.leaf 0x1035d00000016cbaab1))) (.fork (.fork (.fork
      (.leaf 0x4058269a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x1e3476e39e7e0000005) (.leaf 0xab4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x604066180066180068) (.leaf 0x1fb576abef3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x15a1765975fe0000009) (.leaf 0x1bfae05bfaf0)) (.leaf 0x26f38066f384))) (.fork (.fork
      (.fork (.leaf 0xf40067359447359448) (.leaf 0x1000000000000000)) (.leaf 0x4058200000169a78f1))
      (.fork (.fork (.leaf 0x35f60019e60019e62) (.leaf 0x18c0700000019e20687))
      (.leaf 0x1e3476e39e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1af5f082a20986a2088)
      (.leaf 0x18b1700000019e3ae85)) (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork
      (.leaf 0x1035d068baab6cbaab0) (.leaf 0x18c4f6f81ffff81ffe0)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0x0)) (.leaf 0x7c58651e08251e0824)) (.fork
      (.leaf 0x1fc036ab4035af40342) (.leaf 0x31f0000000067ff85))))))

/-- A part of `table0_5`. -/
def table0_5_52 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbfffe0000000)
      (.leaf 0x7c5867801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x15a1765975fe0000009)
      (.leaf 0xf94015f940142)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x74486d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x1035d00000016cbaab1)) (.fork
      (.fork (.leaf 0x35f60016da0016da2) (.leaf 0x74006000000f1c016b))
      (.leaf 0x15a1765975ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x74006000000f145149)) (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork
      (.leaf 0x7c006f9e01ff9e01e2) (.leaf 0x771f6f81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x0)) (.leaf 0x1af5f082a20986a2088)) (.fork
      (.leaf 0x18f1f0981ae9981ae84) (.leaf 0x35d200000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0xbd580baeb80baeb812)) (.leaf 0x7c5867801867801864)) (.fork (.fork
      (.leaf 0x148603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7c006000001f9e01e3)))
      (.fork (.fork (.fork (.leaf 0x1035d068baab6cbaab0) (.leaf 0x1ff5e4d3f6dbd7f6da0))
      (.leaf 0x400000000)) (.fork (.fork (.leaf 0x15a1765975fe0000009) (.leaf 0x1c79601c7968))
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003)
      (.leaf 0xf1c796f1c7968)) (.leaf 0xd1c692d1c6928)) (.fork (.fork (.leaf 0x40000)
      (.leaf 0x1080765975ff5d75fe8)) (.leaf 0x35f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1af5f082a20986a2088) (.leaf 0x58200000001a78f1)) (.leaf 0x15a1765975ff5d75fe8))
      (.fork (.leaf 0x35d201bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x7600007e00007ec) (.leaf 0x0)) (.leaf 0x7c006a9e01da9e01c2)) (.fork
      (.fork (.leaf 0x4000) (.leaf 0x9c5a0baebfebaebff0)) (.leaf 0x1fe0365350405750410))) (.fork
      (.fork (.fork (.leaf 0x7c58651e08251e0824) (.leaf 0x1031d00000010c3aa95))
      (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork (.leaf 0x18f1f09a3ae99e3ae84)
      (.leaf 0x1771d67819e67819e60)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0xbc0249240509240502) (.leaf 0x0)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x1e3476e39e7e0000005) (.leaf 0xbaaa04baab0)) (.leaf 0xf01d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x19e0308a4d318e4d304) (.leaf 0x4000000000000000))
      (.leaf 0x1ac070000001fea06a3)) (.fork (.leaf 0x1fe036d01451d014510)
      (.leaf 0x15a1765975ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1830700218600618600) (.leaf 0x40000000000000)) (.leaf 0x148603dfd603dfd68)) (.fork
      (.fork (.leaf 0x1fe0365350405750410) (.leaf 0x1fc024000001ff40743))
      (.leaf 0x1e3476e39e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003)
      (.leaf 0xf34054f34054a)) (.leaf 0x8a4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1fe036d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x7f180fbff81ffff802)) (.leaf 0x7c58651e08251e0824)) (.fork (.fork
      (.leaf 0xf4006f01d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x18f1f00000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x1ac070faa06bfea06a2) (.leaf 0x0)) (.leaf 0x4000000000)) (.fork
      (.leaf 0x15a1765975fe0000009) (.leaf 0xa9e01da9e01c2))))))

/-- A part of `table0_5`. -/
def table0_5_53 : Bank ℕ :=
  .fork table0_5_51 table0_5_52

/-- A part of `table0_5`. -/
def table0_5_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x35d200000005bfaf1))
      (.leaf 0x7c006d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1080765975ff5d75fe8))
      (.leaf 0x7c58629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1fe0368344118744110)
      (.leaf 0x18e0300000019e18605)) (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork
      (.leaf 0x19e0309a5d719e5d704) (.leaf 0x19c5b2a80f3da80f3c0)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x10a1700820290c20284) (.leaf 0x1ad4b2abef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xbd5e4baebfe0000011) (.leaf 0x19f86019f878))
      (.leaf 0x681aab681aab0))) (.fork (.fork (.fork (.leaf 0x18f1f09232c99632c84) (.leaf 0x0))
      (.leaf 0x1fc036000001ff40743)) (.fork (.leaf 0x35f60019e60019e62)
      (.leaf 0x1e3476e39e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fc000f80001f800000) (.leaf 0x20000000000000)) (.leaf 0x35d201bfae05bfaf0)) (.fork
      (.fork (.leaf 0x7c58629e10429e1044) (.leaf 0x31f0000000063ae85))
      (.leaf 0xbd5e4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003)
      (.leaf 0xfb4075ff40742)) (.leaf 0x9232c99632c84)) (.fork (.fork (.leaf 0x200000)
      (.leaf 0xb55c4baebfebaebff0)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0xbd580baeb80baeb812)) (.leaf 0x1fe0368344118744110)) (.fork (.fork
      (.leaf 0x1035d0681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x19e0300000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x1fc036fb4075ff40742) (.leaf 0x1771d6d3f6dbd7f6da0))
      (.leaf 0x2000000000)) (.fork (.leaf 0x1e3476e39e7e0000005) (.leaf 0xd1e01bd1e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x0))
      (.leaf 0x1af5f0a80a29a80a288)) (.fork (.fork (.leaf 0x35d201b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x7c006000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0xf4006f35d54f35d548) (.leaf 0x1ad4b253f0c257f0c20)) (.leaf 0x200000000)) (.fork
      (.fork (.leaf 0xbd5e4baebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x981d71981d704)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1420124114014514004) (.leaf 0x0)) (.leaf 0x29a70d29a70d0))
      (.fork (.fork (.leaf 0x20000) (.leaf 0x1c2432e39e7fe79e7e4)) (.leaf 0x35f6000f3c000f3c2)))
      (.fork (.fork (.fork (.leaf 0x1af5f02aa8202ea8208) (.leaf 0x0))
      (.leaf 0x1e3476e39e7fe79e7e4)) (.fork (.leaf 0x148603dfd603dfd68) (.leaf 0x2000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x8006198006181) (.leaf 0x70406000000f1c7969))
      (.leaf 0xbd5e4baebfe0000011)) (.fork (.fork (.leaf 0x7c006f9e01ff9e01e2)
      (.leaf 0x1ff5e4f81ffff81ffe0)) (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200)
      (.leaf 0x1c2432e39e7fe79e7e4)) (.leaf 0x1af5f02aa8202ea8208)) (.fork
      (.leaf 0x19e030981d71981d704) (.leaf 0x148600000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4058229a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0xf4006000000f35d549)) (.fork
      (.fork (.leaf 0x35f6000f3c000f3c2) (.leaf 0x7c006000001f940143))
      (.leaf 0xbd5e4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1e3476e39e7e0000005)
      (.leaf 0x0)) (.leaf 0x1b9a605b9a70)) (.fork (.leaf 0x2000000)
      (.leaf 0x1af5f0a80a29a80a288))))))

/-- A part of `table0_5`. -/
def table0_5_55 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7b40647f40642))
      (.leaf 0xbd5e4baebfe0000011)) (.fork (.fork (.leaf 0x1fc036fb4075ff40742)
      (.leaf 0x18c4f653f0c257f0c20)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1ad480fbff81ffff802)) (.leaf 0x7c58629e10429e1044)) (.fork (.fork
      (.leaf 0x4058268078f68078f0) (.leaf 0x800000000000000000)) (.leaf 0x4058200000169a78f1))))
      (.fork (.fork (.fork (.fork (.leaf 0x500060145140145140) (.leaf 0x0))
      (.leaf 0x19e0300000019e5d705)) (.fork (.fork (.leaf 0x1af5f02aa8202ea8208)
      (.leaf 0x1ac030000001fe00603)) (.leaf 0x1e3476e39e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1ff580fbff800000003) (.leaf 0x0)) (.leaf 0x1af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1af5f0a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c1801861801861812) (.leaf 0x9a3ae99e3ae84)) (.leaf 0x1fc0367b40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x14207641147f45147ec)) (.leaf 0x1af5f02aa8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x7c58629e10429e1044) (.leaf 0x35c000000005bfaf1))
      (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork (.leaf 0x4058269a78f69a78f0)
      (.leaf 0xf75d67819e67819e60)) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e0309a5d719e5d704) (.leaf 0x1fb5767bf9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.fork (.leaf 0x1e3476e39e7e0000005) (.leaf 0x3fa8043fa94)) (.leaf 0x68078f68078f0))) (.fork
      (.fork (.fork (.leaf 0x35d201af2c05af2d0) (.leaf 0x0)) (.leaf 0x1fc036000001ff40743)) (.fork
      (.leaf 0x1af5f0a80a29a80a288) (.leaf 0xbd5e4baebfebaebff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3580001f80001f810) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xbd5e4baebfe0000011) (.leaf 0xf1c016f1c016a)) (.leaf 0x276d80676d84))) (.fork (.fork
      (.fork (.leaf 0x1035d068b8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x74486000000f1c7969))
      (.fork (.fork (.leaf 0x35f6000f3c000f3c2) (.leaf 0x19c0300000019e40707)) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x2809242809241) (.leaf 0x0))
      (.leaf 0x1ff580fbff81ffff802)) (.fork (.fork (.leaf 0xf4006f35d54f35d548)
      (.leaf 0x1ce4b2a80f3da80f3c0)) (.leaf 0x80000000000))) (.fork (.fork (.fork (.leaf 0x800)
      (.leaf 0x1521565975ff5d75fe8)) (.leaf 0x1fe0368344118744110)) (.fork
      (.leaf 0x1ac070d2a04bd6a04a2) (.leaf 0x31f0000000067ff85))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x8) (.leaf 0x1ad480fbff81ffff802)) (.leaf 0x7c5867801867801864)) (.fork (.fork
      (.leaf 0x31f00276d80676d84) (.leaf 0x80000000000000000)) (.leaf 0xf4006000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x74486f1c796f1c7968) (.leaf 0x1ce4b2d3f6dbd7f6da0))
      (.leaf 0x800000000)) (.fork (.leaf 0xbd5e4baebfe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ff580fbff800000003) (.leaf 0x6187866187878))
      (.leaf 0x68b8a26cb8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x9c5a0baebfebaebff0))
      (.leaf 0x35f6000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x1fe0368344118744110) (.leaf 0x0))
      (.leaf 0xbd5e4baebfebaebff0)) (.fork (.leaf 0x31f0027ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table0_5`. -/
def table0_5_56 : Bank ℕ :=
  .fork table0_5_54 table0_5_55

/-- A part of `table0_5`. -/
def table0_5_57 : Bank ℕ :=
  .fork table0_5_53 table0_5_56

/-- The words of the types of colouring 0, as numbers in base 5. -/
def words0 : Bank ℕ :=
  words0_0

/-- The number of each word of a type of colouring 0, at the position of the word. -/
def picks0 : Bank ℕ :=
  picks0_15

/-- The table `a0` of colouring 0. -/
def table0_0 : Rows :=
  table0_0_22

/-- The table `a1` of colouring 0. -/
def table0_1 : Rows :=
  table0_1_29

/-- The table `a2` of colouring 0. -/
def table0_2 : Rows :=
  table0_2_36

/-- The table `a3` of colouring 0. -/
def table0_3 : Rows :=
  table0_3_43

/-- The table `a4` of colouring 0. -/
def table0_4 : Rows :=
  table0_4_50

/-- The table `a5` of colouring 0. -/
def table0_5 : Rows :=
  table0_5_57

/-- The script of colouring 0. -/
def script0 : TypeScript :=
  (.step table0_1 0x1ffffffffffffffffff
    (.branch 1 2 4 4 1
      [(71,
        (.step table0_2 0x1ff9f77dfffffffffff
          (.step table0_3 0x1ff9f77dfffffffffff
            (.dead 3)))),
       (72,
        (.step table0_4 0x1ff5f6fbfffffffffff
          (.step table0_5 0x1ff5f6fbfffffffffff
            (.dead 3))))]))

/-- A point with four neighbours coloured as in `fourShape 0` is impossible. -/
theorem four0 {X : Type} (R : C.Rep X) (sym : ∀ x y, R.L x y = R.L y x)
    (B : FourFrame R 3 (fourShape 0)) : False :=
  false_of_fourFrame R rfl sym (by decide) B 73 (fun w => picks0.read (wordIndex w))
    (fun p => decode (words0.read p)) table0_0 script0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A part of `words1`. -/
def words1_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2340) (.leaf 1424)) (.leaf 1832)) (.fork
      (.leaf 1111) (.leaf 1672))) (.fork (.fork (.leaf 1831) (.leaf 1112)) (.fork (.leaf 1671)
      (.leaf 2859)))) (.fork (.fork (.fork (.fork (.leaf 288) (.leaf 1199)) (.leaf 2412)) (.fork
      (.leaf 1191) (.leaf 972))) (.fork (.fork (.leaf 2411) (.leaf 1192)) (.fork (.leaf 971)
      (.leaf 1189))))) (.fork (.fork (.fork (.fork (.fork (.leaf 883) (.leaf 824)) (.leaf 1732))
      (.fork (.leaf 1791) (.leaf 1072))) (.fork (.fork (.leaf 1731) (.leaf 1792)) (.fork
      (.leaf 1071) (.leaf 2789)))) (.fork (.fork (.fork (.fork (.leaf 2431) (.leaf 999))
      (.leaf 1212)) (.fork (.leaf 991) (.leaf 1809))) (.fork (.fork (.leaf 1211) (.leaf 992))
      (.fork (.leaf 2432) (.leaf 2739)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1403)
      (.leaf 1799)) (.leaf 2232)) (.fork (.leaf 2791) (.leaf 2072))) (.fork (.fork (.leaf 2231)
      (.leaf 2792)) (.fork (.leaf 2071) (.leaf 2664)))) (.fork (.fork (.fork (.fork (.leaf 2931)
      (.leaf 1499)) (.leaf 2712)) (.fork (.leaf 1491) (.leaf 1184))) (.fork (.fork (.leaf 2711)
      (.leaf 1492)) (.fork (.leaf 2932) (.leaf 864))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 1308) (.leaf 1449)) (.leaf 2912)) (.fork (.leaf 2691) (.leaf 1472))) (.fork (.fork
      (.leaf 2911) (.leaf 2692)) (.fork (.leaf 1471) (.leaf 2689)))) (.fork (.fork (.fork
      (.leaf 2831) (.leaf 2112)) (.fork (.leaf 2171) (.leaf 984))) (.fork (.fork (.leaf 2111)
      (.leaf 2172)) (.fork (.leaf 2832) (.leaf 989))))))

/-- A part of `picks1`. -/
def picks1_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 42)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 30)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 39)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 51)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 4) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 53)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 61) (.leaf 35)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 46) (.leaf 0)) (.leaf 0))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 31)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 64)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 50) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 48))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 32)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 44)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 57)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 41)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 49)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 37)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 40)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 55) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 66) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 33))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_2 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 43)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 34))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 45)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 29)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 52) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 36)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 3)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 38)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 47)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_3 : Bank ℕ :=
  .fork picks1_1 picks1_2

/-- A part of `picks1`. -/
def picks1_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_5 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_6 : Bank ℕ :=
  .fork picks1_4 picks1_5

/-- A part of `picks1`. -/
def picks1_7 : Bank ℕ :=
  .fork picks1_3 picks1_6

/-- A part of `picks1`. -/
def picks1_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 59)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 54)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 67)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_9 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 60)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 58)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 63) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_10 : Bank ℕ :=
  .fork picks1_8 picks1_9

/-- A part of `picks1`. -/
def picks1_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 19)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 10))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 62)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 2) (.leaf 5)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 28) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 56)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 12)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 69)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 14)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 23)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 1)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_12 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 65)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 24))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 8)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 20)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 17)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 70) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 25)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 13)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 9)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 7)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 26) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 68)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 11))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 22) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 15)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 27)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 6))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 18))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks1`. -/
def picks1_13 : Bank ℕ :=
  .fork picks1_11 picks1_12

/-- A part of `picks1`. -/
def picks1_14 : Bank ℕ :=
  .fork picks1_10 picks1_13

/-- A part of `picks1`. -/
def picks1_15 : Bank ℕ :=
  .fork picks1_7 picks1_14

/-- A part of `table1_0`. -/
def table1_0_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x5295f5d75ff5d75fe8))
      (.leaf 0x7fb0fd01451d014510)) (.fork (.fork (.leaf 0x7a603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x6d018000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x61e799e3ae99e3ae84) (.leaf 0x7ffffd7f6dbd7f6da0)) (.leaf 0x100000000)) (.fork (.fork
      (.leaf 0x5295f5d75fe0000009) (.leaf 0x1c79601c7968)) (.leaf 0xf00796f007968)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d6a0a28a00a28a002) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x6d0187ea0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x5295f5d75ff5d75fe8))
      (.leaf 0xffe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x7fb0e5750405750410)
      (.leaf 0x1a600000001c7969)) (.leaf 0x7cf9fe79e7fe79e7e4)) (.fork (.leaf 0x1f1a6f1c796f1c7968)
      (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x7e00007e0001)
      (.leaf 0x7ea0627ea0622)) (.leaf 0x5295f5d75fe0000009)) (.fork (.fork
      (.leaf 0x6d019fea06bfea06a2) (.leaf 0x7ffffa80f3da80f3c0)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x5295f5d75ff5d75fe8)) (.leaf 0x7fb0e5750405750410))
      (.fork (.leaf 0x1f1a6f00796f007968) (.leaf 0x1f1a6000000f1c7969)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f000a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x61e780000019e3ae85))
      (.fork (.fork (.leaf 0xffe0016da0016da2) (.leaf 0x1f006000000f1c016b))
      (.leaf 0x5295f5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7cf9fe79e7e0000005)
      (.leaf 0x1f94015f940142)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x7fb0fd01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7fffe0000000000000) (.leaf 0x10000000000000)) (.leaf 0xe78067ff8067ff84)) (.fork
      (.fork (.leaf 0x1f1e651e08251e0824) (.leaf 0x7f00e000001ff40743))
      (.leaf 0x5295f5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0xf34054f34054a)) (.leaf 0x7359447359448)) (.fork (.leaf 0x100000)
      (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10)
      (.leaf 0x2b4e0baeb80baeb812)) (.leaf 0x6def986a20986a2088)) (.fork (.fork
      (.leaf 0xe78066f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x44ef80000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x141e369a78f69a78f0) (.leaf 0x7fffe7ff9e67ff9e60))
      (.leaf 0x1000000000)) (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0x1af4035af40342))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1c1866180066180068) (.leaf 0x7ffffafef3dafef3c0))
      (.leaf 0x10000000)) (.fork (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x67ff8067ff84))
      (.leaf 0x66f38066f384))) (.fork (.fork (.fork (.leaf 0x3f3067359447359448)
      (.leaf 0x1000000000000000)) (.leaf 0x141e200000169a78f1)) (.fork (.leaf 0xffe0019e60019e62)
      (.leaf 0x7cf9fe79e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x6def986a20986a2088)
      (.leaf 0x40e780000010c3aa95)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.fork
      (.leaf 0x44ef96cbaab6cbaab0) (.leaf 0x7fffe7819e67819e60)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0x2b4f4baebfebaebff0)) (.leaf 0x1f1e651e08251e0824))
      (.fork (.leaf 0x7f00faf4035af40342) (.leaf 0xe78000000067ff85))))))

/-- A part of `table1_0`. -/
def table1_0_17 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0000000)
      (.leaf 0x1f1e67801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x5295f5d75fe0000009)
      (.leaf 0x5bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1f1a6d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x44ef80000016cbaab1)) (.fork
      (.fork (.leaf 0xffe0016da0016da2) (.leaf 0x610180000019e20687))
      (.leaf 0x5295f5d75ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x1f106000000f145149)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.fork
      (.leaf 0x1f007f9e01ff9e01e2) (.leaf 0x7fffff81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6def986a20986a2088)) (.fork
      (.leaf 0x61e79981ae9981ae84) (.leaf 0xffa00000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x2b4e0baeb80baeb812)) (.leaf 0x1f1e67801867801864)) (.fork (.fork
      (.leaf 0x7a603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x44ef96cbaab6cbaab0) (.leaf 0x7ffffd7f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x1981ae9981ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7ffe1ffff800000003) (.leaf 0xf14514f145148)) (.leaf 0xd1c692d1c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x5295f5d75ff5d75fe8)) (.leaf 0xffe0016da0016da2))) (.fork (.fork
      (.fork (.leaf 0x6def986a20986a2088) (.leaf 0xe78000000043fa95)) (.leaf 0x5295f5d75ff5d75fe8))
      (.fork (.leaf 0xffa05bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e00007e00007ec) (.leaf 0x7a600000003dfd69))
      (.leaf 0x1f007a9e01da9e01c2)) (.fork (.fork (.leaf 0x4000) (.leaf 0x7cf9fe79e7fe79e7e4))
      (.leaf 0x7fb0e5750405750410))) (.fork (.fork (.fork (.leaf 0x1f1e651e08251e0824)
      (.leaf 0xef800000004baab1)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.leaf 0x61e799e3ae99e3ae84)
      (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x2b004924050924050a)
      (.leaf 0x7fffe7ff9e67ff9e60)) (.leaf 0x40000000)) (.fork (.fork (.leaf 0x7cf9fe79e7e0000005)
      (.leaf 0x63ae8063ae84)) (.leaf 0xf01d54f01d548))) (.fork (.fork (.fork
      (.leaf 0x63a098e4d318e4d304) (.leaf 0x4000000000000000)) (.leaf 0x6d018000001fea06a3)) (.fork
      (.leaf 0x7fb0fd01451d014510) (.leaf 0x5295f5d75ff5d75fe8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x60e180618600618600) (.leaf 0x40000000000000)) (.leaf 0x7a603dfd603dfd68))
      (.fork (.fork (.leaf 0x7fb0e5750405750410) (.leaf 0x1f006000001f9e01e3))
      (.leaf 0x7cf9fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0x19e20699e20686)) (.leaf 0x18e4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x7fb0fd01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x5091f45147f45147ec)) (.leaf 0x1f1e651e08251e0824)) (.fork (.fork
      (.leaf 0x3f306f01d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x61e780000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x6d019fea06bfea06a2) (.leaf 0x7fffe7ff9e67ff9e60))
      (.leaf 0x4000000000)) (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x1a9e01da9e01c2))))))

/-- A part of `table1_0`. -/
def table1_0_18 : Bank ℕ :=
  .fork table1_0_16 table1_0_17

/-- A part of `table1_0`. -/
def table1_0_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0xffa00000005bfaf1))
      (.leaf 0x1f007d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x5091f45147f45147ec))
      (.leaf 0x1f1e629e10429e1044))) (.fork (.fork (.fork (.leaf 0x7fb0f8744118744110)
      (.leaf 0xffa00000005bfaf1)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.fork
      (.leaf 0x63a099e5d719e5d704) (.leaf 0x7fffe7819e67819e60)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x408590c20290c20294) (.leaf 0x7ffffafef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0x2b4f4baebfe0000011) (.leaf 0x43fa8043fa94))
      (.leaf 0x1681aab681aab0))) (.fork (.fork (.fork (.leaf 0x61e799632c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0xffe0019e60019e62)
      (.leaf 0x7cf9fe79e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7f001f80001f800000) (.leaf 0x20000000000000)) (.leaf 0xffa05bfae05bfaf0)) (.fork
      (.fork (.leaf 0x1f1e629e10429e1044) (.leaf 0x3f006000000f34054b))
      (.leaf 0x2b4f4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0x19e40719e40706)) (.leaf 0x19632c99632c84)) (.fork (.leaf 0x200000)
      (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x7ffe1ffff81ffff802)) (.leaf 0x7fb0f8744118744110)) (.fork (.fork
      (.leaf 0x44ef9681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x63a080000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x7f00fff4075ff40742) (.leaf 0x7fffe57f0c257f0c20))
      (.leaf 0x2000000000)) (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0x1d1e01bd1e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x2b4f4baebfebaebff0))
      (.leaf 0x6def9a80a29a80a288)) (.fork (.fork (.leaf 0xffa05b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0x3f306f35d54f35d548) (.leaf 0x7ffffd7f6dbd7f6da0)) (.leaf 0x200000000)) (.fork
      (.leaf 0x2b4f4baebfe0000011) (.leaf 0x1981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54b0b4514014514004) (.leaf 0xf1c796f1c7968)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x2b4f4baebfebaebff0)) (.leaf 0xffe000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x6def82ea8202ea8208) (.leaf 0xe78000000067ff85)) (.leaf 0x7cf9fe79e7fe79e7e4))
      (.fork (.leaf 0x7a603dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x18006198006181) (.leaf 0x1f1a6000000f1c7969)) (.leaf 0x2b4f4baebfe0000011))
      (.fork (.fork (.leaf 0x1f007f9e01ff9e01e2) (.leaf 0x7fffff81ffff81ffe0))
      (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x2b4f4baebfebaebff0))
      (.leaf 0x6def82ea8202ea8208)) (.fork (.leaf 0x63a09981d71981d704)
      (.leaf 0x7a600000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x141e329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x3f306000000f35d549)) (.fork (.fork
      (.leaf 0xffe000f3c000f3c2) (.leaf 0x630080000019e40707)) (.leaf 0x2b4f4baebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0xf1c016f1c016a))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x6def9a80a29a80a288))))))

/-- A part of `table1_0`. -/
def table1_0_20 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7f40647f40642))
      (.leaf 0x2b4f4baebfe0000011)) (.fork (.fork (.leaf 0x7f00fff4075ff40742)
      (.leaf 0x7fffff81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x7cf9fe79e7fe79e7e4)) (.leaf 0x1f1e629e10429e1044)) (.fork
      (.leaf 0x141e368078f68078f0) (.leaf 0x141e200000169a78f1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121060145140145140) (.leaf 0x80000000000000)) (.leaf 0x63a080000019e5d705)) (.fork
      (.fork (.leaf 0x6def82ea8202ea8208) (.leaf 0x1f006000001f940143))
      (.leaf 0x7cf9fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0x1f9e01ff9e01e2)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x6def9a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x19e3ae99e3ae84)) (.leaf 0x7f00e7f40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6def82ea8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x1f1e629e10429e1044) (.leaf 0x1e200000001a78f1))
      (.leaf 0x7ffe1ffff81ffff802)) (.fork (.leaf 0x141e369a78f69a78f0) (.leaf 0x800000000000))))
      (.fork (.fork (.fork (.fork (.leaf 0x63a099e5d719e5d704) (.leaf 0x7fffe57f0c257f0c20))
      (.leaf 0x80000000)) (.fork (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0x1a78e01a78f0))
      (.leaf 0x168078f68078f0))) (.fork (.fork (.fork (.leaf 0xffa05af2c05af2d0)
      (.leaf 0x8000000000000000)) (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0x6def9a80a29a80a288)
      (.leaf 0x2b4f4baebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xfe0001f80001f810) (.leaf 0x1f1e67801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0x2b4f4baebfe0000011) (.leaf 0x4baaa04baab0)) (.leaf 0x676d80676d84))) (.fork (.fork
      (.fork (.leaf 0x44ef86cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1f1a6000000f1c7969))
      (.fork (.leaf 0xffe000f3c000f3c2) (.leaf 0x2b4f4baebfebaebff0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x61e780000019e3ae85)) (.leaf 0x7ffe1ffff81ffff802)) (.fork
      (.fork (.leaf 0x3f306f35d54f35d548) (.leaf 0x7ffffa80f3da80f3c0)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x5295f5d75ff5d75fe8))
      (.leaf 0x7fb0f8744118744110)) (.fork (.leaf 0x6d019d6a04bd6a04a2)
      (.leaf 0xe78000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0x7ffe1ffff81ffff802)) (.leaf 0x1f1e67801867801864)) (.fork (.fork
      (.leaf 0xe780676d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x3f306000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x1f1a6f1c796f1c7968) (.leaf 0x7ffffafef3dafef3c0)) (.leaf 0x800000000))
      (.fork (.leaf 0x2b4f4baebfe0000011) (.leaf 0x1d6a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7ffe1ffff800000003) (.leaf 0x1ff4075ff40742)) (.leaf 0x6cb8a26cb8a30)) (.fork (.fork
      (.leaf 0x80000) (.leaf 0x2b4f4baebfebaebff0)) (.leaf 0xffe000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x7fb0f8744118744110) (.leaf 0xe78000000063ae85)) (.leaf 0x2b4f4baebfebaebff0))
      (.fork (.leaf 0xe78067ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table1_0`. -/
def table1_0_21 : Bank ℕ :=
  .fork table1_0_19 table1_0_20

/-- A part of `table1_0`. -/
def table1_0_22 : Bank ℕ :=
  .fork table1_0_18 table1_0_21

/-- A part of `table1_1`. -/
def table1_1_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x5295f5d75ff5d75fe8))
      (.leaf 0x7fb0fd01451d014510)) (.fork (.fork (.leaf 0x7a603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x6d018000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x61e799e3ae99e3ae84) (.leaf 0x7fff5d7f6dbd7f6da0)) (.leaf 0x100000000)) (.fork (.fork
      (.leaf 0x5295f5d75fe0000009) (.leaf 0x1c79601c7968)) (.leaf 0xf00796f007968)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d6a0a28a00a28a002) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x6d0187ea0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x4011f5d75ff5d75fe8))
      (.leaf 0xffe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x7fb0e5750405750410)
      (.leaf 0x1a600000001c7969)) (.leaf 0x7cf9fe79e7fe79e7e4)) (.fork (.leaf 0x1f1a6f1c796f1c7968)
      (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x7e00007e0001)
      (.leaf 0x7ea0627ea0622)) (.leaf 0x5295f5d75fe0000009)) (.fork (.fork
      (.leaf 0x6d019fea06bfea06a2) (.leaf 0x75baba80f3da80f3c0)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x5295f5d75ff5d75fe8)) (.leaf 0x7fb0e5750405750410))
      (.fork (.leaf 0x1f1a6f00796f007968) (.leaf 0x1f1a6000000f1c7969)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f000a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x61e780000019e3ae85))
      (.fork (.fork (.leaf 0xffe0016da0016da2) (.leaf 0x1f006000000f1c016b))
      (.leaf 0x5295f5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7cf9fe79e7e0000005)
      (.leaf 0x1f94015f940142)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x7fb0fd01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7fffe0000000000000) (.leaf 0x10000000000000)) (.leaf 0xe78067ff8067ff84)) (.fork
      (.fork (.leaf 0x1f1e651e08251e0824) (.leaf 0x7f004000001ff40743))
      (.leaf 0x5295f5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0xf34054f34054a)) (.leaf 0x7359447359448)) (.fork (.leaf 0x100000)
      (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10)
      (.leaf 0x2b4e0baeb80baeb812)) (.leaf 0x6def986a20986a2088)) (.fork (.fork
      (.leaf 0xe78066f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x44ef80000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x141e369a78f69a78f0) (.leaf 0x7fffe7ff9e67ff9e60))
      (.leaf 0x1000000000)) (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0x1af4035af40342))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1c1866180066180068) (.leaf 0x7efdfafef3dafef3c0))
      (.leaf 0x10000000)) (.fork (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x67ff8067ff84))
      (.leaf 0x66f38066f384))) (.fork (.fork (.fork (.leaf 0x3f3067359447359448)
      (.leaf 0x1000000000000000)) (.leaf 0x141e200000169a78f1)) (.fork (.leaf 0xffe0019e60019e62)
      (.leaf 0x7cf9fe79e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x6def986a20986a2088)
      (.leaf 0x40e780000010c3aa95)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.fork
      (.leaf 0x44ef96cbaab6cbaab0) (.leaf 0x5ff7e7819e67819e60)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0x230e0baebfebaebff0)) (.leaf 0x1f1e651e08251e0824))
      (.fork (.leaf 0x7f00faf4035af40342) (.leaf 0xe78000000067ff85))))))

/-- A part of `table1_1`. -/
def table1_1_24 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0000000)
      (.leaf 0x1f1e67801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x5295f5d75fe0000009)
      (.leaf 0x5bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1f1a6d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x44ef80000016cbaab1)) (.fork
      (.fork (.leaf 0xffe0016da0016da2) (.leaf 0x610180000019e20687))
      (.leaf 0x5295f5d75ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x1f106000000f145149)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.fork
      (.leaf 0x1f007f9e01ff9e01e2) (.leaf 0x653bff81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6def986a20986a2088)) (.fork
      (.leaf 0x61e79981ae9981ae84) (.leaf 0xffa00000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x2b4e0baeb80baeb812)) (.leaf 0x1f1e67801867801864)) (.fork (.fork
      (.leaf 0x7a603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x44ef96cbaab6cbaab0) (.leaf 0x5ff7fd7f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x1981ae9981ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7ffe1ffff800000003) (.leaf 0xf14514f145148)) (.leaf 0xd1c692d1c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x5295f5d75ff5d75fe8)) (.leaf 0xffe0016da0016da2))) (.fork (.fork
      (.fork (.leaf 0x6def986a20986a2088) (.leaf 0xe78000000043fa95)) (.leaf 0x5295f5d75ff5d75fe8))
      (.fork (.leaf 0xffa05bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e00007e00007ec) (.leaf 0x7a600000003dfd69))
      (.leaf 0x1f007a9e01da9e01c2)) (.fork (.fork (.leaf 0x4000) (.leaf 0x74b8be79e7fe79e7e4))
      (.leaf 0x7fb0e5750405750410))) (.fork (.fork (.fork (.leaf 0x1f1e651e08251e0824)
      (.leaf 0xef800000004baab1)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.leaf 0x61e799e3ae99e3ae84)
      (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x2b004924050924050a)
      (.leaf 0x7efde7ff9e67ff9e60)) (.leaf 0x40000000)) (.fork (.fork (.leaf 0x7cf9fe79e7e0000005)
      (.leaf 0x63ae8063ae84)) (.leaf 0xf01d54f01d548))) (.fork (.fork (.fork
      (.leaf 0x63a098e4d318e4d304) (.leaf 0x4000000000000000)) (.leaf 0x6d018000001fea06a3)) (.fork
      (.leaf 0x7fb0fd01451d014510) (.leaf 0x5295f5d75ff5d75fe8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x60e180618600618600) (.leaf 0x40000000000000)) (.leaf 0x7a603dfd603dfd68))
      (.fork (.fork (.leaf 0x7fb0e5750405750410) (.leaf 0x1f006000001f9e01e3))
      (.leaf 0x7cf9fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0x19e20699e20686)) (.leaf 0x18e4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x7fb0fd01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x5091f45147f45147ec)) (.leaf 0x1f1e651e08251e0824)) (.fork (.fork
      (.leaf 0x3f306f01d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x61e780000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x6d019fea06bfea06a2) (.leaf 0x673ea7ff9e67ff9e60))
      (.leaf 0x4000000000)) (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x1a9e01da9e01c2))))))

/-- A part of `table1_1`. -/
def table1_1_25 : Bank ℕ :=
  .fork table1_1_23 table1_1_24

/-- A part of `table1_1`. -/
def table1_1_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0xffa00000005bfaf1))
      (.leaf 0x1f007d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x5091f45147f45147ec))
      (.leaf 0x1f1e629e10429e1044))) (.fork (.fork (.fork (.leaf 0x7fb0f8744118744110)
      (.leaf 0xff000000005bfaf1)) (.leaf 0x7ffe1ffff81ffff802)) (.fork (.fork
      (.leaf 0x63a099e5d719e5d704) (.leaf 0x3fefe7819e67819e60)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x408590c20290c20294) (.leaf 0x6d7abafef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0x2b4f4baebfe0000011) (.leaf 0x43fa8043fa94))
      (.leaf 0x1681aab681aab0))) (.fork (.fork (.fork (.leaf 0x61e799632c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0xffe0019e60019e62)
      (.leaf 0x7cf9fe79e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7f001f80001f800000) (.leaf 0x20000000000000)) (.leaf 0xffa05bfae05bfaf0)) (.fork
      (.fork (.leaf 0x1f1e629e10429e1044) (.leaf 0x3f006000000f34054b))
      (.leaf 0x2b4f4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0x19e40719e40706)) (.leaf 0x19632c99632c84)) (.fork (.leaf 0x200000)
      (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x6d7a1ffff81ffff802)) (.leaf 0x7fb0f8744118744110)) (.fork (.fork
      (.leaf 0x44ef9681aab681aab0) (.leaf 0x200000000000000000)) (.leaf 0x63a080000019e5d705)))
      (.fork (.fork (.fork (.leaf 0x7f00fff4075ff40742) (.leaf 0x653be57f0c257f0c20))
      (.leaf 0x2000000000)) (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0x1d1e01bd1e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x2b4f4baebfebaebff0))
      (.leaf 0x6def9a80a29a80a288)) (.fork (.fork (.leaf 0xffa05b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0x3f306f35d54f35d548) (.leaf 0x75babd7f6dbd7f6da0)) (.leaf 0x200000000)) (.fork
      (.leaf 0x2b4f4baebfe0000011) (.leaf 0x1981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54b0b4514014514004) (.leaf 0xf1c796f1c7968)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x230e0baebfebaebff0)) (.leaf 0xffe000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x6def82ea8202ea8208) (.leaf 0xe78000000067ff85)) (.leaf 0x7cf9fe79e7fe79e7e4))
      (.fork (.leaf 0x7a603dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x18006198006181) (.leaf 0x1e186000000f1c7969)) (.leaf 0x2b4f4baebfe0000011))
      (.fork (.fork (.leaf 0x1f007f9e01ff9e01e2) (.leaf 0x7fffff81ffff81ffe0))
      (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x2b4f4baebfebaebff0))
      (.leaf 0x6def82ea8202ea8208)) (.fork (.leaf 0x63a09981d71981d704)
      (.leaf 0x7a600000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x141e329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x3f306000000f35d549)) (.fork (.fork
      (.leaf 0xffe000f3c000f3c2) (.leaf 0x630080000019e40707)) (.leaf 0x2b4f4baebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0xf1c016f1c016a))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x6def9a80a29a80a288))))))

/-- A part of `table1_1`. -/
def table1_1_27 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7f40647f40642))
      (.leaf 0x2b4f4baebfe0000011)) (.fork (.fork (.leaf 0x7f00fff4075ff40742)
      (.leaf 0x7fff5f81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x74b8be79e7fe79e7e4)) (.leaf 0x1f1e629e10429e1044)) (.fork
      (.leaf 0x141e368078f68078f0) (.leaf 0x141e200000169a78f1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121060145140145140) (.leaf 0x80000000000000)) (.leaf 0x63a080000019e5d705)) (.fork
      (.fork (.leaf 0x6def82ea8202ea8208) (.leaf 0x1f006000001f940143))
      (.leaf 0x7cf9fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7ffe1ffff800000003)
      (.leaf 0x1f9e01ff9e01e2)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x6def9a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x19e3ae99e3ae84)) (.leaf 0x7f00e7f40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6def82ea8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x1f1e629e10429e1044) (.leaf 0x1e200000001a78f1))
      (.leaf 0x7ffe1ffff81ffff802)) (.fork (.leaf 0x141e369a78f69a78f0) (.leaf 0x800000000000))))
      (.fork (.fork (.fork (.fork (.leaf 0x63a099e5d719e5d704) (.leaf 0x6d7aa57f0c257f0c20))
      (.leaf 0x80000000)) (.fork (.fork (.leaf 0x7cf9fe79e7e0000005) (.leaf 0x1a78e01a78f0))
      (.leaf 0x168078f68078f0))) (.fork (.fork (.fork (.leaf 0xffa05af2c05af2d0)
      (.leaf 0x8000000000000000)) (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0x6def9a80a29a80a288)
      (.leaf 0x2b4f4baebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xfe0001f80001f810) (.leaf 0x1f1e67801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0x2b4f4baebfe0000011) (.leaf 0x4baaa04baab0)) (.leaf 0x676d80676d84))) (.fork (.fork
      (.fork (.leaf 0x44ef86cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1f1a6000000f1c7969))
      (.fork (.leaf 0xffe000f3c000f3c2) (.leaf 0x2b4f4baebfebaebff0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x60e580000019e3ae85)) (.leaf 0x7ffe1ffff81ffff802)) (.fork
      (.fork (.leaf 0x3f306f35d54f35d548) (.leaf 0x673eba80f3da80f3c0)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x4011f5d75ff5d75fe8))
      (.leaf 0x7fb0f8744118744110)) (.fork (.leaf 0x6d019d6a04bd6a04a2)
      (.leaf 0xe78000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0x6d7a1ffff81ffff802)) (.leaf 0x1f1e67801867801864)) (.fork (.fork
      (.leaf 0xe780676d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x3f306000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x1f1a6f1c796f1c7968) (.leaf 0x3feffafef3dafef3c0)) (.leaf 0x800000000))
      (.fork (.leaf 0x2b4f4baebfe0000011) (.leaf 0x1d6a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7ffe1ffff800000003) (.leaf 0x1ff4075ff40742)) (.leaf 0x6cb8a26cb8a30)) (.fork (.fork
      (.leaf 0x80000) (.leaf 0x2b4f4baebfebaebff0)) (.leaf 0xffe000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x7fb0f8744118744110) (.leaf 0xe78000000063ae85)) (.leaf 0x2b4f4baebfebaebff0))
      (.fork (.leaf 0xe78067ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table1_1`. -/
def table1_1_28 : Bank ℕ :=
  .fork table1_1_26 table1_1_27

/-- A part of `table1_1`. -/
def table1_1_29 : Bank ℕ :=
  .fork table1_1_25 table1_1_28

/-- A part of `table1_2`. -/
def table1_2_30 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x7fb0f501451d014510)) (.fork (.fork (.leaf 0x72601d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x6d018000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x61e791c3ae99e3ae84) (.leaf 0x7ff7555f6dbd7f6da0)) (.leaf 0x100000000)) (.fork (.fork
      (.leaf 0x5295f5d75fe0000009) (.leaf 0x1c79601c7968)) (.leaf 0x700796f007968)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d620208a00a28a002) (.leaf 0x10c3aa90c3aa94))
      (.leaf 0x6d0187ca0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x4011f5d75ff5d75fe8))
      (.leaf 0xf7e0016da0016da2))) (.fork (.fork (.fork (.leaf 0x7fb0e5550405750410)
      (.leaf 0x12600000001c7969)) (.leaf 0x7cf1f659e7fe79e7e4)) (.fork (.leaf 0x1f12671c796f1c7968)
      (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5e00007e0001)
      (.leaf 0x7ca0627ea0622)) (.leaf 0x5295f5d75fe0000009)) (.fork (.fork
      (.leaf 0x6d0197ca06bfea06a2) (.leaf 0x75b2b280f3da80f3c0)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x0)) (.leaf 0x7fb0e5550405750410)) (.fork
      (.leaf 0x1f126700796f007968) (.leaf 0x1f126000000f1c7969)))) (.fork (.fork (.fork (.fork
      (.leaf 0x47000a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x61e780000019e3ae85)) (.fork
      (.fork (.leaf 0xf7e0016da0016da2) (.leaf 0x1f006000000f1c016b))
      (.leaf 0x5295f5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7cf1f659e7e0000005)
      (.leaf 0x1794015f940142)) (.leaf 0x1d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x7fb0f501451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7ff7e0000000000000) (.leaf 0x10000000000000)) (.leaf 0xe78047ff8067ff84)) (.fork
      (.fork (.leaf 0x1f16651e08251e0824) (.leaf 0x7f004000001ff40743))
      (.leaf 0x5295f5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7ff617dff800000003)
      (.leaf 0x714054f34054a)) (.leaf 0x7159447359448)) (.fork (.leaf 0x100000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x2b46038eb80baeb812))
      (.leaf 0x6de7904a20986a2088)) (.fork (.fork (.leaf 0xe78046f38066f384)
      (.leaf 0x100000000000000000)) (.leaf 0x44e780000016cbaab1))) (.fork (.fork (.fork
      (.leaf 0x1416369a78f69a78f0) (.leaf 0x7ff7e7df9e67ff9e60)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x7cf1f659e7e0000005) (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c1066180066180068) (.leaf 0x7ef5f2def3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x5295f5d75fe0000009) (.leaf 0x47ff8067ff84)) (.leaf 0x46f38066f384))) (.fork (.fork
      (.fork (.leaf 0x3f3067159447359448) (.leaf 0x1000000000000000)) (.leaf 0x1416200000169a78f1))
      (.fork (.leaf 0xf7e0019e60019e62) (.leaf 0x7cf1f659e7fe79e7e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6de7904a20986a2088) (.leaf 0x40e780000010c3aa95)) (.leaf 0x7ff617dff81ffff802))
      (.fork (.fork (.leaf 0x44e796cbaab6cbaab0) (.leaf 0x5ff7e7819e67819e60))
      (.leaf 0x100000000000))) (.fork (.fork (.fork (.leaf 0x1000) (.leaf 0x2306038ebfebaebff0))
      (.leaf 0x1f16651e08251e0824)) (.fork (.leaf 0x7f00f2d4035af40342)
      (.leaf 0xe78000000067ff85))))))

/-- A part of `table1_2`. -/
def table1_2_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17dfffe0000000) (.leaf 0x0))
      (.leaf 0x4000000)) (.fork (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x5bfae05bfaf0))
      (.leaf 0x1d9c603d9c68))) (.fork (.fork (.fork (.leaf 0x1f12651c692d1c6928)
      (.leaf 0x400000000000000)) (.leaf 0x44e780000016cbaab1)) (.fork (.fork
      (.leaf 0xf7e0016da0016da2) (.leaf 0x610180000019e20687)) (.leaf 0x0)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5010c25010c21) (.leaf 0x1f106000000f145149)) (.leaf 0x7ff617dff81ffff802))
      (.fork (.fork (.leaf 0x1f00779e01ff9e01e2) (.leaf 0x6533f781ffff81ffe0))
      (.leaf 0x40000000000))) (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x20541861fe1861ff8))
      (.leaf 0x6de7904a20986a2088)) (.fork (.leaf 0x61e79181ae9981ae84)
      (.leaf 0xf7a00000005bfaf1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4)
      (.leaf 0x2b46038eb80baeb812)) (.leaf 0x1f1667801867801864)) (.fork (.fork
      (.leaf 0x72601d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x44e796cbaab6cbaab0) (.leaf 0x0)) (.leaf 0x400000000)) (.fork
      (.leaf 0x5295f5d75fe0000009) (.leaf 0x1181ae9981ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7ff617dff800000003) (.leaf 0x714514f145148)) (.leaf 0x51c692d1c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x5295f5d75ff5d75fe8)) (.leaf 0xf7e0016da0016da2))) (.fork (.fork
      (.fork (.leaf 0x6de7904a20986a2088) (.leaf 0xe78000000043fa95)) (.leaf 0x5295f5d75ff5d75fe8))
      (.fork (.leaf 0xf7a05bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e00007e00007ec) (.leaf 0x72600000003dfd69))
      (.leaf 0x1f00729e01da9e01c2)) (.fork (.fork (.leaf 0x4000) (.leaf 0x74b0b659e7fe79e7e4))
      (.leaf 0x7fb0e5550405750410))) (.fork (.fork (.fork (.leaf 0x1f16651e08251e0824)
      (.leaf 0xe7800000004baab1)) (.leaf 0x7ff617dff81ffff802)) (.fork (.leaf 0x61e791c3ae99e3ae84)
      (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x2b004104050924050a)
      (.leaf 0x7ef5e7df9e67ff9e60)) (.leaf 0x40000000)) (.fork (.fork (.leaf 0x7cf1f659e7e0000005)
      (.leaf 0x43ae8063ae84)) (.leaf 0x701d54f01d548))) (.fork (.fork (.fork
      (.leaf 0x63a090c4d318e4d304) (.leaf 0x4000000000000000)) (.leaf 0x6d018000001fea06a3)) (.fork
      (.leaf 0x7fb0f501451d014510) (.leaf 0x5295f5d75ff5d75fe8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x60e180418600618600) (.leaf 0x40000000000000)) (.leaf 0x72601dfd603dfd68))
      (.fork (.fork (.leaf 0x7fb0e5550405750410) (.leaf 0x1f006000001f9e01e3))
      (.leaf 0x7cf1f659e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7ff617dff800000003)
      (.leaf 0x11c20699e20686)) (.leaf 0x10c4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x7fb0f501451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x5091f45147f45147ec)) (.leaf 0x1f16651e08251e0824)) (.fork (.fork
      (.leaf 0x3f306701d54f01d548) (.leaf 0x400000000000000000)) (.leaf 0x61e780000019e3ae85)))
      (.fork (.fork (.fork (.leaf 0x6d0197ca06bfea06a2) (.leaf 0x6736a7df9e67ff9e60))
      (.leaf 0x4000000000)) (.fork (.leaf 0x5295f5d75fe0000009) (.leaf 0x129e01da9e01c2))))))

/-- A part of `table1_2`. -/
def table1_2_32 : Bank ℕ :=
  .fork table1_2_30 table1_2_31

/-- A part of `table1_2`. -/
def table1_2_33 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x0))
      (.leaf 0x1f00751e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x5091f45147f45147ec))
      (.leaf 0x1f16629e10429e1044))) (.fork (.fork (.fork (.leaf 0x7fb0f0544118744110)
      (.leaf 0xf7000000005bfaf1)) (.leaf 0x7ff617dff81ffff802)) (.fork (.fork
      (.leaf 0x63a091c5d719e5d704) (.leaf 0x3fe7e7819e67819e60)) (.leaf 0x0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x408590c20290c20294) (.leaf 0x6d72b2def3dafef3c0)) (.leaf 0x20000000))
      (.fork (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x43fa8043fa94)) (.leaf 0x1681aab681aab0)))
      (.fork (.fork (.fork (.leaf 0x61e791432c99632c84) (.leaf 0x2000000000000000))
      (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0xf7e0019e60019e62)
      (.leaf 0x7cf1f659e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7f001780001f800000) (.leaf 0x20000000000000)) (.leaf 0xf7a05bfae05bfaf0)) (.fork
      (.fork (.leaf 0x1f16629e10429e1044) (.leaf 0x3f006000000f34054b))
      (.leaf 0x2b47438ebfebaebff0))) (.fork (.fork (.fork (.leaf 0x7ff617dff800000003) (.leaf 0x0))
      (.leaf 0x11432c99632c84)) (.fork (.leaf 0x200000) (.leaf 0xf7e0019e60019e62)))) (.fork (.fork
      (.fork (.fork (.leaf 0x20) (.leaf 0x6d7217dff81ffff802)) (.leaf 0x7fb0f0544118744110)) (.fork
      (.fork (.leaf 0x44e79681aab681aab0) (.leaf 0x200000000000000000))
      (.leaf 0x63a080000019e5d705))) (.fork (.fork (.fork (.leaf 0x7f00f7d4075ff40742)
      (.leaf 0x6533e55f0c257f0c20)) (.leaf 0x2000000000)) (.fork (.leaf 0x7cf1f659e7e0000005)
      (.leaf 0x151e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2)
      (.leaf 0x2b47438ebfebaebff0)) (.leaf 0x6de79280a29a80a288)) (.fork (.fork
      (.leaf 0xf7a05b9a605b9a70) (.leaf 0x20000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x3f306715d54f35d548) (.leaf 0x75b2b55f6dbd7f6da0)) (.leaf 0x200000000))
      (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54b0b4514014514004) (.leaf 0x71c796f1c7968)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x2306038ebfebaebff0)) (.leaf 0xf7e000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x6de782ca8202ea8208) (.leaf 0xe78000000067ff85)) (.leaf 0x7cf1f659e7fe79e7e4))
      (.fork (.leaf 0x72601dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x10006198006181) (.leaf 0x1e106000000f1c7969)) (.leaf 0x2b47438ebfe0000011))
      (.fork (.fork (.leaf 0x1f00779e01ff9e01e2) (.leaf 0x7ff7f781ffff81ffe0))
      (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x2b47438ebfebaebff0))
      (.leaf 0x6de782ca8202ea8208)) (.fork (.leaf 0x63a09181d71981d704)
      (.leaf 0x72600000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x1416329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x3f306000000f35d549)) (.fork (.fork
      (.leaf 0xf7e000f3c000f3c2) (.leaf 0x630080000019e40707)) (.leaf 0x2b47438ebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x7cf1f659e7e0000005) (.leaf 0x71c016f1c016a))
      (.leaf 0x5b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x6de79280a29a80a288))))))

/-- A part of `table1_2`. -/
def table1_2_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0))
      (.leaf 0x2b47438ebfe0000011)) (.fork (.fork (.leaf 0x7f00f7d4075ff40742)
      (.leaf 0x7ff75781ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x74b0b659e7fe79e7e4)) (.leaf 0x1f16629e10429e1044)) (.fork
      (.leaf 0x1416368078f68078f0) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121060145140145140) (.leaf 0x80000000000000)) (.leaf 0x63a080000019e5d705)) (.fork
      (.fork (.leaf 0x6de782ca8202ea8208) (.leaf 0x1f006000001f940143))
      (.leaf 0x7cf1f659e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7ff617dff800000003)
      (.leaf 0x179e01ff9e01e2)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x6de79280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x11c3ae99e3ae84)) (.leaf 0x7f00e7d40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6de782ca8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x1f16629e10429e1044) (.leaf 0x0)) (.leaf 0x7ff617dff81ffff802)) (.fork
      (.leaf 0x1416369a78f69a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63a091c5d719e5d704) (.leaf 0x6d72a55f0c257f0c20)) (.leaf 0x80000000)) (.fork (.fork
      (.leaf 0x7cf1f659e7e0000005) (.leaf 0x1a78e01a78f0)) (.leaf 0x168078f68078f0))) (.fork (.fork
      (.fork (.leaf 0xf7a05af2c05af2d0) (.leaf 0x8000000000000000)) (.leaf 0x7f00e000001ff40743))
      (.fork (.leaf 0x6de79280a29a80a288) (.leaf 0x2b47438ebfebaebff0)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xf60001f80001f810) (.leaf 0x1f1667801867801864))
      (.leaf 0x8000000)) (.fork (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x4baaa04baab0))
      (.leaf 0x476d80676d84))) (.fork (.fork (.fork (.leaf 0x44e786cb8a26cb8a30) (.leaf 0x0))
      (.leaf 0x1f126000000f1c7969)) (.fork (.leaf 0xf7e000f3c000f3c2)
      (.leaf 0x2b47438ebfebaebff0)))) (.fork (.fork (.fork (.fork (.leaf 0x2809242809241)
      (.leaf 0x60e580000019e3ae85)) (.leaf 0x7ff617dff81ffff802)) (.fork (.fork
      (.leaf 0x3f306715d54f35d548) (.leaf 0x6736b280f3da80f3c0)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x4011f5d75ff5d75fe8)) (.leaf 0x7fb0f0544118744110))
      (.fork (.leaf 0x6d01954a04bd6a04a2) (.leaf 0xe78000000067ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0x6d7217dff81ffff802)) (.leaf 0x1f1667801867801864)) (.fork
      (.fork (.leaf 0xe780476d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x3f306000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x1f12671c796f1c7968) (.leaf 0x3fe7f2def3dafef3c0))
      (.leaf 0x800000000)) (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x154a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7ff617dff800000003) (.leaf 0x17d4075ff40742))
      (.leaf 0x6cb8a26cb8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x2b47438ebfebaebff0))
      (.leaf 0xf7e000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x7fb0f0544118744110)
      (.leaf 0xe78000000063ae85)) (.leaf 0x2b47438ebfebaebff0)) (.fork (.leaf 0xe78047ff8067ff84)
      (.leaf 0x0))))))

/-- A part of `table1_2`. -/
def table1_2_35 : Bank ℕ :=
  .fork table1_2_33 table1_2_34

/-- A part of `table1_2`. -/
def table1_2_36 : Bank ℕ :=
  .fork table1_2_32 table1_2_35

/-- A part of `table1_3`. -/
def table1_3_37 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x3fb0f1004519004510)) (.fork (.fork (.leaf 0x72601c6d203c6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x2d018000001bea06a3))) (.fork (.fork (.fork
      (.leaf 0x21e791c2ae99e2ae84) (.leaf 0x3ff7515e6db97e6da0)) (.leaf 0x100000000)) (.fork (.fork
      (.leaf 0x1295f1d65fe0000009) (.leaf 0x0)) (.leaf 0x300796b007968)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2d620208a00a28a002) (.leaf 0x10c2aa90c2aa94)) (.leaf 0x2d0183ca0623ea0622))
      (.fork (.fork (.leaf 0x0) (.leaf 0x11f1d65ff1d65fe8)) (.leaf 0xf7e0006da0006da2))) (.fork
      (.fork (.fork (.leaf 0x3fb0e1540401740410) (.leaf 0x12600000001c7969))
      (.leaf 0x3cf1f258e7fa78e7e4)) (.fork (.leaf 0x1f12631c796b1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5e00007e0001) (.leaf 0x3ca0623ea0622))
      (.leaf 0x1295f1d65fe0000009)) (.fork (.fork (.leaf 0x2d0193ca06bbea06a2)
      (.leaf 0x35b2b280f3da80f3c0)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x100) (.leaf 0x0))
      (.leaf 0x3fb0e1540401740410)) (.fork (.leaf 0x1f126300796b007968)
      (.leaf 0x1f126000000b1c7969)))) (.fork (.fork (.fork (.fork (.leaf 0x47000a28a00a28a0)
      (.leaf 0x100000000000000)) (.leaf 0x21e780000019e2ae85)) (.fork (.fork
      (.leaf 0xf7e0006da0006da2) (.leaf 0x1f006000000b1c016b)) (.leaf 0x1295f1d65ff1d65fe8)))
      (.fork (.fork (.fork (.leaf 0x3cf1f258e7e0000005) (.leaf 0x1394015b940142))
      (.leaf 0x1c6d203c6d28)) (.fork (.leaf 0x1000000) (.leaf 0x3fb0f1004519004510)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ff7e0000000000000) (.leaf 0x10000000000000))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x1f16611e08211e0824) (.leaf 0x3f004000001bf40743))
      (.leaf 0x1295f1d65ff1d65fe8))) (.fork (.fork (.fork (.leaf 0x3ff613def800000003)
      (.leaf 0x314054b34054a)) (.leaf 0x3149443349448)) (.fork (.leaf 0x100000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x2b46038eb80baeb812))
      (.leaf 0x2de7904a20986a2088)) (.fork (.fork (.leaf 0x0) (.leaf 0x100000000000000000))
      (.leaf 0x4e780000012caaab1))) (.fork (.fork (.fork (.leaf 0x1416329a78f29a78f0)
      (.leaf 0x3ff7e3de9e63fe9e60)) (.leaf 0x1000000000)) (.fork (.leaf 0x3cf1f258e7e0000005)
      (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c1062180062180068)
      (.leaf 0x3ef5f2def3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork (.leaf 0x1295f1d65fe0000009)
      (.leaf 0x46ff8066ff84)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x3f3063149443349448)
      (.leaf 0x1000000000000000)) (.leaf 0x1416200000129a78f1)) (.fork (.leaf 0xf7e0009e60009e62)
      (.leaf 0x3cf1f258e7fa78e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x2de7904a20986a2088)
      (.leaf 0xe780000010c2aa95)) (.leaf 0x3ff613def81bfef802)) (.fork (.fork
      (.leaf 0x4e792caaab2caaab0) (.leaf 0x1ff7e3809e63809e60)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0x2306038ebfebaebff0)) (.leaf 0x1f16611e08211e0824))
      (.fork (.leaf 0x3f00f2d4035af40342) (.leaf 0x0))))))

/-- A part of `table1_3`. -/
def table1_3_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x13deffe0000000) (.leaf 0x0))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x1295f1d65fe0000009) (.leaf 0x5afae05afaf0))
      (.leaf 0x1c9c603c9c68))) (.fork (.fork (.fork (.leaf 0x1f12611c69291c6928)
      (.leaf 0x400000000000000)) (.leaf 0x4e780000012caaab1)) (.fork (.fork
      (.leaf 0xf7e0006da0006da2) (.leaf 0x0)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1000c21000c21) (.leaf 0x1f106000000b145149)) (.leaf 0x3ff613def81bfef802)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x2533f380fffb80ffe0)) (.leaf 0x40000000000))) (.fork (.fork (.fork
      (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x2de7904a20986a2088)) (.fork
      (.leaf 0x21e79180ae9980ae84) (.leaf 0xf7a00000005afaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x2b46038eb80baeb812)) (.leaf 0x1f1663801863801864)) (.fork (.fork
      (.leaf 0x72601c9c603c9c68) (.leaf 0x40000000000000000)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x4e792caaab2caaab0) (.leaf 0x0)) (.leaf 0x400000000)) (.fork
      (.leaf 0x1295f1d65fe0000009) (.leaf 0x1180ae9980ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ff613def800000003) (.leaf 0x314514b145148)) (.leaf 0x11c69291c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x1295f1d65ff1d65fe8)) (.leaf 0xf7e0006da0006da2))) (.fork (.fork
      (.fork (.leaf 0x2de7904a20986a2088) (.leaf 0xe78000000042fa95)) (.leaf 0x1295f1d65ff1d65fe8))
      (.fork (.leaf 0xf7a05afae05afaf0) (.leaf 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1e00007e00007ec) (.leaf 0x72600000003cfd69)) (.leaf 0x0)) (.fork (.fork
      (.leaf 0x4000) (.leaf 0x34b0b258e7fa78e7e4)) (.leaf 0x3fb0e1540401740410))) (.fork (.fork
      (.fork (.leaf 0x1f16611e08211e0824) (.leaf 0xe7800000004aaab1)) (.leaf 0x3ff613def81bfef802))
      (.fork (.leaf 0x21e791c2ae99e2ae84) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b004104050924050a) (.leaf 0x3ef5e3de9e63fe9e60)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x3cf1f258e7e0000005) (.leaf 0x42ae8062ae84)) (.leaf 0x300d54b00d548))) (.fork (.fork
      (.fork (.leaf 0x23a090c4d318e4d304) (.leaf 0x4000000000000000)) (.leaf 0x2d018000001bea06a3))
      (.fork (.leaf 0x3fb0f1004519004510) (.leaf 0x1295f1d65ff1d65fe8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x20e180408600608600) (.leaf 0x40000000000000))
      (.leaf 0x72601cfd603cfd68)) (.fork (.fork (.leaf 0x3fb0e1540401740410)
      (.leaf 0x1f006000001b9e01e3)) (.leaf 0x3cf1f258e7fa78e7e4))) (.fork (.fork (.fork
      (.leaf 0x3ff613def800000003) (.leaf 0x11c20699e20686)) (.leaf 0x10c4d318e4d304)) (.fork
      (.leaf 0x400000) (.leaf 0x3fb0f1004519004510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x1091f05047f05047ec)) (.leaf 0x1f16611e08211e0824)) (.fork (.fork
      (.leaf 0x3f306300d54b00d548) (.leaf 0x0)) (.leaf 0x21e780000019e2ae85))) (.fork (.fork (.fork
      (.leaf 0x2d0193ca06bbea06a2) (.leaf 0x2736a3de9e63fe9e60)) (.leaf 0x4000000000)) (.fork
      (.leaf 0x1295f1d65fe0000009) (.leaf 0x0))))))

/-- A part of `table1_3`. -/
def table1_3_39 : Bank ℕ :=
  .fork table1_3_37 table1_3_38

/-- A part of `table1_3`. -/
def table1_3_40 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1bfeffe0) (.leaf 0x0))
      (.leaf 0x1f00711e01b91e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1091f05047f05047ec))
      (.leaf 0x1f16629e10429e1044))) (.fork (.fork (.fork (.leaf 0x3fb0f0544118744110)
      (.leaf 0xf7000000005afaf1)) (.leaf 0x3ff613def81bfef802)) (.fork (.fork
      (.leaf 0x23a091c4d719e4d704) (.leaf 0x0)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8590c20290c20294) (.leaf 0x2d72b2def3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0x0) (.leaf 0x42fa8042fa94)) (.leaf 0x1280aab280aab0))) (.fork (.fork (.fork
      (.leaf 0x21e791422c99622c84) (.leaf 0x2000000000000000)) (.leaf 0x3f00e000001bf40743)) (.fork
      (.leaf 0xf7e0009e60009e62) (.leaf 0x3cf1f258e7fa78e7e4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3f001380001b800000) (.leaf 0x20000000000000)) (.leaf 0xf7a05afae05afaf0))
      (.fork (.fork (.leaf 0x1f16629e10429e1044) (.leaf 0x3f006000000b34054b)) (.leaf 0x0))) (.fork
      (.fork (.fork (.leaf 0x3ff613def800000003) (.leaf 0x0)) (.leaf 0x11422c99622c84)) (.fork
      (.leaf 0x200000) (.leaf 0xf7e0009e60009e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x2d7213def81bfef802)) (.leaf 0x3fb0f0544118744110)) (.fork (.fork
      (.leaf 0x4e79280aab280aab0) (.leaf 0x200000000000000000)) (.leaf 0x23a080000019e4d705)))
      (.fork (.fork (.fork (.leaf 0x3f00f3d4075bf40742) (.leaf 0x2533e15e0c217e0c20))
      (.leaf 0x2000000000)) (.fork (.leaf 0x3cf1f258e7e0000005) (.leaf 0x111e01b91e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x2b47438ebfebaebff0))
      (.leaf 0x0)) (.fork (.fork (.leaf 0xf7a05a9a605a9a70) (.leaf 0x20000000000000000))
      (.leaf 0x1f006000001b9e01e3))) (.fork (.fork (.fork (.leaf 0x3f306314d54b34d548)
      (.leaf 0x35b2b15e6db97e6da0)) (.leaf 0x200000000)) (.fork (.leaf 0x2b47438ebfe0000011)
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x14b0b0504010504004)
      (.leaf 0x31c796b1c7968)) (.leaf 0x129a70d29a70d0)) (.fork (.fork (.leaf 0x20000)
      (.leaf 0x2306038ebfebaebff0)) (.leaf 0xf7e000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x2de782ca8202ea8208) (.leaf 0xe78000000066ff85)) (.leaf 0x3cf1f258e7fa78e7e4)) (.fork
      (.leaf 0x72601cfd603cfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10006198006181) (.leaf 0x1e106000000b1c7969)) (.leaf 0x2b47438ebfe0000011)) (.fork
      (.fork (.leaf 0x1f00739e01fb9e01e2) (.leaf 0x3ff7f380fffb80ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x2b47438ebfebaebff0))
      (.leaf 0x2de782ca8202ea8208)) (.fork (.leaf 0x23a09180d71980d704)
      (.leaf 0x72600000003cfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x1416329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x3f306000000b34d549)) (.fork (.fork
      (.leaf 0xf7e000f3c000f3c2) (.leaf 0x230080000019e40707)) (.leaf 0x2b47438ebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x3cf1f258e7e0000005) (.leaf 0x31c016b1c016a))
      (.leaf 0x5a9a605a9a70)) (.fork (.leaf 0x2000000) (.leaf 0x0))))))

/-- A part of `table1_3`. -/
def table1_3_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0)) (.leaf 0x0)) (.fork
      (.fork (.leaf 0x3f00f3d4075bf40742) (.leaf 0x3ff75380fffb80ffe0)) (.leaf 0x8000000000)))
      (.fork (.fork (.fork (.leaf 0x80) (.leaf 0x34b0b258e7fa78e7e4)) (.leaf 0x1f16629e10429e1044))
      (.fork (.leaf 0x1416328078f28078f0) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121060145140145140) (.leaf 0x80000000000000)) (.leaf 0x23a080000019e4d705)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x1f006000001b940143)) (.leaf 0x3cf1f258e7fa78e7e4))) (.fork (.fork
      (.fork (.leaf 0x3ff613def800000003) (.leaf 0x139e01fb9e01e2)) (.leaf 0x5af2c05af2d0)) (.fork
      (.leaf 0x800000) (.leaf 0x2de79280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x11c2ae99e2ae84)) (.leaf 0x3f00e3d40643f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x20541861fe1861ff8)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x1f16629e10429e1044) (.leaf 0x0)) (.leaf 0x3ff613def81bfef802)) (.fork
      (.leaf 0x1416329a78f29a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x23a091c4d719e4d704) (.leaf 0x2d72a15e0c217e0c20)) (.leaf 0x80000000)) (.fork (.fork
      (.leaf 0x3cf1f258e7e0000005) (.leaf 0x1a78e01a78f0)) (.leaf 0x128078f28078f0))) (.fork (.fork
      (.fork (.leaf 0xf7a05af2c05af2d0) (.leaf 0x8000000000000000)) (.leaf 0x3f00e000001bf40743))
      (.fork (.leaf 0x2de79280a29a80a288) (.leaf 0x0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf60000f80000f810) (.leaf 0x1f1663801863801864)) (.leaf 0x8000000)) (.fork
      (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x4aaaa04aaab0)) (.leaf 0x466d80666d84))) (.fork
      (.fork (.fork (.leaf 0x4e782ca8a22ca8a30) (.leaf 0x0)) (.leaf 0x1f126000000b1c7969)) (.fork
      (.leaf 0xf7e000f3c000f3c2) (.leaf 0x2b47438ebfebaebff0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x20e580000019e2ae85)) (.leaf 0x3ff613def81bfef802)) (.fork
      (.fork (.leaf 0x3f306314d54b34d548) (.leaf 0x2736b280f3da80f3c0)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x11f1d65ff1d65fe8)) (.leaf 0x3fb0f0544118744110))
      (.fork (.leaf 0x2d01914a04b96a04a2) (.leaf 0xe78000000066ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0x2d7213def81bfef802)) (.leaf 0x1f1663801863801864)) (.fork
      (.fork (.leaf 0xe780466d80666d84) (.leaf 0x80000000000000000)) (.leaf 0x3f306000000b34d549)))
      (.fork (.fork (.fork (.leaf 0x1f12631c796b1c7968) (.leaf 0x3fe7f2def3dafef3c0))
      (.leaf 0x800000000)) (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x114a04b96a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3ff613def800000003) (.leaf 0x13d4075bf40742))
      (.leaf 0x2ca8a22ca8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x0))
      (.leaf 0xf7e000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x3fb0f0544118744110)
      (.leaf 0xe78000000062ae85)) (.leaf 0x2b47438ebfebaebff0)) (.fork (.leaf 0xe78046ff8066ff84)
      (.leaf 0x0))))))

/-- A part of `table1_3`. -/
def table1_3_42 : Bank ℕ :=
  .fork table1_3_40 table1_3_41

/-- A part of `table1_3`. -/
def table1_3_43 : Bank ℕ :=
  .fork table1_3_39 table1_3_42

/-- A part of `table1_4`. -/
def table1_4_44 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x3fb0f1004519004510)) (.fork (.fork (.leaf 0x72601c6d203c6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x2d018000001bea06a3))) (.fork (.fork (.fork
      (.leaf 0x21e791c2ae99e2ae84) (.leaf 0x3ff7515e6db97e6da0)) (.leaf 0x100000000)) (.fork (.fork
      (.leaf 0x1295f1d65fe0000009) (.leaf 0x0)) (.leaf 0x300796b007968)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2d620208a00a28a002) (.leaf 0x10c2aa90c2aa94)) (.leaf 0x2d0183ca0623ea0622))
      (.fork (.fork (.leaf 0x0) (.leaf 0x11f1d65ff1d65fe8)) (.leaf 0xf7e0006da0006da2))) (.fork
      (.fork (.fork (.leaf 0x3fb0e1540401740410) (.leaf 0x12600000001c7969))
      (.leaf 0x3cf1f258e7fa78e7e4)) (.fork (.leaf 0x1f12631c796b1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5e00007e0001) (.leaf 0x3ca0623ea0622))
      (.leaf 0x1295f1d65fe0000009)) (.fork (.fork (.leaf 0x2d0193ca06bbea06a2)
      (.leaf 0x35b2b280f3da80f3c0)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x100) (.leaf 0x0))
      (.leaf 0x3fb0e1540401740410)) (.fork (.leaf 0x1f126300796b007968)
      (.leaf 0x1f126000000b1c7969)))) (.fork (.fork (.fork (.fork (.leaf 0x47000a28a00a28a0)
      (.leaf 0x100000000000000)) (.leaf 0x21e780000019e2ae85)) (.fork (.fork
      (.leaf 0xf7e0006da0006da2) (.leaf 0x1f006000000b1c016b)) (.leaf 0x1295f1d65ff1d65fe8)))
      (.fork (.fork (.fork (.leaf 0x3cf1f258e7e0000005) (.leaf 0x1394015b940142))
      (.leaf 0x1c6d203c6d28)) (.fork (.leaf 0x1000000) (.leaf 0x3fb0f1004519004510)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ff7e0000000000000) (.leaf 0x10000000000000))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x1f16611e08211e0824) (.leaf 0x3f004000001bf40743))
      (.leaf 0x1295f1d65ff1d65fe8))) (.fork (.fork (.fork (.leaf 0x3ff613def800000003)
      (.leaf 0x314054b34054a)) (.leaf 0x3149443349448)) (.fork (.leaf 0x100000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x2b46038eb80baeb812))
      (.leaf 0x2de7904a20986a2088)) (.fork (.fork (.leaf 0x0) (.leaf 0x100000000000000000))
      (.leaf 0x4e780000012caaab1))) (.fork (.fork (.fork (.leaf 0x1416329a78f29a78f0)
      (.leaf 0x3ff7e3de9e63fe9e60)) (.leaf 0x1000000000)) (.fork (.leaf 0x3cf1f258e7e0000005)
      (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c1062180062180068)
      (.leaf 0x3ef5f2def3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork (.leaf 0x1295f1d65fe0000009)
      (.leaf 0x46ff8066ff84)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x3f3063149443349448)
      (.leaf 0x1000000000000000)) (.leaf 0x1416200000129a78f1)) (.fork (.leaf 0xf7e0009e60009e62)
      (.leaf 0x3cf1f258e7fa78e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x2de7904a20986a2088)
      (.leaf 0xe780000010c2aa95)) (.leaf 0x3ff613def81bfef802)) (.fork (.fork
      (.leaf 0x4e792caaab2caaab0) (.leaf 0x1ff7e3809e63809e60)) (.leaf 0x100000000000))) (.fork
      (.fork (.fork (.leaf 0x1000) (.leaf 0x2306038ebfebaebff0)) (.leaf 0x1f16611e08211e0824))
      (.fork (.leaf 0x3f00f2d4035af40342) (.leaf 0x0))))))

/-- A part of `table1_4`. -/
def table1_4_45 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x13deffe0000000) (.leaf 0x0))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x1295f1d65fe0000009) (.leaf 0x5afae05afaf0))
      (.leaf 0x1c9c603c9c68))) (.fork (.fork (.fork (.leaf 0x1f12611c69291c6928)
      (.leaf 0x400000000000000)) (.leaf 0x4e780000012caaab1)) (.fork (.fork
      (.leaf 0xf7e0006da0006da2) (.leaf 0x0)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1000c21000c21) (.leaf 0x1f106000000b145149)) (.leaf 0x3ff613def81bfef802)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x2533f380fffb80ffe0)) (.leaf 0x40000000000))) (.fork (.fork (.fork
      (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x2de7904a20986a2088)) (.fork
      (.leaf 0x21e79180ae9980ae84) (.leaf 0xf7a00000005afaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x2b46038eb80baeb812)) (.leaf 0x1f1663801863801864)) (.fork (.fork
      (.leaf 0x72601c9c603c9c68) (.leaf 0x40000000000000000)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x4e792caaab2caaab0) (.leaf 0x0)) (.leaf 0x400000000)) (.fork
      (.leaf 0x1295f1d65fe0000009) (.leaf 0x1180ae9980ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ff613def800000003) (.leaf 0x314514b145148)) (.leaf 0x11c69291c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x1295f1d65ff1d65fe8)) (.leaf 0xf7e0006da0006da2))) (.fork (.fork
      (.fork (.leaf 0x2de7904a20986a2088) (.leaf 0xe78000000042fa95)) (.leaf 0x1295f1d65ff1d65fe8))
      (.fork (.leaf 0xf7a05afae05afaf0) (.leaf 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1e00007e00007ec) (.leaf 0x72600000003cfd69)) (.leaf 0x0)) (.fork (.fork
      (.leaf 0x4000) (.leaf 0x34b0b258e7fa78e7e4)) (.leaf 0x3fb0e1540401740410))) (.fork (.fork
      (.fork (.leaf 0x1f16611e08211e0824) (.leaf 0xe7800000004aaab1)) (.leaf 0x3ff613def81bfef802))
      (.fork (.leaf 0x21e791c2ae99e2ae84) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b0041040509240502) (.leaf 0x3ef5e3de9e63fe9e60)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x3cf1f258e7e0000005) (.leaf 0x42ae8062ae84)) (.leaf 0x300d54b00d548))) (.fork (.fork
      (.fork (.leaf 0x23a090c4d318e4d304) (.leaf 0x4000000000000000)) (.leaf 0x2d018000001bea06a3))
      (.fork (.leaf 0x3fb0f1004519004510) (.leaf 0x1295f1d65ff1d65fe8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x20e180408600608600) (.leaf 0x40000000000000))
      (.leaf 0x72601cfd603cfd68)) (.fork (.fork (.leaf 0x3fb0e1540401740410)
      (.leaf 0x1f006000001b9e01e3)) (.leaf 0x3cf1f258e7fa78e7e4))) (.fork (.fork (.fork
      (.leaf 0x3ff613def800000003) (.leaf 0x11c20699e20686)) (.leaf 0x10c4d318e4d304)) (.fork
      (.leaf 0x400000) (.leaf 0x3fb0f1004519004510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x1091f05047f05047ec)) (.leaf 0x1f16611e08211e0824)) (.fork (.fork
      (.leaf 0x3f306300d54b00d548) (.leaf 0x0)) (.leaf 0x21e780000019e2ae85))) (.fork (.fork (.fork
      (.leaf 0x2d0193ca06bbea06a2) (.leaf 0x2736a3de9e63fe9e60)) (.leaf 0x4000000000)) (.fork
      (.leaf 0x1295f1d65fe0000009) (.leaf 0x0))))))

/-- A part of `table1_4`. -/
def table1_4_46 : Bank ℕ :=
  .fork table1_4_44 table1_4_45

/-- A part of `table1_4`. -/
def table1_4_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1bfeffe0) (.leaf 0x0))
      (.leaf 0x1f00711e01b91e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1091f05047f05047ec))
      (.leaf 0x1f16629e10429e1044))) (.fork (.fork (.fork (.leaf 0x3fb0f0544118744110)
      (.leaf 0xf7000000005afaf1)) (.leaf 0x3ff613def81bfef802)) (.fork (.fork
      (.leaf 0x23a091c4d719e4d704) (.leaf 0x0)) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8590c20290c20284) (.leaf 0x2d72b2def3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0x0) (.leaf 0x42fa8042fa94)) (.leaf 0x1280aab280aab0))) (.fork (.fork (.fork
      (.leaf 0x21e791422c99622c84) (.leaf 0x2000000000000000)) (.leaf 0x3f00e000001bf40743)) (.fork
      (.leaf 0xf7e0009e60009e62) (.leaf 0x3cf1f258e7fa78e7e4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3f001380001b800000) (.leaf 0x20000000000000)) (.leaf 0xf7a05afae05afaf0))
      (.fork (.fork (.leaf 0x1f16629e10429e1044) (.leaf 0x3f006000000b34054b)) (.leaf 0x0))) (.fork
      (.fork (.fork (.leaf 0x3ff613def800000003) (.leaf 0x0)) (.leaf 0x11422c99622c84)) (.fork
      (.leaf 0x200000) (.leaf 0xf7e0009e60009e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x2d7213def81bfef802)) (.leaf 0x3fb0f0544118744110)) (.fork (.fork
      (.leaf 0x4e79280aab280aab0) (.leaf 0x200000000000000000)) (.leaf 0x23a080000019e4d705)))
      (.fork (.fork (.fork (.leaf 0x3f00f3d4075bf40742) (.leaf 0x2533e15e0c217e0c20))
      (.leaf 0x2000000000)) (.fork (.leaf 0x3cf1f258e7e0000005) (.leaf 0x111e01b91e01a2))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x2b47438ebfebaebff0))
      (.leaf 0x0)) (.fork (.fork (.leaf 0xf7a05a9a605a9a70) (.leaf 0x20000000000000000))
      (.leaf 0x1f006000001b9e01e3))) (.fork (.fork (.fork (.leaf 0x3f306314d54b34d548)
      (.leaf 0x35b2b15e6db97e6da0)) (.leaf 0x200000000)) (.fork (.leaf 0x2b47438ebfe0000011)
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x14b0b0504010504004)
      (.leaf 0x31c796b1c7968)) (.leaf 0x129a70d29a70d0)) (.fork (.fork (.leaf 0x20000)
      (.leaf 0x2306038ebfebaebff0)) (.leaf 0xf7e000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x2de782ca8202ea8208) (.leaf 0xe78000000066ff85)) (.leaf 0x3cf1f258e7fa78e7e4)) (.fork
      (.leaf 0x72601cfd603cfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10006198006181) (.leaf 0x1e106000000b1c7969)) (.leaf 0x2b47438ebfe0000011)) (.fork
      (.fork (.leaf 0x1f00739e01fb9e01e2) (.leaf 0x3ff7f380fffb80ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x2b47438ebfebaebff0))
      (.leaf 0x2de782ca8202ea8208)) (.fork (.leaf 0x23a09180d71980d704)
      (.leaf 0x72600000003cfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x1416329a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x3f306000000b34d549)) (.fork (.fork
      (.leaf 0xf7e000f3c000f3c2) (.leaf 0x230080000019e40707)) (.leaf 0x2b47438ebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x3cf1f258e7e0000005) (.leaf 0x31c016b1c016a))
      (.leaf 0x5a9a605a9a70)) (.fork (.leaf 0x2000000) (.leaf 0x0))))))

/-- A part of `table1_4`. -/
def table1_4_48 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0)) (.leaf 0x0)) (.fork
      (.fork (.leaf 0x3f00f3d4075bf40742) (.leaf 0x3ff75380fffb80ffe0)) (.leaf 0x8000000000)))
      (.fork (.fork (.fork (.leaf 0x80) (.leaf 0x34b0b258e7fa78e7e4)) (.leaf 0x1f16629e10429e1044))
      (.fork (.leaf 0x1416328078f28078f0) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121060145140145140) (.leaf 0x80000000000000)) (.leaf 0x23a080000019e4d705)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x1f006000001b940143)) (.leaf 0x3cf1f258e7fa78e7e4))) (.fork (.fork
      (.fork (.leaf 0x3ff613def800000003) (.leaf 0x139e01fb9e01e2)) (.leaf 0x5af2c05af2d0)) (.fork
      (.leaf 0x800000) (.leaf 0x2de79280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x11c2ae99e2ae84)) (.leaf 0x3f00e3d40643f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x20541861fe1861ff8)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x1f16629e10429e1044) (.leaf 0x0)) (.leaf 0x3ff613def81bfef802)) (.fork
      (.leaf 0x1416329a78f29a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x23a091c4d719e4d704) (.leaf 0x2d72a15e0c217e0c20)) (.leaf 0x80000000)) (.fork (.fork
      (.leaf 0x3cf1f258e7e0000005) (.leaf 0x1a78e01a78f0)) (.leaf 0x128078f28078f0))) (.fork (.fork
      (.fork (.leaf 0xf7a05af2c05af2d0) (.leaf 0x8000000000000000)) (.leaf 0x3f00e000001bf40743))
      (.fork (.leaf 0x2de79280a29a80a288) (.leaf 0x0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf60000f80000f810) (.leaf 0x1f1663801863801864)) (.leaf 0x8000000)) (.fork
      (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x4aaaa04aaab0)) (.leaf 0x466d80666d84))) (.fork
      (.fork (.fork (.leaf 0x4e782ca8a22ca8a30) (.leaf 0x0)) (.leaf 0x1f126000000b1c7969)) (.fork
      (.leaf 0xf7e000f3c000f3c2) (.leaf 0x2b47438ebfebaebff0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x20e580000019e2ae85)) (.leaf 0x3ff613def81bfef802)) (.fork
      (.fork (.leaf 0x3f306314d54b34d548) (.leaf 0x2736b280f3da80f3c0)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x11f1d65ff1d65fe8)) (.leaf 0x3fb0f0544118744110))
      (.fork (.leaf 0x2d01914a04b96a04a2) (.leaf 0xe78000000066ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0x2d7213def81bfef802)) (.leaf 0x1f1663801863801864)) (.fork
      (.fork (.leaf 0xe780466d80666d84) (.leaf 0x80000000000000000)) (.leaf 0x3f306000000b34d549)))
      (.fork (.fork (.fork (.leaf 0x1f12631c796b1c7968) (.leaf 0x3fe7f2def3dafef3c0))
      (.leaf 0x800000000)) (.fork (.leaf 0x2b47438ebfe0000011) (.leaf 0x114a04b96a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3ff613def800000003) (.leaf 0x13d4075bf40742))
      (.leaf 0x2ca8a22ca8a30)) (.fork (.fork (.leaf 0x80000) (.leaf 0x0))
      (.leaf 0xf7e000f3c000f3c2))) (.fork (.fork (.fork (.leaf 0x3fb0f0544118744110)
      (.leaf 0xe78000000062ae85)) (.leaf 0x2b47438ebfebaebff0)) (.fork (.leaf 0xe78046ff8066ff84)
      (.leaf 0x0))))))

/-- A part of `table1_4`. -/
def table1_4_49 : Bank ℕ :=
  .fork table1_4_47 table1_4_48

/-- A part of `table1_4`. -/
def table1_4_50 : Bank ℕ :=
  .fork table1_4_46 table1_4_49

/-- A part of `table1_5`. -/
def table1_5_51 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x5285e5975ff5d75fe8))
      (.leaf 0x7fa0ed01451d014510)) (.fork (.fork (.leaf 0x6a603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x6d018000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x61e789a3ae99e3ae84) (.leaf 0x7fef4d3f6dbd7f6da0)) (.leaf 0x100000000)) (.fork (.fork
      (.leaf 0x5285e5975fe0000009) (.leaf 0x1c79601c7968)) (.leaf 0xf00796f007968)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d6a0a28a00a28a002) (.leaf 0x83aa90c3aa94))
      (.leaf 0x6d0187aa0627ea0622)) (.fork (.fork (.leaf 0x10000) (.leaf 0x4001e5975ff5d75fe8))
      (.leaf 0xefe0016da0016da2))) (.fork (.fork (.fork (.leaf 0x7fa0e5350405750410) (.leaf 0x0))
      (.leaf 0x7ce9ee39e7fe79e7e4)) (.fork (.leaf 0x1f0a6f1c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e00007e0001) (.leaf 0x0))
      (.leaf 0x5285e5975fe0000009)) (.fork (.fork (.leaf 0x6d018faa06bfea06a2)
      (.leaf 0x75aaaa80f3da80f3c0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x5285e5975ff5d75fe8)) (.leaf 0x7fa0e5350405750410)) (.fork
      (.leaf 0x1f0a6f00796f007968) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f000a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x61e780000019e3ae85)) (.fork
      (.fork (.leaf 0xefe0016da0016da2) (.leaf 0x1f006000000f1c016b))
      (.leaf 0x5285e5975ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x7ce9ee39e7e0000005)
      (.leaf 0xf94015f940142)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x7fa0ed01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7fefe0000000000000) (.leaf 0x0)) (.leaf 0xe78027ff8067ff84)) (.fork (.fork
      (.leaf 0x1f0e651e08251e0824) (.leaf 0x7f004000001ff40743)) (.leaf 0x5285e5975ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x7fee0fbff800000003) (.leaf 0xf34054f34054a))
      (.leaf 0x7359447359448)) (.fork (.leaf 0x100000) (.leaf 0xefe0019e60019e62)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10) (.leaf 0x2b4e0baeb80baeb812)) (.leaf 0x6def882a20986a2088)) (.fork
      (.fork (.leaf 0xe78026f38066f384) (.leaf 0x100000000000000000))
      (.leaf 0x44ef80000016cbaab1))) (.fork (.fork (.fork (.leaf 0x140e269a78f69a78f0)
      (.leaf 0x7fefe7bf9e67ff9e60)) (.leaf 0x1000000000)) (.fork (.leaf 0x7ce9ee39e7e0000005)
      (.leaf 0xab4035af40342))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c0866180066180068)
      (.leaf 0x7eedeabef3dafef3c0)) (.leaf 0x10000000)) (.fork (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0x27ff8067ff84)) (.leaf 0x26f38066f384))) (.fork (.fork (.fork
      (.leaf 0x3f2067359447359448) (.leaf 0x0)) (.leaf 0x140e200000169a78f1)) (.fork
      (.leaf 0xefe0019e60019e62) (.leaf 0x7ce9ee39e7fe79e7e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6def882a20986a2088) (.leaf 0x40e780000010c3aa95)) (.leaf 0x7fee0fbff81ffff802))
      (.fork (.fork (.leaf 0x44ef868baab6cbaab0) (.leaf 0x5fe7e7819e67819e60))
      (.leaf 0x100000000000))) (.fork (.fork (.fork (.leaf 0x1000) (.leaf 0x230e0baebfebaebff0))
      (.leaf 0x1f0e651e08251e0824)) (.fork (.leaf 0x7f00eab4035af40342)
      (.leaf 0xe78000000067ff85))))))

/-- A part of `table1_5`. -/
def table1_5_52 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbfffe0000000)
      (.leaf 0x1f0e67801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0x1bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1f0a6d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x44ef80000016cbaab1)) (.fork
      (.fork (.leaf 0xefe0016da0016da2) (.leaf 0x610180000019e20687))
      (.leaf 0x5285e5975ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x1f006000000f145149)) (.leaf 0x7fee0fbff81ffff802)) (.fork (.fork
      (.leaf 0x1f006f9e01ff9e01e2) (.leaf 0x652bef81ffff81ffe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6def882a20986a2088)) (.fork
      (.leaf 0x61e78981ae9981ae84) (.leaf 0xefa00000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x2b4e0baeb80baeb812)) (.leaf 0x1f0e67801867801864)) (.fork (.fork
      (.leaf 0x6a603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x44ef868baab6cbaab0) (.leaf 0x5fe7ed3f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x5285e5975fe0000009) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7fee0fbff800000003) (.leaf 0xf14514f145148)) (.leaf 0xd1c692d1c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x5285e5975ff5d75fe8)) (.leaf 0xefe0016da0016da2))) (.fork (.fork
      (.fork (.leaf 0x6def882a20986a2088) (.leaf 0xe78000000043fa95)) (.leaf 0x5285e5975ff5d75fe8))
      (.fork (.leaf 0xefa01bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e00007e00007ec) (.leaf 0x0)) (.leaf 0x1f006a9e01da9e01c2)) (.fork
      (.fork (.leaf 0x4000) (.leaf 0x74a8ae39e7fe79e7e4)) (.leaf 0x7fa0e5350405750410))) (.fork
      (.fork (.fork (.leaf 0x1f0e651e08251e0824) (.leaf 0xef800000004baab1))
      (.leaf 0x7fee0fbff81ffff802)) (.fork (.leaf 0x61e789a3ae99e3ae84) (.leaf 0x0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2b004924050924050a) (.leaf 0x7eede7bf9e67ff9e60))
      (.leaf 0x40000000)) (.fork (.fork (.leaf 0x7ce9ee39e7e0000005) (.leaf 0x23ae8063ae84))
      (.leaf 0xf01d54f01d548))) (.fork (.fork (.fork (.leaf 0x63a088a4d318e4d304)
      (.leaf 0x4000000000000000)) (.leaf 0x6d018000001fea06a3)) (.fork (.leaf 0x7fa0ed01451d014510)
      (.leaf 0x5285e5975ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x60e180218600618600) (.leaf 0x40000000000000)) (.leaf 0x6a603dfd603dfd68)) (.fork
      (.fork (.leaf 0x7fa0e5350405750410) (.leaf 0x1f006000001f9e01e3))
      (.leaf 0x7ce9ee39e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7fee0fbff800000003) (.leaf 0x0))
      (.leaf 0x8a4d318e4d304)) (.fork (.leaf 0x400000) (.leaf 0x7fa0ed01451d014510)))) (.fork
      (.fork (.fork (.fork (.leaf 0x40) (.leaf 0x5081e41147f45147ec)) (.leaf 0x1f0e651e08251e0824))
      (.fork (.fork (.leaf 0x3f206f01d54f01d548) (.leaf 0x400000000000000000))
      (.leaf 0x61e780000019e3ae85))) (.fork (.fork (.fork (.leaf 0x6d018faa06bfea06a2)
      (.leaf 0x672ea7bf9e67ff9e60)) (.leaf 0x4000000000)) (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0xa9e01da9e01c2))))))

/-- A part of `table1_5`. -/
def table1_5_53 : Bank ℕ :=
  .fork table1_5_51 table1_5_52

/-- A part of `table1_5`. -/
def table1_5_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0xefa00000005bfaf1))
      (.leaf 0x1f006d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x5081e41147f45147ec))
      (.leaf 0x1f0e629e10429e1044))) (.fork (.fork (.fork (.leaf 0x7fa0e8344118744110)
      (.leaf 0xef000000005bfaf1)) (.leaf 0x7fee0fbff81ffff802)) (.fork (.fork
      (.leaf 0x63a089a5d719e5d704) (.leaf 0x3fefe7819e67819e60)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x408580820290c20294) (.leaf 0x6d6aaabef3dafef3c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0x2b4f4baebfe0000011) (.leaf 0x3fa8043fa94))
      (.leaf 0x681aab681aab0))) (.fork (.fork (.fork (.leaf 0x61e789232c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0xefe0019e60019e62)
      (.leaf 0x7ce9ee39e7fe79e7e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7f000f80001f800000) (.leaf 0x20000000000000)) (.leaf 0xefa01bfae05bfaf0)) (.fork
      (.fork (.leaf 0x1f0e629e10429e1044) (.leaf 0x3f006000000f34054b))
      (.leaf 0x2b4f4baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x7fee0fbff800000003)
      (.leaf 0x9a40719e40706)) (.leaf 0x9232c99632c84)) (.fork (.leaf 0x200000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x20) (.leaf 0x6d6a0fbff81ffff802))
      (.leaf 0x7fa0e8344118744110)) (.fork (.fork (.leaf 0x44ef8681aab681aab0)
      (.leaf 0x200000000000000000)) (.leaf 0x63a080000019e5d705))) (.fork (.fork (.fork
      (.leaf 0x7f00efb4075ff40742) (.leaf 0x652be53f0c257f0c20)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x7ce9ee39e7e0000005) (.leaf 0xd1e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2) (.leaf 0x0)) (.leaf 0x6def8a80a29a80a288)) (.fork (.fork
      (.leaf 0xefa01b9a605b9a70) (.leaf 0x20000000000000000)) (.leaf 0x1f006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x3f206f35d54f35d548) (.leaf 0x75aaad3f6dbd7f6da0)) (.leaf 0x200000000))
      (.fork (.leaf 0x2b4f4baebfe0000011) (.leaf 0x981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54a0a4114014514004) (.leaf 0xf1c796f1c7968)) (.leaf 0x29a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x230e0baebfebaebff0)) (.leaf 0xefe000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x6def82aa8202ea8208) (.leaf 0xe78000000067ff85)) (.leaf 0x7ce9ee39e7fe79e7e4))
      (.fork (.leaf 0x6a603dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x8006198006181) (.leaf 0x1e086000000f1c7969)) (.leaf 0x2b4f4baebfe0000011))
      (.fork (.fork (.leaf 0x1f006f9e01ff9e01e2) (.leaf 0x7fefef81ffff81ffe0))
      (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x0))
      (.leaf 0x6def82aa8202ea8208)) (.fork (.leaf 0x63a08981d71981d704)
      (.leaf 0x6a600000003dfd69)))) (.fork (.fork (.fork (.fork (.leaf 0x140e229a70d29a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x3f206000000f35d549)) (.fork (.fork
      (.leaf 0xefe000f3c000f3c2) (.leaf 0x630080000019e40707)) (.leaf 0x2b4f4baebfebaebff0)))
      (.fork (.fork (.fork (.leaf 0x7ce9ee39e7e0000005) (.leaf 0xf1c016f1c016a))
      (.leaf 0x1b9a605b9a70)) (.fork (.leaf 0x2000000) (.leaf 0x6def8a80a29a80a288))))))

/-- A part of `table1_5`. -/
def table1_5_55 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7b40647f40642))
      (.leaf 0x2b4f4baebfe0000011)) (.fork (.fork (.leaf 0x7f00efb4075ff40742)
      (.leaf 0x7fef4f81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x74a8ae39e7fe79e7e4)) (.leaf 0x1f0e629e10429e1044)) (.fork
      (.leaf 0x140e268078f68078f0) (.leaf 0x140e200000169a78f1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x120060145140145140) (.leaf 0x80000000000000)) (.leaf 0x63a080000019e5d705)) (.fork
      (.fork (.leaf 0x6def82aa8202ea8208) (.leaf 0x1f006000001f940143))
      (.leaf 0x7ce9ee39e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x7fee0fbff800000003)
      (.leaf 0xf9e01ff9e01e2)) (.leaf 0x1af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x6def8a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x9a3ae99e3ae84)) (.leaf 0x7f00e7b40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x20541861fe1861ff8)) (.leaf 0x6def82aa8202ea8208))) (.fork
      (.fork (.fork (.leaf 0x1f0e629e10429e1044) (.leaf 0xe200000001a78f1))
      (.leaf 0x7fee0fbff81ffff802)) (.fork (.leaf 0x140e269a78f69a78f0) (.leaf 0x800000000000))))
      (.fork (.fork (.fork (.fork (.leaf 0x63a089a5d719e5d704) (.leaf 0x6d6aa53f0c257f0c20))
      (.leaf 0x80000000)) (.fork (.fork (.leaf 0x7ce9ee39e7e0000005) (.leaf 0x1a78e01a78f0))
      (.leaf 0x68078f68078f0))) (.fork (.fork (.fork (.leaf 0xefa01af2c05af2d0)
      (.leaf 0x8000000000000000)) (.leaf 0x7f00e000001ff40743)) (.fork (.leaf 0x6def8a80a29a80a288)
      (.leaf 0x2b4f4baebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xee0001f80001f810) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0x2b4f4baebfe0000011) (.leaf 0xbaaa04baab0)) (.leaf 0x276d80676d84))) (.fork (.fork
      (.fork (.leaf 0x44ef868b8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1f0a6000000f1c7969))
      (.fork (.leaf 0xefe000f3c000f3c2) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x60e580000019e3ae85)) (.leaf 0x7fee0fbff81ffff802)) (.fork
      (.fork (.leaf 0x3f206f35d54f35d548) (.leaf 0x672eaa80f3da80f3c0)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x4001e5975ff5d75fe8))
      (.leaf 0x7fa0e8344118744110)) (.fork (.leaf 0x6d018d2a04bd6a04a2)
      (.leaf 0xe78000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0x6d6a0fbff81ffff802)) (.leaf 0x1f0e67801867801864)) (.fork (.fork
      (.leaf 0xe780276d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x3f206000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x1f0a6f1c796f1c7968) (.leaf 0x0)) (.leaf 0x800000000)) (.fork
      (.leaf 0x2b4f4baebfe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7fee0fbff800000003) (.leaf 0xfb4075ff40742)) (.leaf 0x68b8a26cb8a30)) (.fork (.fork
      (.leaf 0x80000) (.leaf 0x2b4f4baebfebaebff0)) (.leaf 0xefe000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x7fa0e8344118744110) (.leaf 0xe78000000063ae85)) (.leaf 0x2b4f4baebfebaebff0))
      (.fork (.leaf 0xe78027ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table1_5`. -/
def table1_5_56 : Bank ℕ :=
  .fork table1_5_54 table1_5_55

/-- A part of `table1_5`. -/
def table1_5_57 : Bank ℕ :=
  .fork table1_5_53 table1_5_56

/-- A part of `table1_6`. -/
def table1_6_58 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x5285e5975ff5d75fe8))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x6a603d6d203d6d28) (.leaf 0x10000000000000000))
      (.leaf 0x4d018000001dea06a3))) (.fork (.fork (.fork (.leaf 0x41e789a32e99e32e84)
      (.leaf 0x5fef4d3f6dbd7f6da0)) (.leaf 0x100000000)) (.fork (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0x1c79601c7968)) (.leaf 0xd00796d007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd6a08282008282002) (.leaf 0x832a90c32a94)) (.leaf 0x4d0185aa0625ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x4001e5975ff5d75fe8)) (.leaf 0xefe0016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x5fa0e5350405750410) (.leaf 0x0)) (.leaf 0x5ce9ec3967fc7967e4)) (.fork
      (.leaf 0x1f0a6d1c796d1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e00007e0001) (.leaf 0x0)) (.leaf 0x5285e5975fe0000009)) (.fork (.fork
      (.leaf 0x4d018daa06bdea06a2) (.leaf 0x55aaa88073d88073c0)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x5285e5975ff5d75fe8)) (.leaf 0x5fa0e5350405750410))
      (.fork (.leaf 0x1f0a6d00796d007968) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f000a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x41e780000019e32e85)) (.fork
      (.fork (.leaf 0xefe0016da0016da2) (.leaf 0x1f006000000d1c016b))
      (.leaf 0x5285e5975ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x5ce9ec3967e0000005)
      (.leaf 0xd94015d940142)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000) (.leaf 0x0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5fefe0000000000000) (.leaf 0x0))
      (.leaf 0xe780277f80677f84)) (.fork (.fork (.leaf 0x1f0e651e08251e0824)
      (.leaf 0x5f004000001df40743)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x5fee0dbf7800000003)
      (.leaf 0xd34054d34054a)) (.leaf 0x5351445351448)) (.fork (.leaf 0x100000)
      (.leaf 0xefe0011e60011e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10)
      (.leaf 0xb4e09ae3809ae3812)) (.leaf 0x4def882a20986a2088)) (.fork (.fork
      (.leaf 0xe780267380667384) (.leaf 0x100000000000000000)) (.leaf 0x44ef80000014cb2ab1)))
      (.fork (.fork (.fork (.leaf 0x140e249a78f49a78f0) (.leaf 0x5fefe5bf1e65ff1e60))
      (.leaf 0x1000000000)) (.fork (.leaf 0x5ce9ec3967e0000005) (.leaf 0x8b40358f40342))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1c0864180064180068) (.leaf 0x5eede8be73d8fe73c0))
      (.leaf 0x10000000)) (.fork (.fork (.leaf 0x0) (.leaf 0x277f80677f84))
      (.leaf 0x267380667384))) (.fork (.fork (.fork (.leaf 0x1f2065351445351448) (.leaf 0x0))
      (.leaf 0x140e200000149a78f1)) (.fork (.leaf 0xefe0011e60011e62)
      (.leaf 0x5ce9ec3967fc7967e4)))) (.fork (.fork (.fork (.fork (.leaf 0x4def882a20986a2088)
      (.leaf 0x40e780000010c32a95)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x44ef848b2ab4cb2ab0) (.leaf 0x0)) (.leaf 0x100000000000))) (.fork (.fork (.fork
      (.leaf 0x1000) (.leaf 0x30e09ae3fe9ae3ff0)) (.leaf 0x1f0e651e08251e0824)) (.fork
      (.leaf 0x5f00e8b40358f40342) (.leaf 0xe780000000677f85))))))

/-- A part of `table1_6`. -/
def table1_6_59 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdbf7fe0000000)
      (.leaf 0x1f0e65801865801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0x1b7ae05b7af0)) (.leaf 0x3d1c603d1c68))) (.fork (.fork (.fork
      (.leaf 0x1f0a6d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x44ef80000014cb2ab1)) (.fork
      (.fork (.leaf 0xefe0016da0016da2) (.leaf 0x410180000019e20687))
      (.leaf 0x5285e5975ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x1f006000000d145149)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x1f006d9e01fd9e01e2) (.leaf 0x452bed817ffd817fe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x4def882a20986a2088)) (.fork
      (.leaf 0x41e789812e99812e84) (.leaf 0xefa00000005b7af1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0xb4e09ae3809ae3812)) (.leaf 0x1f0e65801865801864)) (.fork (.fork
      (.leaf 0x6a603d1c603d1c68) (.leaf 0x40000000000000000)) (.leaf 0x1f006000001d9e01e3))) (.fork
      (.fork (.fork (.leaf 0x44ef848b2ab4cb2ab0) (.leaf 0x5fe7ed3f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x5285e5975fe0000009) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5fee0dbf7800000003) (.leaf 0xd14514d145148)) (.leaf 0xd1c692d1c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x0)) (.leaf 0xefe0016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x4def882a20986a2088) (.leaf 0xe780000000437a95)) (.leaf 0x5285e5975ff5d75fe8)) (.fork
      (.leaf 0xefa01b7ae05b7af0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1e00007e00007ec) (.leaf 0x0)) (.leaf 0x1f00689e01d89e01c2)) (.fork (.fork
      (.leaf 0x4000) (.leaf 0x54a8ac3967fc7967e4)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x1f0e651e08251e0824) (.leaf 0xef800000004b2ab1)) (.leaf 0x5fee0dbf781dff7802)) (.fork
      (.leaf 0x41e789a32e99e32e84) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb004924050924050a) (.leaf 0x5eede5bf1e65ff1e60)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x5ce9ec3967e0000005) (.leaf 0x232e80632e84)) (.leaf 0xd01554d015548))) (.fork (.fork
      (.fork (.leaf 0x43a088a45318e45304) (.leaf 0x4000000000000000)) (.leaf 0x4d018000001dea06a3))
      (.fork (.leaf 0x5fa0ed01451d014510) (.leaf 0x0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40e180210600610600) (.leaf 0x40000000000000)) (.leaf 0x6a603d7d603d7d68)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x1f006000001d9e01e3)) (.leaf 0x5ce9ec3967fc7967e4))) (.fork (.fork
      (.fork (.leaf 0x5fee0dbf7800000003) (.leaf 0x0)) (.leaf 0x8a45318e45304)) (.fork
      (.leaf 0x400000) (.leaf 0x5fa0ed01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x5081e41147f45147ec)) (.leaf 0x1f0e651e08251e0824)) (.fork (.fork
      (.leaf 0x1f206d01554d015548) (.leaf 0x400000000000000000)) (.leaf 0x41e780000019e32e85)))
      (.fork (.fork (.fork (.leaf 0x4d018daa06bdea06a2) (.leaf 0x472ea5bf1e65ff1e60))
      (.leaf 0x4000000000)) (.fork (.leaf 0x0) (.leaf 0x89e01d89e01c2))))))

/-- A part of `table1_6`. -/
def table1_6_60 : Bank ℕ :=
  .fork table1_6_58 table1_6_59

/-- A part of `table1_6`. -/
def table1_6_61 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1dff7fe0) (.leaf 0xefa00000005b7af1))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x2000) (.leaf 0x5081e41147f45147ec))
      (.leaf 0x1f0e609e10409e1044))) (.fork (.fork (.fork (.leaf 0x5fa0e8344118744110)
      (.leaf 0xef000000005b7af1)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x43a089a55719e55704) (.leaf 0x1fefe5811e65811e60)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x408580820290c20294) (.leaf 0x4d6aa8be73d8fe73c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xb4f49ae3fe0000011) (.leaf 0x37a80437a94))
      (.leaf 0x4812ab4812ab0))) (.fork (.fork (.fork (.leaf 0x41e789232c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x5f00e000001df40743)) (.fork (.leaf 0xefe0011e60011e62)
      (.leaf 0x5ce9ec3967fc7967e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5f000d80001d800000) (.leaf 0x20000000000000)) (.leaf 0xefa01b7ae05b7af0)) (.fork
      (.fork (.leaf 0x1f0e609e10409e1044) (.leaf 0x1f006000000d34054b))
      (.leaf 0xb4f49ae3fe9ae3ff0))) (.fork (.fork (.fork (.leaf 0x5fee0dbf7800000003)
      (.leaf 0x9a40719e40706)) (.leaf 0x9232c99632c84)) (.fork (.leaf 0x200000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x20) (.leaf 0x4d6a0dbf781dff7802))
      (.leaf 0x5fa0e8344118744110)) (.fork (.fork (.leaf 0x44ef84812ab4812ab0) (.leaf 0x0))
      (.leaf 0x43a080000019e55705))) (.fork (.fork (.fork (.leaf 0x5f00edb4075df40742)
      (.leaf 0x452be53f0c257f0c20)) (.leaf 0x2000000000)) (.fork (.leaf 0x5ce9ec3967e0000005)
      (.leaf 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x0))
      (.leaf 0x4def88802298802288)) (.fork (.fork (.leaf 0xefa01b1a605b1a70)
      (.leaf 0x20000000000000000)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x1f206d35554d355548)
      (.leaf 0x55aaad3f6dbd7f6da0)) (.leaf 0x200000000)) (.fork (.leaf 0xb4f49ae3fe0000011)
      (.leaf 0x9815719815704)))) (.fork (.fork (.fork (.fork (.leaf 0x54a0a4114014514004)
      (.leaf 0xd1c796d1c7968)) (.leaf 0x9a70d09a70d0)) (.fork (.fork (.leaf 0x20000)
      (.leaf 0x30e09ae3fe9ae3ff0)) (.leaf 0xefe00073c00073c2))) (.fork (.fork (.fork
      (.leaf 0x4def80aa0200ea0208) (.leaf 0xe780000000677f85)) (.leaf 0x5ce9ec3967fc7967e4)) (.fork
      (.leaf 0x6a603d7d603d7d68) (.leaf 0x0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8006198006181) (.leaf 0x1e086000000d1c7969)) (.leaf 0xb4f49ae3fe0000011)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x5fefed817ffd817fe0)) (.leaf 0x20000000000))) (.fork (.fork (.fork
      (.leaf 0x200) (.leaf 0x0)) (.leaf 0x4def80aa0200ea0208)) (.fork (.leaf 0x43a089815719815704)
      (.leaf 0x6a600000003d7d69)))) (.fork (.fork (.fork (.fork (.leaf 0x140e209a70d09a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x1f206000000d355549)) (.fork (.fork
      (.leaf 0xefe00073c00073c2) (.leaf 0x0)) (.leaf 0xb4f49ae3fe9ae3ff0))) (.fork (.fork (.fork
      (.leaf 0x5ce9ec3967e0000005) (.leaf 0xd1c016d1c016a)) (.leaf 0x1b1a605b1a70)) (.fork
      (.leaf 0x0) (.leaf 0x4def88802298802288))))))

/-- A part of `table1_6`. -/
def table1_6_62 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x5b40645f40642))
      (.leaf 0xb4f49ae3fe0000011)) (.fork (.fork (.leaf 0x5f00edb4075df40742)
      (.leaf 0x5fef4d817ffd817fe0)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x54a8ac3967fc7967e4)) (.leaf 0x1f0e609e10409e1044)) (.fork
      (.leaf 0x140e248078f48078f0) (.leaf 0x140e200000149a78f1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x120060145140145140) (.leaf 0x80000000000000)) (.leaf 0x43a080000019e55705)) (.fork
      (.fork (.leaf 0x4def80aa0200ea0208) (.leaf 0x1f006000001d940143))
      (.leaf 0x5ce9ec3967fc7967e4))) (.fork (.fork (.fork (.leaf 0x5fee0dbf7800000003)
      (.leaf 0xd9e01fd9e01e2)) (.leaf 0x1a72c05a72d0)) (.fork (.leaf 0x800000)
      (.leaf 0x4def88802298802288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x9a32e99e32e84)) (.leaf 0x5f00e5b40645f40642)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x20541861fe1861ff8)) (.leaf 0x4def80aa0200ea0208))) (.fork (.fork
      (.fork (.leaf 0x1f0e609e10409e1044) (.leaf 0xe200000001a78f1)) (.leaf 0x5fee0dbf781dff7802))
      (.fork (.leaf 0x140e249a78f49a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43a089a55719e55704) (.leaf 0x4d6aa53f0c257f0c20)) (.leaf 0x80000000)) (.fork (.fork
      (.leaf 0x5ce9ec3967e0000005) (.leaf 0x0)) (.leaf 0x48078f48078f0))) (.fork (.fork (.fork
      (.leaf 0xefa01a72c05a72d0) (.leaf 0x8000000000000000)) (.leaf 0x5f00e000001df40743)) (.fork
      (.leaf 0x4def88802298802288) (.leaf 0xb4f49ae3fe9ae3ff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xee00017800017810) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xb4f49ae3fe0000011) (.leaf 0xb2aa04b2ab0)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x44ef848b0a24cb0a30) (.leaf 0x800000000000000)) (.leaf 0x1f0a6000000d1c7969)) (.fork
      (.leaf 0xefe00073c00073c2) (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x801240801241)
      (.leaf 0x40e580000019e32e85)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x1f206d35554d355548) (.leaf 0x472ea88073d88073c0)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x4001e5975ff5d75fe8)) (.leaf 0x5fa0e8344118744110))
      (.fork (.leaf 0x4d018d2a04bd6a04a2) (.leaf 0x0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8) (.leaf 0x4d6a0dbf781dff7802)) (.leaf 0x1f0e65801865801864)) (.fork (.fork
      (.leaf 0x0) (.leaf 0x80000000000000000)) (.leaf 0x1f206000000d355549))) (.fork (.fork (.fork
      (.leaf 0x1f0a6d1c796d1c7968) (.leaf 0x0)) (.leaf 0x800000000)) (.fork
      (.leaf 0xb4f49ae3fe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5fee0dbf7800000003) (.leaf 0xdb4075df40742)) (.leaf 0x48b0a24cb0a30)) (.fork (.fork
      (.leaf 0x80000) (.leaf 0xb4f49ae3fe9ae3ff0)) (.leaf 0xefe00073c00073c2))) (.fork (.fork
      (.fork (.leaf 0x5fa0e8344118744110) (.leaf 0xe780000000632e85)) (.leaf 0xb4f49ae3fe9ae3ff0))
      (.fork (.leaf 0x0) (.leaf 0x8000000000000))))))

/-- A part of `table1_6`. -/
def table1_6_63 : Bank ℕ :=
  .fork table1_6_61 table1_6_62

/-- A part of `table1_6`. -/
def table1_6_64 : Bank ℕ :=
  .fork table1_6_60 table1_6_63

/-- A part of `table1_7`. -/
def table1_7_65 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x5285e5975ff5d75fe8))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x6a603d6d203d6d28) (.leaf 0x10000000000000000))
      (.leaf 0x4d018000001dea06a3))) (.fork (.fork (.fork (.leaf 0x41e789a32e99e32e84)
      (.leaf 0x5fef4d3f6dbd7f6da0)) (.leaf 0x100000000)) (.fork (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0x1c79601c7968)) (.leaf 0xd00796d007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd6a08282008282002) (.leaf 0x832a90c32a94)) (.leaf 0x4d0185aa0625ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x4001e5975ff5d75fe8)) (.leaf 0xefe0016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x5fa0e5350405750410) (.leaf 0x0)) (.leaf 0x5ce9ec3967fc7967e4)) (.fork
      (.leaf 0x1f0a6d1c796d1c7968) (.leaf 0x1000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3e00007e0001) (.leaf 0x0)) (.leaf 0x5285e5975fe0000009)) (.fork (.fork
      (.leaf 0x4d018daa06bdea06a2) (.leaf 0x55aaa88073d88073c0)) (.leaf 0x10000000000))) (.fork
      (.fork (.fork (.leaf 0x100) (.leaf 0x5285e5975ff5d75fe8)) (.leaf 0x5fa0e5350405750410))
      (.fork (.leaf 0x1f0a6d00796d007968) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f000a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x41e780000019e32e85)) (.fork
      (.fork (.leaf 0xefe0016da0016da2) (.leaf 0x1f006000000d1c016b))
      (.leaf 0x5285e5975ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x5ce9ec3967e0000005)
      (.leaf 0xd94015d940142)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000) (.leaf 0x0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5fefe0000000000000) (.leaf 0x0))
      (.leaf 0xe780277f80677f84)) (.fork (.fork (.leaf 0x1f0e651e08251e0824)
      (.leaf 0x5f004000001df40743)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x5fee0dbf7800000003)
      (.leaf 0xd34054d34054a)) (.leaf 0x5351445351448)) (.fork (.leaf 0x100000)
      (.leaf 0xefe0011e60011e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10)
      (.leaf 0xb4e09ae3809ae3812)) (.leaf 0x4def882a20986a2088)) (.fork (.fork
      (.leaf 0xe780267380667384) (.leaf 0x100000000000000000)) (.leaf 0x44ef80000014cb2ab1)))
      (.fork (.fork (.fork (.leaf 0x140e249a78f49a78f0) (.leaf 0x5fefe5bf1e65ff1e60))
      (.leaf 0x1000000000)) (.fork (.leaf 0x5ce9ec3967e0000005) (.leaf 0x8b40358f40342))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1c0864180064180068) (.leaf 0x5eede8be73d8fe73c0))
      (.leaf 0x10000000)) (.fork (.fork (.leaf 0x0) (.leaf 0x277f80677f84))
      (.leaf 0x267380667384))) (.fork (.fork (.fork (.leaf 0x1f2065351445351448) (.leaf 0x0))
      (.leaf 0x140e200000149a78f1)) (.fork (.leaf 0xefe0011e60011e62)
      (.leaf 0x5ce9ec3967fc7967e4)))) (.fork (.fork (.fork (.fork (.leaf 0x4def882a20986a2088)
      (.leaf 0x40e780000010c32a95)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x44ef848b2ab4cb2ab0) (.leaf 0x0)) (.leaf 0x100000000000))) (.fork (.fork (.fork
      (.leaf 0x1000) (.leaf 0x30e09ae3fe9ae3ff0)) (.leaf 0x1f0e651e08251e0824)) (.fork
      (.leaf 0x5f00e8b40358f40342) (.leaf 0xe780000000677f85))))))

/-- A part of `table1_7`. -/
def table1_7_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdbf7fe0000000)
      (.leaf 0x1f0e65801865801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x5285e5975fe0000009)
      (.leaf 0x1b7ae05b7af0)) (.leaf 0x3d1c603d1c68))) (.fork (.fork (.fork
      (.leaf 0x1f0a6d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x44ef80000014cb2ab1)) (.fork
      (.fork (.leaf 0xefe0016da0016da2) (.leaf 0x410180000019e20687))
      (.leaf 0x5285e5975ff5d75fe8)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x1f006000000d145149)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x1f006d9e01fd9e01e2) (.leaf 0x452bed817ffd817fe0)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x20541861fe1861ff8)) (.leaf 0x4def882a20986a2088)) (.fork
      (.leaf 0x41e789812e99812e84) (.leaf 0xefa00000005b7af1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0xb4e09ae3809ae3812)) (.leaf 0x1f0e65801865801864)) (.fork (.fork
      (.leaf 0x6a603d1c603d1c68) (.leaf 0x40000000000000000)) (.leaf 0x1f006000001d9e01e3))) (.fork
      (.fork (.fork (.leaf 0x44ef848b2ab4cb2ab0) (.leaf 0x5fe7ed3f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x5285e5975fe0000009) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5fee0dbf7800000003) (.leaf 0xd14514d145148)) (.leaf 0xd1c692d1c6928)) (.fork (.fork
      (.leaf 0x40000) (.leaf 0x0)) (.leaf 0xefe0016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x4def882a20986a2088) (.leaf 0xe780000000437a95)) (.leaf 0x5285e5975ff5d75fe8)) (.fork
      (.leaf 0xefa01b7ae05b7af0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1e00007e00007ec) (.leaf 0x0)) (.leaf 0x1f00689e01d89e01c2)) (.fork (.fork
      (.leaf 0x4000) (.leaf 0x54a8ac3967fc7967e4)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x1f0e651e08251e0824) (.leaf 0xef800000004b2ab1)) (.leaf 0x5fee0dbf781dff7802)) (.fork
      (.leaf 0x41e789a32e99e32e84) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb0049240509240502) (.leaf 0x5eede5bf1e65ff1e60)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x5ce9ec3967e0000005) (.leaf 0x232e80632e84)) (.leaf 0xd01554d015548))) (.fork (.fork
      (.fork (.leaf 0x43a088a45318e45304) (.leaf 0x4000000000000000)) (.leaf 0x4d018000001dea06a3))
      (.fork (.leaf 0x5fa0ed01451d014510) (.leaf 0x0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40e180210600610600) (.leaf 0x40000000000000)) (.leaf 0x6a603d7d603d7d68)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x1f006000001d9e01e3)) (.leaf 0x5ce9ec3967fc7967e4))) (.fork (.fork
      (.fork (.leaf 0x5fee0dbf7800000003) (.leaf 0x0)) (.leaf 0x8a45318e45304)) (.fork
      (.leaf 0x400000) (.leaf 0x5fa0ed01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0x5081e41147f45147ec)) (.leaf 0x1f0e651e08251e0824)) (.fork (.fork
      (.leaf 0x1f206d01554d015548) (.leaf 0x400000000000000000)) (.leaf 0x41e780000019e32e85)))
      (.fork (.fork (.fork (.leaf 0x4d018daa06bdea06a2) (.leaf 0x472ea5bf1e65ff1e60))
      (.leaf 0x4000000000)) (.fork (.leaf 0x0) (.leaf 0x89e01d89e01c2))))))

/-- A part of `table1_7`. -/
def table1_7_67 : Bank ℕ :=
  .fork table1_7_65 table1_7_66

/-- A part of `table1_7`. -/
def table1_7_68 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1dff7fe0) (.leaf 0xefa00000005b7af1))
      (.leaf 0x0)) (.fork (.fork (.leaf 0x2000) (.leaf 0x5081e41147f45147ec))
      (.leaf 0x1f0e609e10409e1044))) (.fork (.fork (.fork (.leaf 0x5fa0e8344118744110)
      (.leaf 0xef000000005b7af1)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x43a089a55719e55704) (.leaf 0x1fefe5811e65811e60)) (.leaf 0x200000000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x408580820290c20284) (.leaf 0x4d6aa8be73d8fe73c0))
      (.leaf 0x20000000)) (.fork (.fork (.leaf 0xb4f49ae3fe0000011) (.leaf 0x37a80437a94))
      (.leaf 0x4812ab4812ab0))) (.fork (.fork (.fork (.leaf 0x41e789232c99632c84)
      (.leaf 0x2000000000000000)) (.leaf 0x5f00e000001df40743)) (.fork (.leaf 0xefe0011e60011e62)
      (.leaf 0x5ce9ec3967fc7967e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5f000d80001d800000) (.leaf 0x20000000000000)) (.leaf 0xefa01b7ae05b7af0)) (.fork
      (.fork (.leaf 0x1f0e609e10409e1044) (.leaf 0x1f006000000d34054b))
      (.leaf 0xb4f49ae3fe9ae3ff0))) (.fork (.fork (.fork (.leaf 0x5fee0dbf7800000003)
      (.leaf 0x9a40719e40706)) (.leaf 0x9232c99632c84)) (.fork (.leaf 0x200000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x20) (.leaf 0x4d6a0dbf781dff7802))
      (.leaf 0x5fa0e8344118744110)) (.fork (.fork (.leaf 0x44ef84812ab4812ab0) (.leaf 0x0))
      (.leaf 0x43a080000019e55705))) (.fork (.fork (.fork (.leaf 0x5f00edb4075df40742)
      (.leaf 0x452be53f0c257f0c20)) (.leaf 0x2000000000)) (.fork (.leaf 0x5ce9ec3967e0000005)
      (.leaf 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2) (.leaf 0x0))
      (.leaf 0x4def88802298802288)) (.fork (.fork (.leaf 0xefa01b1a605b1a70)
      (.leaf 0x20000000000000000)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x1f206d35554d355548)
      (.leaf 0x55aaad3f6dbd7f6da0)) (.leaf 0x200000000)) (.fork (.leaf 0xb4f49ae3fe0000011)
      (.leaf 0x9815719815704)))) (.fork (.fork (.fork (.fork (.leaf 0x54a0a4114014514004)
      (.leaf 0xd1c796d1c7968)) (.leaf 0x9a70d09a70d0)) (.fork (.fork (.leaf 0x20000)
      (.leaf 0x30e09ae3fe9ae3ff0)) (.leaf 0xefe00073c00073c2))) (.fork (.fork (.fork
      (.leaf 0x4def80aa0200ea0208) (.leaf 0xe780000000677f85)) (.leaf 0x5ce9ec3967fc7967e4)) (.fork
      (.leaf 0x6a603d7d603d7d68) (.leaf 0x0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8006198006181) (.leaf 0x1e086000000d1c7969)) (.leaf 0xb4f49ae3fe0000011)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x5fefed817ffd817fe0)) (.leaf 0x20000000000))) (.fork (.fork (.fork
      (.leaf 0x200) (.leaf 0x0)) (.leaf 0x4def80aa0200ea0208)) (.fork (.leaf 0x43a089815719815704)
      (.leaf 0x6a600000003d7d69)))) (.fork (.fork (.fork (.fork (.leaf 0x140e209a70d09a70d0)
      (.leaf 0x200000000000000)) (.leaf 0x1f206000000d355549)) (.fork (.fork
      (.leaf 0xefe00073c00073c2) (.leaf 0x0)) (.leaf 0xb4f49ae3fe9ae3ff0))) (.fork (.fork (.fork
      (.leaf 0x5ce9ec3967e0000005) (.leaf 0xd1c016d1c016a)) (.leaf 0x1b1a605b1a70)) (.fork
      (.leaf 0x0) (.leaf 0x4def88802298802288))))))

/-- A part of `table1_7`. -/
def table1_7_69 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x5b40645f40642))
      (.leaf 0xb4f49ae3fe0000011)) (.fork (.fork (.leaf 0x5f00edb4075df40742)
      (.leaf 0x5fef4d817ffd817fe0)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x54a8ac3967fc7967e4)) (.leaf 0x1f0e609e10409e1044)) (.fork
      (.leaf 0x140e248078f48078f0) (.leaf 0x140e200000149a78f1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x120060145140145140) (.leaf 0x80000000000000)) (.leaf 0x43a080000019e55705)) (.fork
      (.fork (.leaf 0x4def80aa0200ea0208) (.leaf 0x1f006000001d940143))
      (.leaf 0x5ce9ec3967fc7967e4))) (.fork (.fork (.fork (.leaf 0x5fee0dbf7800000003)
      (.leaf 0xd9e01fd9e01e2)) (.leaf 0x1a72c05a72d0)) (.fork (.leaf 0x800000)
      (.leaf 0x4def88802298802288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30601861801861812) (.leaf 0x9a32e99e32e84)) (.leaf 0x5f00e5b40645f40642)) (.fork
      (.fork (.leaf 0x0) (.leaf 0x20541861fe1861ff8)) (.leaf 0x4def80aa0200ea0208))) (.fork (.fork
      (.fork (.leaf 0x1f0e609e10409e1044) (.leaf 0xe200000001a78f1)) (.leaf 0x5fee0dbf781dff7802))
      (.fork (.leaf 0x140e249a78f49a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43a089a55719e55704) (.leaf 0x4d6aa53f0c257f0c20)) (.leaf 0x80000000)) (.fork (.fork
      (.leaf 0x5ce9ec3967e0000005) (.leaf 0x0)) (.leaf 0x48078f48078f0))) (.fork (.fork (.fork
      (.leaf 0xefa01a72c05a72d0) (.leaf 0x8000000000000000)) (.leaf 0x5f00e000001df40743)) (.fork
      (.leaf 0x4def88802298802288) (.leaf 0xb4f49ae3fe9ae3ff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xee00017800017810) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xb4f49ae3fe0000011) (.leaf 0xb2aa04b2ab0)) (.leaf 0x0))) (.fork (.fork (.fork
      (.leaf 0x44ef848b0a24cb0a30) (.leaf 0x800000000000000)) (.leaf 0x1f0a6000000d1c7969)) (.fork
      (.leaf 0xefe00073c00073c2) (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x801240801241)
      (.leaf 0x40e580000019e32e85)) (.leaf 0x5fee0dbf781dff7802)) (.fork (.fork
      (.leaf 0x1f206d35554d355548) (.leaf 0x472ea88073d88073c0)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x4001e5975ff5d75fe8)) (.leaf 0x5fa0e8344118744110))
      (.fork (.leaf 0x4d018d2a04bd6a04a2) (.leaf 0x0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8) (.leaf 0x4d6a0dbf781dff7802)) (.leaf 0x1f0e65801865801864)) (.fork (.fork
      (.leaf 0x0) (.leaf 0x80000000000000000)) (.leaf 0x1f206000000d355549))) (.fork (.fork (.fork
      (.leaf 0x1f0a6d1c796d1c7968) (.leaf 0x0)) (.leaf 0x800000000)) (.fork
      (.leaf 0xb4f49ae3fe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5fee0dbf7800000003) (.leaf 0xdb4075df40742)) (.leaf 0x48b0a24cb0a30)) (.fork (.fork
      (.leaf 0x80000) (.leaf 0xb4f49ae3fe9ae3ff0)) (.leaf 0xefe00073c00073c2))) (.fork (.fork
      (.fork (.leaf 0x5fa0e8344118744110) (.leaf 0xe780000000632e85)) (.leaf 0xb4f49ae3fe9ae3ff0))
      (.fork (.leaf 0x0) (.leaf 0x8000000000000))))))

/-- A part of `table1_7`. -/
def table1_7_70 : Bank ℕ :=
  .fork table1_7_68 table1_7_69

/-- A part of `table1_7`. -/
def table1_7_71 : Bank ℕ :=
  .fork table1_7_67 table1_7_70

/-- The words of the types of colouring 1, as numbers in base 5. -/
def words1 : Bank ℕ :=
  words1_0

/-- The number of each word of a type of colouring 1, at the position of the word. -/
def picks1 : Bank ℕ :=
  picks1_15

/-- The table `a0` of colouring 1. -/
def table1_0 : Rows :=
  table1_0_22

/-- The table `a1` of colouring 1. -/
def table1_1 : Rows :=
  table1_1_29

/-- The table `a2` of colouring 1. -/
def table1_2 : Rows :=
  table1_2_36

/-- The table `a3` of colouring 1. -/
def table1_3 : Rows :=
  table1_3_43

/-- The table `a4` of colouring 1. -/
def table1_4 : Rows :=
  table1_4_50

/-- The table `a5` of colouring 1. -/
def table1_5 : Rows :=
  table1_5_57

/-- The table `a6` of colouring 1. -/
def table1_6 : Rows :=
  table1_6_64

/-- The table `a7` of colouring 1. -/
def table1_7 : Rows :=
  table1_7_71

/-- The script of colouring 1. -/
def script1 : TypeScript :=
  (.step table1_1 0x7fffffffffffffffff
    (.branch 1 2 4 4 1
      [(69,
        (.step table1_2 0x7ff7f7dfffffffffff
          (.branch 1 2 2 2 1
            [(60,
              (.step table1_3 0x3ff7f3defffbfeffff
                (.step table1_4 0x3ff7f3defffbfeffff
                  (.dead 3))))]))),
       (70,
        (.step table1_5 0x7fefefbfffffffffff
          (.branch 1 2 2 2 1
            [(59,
              (.step table1_6 0x5fefedbf7ffdff7fff
                (.step table1_7 0x5fefedbf7ffdff7fff
                  (.dead 3))))])))]))

/-- A point with four neighbours coloured as in `fourShape 1` is impossible. -/
theorem four1 {X : Type} (R : C.Rep X) (sym : ∀ x y, R.L x y = R.L y x)
    (B : FourFrame R 3 (fourShape 1)) : False :=
  false_of_fourFrame R rfl sym (by decide) B 71 (fun w => picks1.read (wordIndex w))
    (fun p => decode (words1.read p)) table1_0 script1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A part of `words2`. -/
def words2_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2340) (.leaf 1424)) (.leaf 1832)) (.fork
      (.leaf 1111) (.leaf 1672))) (.fork (.fork (.leaf 1831) (.leaf 1112)) (.fork (.leaf 1671)
      (.leaf 1484)))) (.fork (.fork (.fork (.fork (.leaf 188) (.leaf 999)) (.leaf 2412)) (.fork
      (.leaf 1191) (.leaf 972))) (.fork (.fork (.leaf 2411) (.leaf 1192)) (.fork (.leaf 971)
      (.leaf 1164))))) (.fork (.fork (.fork (.fork (.fork (.leaf 1508) (.leaf 1549)) (.leaf 1732))
      (.fork (.leaf 1791) (.leaf 1072))) (.fork (.fork (.leaf 1731) (.leaf 1792)) (.fork
      (.leaf 1071) (.leaf 1609)))) (.fork (.fork (.fork (.leaf 2431) (.leaf 1212)) (.fork
      (.leaf 991) (.leaf 1184))) (.fork (.fork (.leaf 1211) (.leaf 992)) (.fork (.leaf 2432)
      (.leaf 2689)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 1528) (.leaf 924))
      (.leaf 2232)) (.fork (.leaf 2791) (.leaf 2072))) (.fork (.fork (.leaf 2231) (.leaf 2792))
      (.fork (.leaf 2071) (.leaf 984)))) (.fork (.fork (.fork (.leaf 2931) (.leaf 2712)) (.fork
      (.leaf 1491) (.leaf 2684))) (.fork (.fork (.leaf 2711) (.leaf 1492)) (.fork (.leaf 2932)
      (.leaf 3039))))) (.fork (.fork (.fork (.fork (.fork (.leaf 688) (.leaf 1499)) (.leaf 2912))
      (.fork (.leaf 2691) (.leaf 1472))) (.fork (.fork (.leaf 2911) (.leaf 2692)) (.fork
      (.leaf 1471) (.leaf 2664)))) (.fork (.fork (.fork (.leaf 2831) (.leaf 2112)) (.fork
      (.leaf 2171) (.leaf 3059))) (.fork (.fork (.leaf 2111) (.leaf 2172)) (.fork (.leaf 2832)
      (.leaf 1189))))))

/-- A part of `picks2`. -/
def picks2_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 42)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 30)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 39)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 51)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 54)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 35)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 46) (.leaf 0)) (.leaf 0))))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 31)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 64)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 50) (.leaf 0))) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 3) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 48))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 32)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 44)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 59)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 41)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 49)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 37)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 40)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 57) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 33))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 1)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_2 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 43)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 34))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 2)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 45)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 29)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 60)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 56)) (.fork (.fork (.leaf 52) (.leaf 0))
      (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 36)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 65) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 4) (.leaf 0)) (.leaf 38)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 47)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 53)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_3 : Bank ℕ :=
  .fork picks2_1 picks2_2

/-- A part of `picks2`. -/
def picks2_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_5 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_6 : Bank ℕ :=
  .fork picks2_4 picks2_5

/-- A part of `picks2`. -/
def picks2_7 : Bank ℕ :=
  .fork picks2_3 picks2_6

/-- A part of `picks2`. -/
def picks2_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 62)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 58))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_9 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 63)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 66))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_10 : Bank ℕ :=
  .fork picks2_8 picks2_9

/-- A part of `picks2`. -/
def picks2_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 19)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 10))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 21)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 5)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 55))
      (.leaf 0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.fork (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 28) (.leaf 0)) (.leaf 0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0)))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 12)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 67)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 14)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 23)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_12 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork
      (.leaf 0) (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 24)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 8)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 20)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 17)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 68) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 25)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 13)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 16)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 9)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0)
      (.leaf 0))) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 7)) (.leaf 0)))) (.fork (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 26) (.leaf 0))) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.fork (.leaf 0) (.leaf 0))) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 11))
      (.leaf 0)))) (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork
      (.fork (.leaf 22) (.leaf 61)) (.leaf 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 15)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork
      (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0))
      (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 27)) (.fork (.fork (.leaf 0)
      (.leaf 0)) (.leaf 0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))) (.fork (.fork (.fork (.leaf 0) (.leaf 6))
      (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0)))) (.fork (.fork (.fork (.fork
      (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 18))) (.fork (.fork
      (.fork (.leaf 0) (.leaf 0)) (.leaf 0)) (.fork (.fork (.leaf 0) (.leaf 0)) (.leaf 0))))))))

/-- A part of `picks2`. -/
def picks2_13 : Bank ℕ :=
  .fork picks2_11 picks2_12

/-- A part of `picks2`. -/
def picks2_14 : Bank ℕ :=
  .fork picks2_10 picks2_13

/-- A part of `picks2`. -/
def picks2_15 : Bank ℕ :=
  .fork picks2_7 picks2_14

/-- A part of `table2_0`. -/
def table2_0_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x16b6d5d75ff5d75fe8))
      (.leaf 0x1f975d01451d014510)) (.fork (.fork (.leaf 0xf9e03d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1f072000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x1f0f19e3ae99e3ae84) (.leaf 0x1fffe7ff9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.leaf 0x16b6d5d75fe0000009) (.leaf 0xf00796f007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9492a28a00a28a010) (.leaf 0x19e3ae99e3ae84)) (.leaf 0x1f0727ea0627ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x16b6d5d75ff5d75fe8)) (.leaf 0xffe0016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x1f9745750405750410) (.leaf 0xf9e00000003dfd69))
      (.leaf 0x18c7fe79e7fe79e7e4)) (.fork (.leaf 0x1f8ef1c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x7e00007e0001) (.leaf 0x7ea0627ea0622))
      (.leaf 0x16b6d5d75fe0000009)) (.fork (.fork (.leaf 0x1f073fea06bfea06a2)
      (.leaf 0x1fffff81ffff81ffe0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x1086d45147f45147ec)) (.leaf 0x1f9745750405750410)) (.fork
      (.leaf 0x1f8ef00796f007968) (.leaf 0x1f8e000000f1c7969)))) (.fork (.fork (.fork (.fork
      (.leaf 0x68a00a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x1f0f00000019e3ae85)) (.fork
      (.fork (.leaf 0xffe0016da0016da2) (.leaf 0x1f0700000019e20687))
      (.leaf 0x16b6d5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x18c7fe79e7e0000005)
      (.leaf 0x19e40719e40706)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x1f975d01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fffe0000000000000) (.leaf 0x10000000000000)) (.leaf 0x3f0067ff8067ff84)) (.fork
      (.fork (.leaf 0x7f8e51e08251e0824) (.leaf 0x1f074000001ff40743))
      (.leaf 0x16b6d5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x1ff81ffff800000003)
      (.leaf 0x6187866187878)) (.leaf 0x7359447359448)) (.fork (.leaf 0x100000)
      (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10)
      (.leaf 0x1ff81ffff81ffff802)) (.leaf 0x1f4f386a20986a2088)) (.fork (.fork
      (.leaf 0x3f0066f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x124a20000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x2f8f69a78f69a78f0) (.leaf 0x1ffff87e61987e6180))
      (.leaf 0x1000000000)) (.fork (.leaf 0x18c7fe79e7e0000005) (.leaf 0x1af4035af40342))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xc0e6180066180078) (.leaf 0x1ffffd7f6dbd7f6da0))
      (.leaf 0x10000000)) (.fork (.fork (.leaf 0x16b6d5d75fe0000009) (.leaf 0x19f86019f878))
      (.leaf 0x66f38066f384))) (.fork (.fork (.fork (.leaf 0x99147359447359448)
      (.leaf 0x1000000000000000)) (.leaf 0x2f8e00000169a78f1)) (.fork (.leaf 0xffe0019e60019e62)
      (.leaf 0x18c7fe79e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1f4f386a20986a2088)
      (.leaf 0x1f1700000019e5d705)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.leaf 0x124a36cbaab6cbaab0) (.leaf 0x100000000000))) (.fork (.fork (.fork (.leaf 0x1000)
      (.leaf 0xd6dabaebfebaebff0)) (.leaf 0x7f8e51e08251e0824)) (.fork (.leaf 0x1f075af4035af40342)
      (.leaf 0x3f0000000067ff85))))))

/-- A part of `table2_0`. -/
def table2_0_17 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0000000)
      (.leaf 0x7f8e7801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x16b6d5d75fe0000009)
      (.leaf 0x5bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1f8ed1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x124a20000016cbaab1)) (.fork
      (.leaf 0xffe0016da0016da2) (.leaf 0x16b6d5d75ff5d75fe8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5010c25010c21) (.leaf 0x1f8e000000f1c7969)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.fork (.leaf 0x700ff9e01ff9e01e2) (.leaf 0x1fffe7819e67819e60)) (.leaf 0x40000000000)))
      (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x18c7fe79e7fe79e7e4))
      (.leaf 0x1f4f386a20986a2088)) (.fork (.leaf 0x1f0f1981ae9981ae84)
      (.leaf 0xfae00000005bfaf1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4)
      (.leaf 0x16b015d75815d7580a)) (.leaf 0x7f8e7801867801864)) (.fork (.fork
      (.leaf 0xf9e03d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x700e000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x124a36cbaab6cbaab0) (.leaf 0x1ffffd7f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x16b6d5d75fe0000009) (.leaf 0x1981ae9981ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ff81ffff800000003) (.leaf 0x169a78f69a78f0)) (.leaf 0xd1c692d1c6928)) (.fork
      (.leaf 0x40000) (.leaf 0xffe0016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1f4f386a20986a2088) (.leaf 0xf8e00000001a78f1)) (.leaf 0x16b6d5d75ff5d75fe8)) (.fork
      (.leaf 0xfae05bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7e00007e00007e4) (.leaf 0xf9e00000003dfd69)) (.leaf 0x700fa9e01da9e01c2))
      (.fork (.fork (.leaf 0x4000) (.leaf 0x845aa28a7ea28a7f4)) (.leaf 0x1f9745750405750410)))
      (.fork (.fork (.fork (.leaf 0x7f8e51e08251e0824) (.leaf 0x1f0700000019e18605))
      (.leaf 0x1ff81ffff81ffff802)) (.fork (.leaf 0x1f0f19e3ae99e3ae84) (.leaf 0x400000000000))))
      (.fork (.fork (.fork (.fork (.leaf 0xd0509240509240506) (.leaf 0x1ffff87e61987e6180))
      (.leaf 0x40000000)) (.fork (.fork (.leaf 0x18c7fe79e7e0000005) (.leaf 0x1c79601c7968))
      (.leaf 0xf01d54f01d548))) (.fork (.fork (.fork (.leaf 0x1f1718e4d318e4d304)
      (.leaf 0x4000000000000000)) (.leaf 0x1f072000001fea06a3)) (.fork (.leaf 0x1f975d01451d014510)
      (.leaf 0x16b6d5d75ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x180700618600618600) (.leaf 0x40000000000000)) (.leaf 0xf9e03dfd603dfd68)) (.fork
      (.fork (.leaf 0x1f9745750405750410) (.leaf 0x1f070000001fe00603))
      (.leaf 0x18c7fe79e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1ff81ffff800000003)
      (.leaf 0x1fea06bfea06a2)) (.leaf 0x18e4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1f975d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0xd680baeb80baeb812)) (.leaf 0x7f8e51e08251e0824)) (.fork (.leaf 0x9914f01d54f01d548)
      (.leaf 0x1f0f00000019e3ae85))) (.fork (.fork (.fork (.leaf 0x1f073fea06bfea06a2)
      (.leaf 0x1ffffafef3dafef3c0)) (.leaf 0x4000000000)) (.fork (.leaf 0x16b6d5d75fe0000009)
      (.leaf 0x1a9e01da9e01c2))))))

/-- A part of `table2_0`. -/
def table2_0_18 : Bank ℕ :=
  .fork table2_0_16 table2_0_17

/-- A part of `table2_0`. -/
def table2_0_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0xfae00000005bfaf1))
      (.leaf 0x700fd1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1086d45147f45147ec))
      (.leaf 0x7f8e29e10429e1044))) (.fork (.fork (.fork (.leaf 0x1f9758744118744110)
      (.leaf 0x1f0f00000019e3ae85)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.leaf 0x1f1719e5d719e5d704) (.leaf 0x200000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160610c20290c20286) (.leaf 0x1ffffafef3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0xd6dabaebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x1681aab681aab0))) (.fork (.fork
      (.fork (.leaf 0x1f0f19632c99632c84) (.leaf 0x2000000000000000)) (.leaf 0x1f074000001ff40743))
      (.fork (.leaf 0xffe0019e60019e62) (.leaf 0x18c7fe79e7fe79e7e4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1f001f80001f800000) (.leaf 0x20000000000000))
      (.leaf 0xfae05bfae05bfaf0)) (.fork (.fork (.leaf 0x7f8e29e10429e1044)
      (.leaf 0x1f072000001fea06a3)) (.leaf 0xd6dabaebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x1ff81ffff800000003) (.leaf 0x1ff4075ff40742)) (.leaf 0x19632c99632c84)) (.fork
      (.leaf 0x200000) (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x16b015d75815d7580a)) (.leaf 0x1f9758744118744110)) (.fork
      (.leaf 0x124a3681aab681aab0) (.leaf 0x1f1700000019e5d705))) (.fork (.fork (.fork
      (.leaf 0x1f075ff4075ff40742) (.leaf 0x1ffffd7f6dbd7f6da0)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x18c7fe79e7e0000005) (.leaf 0x1d1e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2) (.leaf 0xd6dabaebfebaebff0)) (.leaf 0x1f4f3a80a29a80a288)) (.fork (.fork
      (.leaf 0xfae05b9a605b9a70) (.leaf 0x20000000000000000)) (.leaf 0x700e000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x9914f35d54f35d548) (.leaf 0x1fffe7ff9e67ff9e60)) (.leaf 0x200000000))
      (.fork (.leaf 0xd6dabaebfe0000011) (.leaf 0x1981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x129254514014514008) (.leaf 0x19e18619e18604)) (.leaf 0x129a70d29a70d0)) (.fork
      (.fork (.leaf 0x20000) (.leaf 0xd6dabaebfebaebff0)) (.leaf 0xffe000f3c000f3c2))) (.fork
      (.fork (.fork (.leaf 0x1f4f22ea8202ea8208) (.leaf 0xf8e000000019f879))
      (.leaf 0x18c7fe79e7fe79e7e4)) (.fork (.leaf 0xf9e03dfd603dfd68) (.leaf 0x2000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x18006198006181) (.leaf 0x2f8e00000169a78f1))
      (.leaf 0xd6dabaebfe0000011)) (.fork (.fork (.leaf 0x700ff9e01ff9e01e2)
      (.leaf 0x1fffff81ffff81ffe0)) (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200)
      (.leaf 0x845aa28a7ea28a7f4)) (.leaf 0x1f4f22ea8202ea8208)) (.fork
      (.leaf 0x1f171981d71981d704) (.leaf 0xf9e00000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f8f29a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0x9914000000f35d549)) (.fork
      (.leaf 0xffe000f3c000f3c2) (.leaf 0xd6dabaebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x18c7fe79e7e0000005) (.leaf 0x19e20699e20686)) (.leaf 0x5b9a605b9a70)) (.fork
      (.leaf 0x2000000) (.leaf 0x1f4f3a80a29a80a288))))))

/-- A part of `table2_0`. -/
def table2_0_20 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7f40647f40642))
      (.leaf 0xd6dabaebfe0000011)) (.fork (.fork (.leaf 0x1f075ff4075ff40742)
      (.leaf 0x1fffff81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x1ff81ffff81ffff802)) (.leaf 0x7f8e29e10429e1044)) (.fork (.leaf 0x2f8f68078f68078f0)
      (.leaf 0x2f8e00000169a78f1)))) (.fork (.fork (.fork (.fork (.leaf 0xb0c0145140145140)
      (.leaf 0x80000000000000)) (.leaf 0x1f1700000019e5d705)) (.fork (.fork
      (.leaf 0x1f4f22ea8202ea8208) (.leaf 0x1f0700000019e40707)) (.leaf 0x18c7fe79e7fe79e7e4)))
      (.fork (.fork (.fork (.leaf 0x1ff81ffff800000003) (.leaf 0x1fe0061fe00602))
      (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000) (.leaf 0x1f4f3a80a29a80a288))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x73801861801861802) (.leaf 0x19e5d719e5d704))
      (.leaf 0x1f0747f40647f40642)) (.fork (.fork (.leaf 0x8000) (.leaf 0x18c7fe79e7fe79e7e4))
      (.leaf 0x1f4f22ea8202ea8208))) (.fork (.fork (.fork (.leaf 0x7f8e29e10429e1044)
      (.leaf 0xfae00000005bfaf1)) (.leaf 0x1ff81ffff81ffff802)) (.fork (.leaf 0x2f8f69a78f69a78f0)
      (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x1f1719e5d719e5d704)
      (.leaf 0x1fffe7ff9e67ff9e60)) (.leaf 0x80000000)) (.fork (.leaf 0x18c7fe79e7e0000005)
      (.leaf 0x168078f68078f0))) (.fork (.fork (.fork (.leaf 0xfae05af2c05af2d0)
      (.leaf 0x8000000000000000)) (.leaf 0x1f074000001ff40743)) (.fork (.leaf 0x1f4f3a80a29a80a288)
      (.leaf 0xd6dabaebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf80001f80001f818) (.leaf 0x7f8e7801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xd6dabaebfe0000011) (.leaf 0x3dfd603dfd68)) (.leaf 0x676d80676d84))) (.fork (.fork
      (.fork (.leaf 0x124a26cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1f8e000000f1c7969))
      (.fork (.leaf 0xffe000f3c000f3c2) (.leaf 0xd6dabaebfebaebff0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0xf8e0000006187879)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.fork (.leaf 0x9914f35d54f35d548) (.leaf 0x1fffe7819e67819e60)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x16b6d5d75ff5d75fe8))
      (.leaf 0x1f9758744118744110)) (.fork (.leaf 0x1f073d6a04bd6a04a2)
      (.leaf 0x3f0000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0xd680baeb80baeb812)) (.leaf 0x7f8e7801867801864)) (.fork (.fork
      (.leaf 0x3f00676d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x9914000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x1f8ef1c796f1c7968) (.leaf 0x1ffffafef3dafef3c0)) (.leaf 0x800000000))
      (.fork (.leaf 0xd6dabaebfe0000011) (.leaf 0x1d6a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ff81ffff800000003) (.leaf 0xf1c796f1c7968)) (.leaf 0x6cb8a26cb8a30)) (.fork
      (.leaf 0x80000) (.leaf 0xffe000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x1f9758744118744110) (.leaf 0xf8e00000001c7969)) (.leaf 0xd6dabaebfebaebff0)) (.fork
      (.leaf 0x3f0067ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table2_0`. -/
def table2_0_21 : Bank ℕ :=
  .fork table2_0_19 table2_0_20

/-- A part of `table2_0`. -/
def table2_0_22 : Bank ℕ :=
  .fork table2_0_18 table2_0_21

/-- A part of `table2_1`. -/
def table2_1_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x16b6d5d75ff5d75fe8))
      (.leaf 0x1f975d01451d014510)) (.fork (.fork (.leaf 0xf9e03d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1f072000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x1f0f19e3ae99e3ae84) (.leaf 0x1ef7e7ff9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.leaf 0x16b6d5d75fe0000009) (.leaf 0xf00796f007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9492a28a00a28a010) (.leaf 0x19e3ae99e3ae84)) (.leaf 0x1f0727ea0627ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x129255d75ff5d75fe8)) (.leaf 0xffe0016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x1f9745750405750410) (.leaf 0xf8c00000003dfd69))
      (.leaf 0x18c7fe79e7fe79e7e4)) (.fork (.leaf 0x1f8ef1c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x7e00007e0001) (.leaf 0x7ea0627ea0622))
      (.leaf 0x16b6d5d75fe0000009)) (.fork (.fork (.leaf 0x1f073fea06bfea06a2)
      (.leaf 0x1ffedf81ffff81ffe0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x1086d45147f45147ec)) (.leaf 0x1f9745750405750410)) (.fork
      (.leaf 0x1f8ef00796f007968) (.leaf 0x1f8e000000f1c7969)))) (.fork (.fork (.fork (.fork
      (.leaf 0x68a00a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x1f0f00000019e3ae85)) (.fork
      (.fork (.leaf 0xffe0016da0016da2) (.leaf 0x1f0700000019e20687))
      (.leaf 0x16b6d5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x18c7fe79e7e0000005)
      (.leaf 0x19e40719e40706)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x1f975d01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1fffe0000000000000) (.leaf 0x10000000000000)) (.leaf 0x3f0067ff8067ff84)) (.fork
      (.fork (.leaf 0x7f8e51e08251e0824) (.leaf 0x1f050000001ff40743))
      (.leaf 0x16b6d5d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x1ff81ffff800000003)
      (.leaf 0x6187866187878)) (.leaf 0x7359447359448)) (.fork (.leaf 0x100000)
      (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x10)
      (.leaf 0x7381ffff81ffff802)) (.leaf 0x1f4f386a20986a2088)) (.fork (.fork
      (.leaf 0x3f0066f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x124a20000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x2f8f69a78f69a78f0) (.leaf 0x31ff87e61987e6180))
      (.leaf 0x1000000000)) (.fork (.leaf 0x18c7fe79e7e0000005) (.leaf 0x1af4035af40342))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xc0e6180066180078) (.leaf 0x1deffd7f6dbd7f6da0))
      (.leaf 0x10000000)) (.fork (.fork (.leaf 0x16b6d5d75fe0000009) (.leaf 0x19f86019f878))
      (.leaf 0x66f38066f384))) (.fork (.fork (.fork (.leaf 0x99147359447359448)
      (.leaf 0x1000000000000000)) (.leaf 0x2f8e00000169a78f1)) (.fork (.leaf 0xffe0019e60019e62)
      (.leaf 0x18c7fe79e7fe79e7e4)))) (.fork (.fork (.fork (.fork (.leaf 0x1f4f386a20986a2088)
      (.leaf 0x1d0700000019e5d705)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.leaf 0x124a36cbaab6cbaab0) (.leaf 0x100000000000))) (.fork (.fork (.fork (.leaf 0x1000)
      (.leaf 0x9492baebfebaebff0)) (.leaf 0x7f8e51e08251e0824)) (.fork (.leaf 0x1f075af4035af40342)
      (.leaf 0x3f0000000067ff85))))))

/-- A part of `table2_1`. -/
def table2_1_24 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0000000)
      (.leaf 0x7f8e7801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x16b6d5d75fe0000009)
      (.leaf 0x5bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1f8ed1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x124a20000016cbaab1)) (.fork
      (.leaf 0xffe0016da0016da2) (.leaf 0x16b6d5d75ff5d75fe8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5010c25010c21) (.leaf 0xf0e000000f1c7969)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.fork (.leaf 0x700ff9e01ff9e01e2) (.leaf 0x139b67819e67819e60)) (.leaf 0x40000000000)))
      (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x7fe79e7fe79e7e4)) (.leaf 0x1f4f386a20986a2088))
      (.fork (.leaf 0x1f0f1981ae9981ae84) (.leaf 0xfae00000005bfaf1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4) (.leaf 0x16b015d75815d7580a)) (.leaf 0x7f8e7801867801864)) (.fork
      (.fork (.leaf 0xf9e03d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x700e000001f9e01e3)))
      (.fork (.fork (.fork (.leaf 0x124a36cbaab6cbaab0) (.leaf 0x1ffdbd7f6dbd7f6da0))
      (.leaf 0x400000000)) (.fork (.leaf 0x16b6d5d75fe0000009) (.leaf 0x1981ae9981ae84)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ff81ffff800000003) (.leaf 0x169a78f69a78f0))
      (.leaf 0xd1c692d1c6928)) (.fork (.leaf 0x40000) (.leaf 0xffe0016da0016da2))) (.fork (.fork
      (.fork (.leaf 0x1f4f386a20986a2088) (.leaf 0xf8e00000001a78f1)) (.leaf 0x16b6d5d75ff5d75fe8))
      (.fork (.leaf 0xfae05bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x7e00007e00007e4) (.leaf 0xf9e00000003dfd69))
      (.leaf 0x700fa9e01da9e01c2)) (.fork (.fork (.leaf 0x4000) (.leaf 0x845aa28a7ea28a7f4))
      (.leaf 0x1f9745750405750410))) (.fork (.fork (.fork (.leaf 0x7f8e51e08251e0824)
      (.leaf 0x1f0700000019e18605)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.leaf 0x1f0f19e3ae99e3ae84) (.leaf 0x400000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd0509240509240506) (.leaf 0x73b787e61987e6180)) (.leaf 0x40000000)) (.fork (.fork
      (.leaf 0x18c7fe79e7e0000005) (.leaf 0x1c79601c7968)) (.leaf 0xf01d54f01d548))) (.fork (.fork
      (.fork (.leaf 0x1f1718e4d318e4d304) (.leaf 0x4000000000000000)) (.leaf 0x1f072000001fea06a3))
      (.fork (.leaf 0x1f975d01451d014510) (.leaf 0x16b6d5d75ff5d75fe8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x180700618600618600) (.leaf 0x40000000000000))
      (.leaf 0xf9e03dfd603dfd68)) (.fork (.fork (.leaf 0x1f9745750405750410)
      (.leaf 0x1f070000001fe00603)) (.leaf 0x18c7fe79e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1ff81ffff800000003) (.leaf 0x1fea06bfea06a2)) (.leaf 0x18e4d318e4d304)) (.fork
      (.leaf 0x400000) (.leaf 0x1f975d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0xd680baeb80baeb812)) (.leaf 0x7f8e51e08251e0824)) (.fork (.leaf 0x9914f01d54f01d548)
      (.leaf 0x1f0f00000019e3ae85))) (.fork (.fork (.fork (.leaf 0x1f073fea06bfea06a2)
      (.leaf 0xb5b7afef3dafef3c0)) (.leaf 0x4000000000)) (.fork (.leaf 0x16b6d5d75fe0000009)
      (.leaf 0x1a9e01da9e01c2))))))

/-- A part of `table2_1`. -/
def table2_1_25 : Bank ℕ :=
  .fork table2_1_23 table2_1_24

/-- A part of `table2_1`. -/
def table2_1_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0xfae00000005bfaf1))
      (.leaf 0x700fd1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1086d45147f45147ec))
      (.leaf 0x7f8e29e10429e1044))) (.fork (.fork (.fork (.leaf 0x1f9758744118744110)
      (.leaf 0x1e0700000019e3ae85)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.leaf 0x1f1719e5d719e5d704) (.leaf 0x200000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160610c20290c20286) (.leaf 0x1ef7fafef3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0xd6dabaebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x1681aab681aab0))) (.fork (.fork
      (.fork (.leaf 0x1f0f19632c99632c84) (.leaf 0x2000000000000000)) (.leaf 0x1f074000001ff40743))
      (.fork (.leaf 0xffe0019e60019e62) (.leaf 0x18c7fe79e7fe79e7e4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1f001f80001f800000) (.leaf 0x20000000000000))
      (.leaf 0xfae05bfae05bfaf0)) (.fork (.fork (.leaf 0x7f8e29e10429e1044)
      (.leaf 0x1f060000001fea06a3)) (.leaf 0xd6dabaebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x1ff81ffff800000003) (.leaf 0x1ff4075ff40742)) (.leaf 0x19632c99632c84)) (.fork
      (.leaf 0x200000) (.leaf 0xffe0019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x16b015d75815d7580a)) (.leaf 0x1f9758744118744110)) (.fork
      (.leaf 0x124a3681aab681aab0) (.leaf 0x1f1700000019e5d705))) (.fork (.fork (.fork
      (.leaf 0x1f075ff4075ff40742) (.leaf 0x139b7d7f6dbd7f6da0)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x18c7fe79e7e0000005) (.leaf 0x1d1e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2) (.leaf 0xd6dabaebfebaebff0)) (.leaf 0x1f4f3a80a29a80a288)) (.fork (.fork
      (.leaf 0xfae05b9a605b9a70) (.leaf 0x20000000000000000)) (.leaf 0x700e000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x9914f35d54f35d548) (.leaf 0x73b67ff9e67ff9e60)) (.leaf 0x200000000))
      (.fork (.leaf 0xd6dabaebfe0000011) (.leaf 0x1981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x129254514014514008) (.leaf 0x19e18619e18604)) (.leaf 0x129a70d29a70d0)) (.fork
      (.fork (.leaf 0x20000) (.leaf 0x9492baebfebaebff0)) (.leaf 0xffe000f3c000f3c2))) (.fork
      (.fork (.fork (.leaf 0x1f4f22ea8202ea8208) (.leaf 0xf8e000000019f879))
      (.leaf 0x18c7fe79e7fe79e7e4)) (.fork (.leaf 0xf9e03dfd603dfd68) (.leaf 0x2000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x18006198006181) (.leaf 0xe8e00000169a78f1))
      (.leaf 0xd6dabaebfe0000011)) (.fork (.fork (.leaf 0x700ff9e01ff9e01e2)
      (.leaf 0x31fff81ffff81ffe0)) (.leaf 0x20000000000))) (.fork (.fork (.fork (.leaf 0x200)
      (.leaf 0x845aa28a7ea28a7f4)) (.leaf 0x1f4f22ea8202ea8208)) (.fork
      (.leaf 0x1f171981d71981d704) (.leaf 0xf9e00000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f8f29a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0x9914000000f35d549)) (.fork
      (.leaf 0xffe000f3c000f3c2) (.leaf 0xd6dabaebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x18c7fe79e7e0000005) (.leaf 0x19e20699e20686)) (.leaf 0x5b9a605b9a70)) (.fork
      (.leaf 0x2000000) (.leaf 0x1f4f3a80a29a80a288))))))

/-- A part of `table2_1`. -/
def table2_1_27 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7f40647f40642))
      (.leaf 0xd6dabaebfe0000011)) (.fork (.fork (.leaf 0x1f075ff4075ff40742)
      (.leaf 0x1ffdbf81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x7381ffff81ffff802)) (.leaf 0x7f8e29e10429e1044)) (.fork (.leaf 0x2f8f68078f68078f0)
      (.leaf 0x2f8e00000169a78f1)))) (.fork (.fork (.fork (.fork (.leaf 0xb0c0145140145140)
      (.leaf 0x80000000000000)) (.leaf 0x1f1700000019e5d705)) (.fork (.fork
      (.leaf 0x1f4f22ea8202ea8208) (.leaf 0x1f0700000019e40707)) (.leaf 0x18c7fe79e7fe79e7e4)))
      (.fork (.fork (.fork (.leaf 0x1ff81ffff800000003) (.leaf 0x1fe0061fe00602))
      (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000) (.leaf 0x1f4f3a80a29a80a288))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x73801861801861802) (.leaf 0x19e5d719e5d704))
      (.leaf 0x1f0747f40647f40642)) (.fork (.fork (.leaf 0x8000) (.leaf 0x7fe79e7fe79e7e4))
      (.leaf 0x1f4f22ea8202ea8208))) (.fork (.fork (.fork (.leaf 0x7f8e29e10429e1044)
      (.leaf 0xf8a00000005bfaf1)) (.leaf 0x1ff81ffff81ffff802)) (.fork (.leaf 0x2f8f69a78f69a78f0)
      (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x1f1719e5d719e5d704)
      (.leaf 0x1defe7ff9e67ff9e60)) (.leaf 0x80000000)) (.fork (.leaf 0x18c7fe79e7e0000005)
      (.leaf 0x168078f68078f0))) (.fork (.fork (.fork (.leaf 0xfae05af2c05af2d0)
      (.leaf 0x8000000000000000)) (.leaf 0x1f074000001ff40743)) (.fork (.leaf 0x1f4f3a80a29a80a288)
      (.leaf 0xd6dabaebfebaebff0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf80001f80001f818) (.leaf 0x7f8e7801867801864)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xd6dabaebfe0000011) (.leaf 0x3dfd603dfd68)) (.leaf 0x676d80676d84))) (.fork (.fork
      (.fork (.leaf 0x124a26cb8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1f8e000000f1c7969))
      (.fork (.leaf 0xffe000f3c000f3c2) (.leaf 0xd6dabaebfebaebff0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0xf8e0000006187879)) (.leaf 0x1ff81ffff81ffff802)) (.fork
      (.fork (.leaf 0x9914f35d54f35d548) (.leaf 0xb5b67819e67819e60)) (.leaf 0x80000000000)))
      (.fork (.fork (.fork (.leaf 0x800) (.leaf 0x129255d75ff5d75fe8))
      (.leaf 0x1f9758744118744110)) (.fork (.leaf 0x1f073d6a04bd6a04a2)
      (.leaf 0x3f0000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0xd680baeb80baeb812)) (.leaf 0x7f8e7801867801864)) (.fork (.fork
      (.leaf 0x3f00676d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x9914000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x1f8ef1c796f1c7968) (.leaf 0x1ffedafef3dafef3c0)) (.leaf 0x800000000))
      (.fork (.leaf 0xd6dabaebfe0000011) (.leaf 0x1d6a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ff81ffff800000003) (.leaf 0xf1c796f1c7968)) (.leaf 0x6cb8a26cb8a30)) (.fork
      (.leaf 0x80000) (.leaf 0xffe000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x1f9758744118744110) (.leaf 0xf8e00000001c7969)) (.leaf 0xd6dabaebfebaebff0)) (.fork
      (.leaf 0x3f0067ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table2_1`. -/
def table2_1_28 : Bank ℕ :=
  .fork table2_1_26 table2_1_27

/-- A part of `table2_1`. -/
def table2_1_29 : Bank ℕ :=
  .fork table2_1_25 table2_1_28

/-- A part of `table2_2`. -/
def table2_2_30 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x1f975501451d014510)) (.fork (.fork (.leaf 0x99601d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1f072000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x1f0f11c3ae99e3ae84) (.leaf 0x1e9767df9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.leaf 0x169655d75fe0000009) (.leaf 0x700796f007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9092208a00a28a010) (.leaf 0x11c3ae99e3ae84)) (.leaf 0x1f0727ca0627ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x129255d75ff5d75fe8)) (.leaf 0x9f60016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x1f9745550405750410) (.leaf 0x98400000003dfd69))
      (.leaf 0x18877659e7fe79e7e4)) (.fork (.leaf 0x198671c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5e00007e0001) (.leaf 0x7ca0627ea0622))
      (.leaf 0x169655d75fe0000009)) (.fork (.fork (.leaf 0x1f0737ca06bfea06a2)
      (.leaf 0x1f9e5781ffff81ffe0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x1086545147f45147ec)) (.leaf 0x1f9745550405750410)) (.fork
      (.leaf 0x1986700796f007968) (.leaf 0x1986000000f1c7969)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8200a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x1f0f00000019e3ae85)) (.fork
      (.fork (.leaf 0x9f60016da0016da2) (.leaf 0x1f0700000019e20687))
      (.leaf 0x169655d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x18877659e7e0000005) (.leaf 0x0))
      (.leaf 0x1d6d203d6d28)) (.fork (.leaf 0x1000000) (.leaf 0x1f975501451d014510)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f9f60000000000000) (.leaf 0x10000000000000))
      (.leaf 0x1f0047ff8067ff84)) (.fork (.fork (.leaf 0x798651e08251e0824)
      (.leaf 0x1f050000001ff40743)) (.leaf 0x169655d75ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x6187866187878)) (.leaf 0x7159447359448)) (.fork
      (.leaf 0x100000) (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x0))
      (.leaf 0x1f0f304a20986a2088)) (.fork (.fork (.leaf 0x1f0046f38066f384)
      (.leaf 0x100000000000000000)) (.leaf 0x120a20000016cbaab1))) (.fork (.fork (.fork
      (.leaf 0x298769a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8066180066180078) (.leaf 0x1d8f755f6dbd7f6da0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x169655d75fe0000009) (.leaf 0x19f86019f878)) (.leaf 0x46f38066f384))) (.fork (.fork
      (.fork (.leaf 0x99147159447359448) (.leaf 0x1000000000000000)) (.leaf 0x298600000169a78f1))
      (.fork (.leaf 0x9f60019e60019e62) (.leaf 0x18877659e7fe79e7e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f0f304a20986a2088) (.leaf 0x1d0700000019e5d705)) (.leaf 0x1f9817dff81ffff802))
      (.fork (.leaf 0x120a36cbaab6cbaab0) (.leaf 0x100000000000))) (.fork (.fork (.fork
      (.leaf 0x1000) (.leaf 0x909238ebfebaebff0)) (.leaf 0x798651e08251e0824)) (.fork
      (.leaf 0x1f0752d4035af40342) (.leaf 0x1f0000000067ff85))))))

/-- A part of `table2_2`. -/
def table2_2_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17dfffe0000000) (.leaf 0x0))
      (.leaf 0x4000000)) (.fork (.fork (.leaf 0x169655d75fe0000009) (.leaf 0x5bfae05bfaf0))
      (.leaf 0x1d9c603d9c68))) (.fork (.fork (.fork (.leaf 0x198651c692d1c6928)
      (.leaf 0x400000000000000)) (.leaf 0x120a20000016cbaab1)) (.fork (.leaf 0x9f60016da0016da2)
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x906000000f1c7969)) (.leaf 0x1f9817dff81ffff802)) (.fork (.fork
      (.leaf 0x700779e01ff9e01e2) (.leaf 0x139b67819e67819e60)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x0)) (.leaf 0x1f0f304a20986a2088)) (.fork
      (.leaf 0x1f0f1181ae9981ae84) (.leaf 0x9a600000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x169015d75815d7580a)) (.leaf 0x79867801867801864)) (.fork (.fork
      (.leaf 0x99601d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x120a36cbaab6cbaab0) (.leaf 0x1f9d355f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x169655d75fe0000009) (.leaf 0x1181ae9981ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x169a78f69a78f0)) (.leaf 0x51c692d1c6928)) (.fork
      (.leaf 0x40000) (.leaf 0x9f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1f0f304a20986a2088) (.leaf 0x0)) (.leaf 0x169655d75ff5d75fe8)) (.fork
      (.leaf 0x9a605bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7600007e00007e4) (.leaf 0x99600000003dfd69)) (.leaf 0x700729e01da9e01c2))
      (.fork (.fork (.leaf 0x4000) (.leaf 0x8052208a7ea28a7f4)) (.leaf 0x1f9745550405750410)))
      (.fork (.fork (.fork (.leaf 0x798651e08251e0824) (.leaf 0x1f0700000019e18605))
      (.leaf 0x1f9817dff81ffff802)) (.fork (.leaf 0x1f0f11c3ae99e3ae84) (.leaf 0x400000000000))))
      (.fork (.fork (.fork (.fork (.leaf 0xd0501040509240506) (.leaf 0x0)) (.leaf 0x40000000))
      (.fork (.fork (.leaf 0x18877659e7e0000005) (.leaf 0x1c79601c7968)) (.leaf 0x701d54f01d548)))
      (.fork (.fork (.fork (.leaf 0x1f1710c4d318e4d304) (.leaf 0x0)) (.leaf 0x1f072000001fea06a3))
      (.fork (.leaf 0x1f975501451d014510) (.leaf 0x169655d75ff5d75fe8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x180700418600618600) (.leaf 0x40000000000000))
      (.leaf 0x99601dfd603dfd68)) (.fork (.fork (.leaf 0x1f9745550405750410)
      (.leaf 0x1f070000001fe00603)) (.leaf 0x18877659e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x17ca06bfea06a2)) (.leaf 0x10c4d318e4d304)) (.fork
      (.leaf 0x400000) (.leaf 0x1f975501451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0xd08038eb80baeb812)) (.leaf 0x798651e08251e0824)) (.fork (.leaf 0x9914701d54f01d548)
      (.leaf 0x1f0f00000019e3ae85))) (.fork (.fork (.fork (.leaf 0x1f0737ca06bfea06a2)
      (.leaf 0xb1b72def3dafef3c0)) (.leaf 0x4000000000)) (.fork (.leaf 0x169655d75fe0000009)
      (.leaf 0x129e01da9e01c2))))))

/-- A part of `table2_2`. -/
def table2_2_32 : Bank ℕ :=
  .fork table2_2_30 table2_2_31

/-- A part of `table2_2`. -/
def table2_2_33 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x0))
      (.leaf 0x700751e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1086545147f45147ec))
      (.leaf 0x798629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1f9750544118744110)
      (.leaf 0x1e0700000019e3ae85)) (.leaf 0x1f9817dff81ffff802)) (.fork
      (.leaf 0x1f1711c5d719e5d704) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160610c20290c20286) (.leaf 0x1e9772def3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0xd0d238ebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x1681aab681aab0))) (.fork (.fork
      (.fork (.leaf 0x1f0f11432c99632c84) (.leaf 0x0)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x9f60019e60019e62) (.leaf 0x18877659e7fe79e7e4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1f001780001f800000) (.leaf 0x20000000000000)) (.leaf 0x9a605bfae05bfaf0))
      (.fork (.fork (.leaf 0x798629e10429e1044) (.leaf 0x1f060000001fea06a3))
      (.leaf 0xd0d238ebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1f9817dff800000003)
      (.leaf 0x17d4075ff40742)) (.leaf 0x11432c99632c84)) (.fork (.leaf 0x200000)
      (.leaf 0x9f60019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x169015d75815d7580a)) (.leaf 0x1f9750544118744110)) (.fork
      (.leaf 0x120a3681aab681aab0) (.leaf 0x1f1700000019e5d705))) (.fork (.fork (.fork
      (.leaf 0x1f0757d4075ff40742) (.leaf 0x0)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x151e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2) (.leaf 0xd0d238ebfebaebff0)) (.leaf 0x1f0f3280a29a80a288)) (.fork (.fork
      (.leaf 0x9a605b9a605b9a70) (.leaf 0x20000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x9914715d54f35d548) (.leaf 0x71b67df9e67ff9e60)) (.leaf 0x200000000))
      (.fork (.leaf 0xd0d238ebfe0000011) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x129254514014514008) (.leaf 0x0)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x909238ebfebaebff0)) (.leaf 0x9f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1f0f22ca8202ea8208) (.leaf 0x0)) (.leaf 0x18877659e7fe79e7e4)) (.fork
      (.leaf 0x99601dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10006198006181) (.leaf 0x88600000169a78f1)) (.leaf 0xd0d238ebfe0000011)) (.fork
      (.fork (.leaf 0x700779e01ff9e01e2) (.leaf 0x31f7781ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x8052208a7ea28a7f4)) (.leaf 0x1f0f22ca8202ea8208))
      (.fork (.leaf 0x1f171181d71981d704) (.leaf 0x99600000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x298729a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0x9914000000f35d549)) (.fork
      (.leaf 0x9f6000f3c000f3c2) (.leaf 0xd0d238ebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x11c20699e20686)) (.leaf 0x5b9a605b9a70)) (.fork
      (.leaf 0x2000000) (.leaf 0x1f0f3280a29a80a288))))))

/-- A part of `table2_2`. -/
def table2_2_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0))
      (.leaf 0xd0d238ebfe0000011)) (.fork (.fork (.leaf 0x1f0757d4075ff40742)
      (.leaf 0x1f9d3781ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x71817dff81ffff802)) (.leaf 0x798629e10429e1044)) (.fork (.leaf 0x298768078f68078f0)
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x9040145140145140) (.leaf 0x0))
      (.leaf 0x1f1700000019e5d705)) (.fork (.fork (.leaf 0x1f0f22ca8202ea8208)
      (.leaf 0x1f0700000019e40707)) (.leaf 0x18877659e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x0)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1f0f3280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x71801861801861802) (.leaf 0x11c5d719e5d704)) (.leaf 0x1f0747d40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x77659e7fe79e7e4)) (.leaf 0x1f0f22ca8202ea8208))) (.fork (.fork
      (.fork (.leaf 0x798629e10429e1044) (.leaf 0x98200000005bfaf1)) (.leaf 0x1f9817dff81ffff802))
      (.fork (.leaf 0x298769a78f69a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f1711c5d719e5d704) (.leaf 0x1d8f67df9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x168078f68078f0))) (.fork (.fork (.fork
      (.leaf 0x9a605af2c05af2d0) (.leaf 0x8000000000000000)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x1f0f3280a29a80a288) (.leaf 0xd0d238ebfebaebff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x980001f80001f818) (.leaf 0x79867801867801864)) (.leaf 0x8000000))
      (.fork (.fork (.leaf 0xd0d238ebfe0000011) (.leaf 0x1dfd603dfd68)) (.leaf 0x476d80676d84)))
      (.fork (.fork (.fork (.leaf 0x120a26cb8a26cb8a30) (.leaf 0x800000000000000))
      (.leaf 0x1986000000f1c7969)) (.fork (.leaf 0x9f6000f3c000f3c2) (.leaf 0xd0d238ebfebaebff0))))
      (.fork (.fork (.fork (.fork (.leaf 0x2809242809241) (.leaf 0x0))
      (.leaf 0x1f9817dff81ffff802)) (.fork (.fork (.leaf 0x9914715d54f35d548)
      (.leaf 0xb1b67819e67819e60)) (.leaf 0x80000000000))) (.fork (.fork (.fork (.leaf 0x800)
      (.leaf 0x0)) (.leaf 0x1f9750544118744110)) (.fork (.leaf 0x1f07354a04bd6a04a2)
      (.leaf 0x1f0000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0xd08038eb80baeb812)) (.leaf 0x79867801867801864)) (.fork (.fork
      (.leaf 0x1f00476d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x9914000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x198671c796f1c7968) (.leaf 0x1f9e52def3dafef3c0)) (.leaf 0x800000000))
      (.fork (.leaf 0xd0d238ebfe0000011) (.leaf 0x154a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x71c796f1c7968)) (.leaf 0x6cb8a26cb8a30)) (.fork
      (.leaf 0x80000) (.leaf 0x9f6000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x1f9750544118744110) (.leaf 0x98600000001c7969)) (.leaf 0xd0d238ebfebaebff0)) (.fork
      (.leaf 0x1f0047ff8067ff84) (.leaf 0x0))))))

/-- A part of `table2_2`. -/
def table2_2_35 : Bank ℕ :=
  .fork table2_2_33 table2_2_34

/-- A part of `table2_2`. -/
def table2_2_36 : Bank ℕ :=
  .fork table2_2_32 table2_2_35

/-- A part of `table2_3`. -/
def table2_3_37 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x0))
      (.leaf 0x1f975501451d014510)) (.fork (.fork (.leaf 0x99601d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1f072000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x1f0f11c3ae99e3ae84) (.leaf 0x1e9767df9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.leaf 0x169655d75fe0000009) (.leaf 0x700796f007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9092208a00a28a000) (.leaf 0x11c3ae99e3ae84)) (.leaf 0x1f0727ca0627ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x129255d75ff5d75fe8)) (.leaf 0x9f60016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x1f9745550405750410) (.leaf 0x98400000003dfd69))
      (.leaf 0x18877659e7fe79e7e4)) (.fork (.leaf 0x198671c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5e00007e0001) (.leaf 0x7ca0627ea0622))
      (.leaf 0x169655d75fe0000009)) (.fork (.fork (.leaf 0x1f0737ca06bfea06a2)
      (.leaf 0x1f9e5781ffff81ffe0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x1086545147f45147ec)) (.leaf 0x1f9745550405750410)) (.fork
      (.leaf 0x1986700796f007968) (.leaf 0x1986000000f1c7969)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8200a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x1f0f00000019e3ae85)) (.fork
      (.fork (.leaf 0x9f60016da0016da2) (.leaf 0x1f0700000019e20687))
      (.leaf 0x169655d75ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x18877659e7e0000005) (.leaf 0x0))
      (.leaf 0x1d6d203d6d28)) (.fork (.leaf 0x1000000) (.leaf 0x1f975501451d014510)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f9f60000000000000) (.leaf 0x10000000000000))
      (.leaf 0x1f0047ff8067ff84)) (.fork (.fork (.leaf 0x798651e08251e0824)
      (.leaf 0x1f050000001ff40743)) (.leaf 0x169655d75ff5d75fe8))) (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x6187866187878)) (.leaf 0x7159447359448)) (.fork
      (.leaf 0x100000) (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x10) (.leaf 0x0))
      (.leaf 0x1f0f304a20986a2088)) (.fork (.fork (.leaf 0x1f0046f38066f384)
      (.leaf 0x100000000000000000)) (.leaf 0x120a20000016cbaab1))) (.fork (.fork (.fork
      (.leaf 0x298769a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x12d4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8066180066180078) (.leaf 0x1d8f755f6dbd7f6da0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x169655d75fe0000009) (.leaf 0x19f86019f878)) (.leaf 0x46f38066f384))) (.fork (.fork
      (.fork (.leaf 0x99147159447359448) (.leaf 0x1000000000000000)) (.leaf 0x298600000169a78f1))
      (.fork (.leaf 0x9f60019e60019e62) (.leaf 0x18877659e7fe79e7e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f0f304a20986a2088) (.leaf 0x1d0700000019e5d705)) (.leaf 0x1f9817dff81ffff802))
      (.fork (.leaf 0x120a36cbaab6cbaab0) (.leaf 0x100000000000))) (.fork (.fork (.fork
      (.leaf 0x1000) (.leaf 0x909238ebfebaebff0)) (.leaf 0x798651e08251e0824)) (.fork
      (.leaf 0x1f0752d4035af40342) (.leaf 0x1f0000000067ff85))))))

/-- A part of `table2_3`. -/
def table2_3_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x17dfffe0000000) (.leaf 0x0))
      (.leaf 0x4000000)) (.fork (.fork (.leaf 0x169655d75fe0000009) (.leaf 0x5bfae05bfaf0))
      (.leaf 0x1d9c603d9c68))) (.fork (.fork (.fork (.leaf 0x198651c692d1c6928)
      (.leaf 0x400000000000000)) (.leaf 0x120a20000016cbaab1)) (.fork (.leaf 0x9f60016da0016da2)
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x5010c25010c21)
      (.leaf 0x906000000f1c7969)) (.leaf 0x1f9817dff81ffff802)) (.fork (.fork
      (.leaf 0x700779e01ff9e01e2) (.leaf 0x139b67819e67819e60)) (.leaf 0x40000000000))) (.fork
      (.fork (.fork (.leaf 0x400) (.leaf 0x0)) (.leaf 0x1f0f304a20986a2088)) (.fork
      (.leaf 0x1f0f1181ae9981ae84) (.leaf 0x9a600000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x169015d75815d7580a)) (.leaf 0x79867801867801864)) (.fork (.fork
      (.leaf 0x99601d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x120a36cbaab6cbaab0) (.leaf 0x1f9d355f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x169655d75fe0000009) (.leaf 0x1181ae9981ae84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x169a78f69a78f0)) (.leaf 0x51c692d1c6928)) (.fork
      (.leaf 0x40000) (.leaf 0x9f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1f0f304a20986a2088) (.leaf 0x0)) (.leaf 0x169655d75ff5d75fe8)) (.fork
      (.leaf 0x9a605bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7600007e00007e4) (.leaf 0x99600000003dfd69)) (.leaf 0x700729e01da9e01c2))
      (.fork (.fork (.leaf 0x4000) (.leaf 0x8052208a7ea28a7f4)) (.leaf 0x1f9745550405750410)))
      (.fork (.fork (.fork (.leaf 0x798651e08251e0824) (.leaf 0x1f0700000019e18605))
      (.leaf 0x1f9817dff81ffff802)) (.fork (.leaf 0x1f0f11c3ae99e3ae84) (.leaf 0x400000000000))))
      (.fork (.fork (.fork (.fork (.leaf 0xd0501040509240506) (.leaf 0x0)) (.leaf 0x40000000))
      (.fork (.fork (.leaf 0x18877659e7e0000005) (.leaf 0x1c79601c7968)) (.leaf 0x701d54f01d548)))
      (.fork (.fork (.fork (.leaf 0x1f1710c4d318e4d304) (.leaf 0x0)) (.leaf 0x1f072000001fea06a3))
      (.fork (.leaf 0x1f975501451d014510) (.leaf 0x169655d75ff5d75fe8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x180700418600618600) (.leaf 0x40000000000000))
      (.leaf 0x99601dfd603dfd68)) (.fork (.fork (.leaf 0x1f9745550405750410)
      (.leaf 0x1f070000001fe00603)) (.leaf 0x18877659e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x17ca06bfea06a2)) (.leaf 0x10c4d318e4d304)) (.fork
      (.leaf 0x400000) (.leaf 0x1f975501451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0xd08038eb80baeb812)) (.leaf 0x798651e08251e0824)) (.fork (.leaf 0x9914701d54f01d548)
      (.leaf 0x1f0f00000019e3ae85))) (.fork (.fork (.fork (.leaf 0x1f0737ca06bfea06a2)
      (.leaf 0xb1b72def3dafef3c0)) (.leaf 0x4000000000)) (.fork (.leaf 0x169655d75fe0000009)
      (.leaf 0x129e01da9e01c2))))))

/-- A part of `table2_3`. -/
def table2_3_39 : Bank ℕ :=
  .fork table2_3_37 table2_3_38

/-- A part of `table2_3`. -/
def table2_3_40 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x0))
      (.leaf 0x700751e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1086545147f45147ec))
      (.leaf 0x798629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1f9750544118744110)
      (.leaf 0x1e0700000019e3ae85)) (.leaf 0x1f9817dff81ffff802)) (.fork
      (.leaf 0x1f1711c5d719e5d704) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160610c20290c20286) (.leaf 0x1e9772def3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0xd0d238ebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x1681aab681aab0))) (.fork (.fork
      (.fork (.leaf 0x1f0f11432c99632c84) (.leaf 0x0)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x9f60019e60019e62) (.leaf 0x18877659e7fe79e7e4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1f001780001f800000) (.leaf 0x20000000000000)) (.leaf 0x9a605bfae05bfaf0))
      (.fork (.fork (.leaf 0x798629e10429e1044) (.leaf 0x1f060000001fea06a3))
      (.leaf 0xd0d238ebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1f9817dff800000003)
      (.leaf 0x17d4075ff40742)) (.leaf 0x11432c99632c84)) (.fork (.leaf 0x200000)
      (.leaf 0x9f60019e60019e62)))) (.fork (.fork (.fork (.fork (.leaf 0x20)
      (.leaf 0x169015d75815d7580a)) (.leaf 0x1f9750544118744110)) (.fork
      (.leaf 0x120a3681aab681aab0) (.leaf 0x1f1700000019e5d705))) (.fork (.fork (.fork
      (.leaf 0x1f0757d4075ff40742) (.leaf 0x0)) (.leaf 0x2000000000)) (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x151e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2) (.leaf 0xd0d238ebfebaebff0)) (.leaf 0x1f0f3280a29a80a288)) (.fork (.fork
      (.leaf 0x9a605b9a605b9a70) (.leaf 0x20000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x9914715d54f35d548) (.leaf 0x71b67df9e67ff9e60)) (.leaf 0x200000000))
      (.fork (.leaf 0xd0d238ebfe0000011) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x129254514014514000) (.leaf 0x0)) (.leaf 0x129a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x909238ebfebaebff0)) (.leaf 0x9f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1f0f22ca8202ea8208) (.leaf 0x0)) (.leaf 0x18877659e7fe79e7e4)) (.fork
      (.leaf 0x99601dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10006198006181) (.leaf 0x88600000169a78f1)) (.leaf 0xd0d238ebfe0000011)) (.fork
      (.fork (.leaf 0x700779e01ff9e01e2) (.leaf 0x31f7781ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x8052208a7ea28a7f4)) (.leaf 0x1f0f22ca8202ea8208))
      (.fork (.leaf 0x1f171181d71981d704) (.leaf 0x99600000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x298729a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0x9914000000f35d549)) (.fork
      (.leaf 0x9f6000f3c000f3c2) (.leaf 0xd0d238ebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x11c20699e20686)) (.leaf 0x5b9a605b9a70)) (.fork
      (.leaf 0x2000000) (.leaf 0x1f0f3280a29a80a288))))))

/-- A part of `table2_3`. -/
def table2_3_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x0))
      (.leaf 0xd0d238ebfe0000011)) (.fork (.fork (.leaf 0x1f0757d4075ff40742)
      (.leaf 0x1f9d3781ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x71817dff81ffff802)) (.leaf 0x798629e10429e1044)) (.fork (.leaf 0x298768078f68078f0)
      (.leaf 0x0)))) (.fork (.fork (.fork (.fork (.leaf 0x9040145140145140) (.leaf 0x0))
      (.leaf 0x1f1700000019e5d705)) (.fork (.fork (.leaf 0x1f0f22ca8202ea8208)
      (.leaf 0x1f0700000019e40707)) (.leaf 0x18877659e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x0)) (.leaf 0x5af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1f0f3280a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x71801861801861802) (.leaf 0x11c5d719e5d704)) (.leaf 0x1f0747d40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x77659e7fe79e7e4)) (.leaf 0x1f0f22ca8202ea8208))) (.fork (.fork
      (.fork (.leaf 0x798629e10429e1044) (.leaf 0x98200000005bfaf1)) (.leaf 0x1f9817dff81ffff802))
      (.fork (.leaf 0x298769a78f69a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f1711c5d719e5d704) (.leaf 0x1d8f67df9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.leaf 0x18877659e7e0000005) (.leaf 0x168078f68078f0))) (.fork (.fork (.fork
      (.leaf 0x9a605af2c05af2d0) (.leaf 0x8000000000000000)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x1f0f3280a29a80a288) (.leaf 0xd0d238ebfebaebff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x980001f80001f818) (.leaf 0x79867801867801864)) (.leaf 0x8000000))
      (.fork (.fork (.leaf 0xd0d238ebfe0000011) (.leaf 0x1dfd603dfd68)) (.leaf 0x476d80676d84)))
      (.fork (.fork (.fork (.leaf 0x120a26cb8a26cb8a30) (.leaf 0x800000000000000))
      (.leaf 0x1986000000f1c7969)) (.fork (.leaf 0x9f6000f3c000f3c2) (.leaf 0xd0d238ebfebaebff0))))
      (.fork (.fork (.fork (.fork (.leaf 0x2809242809241) (.leaf 0x0))
      (.leaf 0x1f9817dff81ffff802)) (.fork (.fork (.leaf 0x9914715d54f35d548)
      (.leaf 0xb1b67819e67819e60)) (.leaf 0x80000000000))) (.fork (.fork (.fork (.leaf 0x800)
      (.leaf 0x0)) (.leaf 0x1f9750544118744110)) (.fork (.leaf 0x1f07354a04bd6a04a2)
      (.leaf 0x1f0000000067ff85))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x8)
      (.leaf 0xd08038eb80baeb812)) (.leaf 0x79867801867801864)) (.fork (.fork
      (.leaf 0x1f00476d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x9914000000f35d549))) (.fork
      (.fork (.fork (.leaf 0x198671c796f1c7968) (.leaf 0x1f9e52def3dafef3c0)) (.leaf 0x800000000))
      (.fork (.leaf 0xd0d238ebfe0000011) (.leaf 0x154a04bd6a04a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f9817dff800000003) (.leaf 0x71c796f1c7968)) (.leaf 0x6cb8a26cb8a30)) (.fork
      (.leaf 0x80000) (.leaf 0x9f6000f3c000f3c2))) (.fork (.fork (.fork
      (.leaf 0x1f9750544118744110) (.leaf 0x98600000001c7969)) (.leaf 0xd0d238ebfebaebff0)) (.fork
      (.leaf 0x1f0047ff8067ff84) (.leaf 0x0))))))

/-- A part of `table2_3`. -/
def table2_3_42 : Bank ℕ :=
  .fork table2_3_40 table2_3_41

/-- A part of `table2_3`. -/
def table2_3_43 : Bank ℕ :=
  .fork table2_3_39 table2_3_42

/-- A part of `table2_4`. -/
def table2_4_44 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x161645975ff5d75fe8))
      (.leaf 0x1f174d01451d014510)) (.fork (.fork (.leaf 0x59603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1f072000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x1f0f09a3ae99e3ae84) (.leaf 0x1e5767bf9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.leaf 0x161645975fe0000009) (.leaf 0xf00796f007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9492a28a00a28a010) (.leaf 0x9a3ae99e3ae84)) (.leaf 0x1f0727aa0627ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x121245975ff5d75fe8)) (.leaf 0x5f60016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x1f1745350405750410) (.leaf 0x58400000003dfd69))
      (.leaf 0x18476e39e7fe79e7e4)) (.fork (.leaf 0x1586f1c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e00007e0001) (.leaf 0x0))
      (.leaf 0x161645975fe0000009)) (.fork (.fork (.leaf 0x1f072faa06bfea06a2)
      (.leaf 0x1f5e4f81ffff81ffe0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x1006441147f45147ec)) (.leaf 0x1f1745350405750410)) (.fork
      (.leaf 0x1586f00796f007968) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48200a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x1f0f00000019e3ae85)) (.fork
      (.fork (.leaf 0x5f60016da0016da2) (.leaf 0x1f0700000019e20687))
      (.leaf 0x161645975ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x18476e39e7e0000005)
      (.leaf 0x9a40719e40706)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x1f174d01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f5f60000000000000) (.leaf 0x0)) (.leaf 0x1f0027ff8067ff84)) (.fork (.fork
      (.leaf 0x758651e08251e0824) (.leaf 0x1f050000001ff40743)) (.leaf 0x161645975ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1f580fbff800000003) (.leaf 0x6187866187878))
      (.leaf 0x7359447359448)) (.fork (.leaf 0x100000) (.leaf 0x5f60019e60019e62)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10) (.leaf 0x0)) (.leaf 0x1f4f282a20986a2088)) (.fork (.fork
      (.leaf 0x1f0026f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x124a20000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x258669a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x18476e39e7e0000005) (.leaf 0xab4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4066180066180078) (.leaf 0x1d4f6d3f6dbd7f6da0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x161645975fe0000009) (.leaf 0x19f86019f878)) (.leaf 0x26f38066f384))) (.fork (.fork
      (.fork (.leaf 0x91147359447359448) (.leaf 0x1000000000000000)) (.leaf 0x258600000169a78f1))
      (.fork (.leaf 0x5f60019e60019e62) (.leaf 0x18476e39e7fe79e7e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f4f282a20986a2088) (.leaf 0x1d0700000019e5d705)) (.leaf 0x1f580fbff81ffff802))
      (.fork (.leaf 0x124a268baab6cbaab0) (.leaf 0x100000000000))) (.fork (.fork (.fork
      (.leaf 0x1000) (.leaf 0x0)) (.leaf 0x758651e08251e0824)) (.fork (.leaf 0x1f074ab4035af40342)
      (.leaf 0x1f0000000067ff85))))))

/-- A part of `table2_4`. -/
def table2_4_45 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbfffe0000000)
      (.leaf 0x75867801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x161645975fe0000009)
      (.leaf 0x1bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1586d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x124a20000016cbaab1)) (.fork
      (.leaf 0x5f60016da0016da2) (.leaf 0x161645975ff5d75fe8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5010c25010c21) (.leaf 0x506000000f1c7969)) (.leaf 0x1f580fbff81ffff802)) (.fork
      (.fork (.leaf 0x7006f9e01ff9e01e2) (.leaf 0x131b67819e67819e60)) (.leaf 0x40000000000)))
      (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x0)) (.leaf 0x1f4f282a20986a2088)) (.fork
      (.leaf 0x1f0f0981ae9981ae84) (.leaf 0x5a600000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x161005975815d7580a)) (.leaf 0x75867801867801864)) (.fork (.fork
      (.leaf 0x59603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x124a268baab6cbaab0) (.leaf 0x1f5d2d3f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x161645975fe0000009) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f580fbff800000003) (.leaf 0x69a78f69a78f0)) (.leaf 0xd1c692d1c6928)) (.fork
      (.leaf 0x40000) (.leaf 0x5f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1f4f282a20986a2088) (.leaf 0x58600000001a78f1)) (.leaf 0x161645975ff5d75fe8)) (.fork
      (.leaf 0x5a601bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7600007e00007e4) (.leaf 0x0)) (.leaf 0x7006a9e01da9e01c2)) (.fork (.fork
      (.leaf 0x4000) (.leaf 0x8452a28a7ea28a7f4)) (.leaf 0x1f1745350405750410))) (.fork (.fork
      (.fork (.leaf 0x758651e08251e0824) (.leaf 0x1f0700000019e18605))
      (.leaf 0x1f580fbff81ffff802)) (.fork (.leaf 0x1f0f09a3ae99e3ae84) (.leaf 0x0)))) (.fork
      (.fork (.fork (.fork (.leaf 0xd0509240509240506) (.leaf 0x0)) (.leaf 0x40000000)) (.fork
      (.fork (.leaf 0x18476e39e7e0000005) (.leaf 0x1c79601c7968)) (.leaf 0xf01d54f01d548))) (.fork
      (.fork (.fork (.leaf 0x1f1708a4d318e4d304) (.leaf 0x4000000000000000))
      (.leaf 0x1f072000001fea06a3)) (.fork (.leaf 0x1f174d01451d014510)
      (.leaf 0x161645975ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x180700218600618600) (.leaf 0x40000000000000)) (.leaf 0x59603dfd603dfd68)) (.fork
      (.fork (.leaf 0x1f1745350405750410) (.leaf 0x1f070000001fe00603))
      (.leaf 0x18476e39e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1f580fbff800000003)
      (.leaf 0xfaa06bfea06a2)) (.leaf 0x8a4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1f174d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0xd480baeb80baeb812)) (.leaf 0x758651e08251e0824)) (.fork (.leaf 0x9114f01d54f01d548)
      (.leaf 0x1f0f00000019e3ae85))) (.fork (.fork (.fork (.leaf 0x1f072faa06bfea06a2) (.leaf 0x0))
      (.leaf 0x4000000000)) (.fork (.leaf 0x161645975fe0000009) (.leaf 0xa9e01da9e01c2))))))

/-- A part of `table2_4`. -/
def table2_4_46 : Bank ℕ :=
  .fork table2_4_44 table2_4_45

/-- A part of `table2_4`. -/
def table2_4_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x5a600000005bfaf1))
      (.leaf 0x7006d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1006441147f45147ec))
      (.leaf 0x758629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1f1748344118744110)
      (.leaf 0x1e0700000019e3ae85)) (.leaf 0x1f580fbff81ffff802)) (.fork
      (.leaf 0x1f1709a5d719e5d704) (.leaf 0x200000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160600820290c20286) (.leaf 0x1e576abef3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0xd4d2baebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x681aab681aab0))) (.fork (.fork
      (.fork (.leaf 0x1f0f09232c99632c84) (.leaf 0x0)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x5f60019e60019e62) (.leaf 0x18476e39e7fe79e7e4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1f000f80001f800000) (.leaf 0x20000000000000)) (.leaf 0x5a601bfae05bfaf0))
      (.fork (.fork (.leaf 0x758629e10429e1044) (.leaf 0x1f060000001fea06a3))
      (.leaf 0xd4d2baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1f580fbff800000003)
      (.leaf 0xfb4075ff40742)) (.leaf 0x9232c99632c84)) (.fork (.leaf 0x200000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x20) (.leaf 0x161005975815d7580a))
      (.leaf 0x1f1748344118744110)) (.fork (.leaf 0x124a2681aab681aab0)
      (.leaf 0x1f1700000019e5d705))) (.fork (.fork (.fork (.leaf 0x1f074fb4075ff40742)
      (.leaf 0x131b6d3f6dbd7f6da0)) (.leaf 0x2000000000)) (.fork (.leaf 0x18476e39e7e0000005)
      (.leaf 0xd1e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2)
      (.leaf 0x0)) (.leaf 0x1f4f2a80a29a80a288)) (.fork (.fork (.leaf 0x5a601b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0x9114f35d54f35d548) (.leaf 0x71b67bf9e67ff9e60)) (.leaf 0x200000000)) (.fork
      (.leaf 0xd4d2baebfe0000011) (.leaf 0x981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121244114014514008) (.leaf 0x0)) (.leaf 0x29a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x9492baebfebaebff0)) (.leaf 0x5f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1f4f22aa8202ea8208) (.leaf 0x0)) (.leaf 0x18476e39e7fe79e7e4)) (.fork
      (.leaf 0x59603dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8006198006181) (.leaf 0x48600000169a78f1)) (.leaf 0xd4d2baebfe0000011)) (.fork
      (.fork (.leaf 0x7006f9e01ff9e01e2) (.leaf 0x31f6f81ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x8452a28a7ea28a7f4)) (.leaf 0x1f4f22aa8202ea8208))
      (.fork (.leaf 0x1f170981d71981d704) (.leaf 0x59600000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x258629a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0x9114000000f35d549)) (.fork
      (.leaf 0x5f6000f3c000f3c2) (.leaf 0xd4d2baebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x18476e39e7e0000005) (.leaf 0x0)) (.leaf 0x1b9a605b9a70)) (.fork (.leaf 0x2000000)
      (.leaf 0x1f4f2a80a29a80a288))))))

/-- A part of `table2_4`. -/
def table2_4_48 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7b40647f40642))
      (.leaf 0xd4d2baebfe0000011)) (.fork (.fork (.leaf 0x1f074fb4075ff40742)
      (.leaf 0x1f5d2f81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x7180fbff81ffff802)) (.leaf 0x758629e10429e1044)) (.fork (.leaf 0x258668078f68078f0)
      (.leaf 0x258600000169a78f1)))) (.fork (.fork (.fork (.fork (.leaf 0x1040145140145140)
      (.leaf 0x0)) (.leaf 0x1f1700000019e5d705)) (.fork (.fork (.leaf 0x1f4f22aa8202ea8208)
      (.leaf 0x1f0700000019e40707)) (.leaf 0x18476e39e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1f580fbff800000003) (.leaf 0x0)) (.leaf 0x1af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1f4f2a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x71801861801861802) (.leaf 0x9a5d719e5d704)) (.leaf 0x1f0747b40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x76e39e7fe79e7e4)) (.leaf 0x1f4f22aa8202ea8208))) (.fork (.fork
      (.fork (.leaf 0x758629e10429e1044) (.leaf 0x58200000005bfaf1)) (.leaf 0x1f580fbff81ffff802))
      (.fork (.leaf 0x258669a78f69a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f1709a5d719e5d704) (.leaf 0x1d4f67bf9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.leaf 0x18476e39e7e0000005) (.leaf 0x68078f68078f0))) (.fork (.fork (.fork
      (.leaf 0x5a601af2c05af2d0) (.leaf 0x0)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x1f4f2a80a29a80a288) (.leaf 0xd4d2baebfebaebff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x580001f80001f818) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xd4d2baebfe0000011) (.leaf 0x3dfd603dfd68)) (.leaf 0x276d80676d84))) (.fork (.fork
      (.fork (.leaf 0x124a268b8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1586000000f1c7969))
      (.fork (.leaf 0x5f6000f3c000f3c2) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x0)) (.leaf 0x1f580fbff81ffff802)) (.fork (.fork
      (.leaf 0x9114f35d54f35d548) (.leaf 0xb5b67819e67819e60)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x121245975ff5d75fe8)) (.leaf 0x1f1748344118744110))
      (.fork (.leaf 0x1f072d2a04bd6a04a2) (.leaf 0x1f0000000067ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0xd480baeb80baeb812)) (.leaf 0x75867801867801864)) (.fork
      (.fork (.leaf 0x1f00276d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x9114000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x1586f1c796f1c7968) (.leaf 0x1f5e4abef3dafef3c0))
      (.leaf 0x800000000)) (.fork (.leaf 0xd4d2baebfe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1f580fbff800000003) (.leaf 0xf1c796f1c7968))
      (.leaf 0x68b8a26cb8a30)) (.fork (.leaf 0x80000) (.leaf 0x5f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1f1748344118744110) (.leaf 0x0)) (.leaf 0xd4d2baebfebaebff0)) (.fork
      (.leaf 0x1f0027ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table2_4`. -/
def table2_4_49 : Bank ℕ :=
  .fork table2_4_47 table2_4_48

/-- A part of `table2_4`. -/
def table2_4_50 : Bank ℕ :=
  .fork table2_4_46 table2_4_49

/-- A part of `table2_5`. -/
def table2_5_51 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1) (.leaf 0x161645975ff5d75fe8))
      (.leaf 0x1f174d01451d014510)) (.fork (.fork (.leaf 0x59603d6d203d6d28)
      (.leaf 0x10000000000000000)) (.leaf 0x1f072000001fea06a3))) (.fork (.fork (.fork
      (.leaf 0x1f0f09a3ae99e3ae84) (.leaf 0x1e5767bf9e67ff9e60)) (.leaf 0x100000000)) (.fork
      (.leaf 0x161645975fe0000009) (.leaf 0xf00796f007968)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9492a28a00a28a000) (.leaf 0x9a3ae99e3ae84)) (.leaf 0x1f0727aa0627ea0622)) (.fork
      (.fork (.leaf 0x10000) (.leaf 0x121245975ff5d75fe8)) (.leaf 0x5f60016da0016da2))) (.fork
      (.fork (.fork (.leaf 0x1f1745350405750410) (.leaf 0x58400000003dfd69))
      (.leaf 0x18476e39e7fe79e7e4)) (.fork (.leaf 0x1586f1c796f1c7968) (.leaf 0x1000000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e00007e0001) (.leaf 0x0))
      (.leaf 0x161645975fe0000009)) (.fork (.fork (.leaf 0x1f072faa06bfea06a2)
      (.leaf 0x1f5e4f81ffff81ffe0)) (.leaf 0x10000000000))) (.fork (.fork (.fork (.leaf 0x100)
      (.leaf 0x1006441147f45147ec)) (.leaf 0x1f1745350405750410)) (.fork
      (.leaf 0x1586f00796f007968) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48200a28a00a28a0) (.leaf 0x100000000000000)) (.leaf 0x1f0f00000019e3ae85)) (.fork
      (.fork (.leaf 0x5f60016da0016da2) (.leaf 0x1f0700000019e20687))
      (.leaf 0x161645975ff5d75fe8))) (.fork (.fork (.fork (.leaf 0x18476e39e7e0000005)
      (.leaf 0x9a40719e40706)) (.leaf 0x3d6d203d6d28)) (.fork (.leaf 0x1000000)
      (.leaf 0x1f174d01451d014510)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1f5f60000000000000) (.leaf 0x0)) (.leaf 0x1f0027ff8067ff84)) (.fork (.fork
      (.leaf 0x758651e08251e0824) (.leaf 0x1f050000001ff40743)) (.leaf 0x161645975ff5d75fe8)))
      (.fork (.fork (.fork (.leaf 0x1f580fbff800000003) (.leaf 0x6187866187878))
      (.leaf 0x7359447359448)) (.fork (.leaf 0x100000) (.leaf 0x5f60019e60019e62)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10) (.leaf 0x0)) (.leaf 0x1f4f282a20986a2088)) (.fork (.fork
      (.leaf 0x1f0026f38066f384) (.leaf 0x100000000000000000)) (.leaf 0x124a20000016cbaab1)))
      (.fork (.fork (.fork (.leaf 0x258669a78f69a78f0) (.leaf 0x0)) (.leaf 0x1000000000)) (.fork
      (.leaf 0x18476e39e7e0000005) (.leaf 0xab4035af40342))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4066180066180078) (.leaf 0x1d4f6d3f6dbd7f6da0)) (.leaf 0x10000000)) (.fork (.fork
      (.leaf 0x161645975fe0000009) (.leaf 0x19f86019f878)) (.leaf 0x26f38066f384))) (.fork (.fork
      (.fork (.leaf 0x91147359447359448) (.leaf 0x1000000000000000)) (.leaf 0x258600000169a78f1))
      (.fork (.leaf 0x5f60019e60019e62) (.leaf 0x18476e39e7fe79e7e4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f4f282a20986a2088) (.leaf 0x1d0700000019e5d705)) (.leaf 0x1f580fbff81ffff802))
      (.fork (.leaf 0x124a268baab6cbaab0) (.leaf 0x100000000000))) (.fork (.fork (.fork
      (.leaf 0x1000) (.leaf 0x0)) (.leaf 0x758651e08251e0824)) (.fork (.leaf 0x1f074ab4035af40342)
      (.leaf 0x1f0000000067ff85))))))

/-- A part of `table2_5`. -/
def table2_5_52 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbfffe0000000)
      (.leaf 0x75867801867801864)) (.leaf 0x4000000)) (.fork (.fork (.leaf 0x161645975fe0000009)
      (.leaf 0x1bfae05bfaf0)) (.leaf 0x3d9c603d9c68))) (.fork (.fork (.fork
      (.leaf 0x1586d1c692d1c6928) (.leaf 0x400000000000000)) (.leaf 0x124a20000016cbaab1)) (.fork
      (.leaf 0x5f60016da0016da2) (.leaf 0x161645975ff5d75fe8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5010c25010c21) (.leaf 0x506000000f1c7969)) (.leaf 0x1f580fbff81ffff802)) (.fork
      (.fork (.leaf 0x7006f9e01ff9e01e2) (.leaf 0x131b67819e67819e60)) (.leaf 0x40000000000)))
      (.fork (.fork (.fork (.leaf 0x400) (.leaf 0x0)) (.leaf 0x1f4f282a20986a2088)) (.fork
      (.leaf 0x1f0f0981ae9981ae84) (.leaf 0x5a600000005bfaf1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4) (.leaf 0x161005975815d7580a)) (.leaf 0x75867801867801864)) (.fork (.fork
      (.leaf 0x59603d9c603d9c68) (.leaf 0x40000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork
      (.fork (.fork (.leaf 0x124a268baab6cbaab0) (.leaf 0x1f5d2d3f6dbd7f6da0)) (.leaf 0x400000000))
      (.fork (.leaf 0x161645975fe0000009) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f580fbff800000003) (.leaf 0x69a78f69a78f0)) (.leaf 0xd1c692d1c6928)) (.fork
      (.leaf 0x40000) (.leaf 0x5f60016da0016da2))) (.fork (.fork (.fork
      (.leaf 0x1f4f282a20986a2088) (.leaf 0x58600000001a78f1)) (.leaf 0x161645975ff5d75fe8)) (.fork
      (.leaf 0x5a601bfae05bfaf0) (.leaf 0x4000000000000)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x7600007e00007e4) (.leaf 0x0)) (.leaf 0x7006a9e01da9e01c2)) (.fork (.fork
      (.leaf 0x4000) (.leaf 0x8452a28a7ea28a7f4)) (.leaf 0x1f1745350405750410))) (.fork (.fork
      (.fork (.leaf 0x758651e08251e0824) (.leaf 0x1f0700000019e18605))
      (.leaf 0x1f580fbff81ffff802)) (.fork (.leaf 0x1f0f09a3ae99e3ae84) (.leaf 0x0)))) (.fork
      (.fork (.fork (.fork (.leaf 0xd0509240509240506) (.leaf 0x0)) (.leaf 0x40000000)) (.fork
      (.fork (.leaf 0x18476e39e7e0000005) (.leaf 0x1c79601c7968)) (.leaf 0xf01d54f01d548))) (.fork
      (.fork (.fork (.leaf 0x1f1708a4d318e4d304) (.leaf 0x4000000000000000))
      (.leaf 0x1f072000001fea06a3)) (.fork (.leaf 0x1f174d01451d014510)
      (.leaf 0x161645975ff5d75fe8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x180700218600618600) (.leaf 0x40000000000000)) (.leaf 0x59603dfd603dfd68)) (.fork
      (.fork (.leaf 0x1f1745350405750410) (.leaf 0x1f070000001fe00603))
      (.leaf 0x18476e39e7fe79e7e4))) (.fork (.fork (.fork (.leaf 0x1f580fbff800000003)
      (.leaf 0xfaa06bfea06a2)) (.leaf 0x8a4d318e4d304)) (.fork (.leaf 0x400000)
      (.leaf 0x1f174d01451d014510)))) (.fork (.fork (.fork (.fork (.leaf 0x40)
      (.leaf 0xd480baeb80baeb812)) (.leaf 0x758651e08251e0824)) (.fork (.leaf 0x9114f01d54f01d548)
      (.leaf 0x1f0f00000019e3ae85))) (.fork (.fork (.fork (.leaf 0x1f072faa06bfea06a2) (.leaf 0x0))
      (.leaf 0x4000000000)) (.fork (.leaf 0x161645975fe0000009) (.leaf 0xa9e01da9e01c2))))))

/-- A part of `table2_5`. -/
def table2_5_53 : Bank ℕ :=
  .fork table2_5_51 table2_5_52

/-- A part of `table2_5`. -/
def table2_5_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fffffe0) (.leaf 0x5a600000005bfaf1))
      (.leaf 0x7006d1e01bd1e01a2)) (.fork (.fork (.leaf 0x2000) (.leaf 0x1006441147f45147ec))
      (.leaf 0x758629e10429e1044))) (.fork (.fork (.fork (.leaf 0x1f1748344118744110)
      (.leaf 0x1e0700000019e3ae85)) (.leaf 0x1f580fbff81ffff802)) (.fork
      (.leaf 0x1f1709a5d719e5d704) (.leaf 0x200000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160600820290c20286) (.leaf 0x1e576abef3dafef3c0)) (.leaf 0x20000000)) (.fork (.fork
      (.leaf 0xd4d2baebfe0000011) (.leaf 0x1a78e01a78f0)) (.leaf 0x681aab681aab0))) (.fork (.fork
      (.fork (.leaf 0x1f0f09232c99632c84) (.leaf 0x0)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x5f60019e60019e62) (.leaf 0x18476e39e7fe79e7e4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1f000f80001f800000) (.leaf 0x20000000000000)) (.leaf 0x5a601bfae05bfaf0))
      (.fork (.fork (.leaf 0x758629e10429e1044) (.leaf 0x1f060000001fea06a3))
      (.leaf 0xd4d2baebfebaebff0))) (.fork (.fork (.fork (.leaf 0x1f580fbff800000003)
      (.leaf 0xfb4075ff40742)) (.leaf 0x9232c99632c84)) (.fork (.leaf 0x200000) (.leaf 0x0))))
      (.fork (.fork (.fork (.fork (.leaf 0x20) (.leaf 0x161005975815d7580a))
      (.leaf 0x1f1748344118744110)) (.fork (.leaf 0x124a2681aab681aab0)
      (.leaf 0x1f1700000019e5d705))) (.fork (.fork (.fork (.leaf 0x1f074fb4075ff40742)
      (.leaf 0x131b6d3f6dbd7f6da0)) (.leaf 0x2000000000)) (.fork (.leaf 0x18476e39e7e0000005)
      (.leaf 0xd1e01bd1e01a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2)
      (.leaf 0x0)) (.leaf 0x1f4f2a80a29a80a288)) (.fork (.fork (.leaf 0x5a601b9a605b9a70)
      (.leaf 0x20000000000000000)) (.leaf 0x7006000001f9e01e3))) (.fork (.fork (.fork
      (.leaf 0x9114f35d54f35d548) (.leaf 0x71b67bf9e67ff9e60)) (.leaf 0x200000000)) (.fork
      (.leaf 0xd4d2baebfe0000011) (.leaf 0x981d71981d704)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121244114014514000) (.leaf 0x0)) (.leaf 0x29a70d29a70d0)) (.fork (.fork
      (.leaf 0x20000) (.leaf 0x9492baebfebaebff0)) (.leaf 0x5f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1f4f22aa8202ea8208) (.leaf 0x0)) (.leaf 0x18476e39e7fe79e7e4)) (.fork
      (.leaf 0x59603dfd603dfd68) (.leaf 0x2000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8006198006181) (.leaf 0x48600000169a78f1)) (.leaf 0xd4d2baebfe0000011)) (.fork
      (.fork (.leaf 0x7006f9e01ff9e01e2) (.leaf 0x31f6f81ffff81ffe0)) (.leaf 0x20000000000)))
      (.fork (.fork (.fork (.leaf 0x200) (.leaf 0x8452a28a7ea28a7f4)) (.leaf 0x1f4f22aa8202ea8208))
      (.fork (.leaf 0x1f170981d71981d704) (.leaf 0x59600000003dfd69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x258629a70d29a70d0) (.leaf 0x200000000000000)) (.leaf 0x9114000000f35d549)) (.fork
      (.leaf 0x5f6000f3c000f3c2) (.leaf 0xd4d2baebfebaebff0))) (.fork (.fork (.fork
      (.leaf 0x18476e39e7e0000005) (.leaf 0x0)) (.leaf 0x1b9a605b9a70)) (.fork (.leaf 0x2000000)
      (.leaf 0x1f4f2a80a29a80a288))))))

/-- A part of `table2_5`. -/
def table2_5_55 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e) (.leaf 0x7b40647f40642))
      (.leaf 0xd4d2baebfe0000011)) (.fork (.fork (.leaf 0x1f074fb4075ff40742)
      (.leaf 0x1f5d2f81ffff81ffe0)) (.leaf 0x8000000000))) (.fork (.fork (.fork (.leaf 0x80)
      (.leaf 0x7180fbff81ffff802)) (.leaf 0x758629e10429e1044)) (.fork (.leaf 0x258668078f68078f0)
      (.leaf 0x258600000169a78f1)))) (.fork (.fork (.fork (.fork (.leaf 0x1040145140145140)
      (.leaf 0x0)) (.leaf 0x1f1700000019e5d705)) (.fork (.fork (.leaf 0x1f4f22aa8202ea8208)
      (.leaf 0x1f0700000019e40707)) (.leaf 0x18476e39e7fe79e7e4))) (.fork (.fork (.fork
      (.leaf 0x1f580fbff800000003) (.leaf 0x0)) (.leaf 0x1af2c05af2d0)) (.fork (.leaf 0x800000)
      (.leaf 0x1f4f2a80a29a80a288))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x71801861801861802) (.leaf 0x9a5d719e5d704)) (.leaf 0x1f0747b40647f40642)) (.fork
      (.fork (.leaf 0x8000) (.leaf 0x76e39e7fe79e7e4)) (.leaf 0x1f4f22aa8202ea8208))) (.fork (.fork
      (.fork (.leaf 0x758629e10429e1044) (.leaf 0x58200000005bfaf1)) (.leaf 0x1f580fbff81ffff802))
      (.fork (.leaf 0x258669a78f69a78f0) (.leaf 0x800000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f1709a5d719e5d704) (.leaf 0x1d4f67bf9e67ff9e60)) (.leaf 0x80000000)) (.fork
      (.leaf 0x18476e39e7e0000005) (.leaf 0x68078f68078f0))) (.fork (.fork (.fork
      (.leaf 0x5a601af2c05af2d0) (.leaf 0x0)) (.leaf 0x1f074000001ff40743)) (.fork
      (.leaf 0x1f4f2a80a29a80a288) (.leaf 0xd4d2baebfebaebff0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x580001f80001f818) (.leaf 0x0)) (.leaf 0x8000000)) (.fork (.fork
      (.leaf 0xd4d2baebfe0000011) (.leaf 0x3dfd603dfd68)) (.leaf 0x276d80676d84))) (.fork (.fork
      (.fork (.leaf 0x124a268b8a26cb8a30) (.leaf 0x800000000000000)) (.leaf 0x1586000000f1c7969))
      (.fork (.leaf 0x5f6000f3c000f3c2) (.leaf 0x0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2809242809241) (.leaf 0x0)) (.leaf 0x1f580fbff81ffff802)) (.fork (.fork
      (.leaf 0x9114f35d54f35d548) (.leaf 0xb5b67819e67819e60)) (.leaf 0x80000000000))) (.fork
      (.fork (.fork (.leaf 0x800) (.leaf 0x121245975ff5d75fe8)) (.leaf 0x1f1748344118744110))
      (.fork (.leaf 0x1f072d2a04bd6a04a2) (.leaf 0x1f0000000067ff85))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x8) (.leaf 0xd480baeb80baeb812)) (.leaf 0x75867801867801864)) (.fork
      (.fork (.leaf 0x1f00276d80676d84) (.leaf 0x80000000000000000)) (.leaf 0x9114000000f35d549)))
      (.fork (.fork (.fork (.leaf 0x1586f1c796f1c7968) (.leaf 0x1f5e4abef3dafef3c0))
      (.leaf 0x800000000)) (.fork (.leaf 0xd4d2baebfe0000011) (.leaf 0xd2a04bd6a04a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1f580fbff800000003) (.leaf 0xf1c796f1c7968))
      (.leaf 0x68b8a26cb8a30)) (.fork (.leaf 0x80000) (.leaf 0x5f6000f3c000f3c2))) (.fork (.fork
      (.fork (.leaf 0x1f1748344118744110) (.leaf 0x0)) (.leaf 0xd4d2baebfebaebff0)) (.fork
      (.leaf 0x1f0027ff8067ff84) (.leaf 0x8000000000000))))))

/-- A part of `table2_5`. -/
def table2_5_56 : Bank ℕ :=
  .fork table2_5_54 table2_5_55

/-- A part of `table2_5`. -/
def table2_5_57 : Bank ℕ :=
  .fork table2_5_53 table2_5_56

/-- The words of the types of colouring 2, as numbers in base 5. -/
def words2 : Bank ℕ :=
  words2_0

/-- The number of each word of a type of colouring 2, at the position of the word. -/
def picks2 : Bank ℕ :=
  picks2_15

/-- The table `a0` of colouring 2. -/
def table2_0 : Rows :=
  table2_0_22

/-- The table `a1` of colouring 2. -/
def table2_1 : Rows :=
  table2_1_29

/-- The table `a2` of colouring 2. -/
def table2_2 : Rows :=
  table2_2_36

/-- The table `a3` of colouring 2. -/
def table2_3 : Rows :=
  table2_3_43

/-- The table `a4` of colouring 2. -/
def table2_4 : Rows :=
  table2_4_50

/-- The table `a5` of colouring 2. -/
def table2_5 : Rows :=
  table2_5_57

/-- The script of colouring 2. -/
def script2 : TypeScript :=
  (.step table2_1 0x1fffffffffffffffff
    (.branch 1 2 4 4 1
      [(67,
        (.step table2_2 0x1f9f77dfffffffffff
          (.step table2_3 0x1f9f77dfffffffffff
            (.dead 3)))),
       (68,
        (.step table2_4 0x1f5f6fbfffffffffff
          (.step table2_5 0x1f5f6fbfffffffffff
            (.dead 3))))]))

/-- A point with four neighbours coloured as in `fourShape 2` is impossible. -/
theorem four2 {X : Type} (R : C.Rep X) (sym : ∀ x y, R.L x y = R.L y x)
    (B : FourFrame R 3 (fourShape 2)) : False :=
  false_of_fourFrame R rfl sym (by decide) B 69 (fun w => picks2.read (wordIndex w))
    (fun p => decode (words2.read p)) table2_0 script2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No point has four neighbours. -/
theorem four : FourExcluded := by
  intro t X R sym B
  match t with
  | 0 => exact four0 R sym B
  | 1 => exact four1 R sym B
  | 2 => exact four2 R sym B

end RACatalog.S4N0.RA2963
