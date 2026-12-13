/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentPairs

/-!
# A missing reverse comparison forces a crossing

If H hits K at the same end but K misses H, then H hits every low
companion taken conditionally at the sign opposite to the hit on K.
For two hits of opposite signs with no reverse, this applies to both
choices of the low sign.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b a : ℕ} {H K J L W : Ultrafilter X}

theorem Mixed.oneWay (m : Mixed M H L W b (3 - a)) (k : Blue b)
    (r : Red a) (hi : AtEnd M b H) (hj : AtEnd M b K)
    (hit : first M H K = a) (miss : ¬ Red (first M K H)) :
    first M H W = b ∧ Red (first M H L) := by
  have up : first M H W ≠ 7 - b := fun t ↦ noSelf M H (m.aboveHits k hi t)
  have down : first M H W ≠ 3 - a := fun t ↦
    noSelf M L (m.belowHits k (m.below W (m.bounds k hi).2 t))
  have same : first M H W ≠ a := by
    intro t
    have c : Red (first M H W) := t.symm ▸ r
    have e := aboveFirst k (m.bounds k hi).1 hj c (t.trans hit.symm)
    exact miss (m.aboveHits k hi e)
  have range := rangeFirst (m.escapes k hi) M H
  have e : first M H W = b := by
    unfold Blue at k
    unfold Red at r
    omega
  exact ⟨e, m.belowHits k e⟩

theorem Silent.reverseHit (s : Silent M b H) (k : Blue b)
    (hi : AtEnd M b H) (hj : AtEnd M b K) (h : Red (first M H K)) :
    Red (first M K H) := by
  by_contra miss
  obtain ⟨L,W,m⟩ := mixed (M := M) H k (rr h)
  exact s L m.lo (m.oneWay k h hi hj rfl miss).2

theorem Mixed.twoMisses (m : Mixed M H L W b a) (k : Blue b) (r : Red a)
    (hi : AtEnd M b H) (hj : AtEnd M b K) (hk : AtEnd M b J)
    (left : first M H K = 1) (right : first M H J = 2)
    (kl : ¬ Red (first M K H)) (jl : ¬ Red (first M J H)) :
    first M H W = b ∧ Red (first M H L) := by
  rcases r with rfl | rfl
  · exact Mixed.oneWay (a := 2) m k (.inr rfl) hi hk right jl
  · exact Mixed.oneWay (a := 1) m k (.inl rfl) hi hj left kl

end RACatalog.S0N2.RA79.PairSamples
