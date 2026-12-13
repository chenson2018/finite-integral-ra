/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion
public import Solution.Theory.RA79.HighStar
public import Solution.Theory.RA79.PairSamples

/-!
# Rectangles of red pairs at opposite ends

A common middle in the two ordered blue comparisons forces a red rectangle.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b a : ℕ} {H L W : Ultrafilter X}

theorem redRectangle [Nonempty X] (k : Blue b) (hi : AtEnd M b H)
    (lo : AtEnd M (7 - b) L) (u : first M H W = b) (v : first M L W = 7 - b) :
    ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), Red (M.L p.1 p.2) := by
  obtain ⟨F,test⟩ := uncovered M
  have h := read M H W
  have l := read M L W
  rw [u] at h
  rw [v] at l
  apply ((h.and (hi F)).prod_mk (l.and (lo F))).mono
  rintro ⟨x,y⟩ ⟨⟨g,r⟩,f,s⟩
  obtain ⟨z,xz,yz⟩ := (g.and f).exists
  obtain ⟨p,i,m,n⟩ := test x y
  by_contra e
  have t := step M (br k) (flip M k ((r p i).resolve_left m)) ((s p i).resolve_left n) e
  have w := step M k xz ((flip M (br k) yz).trans (bd k)) e
  unfold Blue at k
  omega

end RACatalog.S0N2.RA79.PairSamples
