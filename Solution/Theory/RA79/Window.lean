/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion

/-!
# Two signed neighbourhoods along a blue path

For b < a, consider a path b < g < c < d < a. Its first two internal
points belong to one signed neighbourhood of a and its last two to one
signed neighbourhood of b. The signs possible on these paths form a
partial matching. This uses two successive witness requests.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion
variable {X : Type*} {M : code.Rep X} {k r s t : ℕ} {a b : X}

/-- The signs r and s are read at the endpoints a and b respectively.
The blue edge from b to a is a separate hypothesis. -/
def Window (M : code.Rep X) (k : ℕ) (a b : X) (r s : ℕ) : Prop :=
  ∃ g c d, M.L b g = k ∧ M.L g c = k ∧ M.L c d = k ∧ M.L d a = k ∧
    M.L a g = r ∧ M.L a c = r ∧ M.L b c = s ∧ M.L b d = s

theorem Window.reverse (h : Window M k a b r s) (blue : Blue k) :
    Window M (7 - k) b a s r := by
  obtain ⟨g,c,d,bg,gc,cd,da,ag,ac,bc,bd'⟩ := h
  exact ⟨d,c,g,flip M blue da,flip M blue cd,flip M blue gc,flip M blue bg,bd',bc,ac,ag⟩

/-- Every return over a prescribed z below b misses the same sign at b
as every other such return. Here z has the specified red sign at a. -/
theorem Window.forcesSign (blue : Blue k) (ba : M.L b a = k)
    (red : Red r) (hs : Red s) (h : Window M k a b r s)
    {z w : X} (az : M.L a z = r) (zb : M.L z b = k) (aw : M.L a w = k)
    (wz : M.L w z = k) : M.L b w = 3 - s := by
  have bw := diagonal M blue ba aw wz zb
  suffices M.L b w ≠ s by unfold Red at *; omega
  rintro rfl
  obtain ⟨g,c,d,bg,gc,cd,da,ag,ac,bc,bd'⟩ := h
  have zg := step M blue zb bg (comparable M red az ag)
  have zc := step M blue zg gc (comparable M red az ac)
  have wc := step M blue wz zc (comparable M bw rfl bc)
  exact comparable M bw rfl bd' (diagonal M blue wc cd da aw)

/-- All the midpoints, even for different choices of z, form one blue chain. -/
theorem Window.independent (blue : Blue k) (ba : M.L b a = k)
    (red : Red r) (hs : Red s) (h : Window M k a b r s) :
    Independent M (fun w ↦ ∃ z, M.L a z = r ∧ M.L z b = k ∧
      M.L a w = k ∧ M.L w z = k) := by
  rintro w v ⟨z,az,zb,aw,wz⟩ ⟨y,ay,yb,av,vy⟩
  exact comparable M (rr hs) (h.forcesSign blue ba red hs az zb aw wz)
    (h.forcesSign blue ba red hs ay yb av vy)

/-- Choose z below b in the prescribed neighbourhood of a, then a < w < z.
The sign towards w at b is unavailable for the entire row r. -/
theorem missingWindow (blue : Blue k) (ba : M.L b a = k) (red : Red r) :
    ∃ s, Red s ∧ ¬ Window M k a b r s := by
  obtain ⟨z,az,bz⟩ := mixed M (br blue) (flip M blue ba) red
  have zb := flip M (br blue) bz
  rw [bd blue] at zb
  obtain ⟨w,aw,wz⟩ := middle M blue (show Red (M.L a z) by rwa [az])
  have bw := diagonal M blue ba aw wz zb
  refine ⟨_,bw,?_⟩
  intro h
  have e := h.forcesSign blue ba red bw az zb aw wz
  unfold Red at bw
  omega

/-- At most one sign at b can occur with a given sign at a. -/
theorem Window.unique (blue : Blue k) (ba : M.L b a = k)
    (red : Red r) (hs : Red s) (ht : Red t)
    (h : Window M k a b r s) (j : Window M k a b r t) : s = t := by
  obtain ⟨u,hu,no⟩ := missingWindow blue ba red
  have su : s ≠ u := fun e ↦ no (e ▸ h)
  have tu : t ≠ u := fun e ↦ no (e ▸ j)
  unfold Red at *
  omega

/-- The same holds with the endpoints exchanged. -/
theorem Window.injective (blue : Blue k) (ba : M.L b a = k)
    (red : Red r) (hs : Red s) (ht : Red t)
    (h : Window M k a b s r) (j : Window M k a b t r) : s = t :=
  Window.unique (br blue) (flip M blue ba) red hs ht (h.reverse blue) (j.reverse blue)

end RACatalog.S0N2.RA79
