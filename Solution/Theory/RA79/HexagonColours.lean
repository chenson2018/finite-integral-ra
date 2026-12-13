/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonHits
public import Solution.Theory.RA79.HexagonPoint2
public import Solution.Theory.RA79.HexagonPoint3
public import Solution.Theory.RA79.Four

/-!
# A monochromatic edge has its hits on disjoint ends

A joint red comparison can be sampled with the generic labels of its
endpoints to any fixed columns. The ordinary colour exclusions therefore
apply to joint comparisons as well as ordinary red edges.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Fin 3 → Ultrafilter X}
  {P Q : Ultrafilter X} {i : Fin 3}

theorem splitHigh (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (i : Fin 3) (h : first M P (H i) = d)
    (l : first M Q (H (i + 2)) = 3 - d) (j : JointRed M P Q) : False := by
  obtain ⟨a,g,D,rfl,rfl,t⟩ := j
  obtain ⟨⟨x,y⟩,xy,u,v⟩ := (t.and ((pull (read M (D.map Prod.fst) (H i))).and
    (pull (read M (D.map Prod.snd) (H (i + 2)))))).exists
  have left : first M (pure x) (H (i + 0)) = d := by
    rw [add_zero]
    exact (firstPureOfEventually u).trans h
  have right : first M (pure y) (H (i + 2)) = 3 - d := (firstPureOfEventually v).trans l
  have e : a = d ∨ a = 3 - d := by unfold Red at g r; omega
  rcases e with e|e
  · exact (c.rotate i).point2 k r (s.rotate i) left right (xy.trans e)
  exact (c.rotate i).point3 k r (s.rotate i) left right (xy.trans e)

theorem splitLow (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (i : Fin 3) (h : first M P (L i) = d)
    (l : first M Q (L (i + 2)) = 3 - d) (j : JointRed M P Q) : False :=
  (c.swap k).splitHigh (br k) r s.swap i h l j

theorem shared {T : Ultrafilter X} (r : Red d) (p : first M P T = d)
    (q : first M Q T = d) (j : JointRed M P Q) : False := by
  obtain ⟨a,g,t⟩ := j
  have f := t.after T
  rw [p,q] at f
  obtain ⟨u,v⟩ := red_cycle g r r f
  exact Rules.neqR g (u.trans v)

theorem highPair (c : Hexagon M b H L) (k : Blue b) (r : Red d) (s : Signs M H L d)
    (h : HighColour M H d P i) (l : HighColour M H d Q i) (j : JointRed M P Q) : False := by
  rcases h with h|h <;> rcases l with l|l
  · exact shared r h l j
  · exact c.splitHigh k r s i h l j
  · exact c.splitHigh k r s i l h j.symm
  exact shared (rr r) h l j

theorem lowPair (c : Hexagon M b H L) (k : Blue b) (r : Red d) (s : Signs M H L d)
    (h : LowColour M L d P i) (l : LowColour M L d Q i) (j : JointRed M P Q) : False := by
  have dual (T : Ultrafilter X) (t : LowColour M L d T i) :
      HighColour M L d T (i + 1) := by
    unfold HighColour
    rw [(by decide : ∀ i : Fin 3, i + 1 + 2 = i) i]
    exact Or.symm t
  exact (c.swap k).highPair (br k) r s.swap (dual _ h) (dual _ l) j

theorem disjoint (c : Hexagon M b H L) (k : Blue b) (r : Red d) (s : Signs M H L d) :
    ∃ (i : Fin 3) (x y : X), Red (M.L x y) ∧ HighColour M H d (pure x) i ∧
      LowColour M L d (pure y) i ∧ (∀ j, first M (pure x) (L j) = 7 - b) ∧
      (∀ j, first M (pure y) (H j) = b) := by
  have : Nonempty X := ⟨((c.high 0 ∅).exists.choose)⟩
  choose f colour using fun x : X ↦ c.colour k r (pure x)
  have edge : ∃ x y, Red (M.L x y) ∧ f x = f y := by
    by_contra no
    exact noProperThree M f (fun x y a e ↦ no ⟨x,y,a,e⟩)
  obtain ⟨x,y,xy,e⟩ := edge
  have g := colour y
  rw [← e] at g
  have a : JointRed M (pure x) (pure y) :=
    ⟨_,xy,orderedJoint (firstPurePure M x y)⟩
  suffices t : ∃ x y, Red (M.L x y) ∧ HighColour M H d (pure x) (f x) ∧
      LowColour M L d (pure y) (f x) by
    obtain ⟨p,q,pq,u,v⟩ := t
    have j : JointRed M (pure p) (pure q) :=
      ⟨_,pq,orderedJoint (firstPurePure M p q)⟩
    refine ⟨f p,p,q,pq,u,v,fun i ↦ ((c.low i).colour (pure p)).resolve_left ?_,
      fun i ↦ ((c.high i).colour (pure q)).resolve_left ?_⟩
    · intro z
      obtain ⟨t,m⟩ := lowColourOfHit r z
      exact c.lowPair k r s m ((c.matchColour k r s u m) ▸ v) j
    intro z
    obtain ⟨t,m⟩ := highColourOfHit r z
    exact c.highPair k r s u ((c.matchColour k r s m v) ▸ m) j
  rcases colour x with h|h <;> rcases g with l|l
  · exact (c.highPair k r s h l a).elim
  · exact ⟨x,y,xy,h,l⟩
  · exact ⟨y,x,reverseRed M xy,by rwa [← e],by rwa [← e]⟩
  exact (c.lowPair k r s h l a).elim

end RACatalog.S0N2.RA79.PairSamples.Hexagon
