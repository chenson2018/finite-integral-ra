/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IntervalContacts

/-!
# A red triangle with an edge inside a blue interval

Suppose that across the two signed neighbourhoods at every centre,
blue contacts are convex. Each vertex of a cyclic red triangle then
lies on a prescribed side of the blue contacts in each of two orders.
The sides agree at a vertex, but differ across each edge.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x y p q u v : X} {d b : ℕ}

def Flat (M : code.Rep X) (x : X) :=
  ∀ ⦃y : X⦄ ⦃d : ℕ⦄, Red d → M.L x y = 3 - d → ConvexAt M x d y

def Side (M : code.Rep X) (x y p : X) (d b : ℕ) :=
  ∃ u, M.L x u = d ∧ M.L p u = b ∧ ¬ Red (M.L y u)

theorem chooseSide (r : Red d) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) :
    ∃ b, Blue b ∧ Side M x y p d b := by
  obtain ⟨u,i,j⟩ := bracket M r (.inl rfl) (oppositeOutside r a).1
  have n : ¬ Red (M.L y u) := fun z ↦ rb z (.inl rfl) j
  have ne : p ≠ u := fun z ↦ n (z ▸ h)
  have nz := mt (M.eq_zero_iff p u).mp ne
  have lt : M.L p u < 5 := M.lt p u
  have m := comparable M r e i
  exact ⟨_,by unfold Red Blue at *; omega,u,i,rfl,n⟩

theorem extend (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (s : Side M x y p d b) :
    ∃ u, M.L x u = d ∧ M.L p u = b ∧ M.L y u = b := by
  obtain ⟨u,i,j,n⟩ := s
  have l := blueOf (oppositeOutside r a) i n
  by_cases m : M.L y u = b
  · exact ⟨u,i,j,m⟩
  have uy := (flip M (br k) (show M.L y u = 7 - b by unfold Blue at *; omega)).trans (bd k)
  obtain ⟨v,t,w⟩ := bracket M r k (oppositeOutside r a).1
  have uv := step M k uy w (comparable M r i t)
  exact ⟨v,t,step M k j uv (comparable M r e t),w⟩

theorem forcedAt (f : ConvexAt M x d y) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b)
    (i : M.L x u = d) (n : ¬ Red (M.L y u)) : M.L p u = b := by
  by_contra no
  have ne : p ≠ u := fun z ↦ n (z ▸ h)
  have nz := mt (M.eq_zero_iff p u).mp ne
  have lt : M.L p u < 5 := M.lt p u
  have m := comparable M r e i
  have t : Side M x y p d (7 - b) := ⟨u,i,by unfold Red Blue at *; omega,n⟩
  obtain ⟨v,j,pv,yv⟩ := extend r k a e s
  obtain ⟨w,l,pw,yw⟩ := extend r (br k) a e t
  rcases k with rfl|rfl
  · exact f w p v l e j (flip M (.inr rfl) pw) pv (flip M (.inr rfl) yw) yv h
  exact f v p w j e l (flip M (.inr rfl) pv) pw (flip M (.inr rfl) yv) yw h

theorem forced (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b)
    (i : M.L x u = d) (n : ¬ Red (M.L y u)) : M.L p u = b :=
  forcedAt (f r a) r k a e h s i n

/-- Switching the two signed neighbourhoods at a centre reverses the side. -/
theorem across (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b) :
    Side M x p y (3 - d) (7 - b) := by
  have e' := e.trans (rd r).symm
  obtain ⟨q,i,pq⟩ := bracket M (rr r) (br k) (oppositeOutside (rr r) e').1
  have qp := (flip M (br k) pq).trans (bd k)
  have n : ¬ Red (M.L p q) := fun z ↦ rb z (br k) pq
  have ne : y ≠ q := fun t ↦ n (reverseRed M (t ▸ h))
  obtain ⟨t,j,yt,qt⟩ := sharedBlue r a i ne
  have pt := forced f r k a e h s j yt
  have qT := step M k qp pt qt
  refine ⟨q,i,?_,n⟩
  have nr := comparable M (rr r) i a
  by_cases l : M.L t y = b
  · exact flip M k (step M k qT l nr)
  have ty := blueOf (oppositeOutside r a) j yt
  have yT : M.L y t = b := by
    by_contra z
    exact l ((flip M (br k) (show M.L y t = 7 - b by unfold Blue at *; omega)).trans (bd k))
  obtain ⟨u,m,yu⟩ := bracket M r (br k) (oppositeOutside r a).1
  have uy := (flip M (br k) yu).trans (bd k)
  have pu := forced f r k a e h s m (fun z ↦ rb z (br k) yu)
  have ut := step M k uy yT (comparable M r m j)
  have nu : ¬ Red (M.L q u) := by
    intro z
    have alt : Side M x q u d (7 - b) :=
      ⟨p,e,flip M k pu,fun w ↦ rb w k qp⟩
    have := forced f r (br k) i m z alt j qt
    unfold Blue at k
    omega
  exact flip M k (step M k (step M k qp pu nu) uy nr)

/-- Red contacts cannot occur on both sides of a blue contact. -/
theorem ray (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (i : M.L x u = d) (n : ¬ Red (M.L y u))
    (j : M.L x q = d) (pu : M.L p u = b) (uq : M.L u q = b) :
    ¬ Red (M.L y q) := by
  intro z
  have l := across f r k a e h ⟨u,i,pu,n⟩
  have m := across f r (br k) a j z ⟨u,i,flip M k uq,n⟩
  have ne : p ≠ q := by
    intro eq
    rw [← eq,flip M k pu] at uq
    unfold Blue at k
    omega
  have e' := e.trans (rd r).symm
  have j' := j.trans (rd r).symm
  obtain ⟨t,w,v,g⟩ := sharedBlue (rr r) e' j' ne
  have A := forced f (rr r) (br k) e' a (reverseRed M h) l w v
  have B := forced f (rr r) (br (br k)) j' a (reverseRed M z) m w g
  unfold Blue at k
  omega

/-- At one page of a red edge, switching the endpoints preserves the side. -/
theorem along (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b) :
    Side M y x p (3 - d) b := by
  obtain ⟨u,i,pu,n⟩ := s
  have ne : y ≠ u := by
    intro eq
    rw [← eq,a] at i
    unfold Red at r
    omega
  obtain ⟨q,j,uq⟩ := bracket M (rr r) k ne
  have yp := (cyc (rr r) a (show Red (M.L x p) from e.symm ▸ r) h).2
  refine ⟨q,j,step M k pu uq (comparable M (rr r) yp j),fun z ↦ ?_⟩
  exact ray f r k a e h i n ((cyc (rr r) a z (j.symm ▸ rr r)).1.trans (rd r)) pu uq (j.symm ▸ rr r)

theorem impossible (f : Flat M x) (g : Flat M y) (l₀ : Flat M p) (a : M.L x y = 2) (e : M.L x p = 1)
    (h : M.L y p = 2) : False := by
  obtain ⟨b,k,s⟩ := chooseSide (.inl rfl) a e (.inr h)
  have t := across f (.inl rfl) k a e (.inr h) s
  have px := rev (.inl rfl) e
  have py := rev (.inr rfl) h
  have yx := rev (.inr rfl) a
  have u := along f (.inr rfl) (br k) e a (.inl py) t
  have v := across l₀ (.inl rfl) (br k) px py (.inr a) u
  have w := along l₀ (.inr rfl) (br (br k)) py px (.inl yx) v
  have l := across g (.inl rfl) (br (br k)) h yx (.inr px) w
  obtain ⟨q,i,m,n⟩ := along g (.inr rfl) (br (br (br k))) yx h (.inl e) l
  have := forced f (.inl rfl) k a e (.inr h) s i n
  unfold Blue at k
  omega

/-- The roots with convex blue contacts across their signed neighbourhoods
induce a triangle-free red graph. -/
theorem someGap (a : M.L x y = 2) (e : M.L x p = 1) (h : M.L y p = 2) :
    ∃ z, (z = x ∨ z = y ∨ z = p) ∧ ¬ Flat M z := by
  by_contra! all
  exact impossible (all x (.inl rfl)) (all y (.inr (.inl rfl))) (all p (.inr (.inr rfl))) a e h

end IntervalEdge

/-- The middle member and the outside point can be required to form
a cyclic red triangle with the root of the signed neighbourhood. -/
theorem triangleInterval {X : Type*} (M : code.Rep X) [Nonempty X] :
    ∃ x y u p v d, Red d ∧ M.L x y = 3 - d ∧ M.L x u = d ∧ M.L x p = d ∧
      M.L x v = d ∧ M.L u p = 3 ∧ M.L p v = 3 ∧ M.L u v = 3 ∧
      M.L u y = 3 ∧ M.L y v = 3 ∧ M.L p y = d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,a,_⟩ := extreme M (.inr rfl) (.inl rfl) x ∅
  obtain ⟨p,e,h⟩ := redPath M (.inl rfl) (oppositeOutside (.inl rfl) a).1 (by omega)
  obtain ⟨z,_,n⟩ := IntervalEdge.someGap a e (rev (.inl rfl) h)
  unfold IntervalEdge.Flat ConvexAt at n
  push Not at n
  obtain ⟨t,d,r,l,u,q,v,i,j,k,m,o,b,c,s⟩ := n
  exact ⟨z,t,u,q,v,d,r,l,i,j,k,m,o,step M (.inl rfl) m o (comparable M r i k),
    b,c,(cyc r j (l.symm ▸ rr r) (reverseRed M s)).2⟩

end RACatalog.S0N2.RA79
