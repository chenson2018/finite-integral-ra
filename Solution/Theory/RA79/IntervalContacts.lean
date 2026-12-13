/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Signed
public import Solution.Theory.RA79.Deletion

/-!
# A red edge inside a blue interval of a signed neighbourhood

Fix a point x. In the order of its incoming neighbours, suppose every
point comparable to some of them has a convex set of blue contacts.
A red contact then gives an entire red tail. Comparing the tails at
outgoing neighbours of x forces all blue neighbours of x to have
a common tail direction, an impossibility.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

namespace IntervalContacts
variable {X : Type*} {M : code.Rep X} {x y z p q c a : X} {b d : ℕ}

/-- A point opposite the signed neighbourhood, or blue to the root. -/
def Outside (M : code.Rep X) (x : X) (d : ℕ) (y : X) :=
  x ≠ y ∧ M.L x y ≠ d

def Tail (M : code.Rep X) (x : X) (d : ℕ) (y : X) (b : ℕ) :=
  ∃ t, M.L x t = d ∧ ∀ u, M.L x u = d → M.L t u = b → Red (M.L y u)

/-- Blue contacts of y cannot have a red contact between them. -/
def ConvexAt (M : code.Rep X) (x : X) (d : ℕ) (y : X) :=
  ∀ u p v, M.L x u = d → M.L x p = d → M.L x v = d →
    M.L u p = 3 → M.L p v = 3 → M.L u y = 3 → M.L y v = 3 → ¬ Red (M.L y p)

theorem blueOf (o : Outside M x d y) (e : M.L x p = d) (n : ¬ Red (M.L y p)) :
    Blue (M.L y p) := by
  have nz := mt (M.eq_zero_iff y p).mp (show y ≠ p from fun h ↦ o.2 (h.symm ▸ e))
  have l : M.L y p < 5 := M.lt y p
  unfold Blue Red at *
  omega

theorem tailOf (r : Red d) (k : Blue b) (o : Outside M x d y) (f : ConvexAt M x d y)
    (e : M.L x p = d) (h : Red (M.L y p))
    (g : M.L x q = d) (l : M.L q p = b) (n : ¬ Red (M.L y q)) : Tail M x d y b := by
  have side {j z} (s : Blue j) (m : M.L x z = d) (t : M.L z p = j)
      (a : ¬ Red (M.L y z)) : ∃ u, M.L x u = d ∧ M.L u p = j ∧ M.L u y = j := by
    have b' := blueOf o m a
    by_cases w : M.L y z = j
    · obtain ⟨u,i,yy⟩ := bracket M r (br s) o.1
      have uy := (flip M (br s) yy).trans (bd s)
      have uz := step M s uy w (comparable M r i m)
      exact ⟨u,i,step M s uz t (comparable M r i e),uy⟩
    have yz : M.L y z = 7 - j := by unfold Blue at *; omega
    exact ⟨z,m,t,(flip M (br s) yz).trans (bd s)⟩
  refine ⟨p,e,fun u m t ↦ by_contra fun a ↦ ?_⟩
  obtain ⟨v,i,vp,vy⟩ := side k g l n
  obtain ⟨w,j,wp,wy⟩ := side (br k) m (flip M k t) a
  rcases k with rfl|rfl
  · exact f v p w i e j vp (flip M (.inr rfl) wp) vy (flip M (.inr rfl) wy) h
  exact f w p v j e i wp (flip M (.inr rfl) vp) wy (flip M (.inr rfl) vy) h

theorem someTail (r : Red d) (o : Outside M x d y) (f : ConvexAt M x d y) :
    ∃ b, Blue b ∧ Tail M x d y b := by
  obtain ⟨p,e,t⟩ := redPath M r o.1 o.2
  have h := reverseRed M (show Red (M.L p y) from t.symm ▸ r)
  obtain ⟨q,g,w⟩ := bracket M r (.inl rfl) o.1
  have n : ¬ Red (M.L y q) := fun z ↦ rb z (.inl rfl) w
  have ne : q ≠ p := fun m ↦ n (m.symm ▸ h)
  have nz := mt (M.eq_zero_iff q p).mp ne
  have lt : M.L q p < 5 := M.lt q p
  have s := comparable M r g e
  have k : Blue (M.L q p) := by unfold Red Blue at *; omega
  exact ⟨_,k,tailOf r k o f e h g rfl n⟩

theorem common (r : Red d) (k : Blue b) (w : Tail M x d y b) (v : Tail M x d z b) :
    ∃ t, M.L x t = d ∧ Red (M.L y t) ∧ Red (M.L z t) := by
  classical
  obtain ⟨p,e,h⟩ := w
  obtain ⟨q,f,l⟩ := v
  obtain ⟨t,g,j⟩ := extreme M r k x {p,q}
  exact ⟨t,g,h _ g ((j p (by simp)).resolve_left (comparable M r e g)),
    l _ g ((j q (by simp)).resolve_left (comparable M r f g))⟩

/-- For x → c → y, a contact of c in the incoming neighbourhood
of x has the form c → t. It cannot be red to y. -/
theorem disjoint (r : Red d) (xc : M.L x c = 3 - d) (cy : M.L c y = 3 - d)
    (xt : M.L x p = d) (cp : Red (M.L c p)) : ¬ Red (M.L y p) := by
  have dp := (cyc (rr r) xc (show Red (M.L x p) from xt.symm ▸ r) cp).2
  exact comparable M (rr r) cy dp

theorem diff (r : Red d) (k : Blue b) (xc : M.L x c = 3 - d) (cy : M.L c y = 3 - d)
    (tc : Tail M x d c b) (ty : Tail M x d y b) : False := by
  obtain ⟨_,l,m,n⟩ := common r k tc ty
  exact disjoint r xc cy l m n

theorem oppositeOutside (r : Red d) (xc : M.L x c = 3 - d) : Outside M x d c := by
  refine ⟨?_,?_⟩
  · intro e
    rw [e,M.L_self] at xc
    unfold Red at *
    omega
  unfold Red at *
  omega

/-- Any two outgoing neighbours have a common incoming neighbour
of the root to which both are blue. -/
theorem sharedBlue (r : Red d) (xc : M.L x c = 3 - d) (xa : M.L x a = 3 - d)
    (ne : c ≠ a) : ∃ t, M.L x t = d ∧ ¬ Red (M.L c t) ∧ ¬ Red (M.L a t) := by
  have cx := (rev (rr r) xc).trans (rd r)
  have ax := (rev (rr r) xa).trans (rd r)
  obtain ⟨y,u,v,i,j⟩ := bypassSign M r cx ax ne
  -- c ← y ← a in the reversed direction, so choose y → t.
  obtain ⟨t,l,m⟩ := both r (rr r) u.symm v
  have ay := (rev r j)
  refine ⟨t,l,fun k ↦ ?_,fun k ↦ ?_⟩
  · have ct := (cyc (rr r) xc (show Red (M.L x t) from l.symm ▸ r) k).2
    exact sameRed M (show Red (M.L c t) from k) (ct.trans m.symm) (i.symm ▸ r)
  exact disjoint r xa ay l k (m.symm ▸ rr r)

/-- A fixed direction cannot supply a red tail to every point above x. -/
theorem notAll (x : X) (r : Red d) (k : Blue b)
    (all : ∀ y, M.L x y = 3 → Tail M x d y b) : False := by
  classical
  apply notBlockAbove M (.inl rfl) x
  refine limitBlock M (f := Filter.atTop) (ι := Finset X)
    (fun F ↦ (extreme M r k x F).choose) ?_
  intro y xy
  obtain ⟨p,e,g⟩ := all y xy
  exact (Filter.eventually_ge_atTop ({p} : Finset X)).mono fun F sub ↦ by
    obtain ⟨m,n⟩ := (extreme M r k x F).choose_spec
    exact g _ m ((n p (sub (Finset.mem_singleton_self _))).resolve_left (comparable M r e m))

theorem missing (r : Red d) (k : Blue b)
    (f : ∀ y, Outside M x d y → ConvexAt M x d y) :
    ∃ c, M.L x c = 3 - d ∧ ¬ Tail M x d c b := by
  by_contra! all
  apply notAll (M := M) x r (br k)
  intro y xy
  have o : Outside M x d y := by
    refine ⟨?_,fun eq ↦ rb r (.inl rfl) (eq.symm.trans xy)⟩
    intro h
    rw [h,M.L_self] at xy
    contradiction
  obtain ⟨c,g,h⟩ := redPath M (rr r) o.1 (fun e ↦ rb (rr r) (.inl rfl) (e.symm.trans xy))
  obtain ⟨i,l,t⟩ := someTail r o (f y o)
  have n : i ≠ b := fun e ↦ diff r k g h (all c g) (e ▸ t)
  exact (show i = 7 - b by unfold Blue at *; omega) ▸ t

theorem notConvex (x : X) (r : Red d)
    (f : ∀ y, Outside M x d y → ConvexAt M x d y) : False := by
  obtain ⟨c,xc,nc⟩ := missing r (.inl rfl) f
  obtain ⟨a,xa,na⟩ := missing r (.inr rfl) f
  have oc := oppositeOutside r xc
  have oa := oppositeOutside r xa
  have fc := f _ oc
  have fa := f _ oa
  obtain ⟨i,h,t⟩ := someTail r oc fc
  obtain ⟨j,l,u⟩ := someTail r oa fa
  have tc : Tail M x d c 4 := (show i = 4 from h.resolve_left fun e ↦ nc (e ▸ t)) ▸ t
  have ta : Tail M x d a 3 := (show j = 3 from l.resolve_right fun e ↦ na (e ▸ u)) ▸ u
  have ne : c ≠ a := fun e ↦ na (e ▸ tc)
  obtain ⟨p,cp,ap⟩ := both (rr r) (rr r) ne (comparable M (rr r) xc xa)
  by_cases xp : M.L x p = d
  · obtain ⟨q,xq,cq,aq⟩ := sharedBlue r xc xa ne
    have m : q ≠ p := fun e ↦ cq (e.symm ▸ (cp.symm ▸ rr r : Red (M.L c p)))
    have pos := mt (M.eq_zero_iff q p).mp m
    have lt : M.L q p < 5 := M.lt q p
    have s := comparable M r xq xp
    have k : Blue (M.L q p) := by unfold Red Blue at *; omega
    rcases k with k|k
    · exact nc (tailOf r (.inl rfl) oc fc xp (cp.symm ▸ rr r) xq k cq)
    exact na (tailOf r (.inr rfl) oa fa xp (ap.symm ▸ rr r) xq k aq)
  have op : Outside M x d p := by
    refine ⟨?_,xp⟩
    intro e
    rw [← e] at cp
    have := rev (rr r) cp
    have := rd r
    unfold Red at *
    omega
  obtain ⟨b,g,w⟩ := someTail r op (f p op)
  rcases g with rfl|rfl
  · exact diff r (.inl rfl) xa ap ta w
  exact diff r (.inr rfl) xc cp tc w

end IntervalContacts

open IntervalContacts
variable {X : Type*} (M : code.Rep X) {d : ℕ}

/-- In each signed neighbourhood of every root, some increasing
triple has an outside point strictly between its endpoints and red
to its middle point. -/
theorem intervalEdge (x : X) (r : Red d) :
    ∃ u p v y, M.L x u = d ∧ M.L x p = d ∧ M.L x v = d ∧
      M.L u p = 3 ∧ M.L p v = 3 ∧ M.L u v = 3 ∧ M.L u y = 3 ∧ M.L y v = 3 ∧
      Red (M.L y p) := by
  have n : ¬ ∀ y, Outside M x d y → ConvexAt M x d y := notConvex x r
  unfold ConvexAt at n
  push Not at n
  obtain ⟨y,_,u,p,v,a,c,e,f,g,h,i,j⟩ := n
  exact ⟨u,p,v,y,a,c,e,f,g,step M (.inl rfl) f g (comparable M r a e),h,i,j⟩

end RACatalog.S0N2.RA79
