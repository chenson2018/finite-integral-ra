/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.GapOrHalf

/-!
# Aligned half-graphs at a root with convex blue contacts

Three opposite neighbours cover a tail of one signed neighbourhood
by their blue successors. At a flat root this allows
a half-graph with its rows bounded and its columns arbitrarily high
in the same blue direction. Reverse midpoints then meet both chains
in red and, after the first diagonal, are blue to the common root.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x p q t : X} {d b : ℕ}

/-- Three opposite neighbours suffice to provide a blue predecessor
for every sufficiently high point, in either chosen direction. -/
theorem threeContacts (M : code.Rep X) (x : X) (r : Red d) (k : Blue b) :
    ∃ a c e t, M.L x a = 3 - d ∧ M.L x c = 3 - d ∧ M.L x e = 3 - d ∧ M.L x t = d ∧
      ∀ p, M.L x p = d → M.L t p = b →
        M.L a p = b ∨ M.L c p = b ∨ M.L e p = b := by
  classical
  have path := notBlockAbove M k x
  unfold Block at path
  push Not at path
  obtain ⟨v,xv,get⟩ := path
  obtain ⟨u,xu,vu⟩ := get 1 (.inl rfl)
  obtain ⟨w,xw,vw⟩ := get 2 (.inr rfl)
  have pick {y} (xy : M.L x y = b) : ∃ a, M.L x a = 3 - d ∧ M.L y a = d := by
    have ne : x ≠ y := by
      intro h
      rw [h,M.L_self] at xy
      unfold Blue at k
      omega
    exact both (rr r) r ne (fun h ↦ rb h k xy)
  obtain ⟨a,xa,ua⟩ := pick xu
  obtain ⟨c,xc,vc⟩ := pick xv
  obtain ⟨e,xe,we⟩ := pick xw
  let F : Finset X := {a,c,e,u,v,w}
  have aux (y : X) : ∃ z, x ≠ y → M.L x z = d ∧ M.L y z = b := by
    by_cases h : x = y
    · exact ⟨x,fun n ↦ (n h).elim⟩
    obtain ⟨z,i,j⟩ := bracket M r k h
    exact ⟨z,fun _ ↦ ⟨i,j⟩⟩
  choose z l using aux
  obtain ⟨t,xt,hi⟩ := extreme M r k x (F.image z)
  refine ⟨a,c,e,t,xa,xc,xe,xt,fun p xp tp ↦ ?_⟩
  have top : Extreme M F b p := by
    intro y m
    by_cases h : x = y
    · subst y
      exact .inl (xp.symm ▸ r)
    obtain ⟨xz,yz⟩ := l y h
    have zt := (hi _ (Finset.mem_image_of_mem _ m)).resolve_left (comparable M r xz xt)
    exact or_iff_not_imp_left.mpr (step M k yz (step M k zt tp (comparable M r xz xp)))
  obtain ⟨s,ps,sx⟩ := middle M k (reverseRed M (show Red (M.L x p) from xp.symm ▸ r))
  have hit {i y} (mi : i ∈ F) (my : y ∈ F) (xi : M.L x i = 3 - d)
      (xy : M.L x y = b) (yi : M.L y i = d) (no : M.L i p ≠ b) : Red (M.L y s) := by
    have ip := (top i mi).resolve_right no
    have pi := (cyc r xp (xi.symm ▸ rr r) (reverseRed M ip)).2
    have yp := (top y my).resolve_left (sameRed M (yi.symm ▸ r) (yi.trans pi.symm))
    exact diagonal M k yp ps sx xy
  by_contra! n
  have us := hit (by simp [F]) (by simp [F]) xa xu ua n.1
  have vs := hit (by simp [F]) (by simp [F]) xc xv vc n.2.1
  have ws := hit (by simp [F]) (by simp [F]) xe xw we n.2.2
  obtain ⟨j,h,m⟩ := neighbourhood M s v vs
  rcases h with rfl|rfl
  · exact m u us vu
  exact m w ws vw

/-- Even without convexity, a fixed opposite neighbour has blue contacts
arbitrarily far out in the chosen direction. -/
theorem escapeTail (M : code.Rep X) (x : X) (r : Red d) (k : Blue b) :
    ∃ q, M.L x q = 3 - d ∧ ¬ Tail M x d q b := by
  classical
  obtain ⟨a,c,e,t,xa,xc,xe,xt,hit⟩ := threeContacts M x r k
  by_contra! all
  obtain ⟨u,xu,ua⟩ := all a xa
  obtain ⟨v,xv,vc⟩ := all c xc
  obtain ⟨w,xw,we⟩ := all e xe
  obtain ⟨p,xp,hi⟩ := extreme M r k x {t,u,v,w}
  have top {y} (xy : M.L x y = d) (m : y ∈ ({t,u,v,w} : Finset X)) :=
    (hi y m).resolve_left (comparable M r xy xp)
  rcases hit p xp (top xt (by simp)) with h|h|h
  · exact rb (ua p xp (top xu (by simp))) k h
  · exact rb (vc p xp (top xv (by simp))) k h
  exact rb (we p xp (top xw (by simp))) k h

private theorem frequentTail (r : Red d) (f : Flat M x) :
    ∃ b, Blue b ∧ ∀ F : Finset X, (∀ q ∈ F, M.L x q = 3 - d) →
      ∃ p, M.L x p = d ∧ Tail M x (3 - d) p b ∧ ∀ q ∈ F, ¬ Red (M.L q p) := by
  classical
  by_contra! n
  obtain ⟨F,h,u⟩ := n 3 (.inl rfl)
  obtain ⟨G,l,v⟩ := n 4 (.inr rfl)
  obtain ⟨p,i,m⟩ := helly r (fun _ a ↦ f r a) (F ∪ G)
    (fun y a ↦ (Finset.mem_union.mp a).elim (h y) (l y))
  have j := i.trans (rd r).symm
  obtain ⟨b,k,t⟩ := someTail (rr r) (oppositeOutside (rr r) j) (f (rr r) j)
  rcases k with rfl | rfl
  · obtain ⟨q,a,z⟩ := u p i t
    exact m q (Finset.mem_union_left _ a) z
  obtain ⟨q,a,z⟩ := v p i t
  exact m q (Finset.mem_union_right _ a) z

private theorem beyond (r : Red d) (k : Blue b) (f : Flat M x)
    (i : M.L x p = d) (a : Tail M x (3 - d) p b)
    (j : M.L x t = d) (n : ¬ Tail M x (3 - d) t b) (F : Finset X) :
    ∃ q, M.L x q = 3 - d ∧ M.L p q = d ∧ M.L p t = b ∧ M.L t q = b ∧
      Extreme M F b q := by
  classical
  obtain ⟨s,xs,red⟩ := a
  obtain ⟨u,xu,pu⟩ := bracket M (rr r) k (oppositeOutside (rr r) (i.trans (rd r).symm)).1
  have pick (y : X) : ∃ z, x ≠ y → M.L x z = 3 - d ∧ M.L y z = b := by
    by_cases e : x = y
    · exact ⟨x,fun h ↦ (h e).elim⟩
    obtain ⟨z,g,h⟩ := bracket M (rr r) k e
    exact ⟨z,fun _ ↦ ⟨g,h⟩⟩
  choose z hz using pick
  obtain ⟨v,xv,hi⟩ := extreme M (rr r) k x (insert u (insert s ((insert t F).image z)))
  unfold Tail at n
  push Not at n
  obtain ⟨q,xq,vq,no⟩ := n v xv
  have next {w} (xw : M.L x w = 3 - d) (m : w ∈ insert u (insert s ((insert t F).image z))) :
      M.L w q = b :=
    step M k ((hi w m).resolve_left (comparable M (rr r) xw xv)) vq
      (comparable M (rr r) xw xq)
  have top : Extreme M (insert t F) b q := by
    intro y m
    by_cases e : x = y
    · subst y
      exact .inl (xq.symm ▸ rr r)
    obtain ⟨xz,yz⟩ := hz y e
    exact or_iff_not_imp_left.mpr (step M k yz (next xz
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)))))
  have tq := (top t (by simp)).resolve_left no
  have pq := red q xq (next xs (by simp))
  have side := across f (rr r) (br k) (i.trans (rd r).symm) xq pq
    ⟨u,xu,flip M k (next xu (by simp)),fun e ↦ rb e k pu⟩
  rw [rd r,bd k] at side
  exact ⟨q,xq,(cyc r i (xq.symm ▸ rr r) pq).2,
    forced f r k xq i (reverseRed M pq) side j (fun e ↦ no (reverseRed M e)),tq,
    fun y m ↦ top _ (Finset.mem_insert_of_mem m)⟩

/-- The common upper bound separates the two chains in the blue order. -/
structure AlignedHalf (M : code.Rep X) (x t : X) (d b : ℕ) (p q : ℕ → X) : Prop where
  graph : HalfGraph M p q d b
  root : ∀ i, M.L x (p i) = d ∧ M.L x (q i) = 3 - d
  rows : ∀ i j, i < j → M.L (p i) (p j) = b
  cols : ∀ i j, i < j → M.L (q i) (q j) = b
  bound : M.L x t = d
  between : ∀ i, M.L (p i) t = b ∧ M.L t (q i) = b

/-- Both chains follow the lower triangular blue label. The same bound
works no matter how far out the columns are required to lie. -/
theorem alignedHalf (r : Red d) (f : Flat M x) :
    ∃ b t, ∀ E : Finset X, ∃ p q, AlignedHalf M x t d b p q ∧
      ∀ i, Extreme M E b (q i) := by
  classical
  obtain ⟨b,k,get⟩ := frequentTail r f
  obtain ⟨t,j,n⟩ := escapeTail M x (rr r) k
  rw [rd r] at j
  refine ⟨b,t,fun E ↦ ?_⟩
  let good (u : X × X) := M.L x u.1 = d ∧ M.L x u.2 = 3 - d ∧
    M.L u.1 u.2 = d ∧ M.L u.1 t = b ∧ M.L t u.2 = b ∧ Extreme M E b u.2
  let rel (u v : X × X) := M.L u.1 v.1 = b ∧ M.L u.2 v.2 = b ∧
    M.L u.1 v.2 = d ∧ M.L v.1 u.2 = b
  have more (S : Finset (X × X)) (old : ∀ u ∈ S, good u) :
      ∃ v, good v ∧ ∀ u ∈ S, rel u v := by
    obtain ⟨p,i,a,m⟩ := get (S.image Prod.snd) (by
      intro y e
      obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp e
      exact (old u h).2.1)
    obtain ⟨q,xq,pq,pt,tq,top⟩ := beyond r k f i a j n (E ∪ S.image Prod.snd)
    refine ⟨(p,q),⟨i,xq,pq,pt,tq,fun _ h ↦ top _ (Finset.mem_union_left _ h)⟩,?_⟩
    intro u h
    obtain ⟨xl,xy,ly,lt,ty,_⟩ := old u h
    have e := Finset.mem_image_of_mem Prod.snd h
    have yq := (top _ (Finset.mem_union_right _ e)).resolve_left (comparable M (rr r) xy xq)
    have yp := m _ e
    have yl := reverseRed M (show Red (M.L u.1 u.2) from ly.symm ▸ r)
    have side : Side M x u.2 u.1 d b :=
      ⟨t,j,lt,fun z ↦ rb (reverseRed M z) k ty⟩
    have lq : Red (M.L u.1 q) := by
      by_contra no
      have eq := forced f (rr r) (br k) (xl.trans (rd r).symm) xy
        (reverseRed M yl) (across f r k xy xl yl side) xq no
      unfold Blue at k
      omega
    exact ⟨forced f r k xy xl yl side i yp,yq,(cyc r xl (xq.symm ▸ rr r) lq).2,
      step M k pt ty (fun z ↦ yp (reverseRed M z))⟩
  obtain ⟨w,g,s⟩ := exists_seq_of_forall_finset_exists good rel more
  let p (i) := (w i).1
  let q (i) := (w i).2
  have rows (i j) (h : i < j) : M.L (p i) (p j) = b := (s i j h).1
  have cols (i j) (h : i < j) : M.L (q i) (q j) = b := (s i j h).2.1
  have table : HalfGraph M p q d b := by
    refine ⟨⟨b,k,rows⟩,⟨b,k,cols⟩,r,k,?_,fun i j h ↦ (s j i h).2.2.2⟩
    intro i j h
    rcases h.eq_or_lt with e|l
    · subst j
      exact (g i).2.2.1
    exact (s i j l).2.2.1
  exact ⟨p,q,⟨table,fun i ↦ ⟨(g i).1,(g i).2.1⟩,rows,cols,j,
    fun i ↦ ⟨(g i).2.2.2.1,(g i).2.2.2.2.1⟩⟩,fun i ↦ (g i).2.2.2.2.2⟩

namespace AlignedHalf

variable {p q : ℕ → X} (h : AlignedHalf M x t d b p q)
include h

/-- Each pair of diagonal midpoints forces both red crossings, in
either order of the midpoints and even if they are red to each other. -/
theorem crossings {i j : ℕ} (lt : i < j) {u v : X}
    (yu : M.L (q i) u = b) (up : M.L u (p i) = b)
    (yv : M.L (q j) v = b) (vp : M.L v (p j) = b) :
    Red (M.L u (p j)) ∧ Red (M.L (q i) v) :=
  ⟨diagonal M h.graph.blue up (h.rows _ _ lt) (h.graph.late _ _ lt) yu,
    diagonal M h.graph.blue (h.cols _ _ lt) yv vp (h.graph.late _ _ lt)⟩

/-- The bound is red to all the reverse midpoints. Every such midpoint
after the first diagonal lies outside both signed neighbourhoods. -/
theorem midpoint {i : ℕ} {w : X} (hi : 0 < i)
    (yw : M.L (q i) w = b) (wp : M.L w (p i) = b) :
    Red (M.L w t) ∧ Blue (M.L x w) := by
  have k := h.graph.blue
  have r := h.graph.red
  have wt := diagonal M k wp (h.between i).1 (h.between i).2 yw
  have qw := diagonal M k (h.cols _ _ hi) yw wp (h.graph.late _ _ hi)
  have a : M.L x w ≠ d := fun e ↦ comparable M r e h.bound wt
  have c : M.L x w ≠ 3 - d := fun e ↦ comparable M (rr r) (h.root 0).2 e qw
  have n : M.L x w ≠ 0 := by
    intro e
    rw [← (M.eq_zero_iff _ _).mp e,(h.root i).1] at wp
    exact rb r k wp
  have l : M.L x w < 5 := M.lt _ _
  exact ⟨wt,by unfold Red Blue at *; omega⟩

end AlignedHalf
end IntervalEdge

open Cslib.RelationAlgebra IntervalEdge

variable {X : Type*} {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (x : X) {d b : ℕ} (r : Red d)
include r

/-- A tail in either signed order has blue predecessors among at most
three points of the opposite order. -/
theorem catalogThreeContacts (k : Blue b) :
    let R := sound.repOfNetwork sat
    ∃ a c e t, R.L x a = 3 - d ∧ R.L x c = 3 - d ∧ R.L x e = 3 - d ∧ R.L x t = d ∧
      ∀ p, R.L x p = d → R.L t p = b →
        R.L a p = b ∨ R.L c p = b ∨ R.L e p = b :=
  threeContacts _ x r k

/-- At the given root there is an aligned half-graph of the specified
sign with arbitrarily high columns, or there is a gap in one order. -/
theorem catalogGapOrAlignedHalf :
    let R := sound.repOfNetwork sat
    (∃ b t, ∀ E : Finset X, ∃ p q, AlignedHalf R x t d b p q ∧
      ∀ i, Extreme R E b (q i)) ∨
    ∃ y u p v a, Red a ∧ R.L x y = 3 - a ∧ R.L x u = a ∧ R.L x p = a ∧ R.L x v = a ∧
      R.L u p = 3 ∧ R.L p v = 3 ∧ R.L u v = 3 ∧ R.L u y = 3 ∧ R.L y v = 3 ∧
      R.L p y = a := by
  intro R
  by_cases f : Flat R x
  · exact .inl (alignedHalf r f)
  unfold Flat ConvexAt at f
  push Not at f
  obtain ⟨y,a,s,l,u,p,v,i,j,g,m,n,o,w,h⟩ := f
  exact .inr ⟨y,u,p,v,a,s,l,i,j,g,m,n,step R (.inl rfl) m n (comparable R s i g),o,w,
    (cyc s j (l.symm ▸ rr s) (reverseRed R h)).2⟩

end RACatalog.S0N2.RA79
