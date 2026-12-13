/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IntervalEdge
public import Solution.Theory.RA79.Nesting

/-!
# Opposite signed neighbourhoods give a gap or a half-graph

Within one signed neighbourhood, the sets of blue contacts of points
from the other side intersect pairwise. If they are convex, they have
the finite intersection property. Each fresh common contact has a red
neighbour on the other side. Thinning the resulting sequence of red
pairs forces the entire upper triangle of the table to be red.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x p q t y : X} {b d : ℕ}

private theorem between (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (f : ConvexAt M x d y) (i : M.L x p = d) (j : M.L x q = d) (l : M.L x t = d)
    (pq : M.L p q = b) (qt : M.L q t = b) (u : ¬ Red (M.L y p))
    (v : ¬ Red (M.L y t)) : ¬ Red (M.L y q) := by
  intro h
  have eq := forcedAt f r k a j h ⟨t,l,qt,v⟩ i u
  rw [flip M k pq] at eq
  unfold Blue at k
  omega

/-- Helly's property for the blue contacts across the two orders. -/
theorem helly (r : Red d) (f : ∀ y, M.L x y = 3 - d → ConvexAt M x d y)
    (F : Finset X) (m : ∀ y ∈ F, M.L x y = 3 - d) :
    ∃ p, M.L x p = d ∧ ∀ y ∈ F, ¬ Red (M.L y p) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨p,i,_⟩ := extreme M r (.inl rfl) x ∅
    exact ⟨p,i,by simp⟩
  | @insert y F out ih =>
    simp only [Finset.forall_mem_insert] at m ⊢
    obtain ⟨p,i,u⟩ := ih m.2
    by_cases h : Red (M.L y p)
    · obtain ⟨b,k,s⟩ := chooseSide r m.1 i h
      have side {q} (j : M.L x q = d) (n : ¬ Red (M.L y q)) :=
        forcedAt (f y m.1) r k m.1 i h s j n
      -- Among pairwise intersections with y keep the point nearest to p.
      have get (G : Finset X) (sub : G ⊆ F) :
          ∃ t, M.L x t = d ∧ ¬ Red (M.L y t) ∧ ∀ z ∈ G, ¬ Red (M.L z t) := by
        induction G using Finset.induction_on with
        | empty =>
          obtain ⟨t,l,_,v⟩ := s
          exact ⟨t,l,v,by simp⟩
        | @insert z G _ prev =>
          have zg := sub (Finset.mem_insert_self z G)
          have z' := m.2 z zg
          have gs : G ⊆ F := fun _ e ↦ sub (Finset.mem_insert_of_mem e)
          obtain ⟨q,j,n,w⟩ := sharedBlue r m.1 z' (fun e ↦ out (e.symm ▸ zg))
          obtain ⟨t,l,v,a⟩ := prev gs
          by_cases red : Red (M.L z t)
          · have ne : q ≠ t := fun e ↦ w (e.symm ▸ red)
            have nz := mt (M.eq_zero_iff q t).mp ne
            have lt : M.L q t < 5 := M.lt q t
            have nr := comparable M r j l
            have qt : M.L q t = b := by
              by_contra no
              have tq := (flip M (br k) (show M.L q t = 7 - b by
                unfold Blue Red at *; omega)).trans (bd k)
              exact between r k z' (f z z') i l j (side l v) tq (u z zg) w red
            refine ⟨q,j,n,?_⟩
            rw [Finset.forall_mem_insert]
            refine ⟨w,fun o og ↦ ?_⟩
            have e := m.2 o (gs og)
            exact between r k e (f o e) i j l (side j n) qt (u o (gs og)) (a o og)
          exact ⟨t,l,v,by rw [Finset.forall_mem_insert]; exact ⟨red,a⟩⟩
      exact get F le_rfl
    exact ⟨p,i,h,u⟩

/-- Without a gap in the indicated order, a half-graph occurs across
the two orders, every red entry completed by the given root. -/
theorem half (r : Red d) (f : ∀ y, M.L x y = 3 - d → ConvexAt M x d y) :
    ∃ p q b, HalfGraph M p q d b ∧ ∀ i, M.L x (p i) = d ∧ M.L x (q i) = 3 - d := by
  classical
  let good (u : X × X) :=
    M.L x u.1 = d ∧ M.L x u.2 = 3 - d ∧ M.L u.1 u.2 = d
  let rel (u v : X × X) := ¬ Red (M.L u.2 v.1)
  have more (F : Finset (X × X)) (a : ∀ u ∈ F, good u) :
      ∃ v, good v ∧ ∀ u ∈ F, rel u v := by
    obtain ⟨p,i,n⟩ := helly r f (F.image Prod.snd) (by
      intro y m
      obtain ⟨u,g,rfl⟩ := Finset.mem_image.mp m
      exact (a u g).2.1)
    have e := i.trans (rd r).symm
    obtain ⟨q,j,l⟩ := redPath M (rr r) (oppositeOutside (rr r) e).1
      (oppositeOutside (rr r) e).2
    exact ⟨(p,q),⟨i,j,(rev (rr r) l).trans (rd r)⟩,
      fun u g ↦ n _ (Finset.mem_image_of_mem _ g)⟩
  obtain ⟨u,h,t⟩ := exists_seq_of_forall_finset_exists good rel more
  let c (v w : X) : Fin 5 := ⟨M.L v w,M.lt _ _⟩
  obtain ⟨g,⟨l,a,b⟩,inc,eq⟩ := thin fun i j ↦
    (c (u i).1 (u j).1,c (u i).2 (u j).2,c (u j).1 (u i).2)
  let p (i) := (u (g i)).1
  let q (i) := (u (g i)).2
  have diag (i) : M.L x (p i) = d ∧ M.L x (q i) = 3 - d ∧ M.L (p i) (q i) = d :=
    h (g i)
  have pp (i j) (lt : i < j) : M.L (p i) (p j) = l.val :=
    congrArg (fun e ↦ e.1.val) (eq i j lt)
  have qq (i j) (lt : i < j) : M.L (q i) (q j) = a.val :=
    congrArg (fun e ↦ e.2.1.val) (eq i j lt)
  have back (i j) (lt : j < i) : M.L (p i) (q j) = b.val :=
    congrArg (fun e ↦ e.2.2.val) (eq j i lt)
  have nr (i j) (lt : i < j) : ¬ Red (M.L (q i) (p j)) := t _ _ (inc lt)
  have k : Blue l.val := by
    rw [← pp 0 1 (by decide)]
    have ne : p 0 ≠ p 1 := fun e ↦ nr 0 1 (by decide)
      (reverseRed M (by rw [← e,(diag 0).2.2]; exact r))
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have lim : M.L (p 0) (p 1) < 5 := M.lt _ _
    have z := comparable M r (diag 0).1 (diag 1).1
    unfold Red Blue at *
    omega
  have k' : Blue a.val := by
    rw [← qq 0 1 (by decide)]
    have ne : q 0 ≠ q 1 := fun e ↦ nr 0 1 (by decide)
      (reverseRed M (by rw [e,(diag 1).2.2]; exact r))
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have lim : M.L (q 0) (q 1) < 5 := M.lt _ _
    have z := comparable M (rr r) (diag 0).2.1 (diag 1).2.1
    unfold Red Blue at *
    omega
  have kb : Blue b.val := by
    rw [← back 1 0 (by decide)]
    exact blueOf (oppositeOutside (rr r) ((diag 1).1.trans (rd r).symm))
      (diag 0).2.1 (fun e ↦ nr 0 1 (by decide) (reverseRed M e))
  refine ⟨p,q,b.val,⟨⟨_,k,pp⟩,⟨_,k',qq⟩,r,kb,?_,back⟩,
    fun i ↦ ⟨(diag i).1,(diag i).2.1⟩⟩
  intro i j le
  rcases le.eq_or_lt with e|lt
  · exact e ▸ (diag i).2.2
  have red : Red (M.L (q j) (p i)) := by
    by_contra n
    have m := (diag j).2.1
    have z := forcedAt (f _ m) r k m (diag j).1
      (reverseRed M (by rw [(diag j).2.2]; exact r))
      ⟨_,(diag (j+1)).1,pp j (j+1) (by omega),nr _ _ (by omega : j < j+1)⟩
      (diag i).1 n
    rw [flip M k (pp _ _ lt)] at z
    unfold Blue at k
    omega
  exact (cyc r (diag i).1 (by rw [(diag j).2.1]; exact rr r) (reverseRed M red)).2

end IntervalEdge

open Cslib.RelationAlgebra

/-- Either the two signed neighbourhoods of the specified root contain
a half-graph with this red sign, or the specified order contains a gap
witnessed by a point of the opposite order. -/
theorem catalogGapOrHalf {X : Type*} {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (x : X) {d : ℕ} (r : Red d) :
    let R := sound.repOfNetwork sat
    (∃ p q b, HalfGraph R p q d b ∧ ∀ i, R.L x (p i) = d ∧ R.L x (q i) = 3 - d) ∨
    ∃ y u p v, R.L x y = 3 - d ∧ R.L x u = d ∧ R.L x p = d ∧ R.L x v = d ∧
      R.L u p = 3 ∧ R.L p v = 3 ∧ R.L u v = 3 ∧ R.L u y = 3 ∧ R.L y v = 3 ∧
      R.L p y = d := by
  intro R
  by_cases f : ∀ y, R.L x y = 3 - d → ConvexAt R x d y
  · exact .inl (IntervalEdge.half r f)
  unfold ConvexAt at f
  push Not at f
  obtain ⟨y,a,u,p,v,i,j,l,m,n,o,s,h⟩ := f
  exact .inr ⟨y,u,p,v,a,i,j,l,m,n,step R (.inl rfl) m n (comparable R r i l),o,s,
    (cyc r j (a.symm ▸ rr r) (reverseRed R h)).2⟩

end RACatalog.S0N2.RA79
