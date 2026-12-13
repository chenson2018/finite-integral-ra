/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Cones
public import Solution.Theory.RA79.Directions

/-!
# Sharing blue paths at a prescribed root in 79₈₃

Fix the root, a red sign and a blue direction. Take high points of that
sign at the root and return via a blue midpoint. The limiting red
neighbourhood of the midpoint cannot contain the signed neighbourhood
of the root. In fact at least two points escape, and the same arbitrarily
late midpoints work for both.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X} {x : X} {a b : ℕ}

/-- A collection of red neighbours of x with arbitrarily fresh simultaneous
blue paths to x. The midpoint can also be reached from an arbitrarily high
neighbour of the same sign. -/
structure SharedPaths (M : code.Rep X) (x : X) (a b : ℕ) (P : Set X) : Prop where
  sign : ∀ p ∈ P, M.L x p = a
  sample : ∀ F : Finset X, ∃ h w, M.L x h = a ∧ Extreme M F b h ∧
    M.L h w = b ∧ M.L w x = b ∧ w ∉ F ∧ ∀ p ∈ F, p ∈ P → M.L p w = b

namespace SharedPaths

/-- If a red neighbour in the given direction escapes the limiting
neighbourhood, its whole forward blue interval lies in that neighbourhood. -/
private theorem data (M : code.Rep X) (x : X) (ra : Red a) (blue : b = 3 ∨ b = 4) :
    ∃ B : X → Prop, Block M B ∧ (∃ y, M.L x y = b ∧ B y) ∧
      (∀ p, M.L x p = a → ¬ B p → ∀ y, M.L x y = b → M.L y p = b → B y) ∧
      ∀ F : Finset X, ∃ h w, M.L x h = a ∧ Extreme M F b h ∧ M.L h w = b ∧
        M.L w x = b ∧ w ∉ F ∧ (∀ p ∈ F, Red (M.L p w) ↔ B p) ∧
        ∀ p ∈ F, M.L x p = a → ¬ B p → M.L p w = b := by
  classical
  obtain ⟨A,B,ba,bb,cov,s⟩ := twoAbove M blue x ra
  have start : ∃ y, M.L x y = b ∧ B y := by
    by_contra! no
    apply notBlockAbove M blue x
    have part (y) (xy : M.L x y = b) := (cov y xy).resolve_right (no y xy)
    intro y xy
    obtain ⟨d,rd,t⟩ := ba y (part y xy)
    exact ⟨d,rd,fun z xz ↦ t z (part z xz)⟩
  have get : ∀ F : Finset X, ∃ h w, M.L x h = a ∧ Extreme M F b h ∧ M.L h w = b ∧
        M.L w x = b ∧ w ∉ F ∧ (∀ p ∈ F, Red (M.L p w) ↔ B p) ∧
        ∀ p ∈ F, M.L x p = a → ¬ B p → M.L p w = b := by
    intro F
    obtain ⟨h,w,xh,hi,hw,wx,same⟩ := s F
    have out : w ∉ F := by
      intro m
      have z := hi w m
      rw [flip M blue hw] at z
      unfold Red at z
      omega
    have path (p) (m : p ∈ F) (xp : M.L x p = a) (np : ¬ B p) :=
      step M blue ((hi p m).resolve_left (comparable M ra xp xh)) hw
        (fun r ↦ np ((same p m).2.mp r))
    exact ⟨h,w,xh,hi,hw,wx,out,fun p m ↦ (same p m).2,path⟩
  refine ⟨B,bb,start,?_,get⟩
  intro p xp np y xy yp
  obtain ⟨h,w,_,_,_,wx,_,same,path⟩ := get {p,y}
  exact (same y (by simp)).mp (diagonal M blue yp (path p (by simp) xp np) wx xy)

/-- Each member p of the set has a forward midpoint that is red
to another member. In fact every forward midpoint works. -/
theorem existsSet (M : code.Rep X) (x : X) (ra : Red a) (blue : b = 3 ∨ b = 4) :
    ∃ P : Set X, SharedPaths M x a b P ∧ P.Nonempty ∧
      ∀ p ∈ P, ∀ y, M.L x y = b → M.L y p = b → ∃ q ∈ P, Red (M.L y q) := by
  obtain ⟨B,bb,⟨y,xy,by'⟩,ints,get⟩ := data M x ra blue
  let P := {p | M.L x p = a ∧ ¬ B p}
  obtain ⟨p,xp,np,_⟩ := outsideBlock M bb by' (by omega : M.L x y = 3 ∨ M.L x y = 4) ra
  refine ⟨P,⟨fun _ m ↦ m.1,?_⟩,⟨p,xp,np⟩,?_⟩
  · intro F
    obtain ⟨h,w,e,i,u,v,o,_,r⟩ := get F
    exact ⟨h,w,e,i,u,v,o,fun z m t ↦ r z m t.1 t.2⟩
  intro z m u xu uz
  obtain ⟨q,xq,nq,uq⟩ := outsideBlock M bb (ints z m.1 m.2 u xu uz)
    (by omega : M.L x u = 3 ∨ M.L x u = 4) ra
  exact ⟨q,⟨xq,nq⟩,uq⟩

theorem pair (M : code.Rep X) (x : X) (ra : Red a) (blue : b = 3 ∨ b = 4) :
    ∃ p q, p ≠ q ∧ M.L x p = a ∧ M.L x q = a ∧
      Set.Infinite {w | M.L p w = b ∧ M.L q w = b ∧ M.L w x = b} := by
  classical
  obtain ⟨P,r,⟨p,m⟩,e⟩ := existsSet M x ra blue
  have xp := r.sign p m
  obtain ⟨y,xy,yp⟩ := middle M blue (show Red (M.L x p) by rwa [xp])
  obtain ⟨q,n,yq⟩ := e p m y xy yp
  have ne : p ≠ q := by rintro rfl; unfold Red at yq; omega
  refine ⟨p,q,ne,xp,r.sign q n,fun fin ↦ ?_⟩
  obtain ⟨h,w,_,_,_,wx,out,t⟩ := r.sample (insert p (insert q fin.toFinset))
  exact out (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨t p (by simp) m,t q (by simp) n,wx⟩)))

/-- If the set of simultaneous starts is finite, use it as a test.
The new starting point must belong to the limiting block B, but the
new midpoint cannot belong to B. -/
private theorem rows (M : code.Rep X) (x : X) (ra : Red a) (blue : b = 3 ∨ b = 4)
    (no : ¬ ∃ P : Set X, P.Infinite ∧ SharedPaths M x a b P) (E : Finset X) :
    ∃ h w : ℕ → X,
      (∀ i, M.L x (h i) = a ∧ M.L (h i) (w i) = b ∧ M.L (w i) x = b ∧
        Extreme M E b (h i) ∧ w i ∉ E) ∧
      ∀ i j, i < j → M.L (h i) (h j) = b ∧ Red (M.L (h i) (w j)) ∧
        (Red (M.L (w i) (h j)) ∨ M.L (w i) (h j) = b) ∧
        (M.L (w i) (w j) = 3 ∨ M.L (w i) (w j) = 4) := by
  classical
  obtain ⟨B,bb,_,_,get⟩ := data M x ra blue
  let P := {p | M.L x p = a ∧ ¬ B p}
  have fin : P.Finite := by
    by_contra inf
    refine no ⟨P,inf,fun _ m ↦ m.1,fun F ↦ ?_⟩
    obtain ⟨h,w,e,i,u,v,o,_,r⟩ := get F
    exact ⟨h,w,e,i,u,v,o,fun z m t ↦ r z m t.1 t.2⟩
  let good (p : X × X) := M.L x p.1 = a ∧ M.L p.1 p.2 = b ∧ M.L p.2 x = b ∧
      Extreme M E b p.1 ∧ p.2 ∉ E ∧ B p.1 ∧ ¬ B p.2
  let rel (p q : X × X) := M.L p.1 q.1 = b ∧ Red (M.L p.1 q.2) ∧
      (Red (M.L p.2 q.1) ∨ M.L p.2 q.1 = b) ∧ (M.L p.2 q.2 = 3 ∨ M.L p.2 q.2 = 4)
  have next (S : Finset (X × X)) (s : ∀ p ∈ S, good p) :
      ∃ q, good q ∧ ∀ p ∈ S, rel p q := by
    let F := E ∪ fin.toFinset ∪ S.image Prod.fst ∪ S.image Prod.snd
    have sub : E ⊆ F := fun _ m ↦ by simp [F,m]
    have mem (p) (m : p ∈ P) : p ∈ F := by simp [F,m]
    obtain ⟨h,w,xh,hi,hw,wx,out,same,path⟩ := get F
    have bh : B h := by
      by_contra n
      have r := hi h (mem h ⟨xh,n⟩)
      rw [M.L_self] at r
      unfold Red at r
      omega
    have nw : ¬ B w := by
      intro bw
      obtain ⟨p,xp,np,wp⟩ := outsideBlock M bb bw
        (by rw [flip M blue wx]; omega : M.L x w = 3 ∨ M.L x w = 4) ra
      have pw := path p (mem _ ⟨xp,np⟩) xp np
      have := reverseRed M wp
      unfold Red at this
      omega
    refine ⟨(h,w),⟨xh,hw,wx,fun y m ↦ hi y (sub m),fun m ↦ out (sub m),bh,nw⟩,?_⟩
    intro p m
    have f : p.1 ∈ F := by simp [F,Finset.mem_image_of_mem Prod.fst m]
    have g : p.2 ∈ F := by simp [F,Finset.mem_image_of_mem Prod.snd m]
    obtain ⟨xp,_,_,_,_,bp,n⟩ := s p m
    refine ⟨(hi _ f).resolve_left (comparable M ra xp xh),(same _ f).mpr bp,hi _ g,?_⟩
    have nz : M.L p.2 w ≠ 0 := fun e ↦ out ((M.eq_zero_iff _ _).mp e ▸ g)
    have nr := mt (same _ g).mp n
    have lt : M.L p.2 w < 5 := M.lt _ _
    unfold Red at nr
    change M.L p.2 w = 3 ∨ M.L p.2 w = 4
    omega
  obtain ⟨p,g,r⟩ := exists_seq_of_forall_finset_exists good rel next
  exact ⟨fun i ↦ (p i).1,fun i ↦ (p i).2,fun i ↦
    ⟨(g i).1,(g i).2.1,(g i).2.2.1,(g i).2.2.2.1,(g i).2.2.2.2.1⟩,r⟩

/-- When sharing fails for every infinite set, there is an array of
returns whose entries strictly above the diagonal are red.
Below the diagonal, either all the entries are red as well or the
midpoints follow their starting points in the same blue order. -/
structure ArrayAt (M : code.Rep X) (x : X) (a b : ℕ) (E : Finset X)
    (h w : ℕ → X) (c d : ℕ) : Prop where
  row : ∀ i, M.L x (h i) = a ∧ M.L (h i) (w i) = b ∧ M.L (w i) x = b ∧
    Extreme M E b (h i) ∧ w i ∉ E
  starts : ∀ i j, i < j → M.L (h i) (h j) = b
  mids : BlueChain M w
  red : Red c
  upper : ∀ i j, i < j → M.L (h i) (w j) = c
  lower : ∀ i j, i < j → M.L (w i) (h j) = d
  shape : Red d ∨ (d = b ∧ ∀ i j, i < j → M.L (w i) (w j) = b)

theorem alternative (M : code.Rep X) (x : X) (ra : Red a) (blue : b = 3 ∨ b = 4) :
    (∃ P : Set X, P.Infinite ∧ SharedPaths M x a b P) ∨
    ∀ E, ∃ h w c d, ArrayAt M x a b E h w c d := by
  apply or_iff_not_imp_left.mpr
  intro no E
  obtain ⟨h,w,row,rel⟩ := rows M x ra blue no E
  let f (p q : X) : Fin 5 := ⟨M.L p q,M.lt p q⟩
  obtain ⟨g,⟨c,d,t⟩,inc,lab⟩ := thin fun i j ↦
    (f (h i) (w j),f (w i) (h j),f (w i) (w j))
  have up (i j) (ij : i < j) : M.L (h (g i)) (w (g j)) = c.val :=
    congrArg (fun v ↦ v.1.val) (lab i j ij)
  have down (i j) (ij : i < j) : M.L (w (g i)) (h (g j)) = d.val :=
    congrArg (fun v ↦ v.2.1.val) (lab i j ij)
  have chain (i j) (ij : i < j) : M.L (w (g i)) (w (g j)) = t.val :=
    congrArg (fun v ↦ v.2.2.val) (lab i j ij)
  obtain ⟨_,rc,rd,bt⟩ := rel _ _ (inc (show 0 < (1 : ℕ) by decide))
  rw [up _ _ (by decide)] at rc
  rw [down _ _ (by decide)] at rd
  rw [chain _ _ (by decide)] at bt
  refine .intro (h ∘ g) ⟨w ∘ g,c.val,d.val,fun i ↦ row (g i),
    fun _ _ ij ↦ (rel _ _ (inc ij)).1,⟨t.val,bt,chain⟩,rc,up,down,?_⟩
  refine rd.imp_right fun e ↦ ⟨e,?_⟩
  intro i j ij
  have nr : ¬ Red (M.L (w (g i)) (w (g j))) := by rw [chain i j ij]; unfold Red; omega
  exact step M blue ((down i j ij).trans e) (row (g j)).2.1 nr

end SharedPaths

theorem catalogSharedPaths {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (x : X) {a b : ℕ} (ra : Red a) (blue : b = 3 ∨ b = 4) :
    let R := sound.repOfNetwork sat
    ∃ p q, p ≠ q ∧ R.L x p = a ∧ R.L x q = a ∧
      Set.Infinite {w | R.L p w = b ∧ R.L q w = b ∧ R.L w x = b} :=
  SharedPaths.pair (sound.repOfNetwork sat) x ra blue

end RACatalog.S0N2.RA79
