/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Nesting

/-!
# Infinite matchings with simultaneous pages in 79₈₃

Repeatedly realize the limiting column of a frame at x in L. Choose h in H
red to x, and take h < v < x. Then v lies in the wall. Each later x is
blue below the old h and red to the old v.

In the absence of a red half-graph, Ramsey thinning makes these two relations
hold in both index orders. If h and v saw only blue across indices, two rows
would give a blue square whose diagonals are blue. Instead, each v completes
every matching edge except the one at its own index.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

/-- In an infinite array, red cannot occur on exactly one of the two
strict triangular regions if infinite half-graphs are absent. -/
theorem halfGraphSymmetry (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    {x y : ℕ → X} (bx : BlueChain M x) (by' : BlueChain M y)
    {a b : Fin 5} (na : 0 < a.val) (nb : 0 < b.val)
    (xy : ∀ i j, i < j → M.L (x i) (y j) = a.val)
    (yx : ∀ i j, i < j → M.L (y i) (x j) = b.val) :
    Red a.val ↔ Red b.val := by
  have sub {p : ℕ → X} (bp : BlueChain M p) (g : ℕ → ℕ) (inc : StrictMono g) :
      BlueChain M (fun i ↦ p (g i)) := by
    obtain ⟨d,bd,h⟩ := bp
    exact ⟨_,bd,fun i j lt ↦ h _ _ (inc lt)⟩
  have one {u v : ℕ → X} (bu : BlueChain M u) (bv : BlueChain M v)
      {c d : Fin 5} (nd : 0 < d.val)
      (uv : ∀ i j, i < j → M.L (u i) (v j) = c.val)
      (vu : ∀ i j, i < j → M.L (v i) (u j) = d.val)
      (r : Red c.val) : Red d.val := by
    by_contra n
    have blue : d.val = 3 ∨ d.val = 4 := by unfold Red at n; omega
    apply none (fun i ↦ u (2*i)) (fun i ↦ v (2*i+1)) c.val (7-d.val)
    exact ⟨sub bu (fun i ↦ 2*i) (by intro i j lt; change 2*i < 2*j; omega),
      sub bv (fun i ↦ 2*i+1) (by intro i j lt; change 2*i+1 < 2*j+1; omega),r,by omega,
      fun i j le ↦ uv _ _ (by omega),fun i j lt ↦
        flip M blue (vu (2*j+1) (2*i) (by omega))⟩
  exact ⟨one bx by' nb xy yx,one by' bx na yx xy⟩

private theorem cycle {x y z : X} (r : Red (M.L x y)) (s : Red (M.L x z))
    (t : Red (M.L y z)) : M.L y z = M.L x y ∧ M.L z x = M.L x y := by
  rcases r with e | e
  · rw [e]
    exact redTriangle M e s t
  · have f : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,e]; rfl
    obtain ⟨xz,zy⟩ := redTriangle M f t s
    rw [M.L_conv sound.lawful z y,M.L_conv sound.lawful x z,zy,xz,e]
    exact ⟨rfl,rfl⟩

namespace Frame

variable (P : Frame M)

/-- The middle point lies in the wall by the cut condition. -/
structure Across (x h v : X) : Prop where
  left : P.L x
  right : P.H h
  wall : P.W v
  red : Red (M.L x h)
  up : M.L h v = P.b
  down : M.L v x = P.b

theorem across (x : X) (lx : P.L x) : ∃ h v, P.Across x h v := by
  obtain ⟨a,ra,miss⟩ := P.low x lx
  have ex : ∃ h, M.L x h = a ∧ ¬ P.W h := by
    by_contra! n
    exact P.forward.noWall x ⟨a,ra,n⟩
  obtain ⟨h,xh,nw⟩ := ex
  have hh := ((P.cover h).resolve_left (fun l ↦ miss h l xh)).resolve_right nw
  have r : Red (M.L x h) := xh.symm ▸ ra
  obtain ⟨v,hv,vx⟩ := middle M P.blue (reverseRed M r)
  have wv := ((P.cover v).resolve_left (fun l ↦ P.cut h v hh l hv)).resolve_left
    (fun u ↦ P.cut v x u lx vx)
  exact ⟨h,v,lx,hh,wv,r,hv,vx⟩

/-- The diagonal edges of x and h form a matching. Each point of v
completes precisely the edges at the other indices. -/
structure Matched (x h v : ℕ → X) (a : ℕ) : Prop where
  lowChain : BlueChain M x
  highChain : BlueChain M h
  wallChain : BlueChain M v
  red : Red a
  row : ∀ i, P.Across (x i) (h i) (v i)
  edge : ∀ i, M.L (x i) (h i) = a
  other : ∀ i j, i ≠ j → M.L (x i) (h j) = P.b ∧
    M.L (h i) (v j) = a ∧ M.L (v j) (x i) = a

private theorem rows (E : Finset X) (D : X → X → X → Prop)
    (often : ∀ F : Finset X, ∃ x h v, P.Across x h v ∧ D x h v ∧
      ∀ t ∈ F, M.L t x = P.f t) :
    ∃ p : ℕ → Fin 3 → X,
      (∀ i, P.Across (p i 0) (p i 1) (p i 2) ∧ D (p i 0) (p i 1) (p i 2) ∧
        ∀ u, p i u ∉ E) ∧
      ∀ i j, i < j → (∀ u w, p i u ≠ p j w) ∧ ∀ u, M.L (p i u) (p j 0) = P.f (p i u) := by
  classical
  let good (p : Fin 3 → X) := P.Across (p 0) (p 1) (p 2) ∧ D (p 0) (p 1) (p 2) ∧
    ∀ u, p u ∉ E
  let rel (p q : Fin 3 → X) := (∀ u w, p u ≠ q w) ∧ ∀ u, M.L (p u) (q 0) = P.f (p u)
  apply exists_seq_of_forall_finset_exists good rel
  intro F _
  let G := E ∪ F.biUnion (fun p ↦ Finset.univ.image p)
  obtain ⟨x,h,v,r,d,e⟩ := often G
  let q (u : Fin 3) := if u = 0 then x else if u = 1 then h else v
  have fresh (u : Fin 3) : q u ∉ G := by
    have := P.blue
    have cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · intro t
      have z := (e x t).trans (P.fl _ r.left)
      rw [M.L_self] at z
      omega
    · intro t
      have z := (e h t).trans (P.fh _ r.right)
      have rz := reverseRed M r.red
      unfold Red at rz
      omega
    · intro t
      have z := e v t
      have rv := P.fw _ r.wall
      have := r.down
      have := P.blue
      unfold Red at rv
      omega
  refine ⟨q,⟨r,d,fun u t ↦ fresh u (Finset.mem_union_left _ t)⟩,fun p hp ↦ ?_⟩
  have mem (u) : p u ∈ G := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨p,hp,Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
  exact ⟨fun u w h ↦ fresh w (h ▸ mem u),fun u ↦ e _ (mem u)⟩

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

include none in
theorem matchedOfOften (E : Finset X) (D : X → X → X → Prop)
    (often : ∀ F : Finset X, ∃ x h v, P.Across x h v ∧ D x h v ∧
      ∀ t ∈ F, M.L t x = P.f t) :
    ∃ (x h v : ℕ → X) (a : ℕ), P.Matched x h v a ∧
      ∀ i, D (x i) (h i) (v i) ∧ x i ∉ E ∧ h i ∉ E ∧ v i ∉ E ∧ P.f (v i) = a := by
  obtain ⟨p,good,rel⟩ := P.rows E D often
  let c (i j : ℕ) (u w : Fin 3) : Fin 5 := ⟨M.L (p i u) (p j w),M.lt _ _⟩
  obtain ⟨g,d,inc,hom⟩ := thin c
  let q (u : Fin 3) (i : ℕ) := p (g i) u
  have eq (u w) (i j) (lt : i < j) : M.L (q u i) (q w j) = (d u w).val :=
    congrArg (fun f ↦ (f u w).val) (hom i j lt)
  have pos (u w) : 0 < (d u w).val := Nat.pos_of_ne_zero fun e ↦
    (rel _ _ (inc (show 0 < 1 by decide))).1 u w
      ((M.eq_zero_iff _ _).mp ((eq u w 0 1 (by decide)).trans e))
  have nr (u) : ¬ Red (d u u).val := by
    intro red
    exact comparable M red (eq u u 0 1 (by decide)) (eq u u 0 2 (by decide))
      (by rw [eq u u 1 2 (by decide)]; exact red)
  have blue (u) : BlueChain M (q u) := by
    have z := pos u u
    have t := nr u
    unfold Red at t
    exact ⟨_,by omega,eq u u⟩
  have symm (u w) := halfGraphSymmetry none (blue u) (blue w) (pos u w) (pos w u) (eq u w) (eq w u)
  have off (u w) (i j) (ne : i ≠ j) :
      Red (M.L (q u i) (q w j)) ↔ Red (d u w).val := by
    rcases ne.lt_or_gt with lt | gt
    · rw [eq _ _ _ _ lt]
    · rw [symm u w,← eq _ _ j i gt]
      exact ⟨reverseRed M,reverseRed M⟩
  have row (i) : P.Across (q 0 i) (q 1 i) (q 2 i) := (good (g i)).1
  have col (u i) : (d u 0).val = P.f (q u i) :=
    (eq u 0 i (i+1) (by omega)).symm.trans ((rel _ _ (inc (Nat.lt_succ_self i))).2 u)
  have high : ¬ Red (d 1 0).val := by
    rw [col _ 0,P.fh _ (row 0).right]
    have := P.blue
    unfold Red
    omega
  have wall : Red (d 2 0).val := by
    rw [col _ 0]
    exact P.fw _ (row 0).wall
  have xh (i j) (ne : i ≠ j) : M.L (q 0 i) (q 1 j) = P.b := by
    have no := mt (off 1 0 j i ne.symm).mp high
    have n := P.cut _ _ (row j).right (row i).left
    have nz : M.L (q 1 j) (q 0 i) ≠ 0 := by
      intro z
      have e := (M.eq_zero_iff _ _).mp z
      have t := P.fh _ (row j).right
      rw [e,P.fl _ (row i).left] at t
      omega
    have limit : M.L (q 1 j) (q 0 i) < 5 := M.lt _ _
    have := P.blue
    unfold Red at no
    have t : M.L (q 1 j) (q 0 i) = 7-P.b := by omega
    rw [flip M (show 7-P.b = 3 ∨ 7-P.b = 4 by omega) t]
    omega
  have hv : Red (d 1 2).val := by
    by_contra n
    have vh (i j) (ne : i ≠ j) : M.L (q 2 i) (q 1 j) = P.b :=
      step M P.blue (row i).down (xh _ _ ne)
        (fun r ↦ n ((off _ _ _ _ ne.symm).mp (reverseRed M r)))
    have red := diagonal M P.blue (row 0).up (vh 0 1 (by decide))
      (row 1).up (vh 1 0 (by decide))
    exact nr 1 ((off 1 1 0 1 (by decide)).mp red)
  have triangle (i j) (ne : i ≠ j) := cycle (row i).red
    ((off 0 2 i j ne).mpr ((symm 0 2).mpr wall)) ((off 1 2 i j ne).mpr hv)
  have sign (i) : M.L (q 0 i) (q 1 i) = (d 1 2).val :=
    (triangle i (i+1) (by omega)).1.symm.trans (eq _ _ _ _ (by omega))
  have page (i j) (ne : i ≠ j) : M.L (q 2 j) (q 0 i) = (d 1 2).val :=
    (triangle i j ne).2.trans (sign i)
  refine ⟨q 0,q 1,q 2,_,⟨blue _,blue _,blue _,hv,row,sign,fun i j ne ↦
    ⟨xh i j ne,(triangle _ _ ne).1.trans (sign i),page _ _ ne⟩⟩,fun i ↦ ?_⟩
  obtain ⟨_,s,t⟩ := good (g i)
  exact ⟨s,t _,t _,t _,(col 2 i).symm.trans
    ((eq 2 0 i (i+1) (by omega)).symm.trans (page _ _ (by omega)))⟩

/-- A prescribed first row of an infinite matching with the indicated
blue returns. The sign on the wall is fixed on every row. -/
def Anchored (x h v : X) :=
  ∃ (u w z : ℕ → X) (a : ℕ), P.Matched u w z a ∧
    u 0 = x ∧ w 0 = h ∧ z 0 = v ∧ ∀ i, P.f (z i) = a

include none in
/-- One test suffices for all triples. Every sufficiently accurate lower x,
every red neighbour h on the other side, and every blue return through v
can be kept as the first row of a whole infinite array. -/
theorem anchorTest :
    ∃ F : Finset X, ∀ x h v, P.Across x h v → (∀ t ∈ F, M.L t x = P.f t) →
      P.Anchored x h v := by
  by_contra! bad
  obtain ⟨x,h,v,a,r,g⟩ := P.matchedOfOften none ∅ (fun x h v ↦ ¬ P.Anchored x h v) (by
    intro F
    obtain ⟨x,h,v,t,e,b⟩ := bad F
    exact ⟨x,h,v,t,b,e⟩)
  exact (g 0).1 ⟨x,h,v,a,r,rfl,rfl,rfl,fun i ↦ (g i).2.2.2.2⟩

include none in
/-- The wall sign of every return over the same test is prescribed. -/
theorem acrossTest :
    ∃ F : Finset X, ∀ x h v, P.Across x h v → (∀ t ∈ F, M.L t x = P.f t) →
      P.f v = M.L x h := by
  obtain ⟨F,t⟩ := P.anchorTest none
  refine ⟨F,fun x h v r g ↦ ?_⟩
  obtain ⟨u,w,z,a,m,rfl,rfl,rfl,s⟩ := t _ _ _ r g
  exact (s 0).trans (m.edge 0).symm

include none in
/-- All red edges from a sufficiently accurate lower realization to the
opposite class have infinitely many cyclic completers in the wall. -/
theorem pageTest :
    ∃ F : Finset X, ∀ x, P.L x → (∀ t ∈ F, M.L t x = P.f t) →
      ∀ h, P.H h → Red (M.L x h) →
        Set.Infinite {v | P.W v ∧ M.L h v = M.L x h ∧ M.L v x = M.L x h} := by
  obtain ⟨F,t⟩ := P.anchorTest none
  refine ⟨F,fun x lx e h hh r ↦ ?_⟩
  obtain ⟨v,hv,vx⟩ := middle M P.blue (reverseRed M r)
  have wv := ((P.cover v).resolve_left (fun l ↦ P.cut h v hh l hv)).resolve_left
    (fun u ↦ P.cut v x u lx vx)
  obtain ⟨u,w,z,a,m,rfl,rfl,rfl,_⟩ := t _ _ _ ⟨lx,hh,wv,r,hv,vx⟩ e
  have inj : Function.Injective (fun i ↦ z (i+1)) := by
    have diff (i j : ℕ) (ij : i ≠ j) : z i ≠ z j := by
      intro eq
      have nz := (m.other i j ij).2.1
      rw [← eq,(m.row i).up] at nz
      have := P.blue
      have ra := m.red
      unfold Red at ra
      omega
    intro i j eq
    exact Classical.byContradiction fun n ↦ diff _ _ (show i+1 ≠ j+1 by omega) eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  rw [Set.mem_ofPred_eq,m.edge]
  exact ⟨(m.row _).wall,(m.other 0 (i+1) (by omega)).2⟩

include none in
theorem matched (E : Finset X) :
    ∃ (x h v : ℕ → X) (a : ℕ), P.Matched x h v a ∧
      ∀ i, x i ∉ E ∧ h i ∉ E ∧ v i ∉ E ∧ P.f (v i) = a := by
  obtain ⟨x,h,v,a,r,g⟩ := P.matchedOfOften none E (fun _ _ _ ↦ True) (by
    intro F
    obtain ⟨x,l,e⟩ := P.frequent F
    obtain ⟨h,v,t⟩ := P.across _ l
    exact ⟨x,h,v,t,trivial,e⟩)
  exact ⟨x,h,v,a,r,fun i ↦ (g i).2⟩

end Frame

/-- Every edge of this infinite induced matching has every member
of the third infinite chain as a cyclic completer. -/
def SimultaneousBooks (M : code.Rep X) (E : Finset X) :=
  ∃ (x h v : ℕ → X) (a : ℕ), BlueChain M x ∧ BlueChain M h ∧ BlueChain M v ∧ Red a ∧
    (∀ i, x i ∉ E ∧ h i ∉ E ∧ v i ∉ E ∧ M.L (x i) (h i) = a) ∧
    ∀ i j, (Red (M.L (x i) (h j)) ↔ i = j) ∧
      M.L (h i) (v j) = a ∧ M.L (v j) (x i) = a

theorem Frame.simultaneousBooks (P : Frame M) (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    (E : Finset X) : SimultaneousBooks M E := by
  obtain ⟨x,h,v,a,r,g⟩ := P.matched none E
  have sub {p : ℕ → X} (bp : BlueChain M p) (k : ℕ) :
      BlueChain M (fun i ↦ p (2*i+k)) := by
    obtain ⟨d,bd,h⟩ := bp
    exact ⟨_,bd,fun i j lt ↦ h _ _ (by omega)⟩
  refine ⟨fun i ↦ x (2*i+0),fun i ↦ h (2*i+0),fun i ↦ v (2*i+1),a,
    sub r.lowChain _,sub r.highChain _,sub r.wallChain _,r.red,
    fun i ↦ ⟨(g _).1,(g _).2.1,(g _).2.2.1,r.edge _⟩,
    fun i j ↦ ⟨?_,(r.other _ _ (by omega)).2⟩⟩
  by_cases ij : i = j
  · subst j
    rw [r.edge]
    exact iff_of_true r.red rfl
  · rw [(r.other _ _ (by omega)).1]
    have := P.blue
    exact iff_of_false (by unfold Red; omega) ij

/-- Each saturated network contains a half-graph or an infinite induced
matching with an infinite set of common pages fixed simultaneously. -/
theorem catalogSimultaneousBooks {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ x y a b, HalfGraph R x y a b) ∨ ∀ E, SimultaneousBooks R E := by
  classical
  let R := sound.repOfNetwork sat
  by_cases ex : ∃ x y a b, HalfGraph R x y a b
  · exact .inl ex
  push Not at ex
  have : Nonempty X := ⟨root⟩
  choose l h w r _ using returns R root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns R l h w r
  exact .inr (P.simultaneousBooks ex)

end RACatalog.S0N2.RA79
