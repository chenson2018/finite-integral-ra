/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LeafMarks
public import Solution.Theory.RA79.CrossPartners

/-!
# Choosing representatives at terminal edges

A short walk of joint comparisons suffices. We need neither a finite
partition into constant signs nor a directed square in that partition.
Consecutive joint comparisons need only agree on their shared marginal.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L S T : Ultrafilter X}
    {A B : Set (Ultrafilter X)}

/-- A starting point for a two-step walk in either red sign. -/
def Starts (M : code.Rep X) (A B : Set (Ultrafilter X)) :=
  ∃ L ∈ B, ∀ d, Red d → ∃ H ∈ A, Joint M L H d ∧ ∃ Q ∈ B, Joint M H Q d

theorem reverse_sign (r : Red d) (j : Joint M H L d) : Joint M L H (3 - d) := by
  have t := j.reverse
  rwa [show code.conv d = 3 - d by rcases r with rfl|rfl <;> rfl] at t

theorem starts_both (a : A.Nonempty) (r : Red d)
    (left : ∀ H ∈ A, ∀ e, Red e → ∃ L ∈ B, Joint M H L e)
    (right : ∀ L ∈ B, ∃ H ∈ A, Joint M L H d) :
    Starts M A B ∧ Starts M B A := by
  obtain ⟨H,h⟩ := a
  obtain ⟨L,l,hl⟩ := left H h d r
  obtain ⟨K,p,lk⟩ := right L l
  obtain ⟨Q,q,kq⟩ := left K p d r
  obtain ⟨D,g,qd⟩ := right Q q
  have signs : ∀ e, Red e → e = d ∨ e = 3 - d := by
    unfold Red at *
    omega
  constructor
  · refine ⟨L,l,fun e u ↦ ?_⟩
    rcases signs e u with rfl|rfl
    · exact ⟨K,p,lk,Q,q,kq⟩
    exact ⟨H,h,reverse_sign r hl,left H h _ (rr r)⟩
  refine ⟨K,p,fun e u ↦ ?_⟩
  rcases signs e u with rfl|rfl
  · exact ⟨Q,q,kq,D,g,qd⟩
  exact ⟨L,l,reverse_sign r lk,H,h,reverse_sign r hl⟩

/-- A separator for another edge of an induced matching has these
exclusions on the marks of the entire two classes. -/
def Foreign (M : code.Rep X) (b : ℕ) (A B : Set (Ultrafilter X)) (T : Ultrafilter X) :=
  Escapes T ∧ (∀ P ∈ A, first M P T ≠ b) ∧ ∀ Q ∈ B, first M Q T ≠ 7 - b

def Choice (M : code.Rep X) (b : ℕ) (A B : Set (Ultrafilter X)) :=
  ∃ H ∈ A, ∃ L ∈ B, ∃ S, Separates M H L S b ∧
    ∀ T, Foreign M b A B T → ¬ (Red (first M H T) ∧ Red (first M L T))

theorem Choice.flip (k : Blue b) (a : Choice M (7 - b) B A) : Choice M b A B := by
  obtain ⟨L,l,H,h,S,s,g⟩ := a
  refine ⟨H,h,L,l,S,⟨?_,s.hi,s.free,?_,s.left⟩,?_⟩
  · simpa only [bd k] using s.lo
  · simpa only [bd k] using s.right
  rintro T ⟨f,p,q⟩ ⟨u,v⟩
  exact g T ⟨f,q,by rwa [bd k]⟩ ⟨v,u⟩

theorem forward_choice (k : Blue b) (f : Escapes S) (diag : first M S S = b)
    (left : ∀ H ∈ A, AtEnd M b H ∧ first M H S = b)
    (right : ∀ L ∈ B, AtEnd M (7 - b) L ∧ first M L S = 7 - b)
    (a : Starts M A B) : Choice M b A B := by
  obtain ⟨L,l,next⟩ := a
  obtain ⟨lo,ls⟩ := right L l
  have r : Red (first M S L) := by
    apply (lo.colour S).resolve_right
    intro e
    have t := (separate M S L).after S
    rw [e,ls,diag] at t
    rcases k with rfl|rfl <;> contradiction
  obtain ⟨H,h,j,Q,q,u⟩ := next _ r
  obtain ⟨K,p,v,_⟩ := next _ (rr r)
  obtain ⟨hi,hs⟩ := left H h
  refine ⟨H,h,L,l,S,⟨hi,lo,f,hs,ls⟩,?_⟩
  rintro T ⟨t,na,nb⟩ ⟨x,y⟩
  have e := red_cycle r x y (j.after T)
  have kt : first M K T = 7 - b := by
    rcases mark_cases M K k t with z|z|z
    · have := (red_cycle (rr r) z y (v.after T)).2
      unfold Red at r
      omega
    · exact (na K p z).elim
    exact z
  have qt : first M Q T = b := by
    rcases mark_cases M Q k t with z|z|z
    · have := (red_cycle r z x (u.after T)).2
      unfold Red at r
      omega
    · exact z
    exact (nb Q q z).elim
  have st : Red (first M S T) := by
    rcases mark_cases M S k t with z|z|z
    · exact z
    · have w := (separate M K S).after T
      rw [(left K p).2,z,kt] at w
      rcases k with rfl|rfl <;> contradiction
    have w := (separate M Q S).after T
    rw [(right Q q).2,z,qt] at w
    rcases k with rfl|rfl <;> contradiction
  have := (red_cycle r y st ((separate M S L).after T)).1
  unfold Red at r
  omega

theorem choose_edge (k : Blue b) (f : Escapes S)
    (left : ∀ H ∈ A, AtEnd M b H ∧ first M H S = b)
    (right : ∀ L ∈ B, AtEnd M (7 - b) L ∧ first M L S = 7 - b)
    (a : Starts M A B ∧ Starts M B A) : Choice M b A B := by
  rcases mark_cases M S k f with t|t|t
  · have w := (separate M S S).after S
    rcases t with e|e <;> rw [e] at w <;> contradiction
  · exact forward_choice k f t left right a.1
  exact Choice.flip k (forward_choice (br k) f t right (by rw [bd k]; exact left) a.2)

/-- The first endpoint has degree one and its neighbour has at most two neighbours. -/
def Terminal {c : ℕ} (i : Vertex M b) (j : Vertex M c) :=
  adj i j ∧ (∀ q : Vertex M c, adj i q → q = j) ∧
    ∀ p q : Vertex M b, adj p j → adj q j → p ≠ i → q ≠ i → p = q

variable {i : Vertex M b} {j : Vertex M (7 - b)}

theorem Terminal.leaf (a : Terminal i j) (h : H ∈ probes i) : Leaf M b H := by
  intro D t Q q
  have e := (a.2.1 _ ⟨H,h,D,mem_vertex t.1,t.2⟩).trans
    (a.2.1 _ ⟨H,h,Q,mem_vertex q.1,q.2⟩).symm
  exact congrArg Subtype.val e

theorem Terminal.left (a : Terminal i j) (k : Blue b) :
    ∀ H ∈ probes i, ∀ e, Red e → ∃ L ∈ probes j, Joint M H L e := by
  intro H h e r
  obtain ⟨L,_,m⟩ := mixed (M := M) H k r
  have q := a.2.1 (vertex m.lo) ⟨H,h,L,mem_vertex m.lo,_,r,m.hl⟩
  exact ⟨L,q ▸ mem_vertex m.lo,m.hl⟩

theorem Terminal.inclusion (a : Terminal i j) (k : Blue b) {p : Vertex M b}
    (n : p ≠ i) (e : adj p j) : i.val ⊂ p.val := by
  have s := subset_of_adj k (i := i) (i' := p) fun q w ↦ (a.2.1 q w).symm ▸ e
  exact ⟨s,fun f ↦ n (Subtype.ext (Set.Subset.antisymm f s))⟩

theorem Terminal.right [Nonempty X] (a : Terminal i j) (k : Blue b)
    (sep : JointSeparation M b) :
    ∃ d, Red d ∧ ∀ L ∈ probes j, ∃ H ∈ probes i, Joint M L H d := by
  have aux : ∃ d, Red d ∧ ∀ L ∈ probes j, ∀ p : Vertex M b, adj p j → p ≠ i →
      ∀ P ∈ probes p, ¬ Joint M L P d := by
    by_cases ex : ∃ p : Vertex M b, adj p j ∧ p ≠ i
    · obtain ⟨p,e,n⟩ := ex
      obtain ⟨H,h⟩ := inhabited i
      obtain ⟨K,g⟩ := inhabited p
      have s := a.inclusion k n e
      rw [← h.2,← g.2] at s
      obtain ⟨d,r,c⟩ := leaf_class_signs k sep h.1 g.1 (a.leaf h) s
      refine ⟨d,r,?_⟩
      intro L l q y z P m v
      have same := a.2.2 q p y e z n
      have v' := reverse_sign r v
      have u := c P m.1 (m.2.trans ((congrArg Subtype.val same).trans g.2.symm)) L
        ⟨l.1,(adj_iff k g l).mp e⟩ _ v'
      have := u.1 ⟨l.1,(adj_iff k h l).mp a.1⟩
      unfold Red at r
      omega
    exact ⟨1,.inl rfl,fun _ _ p e n ↦ (ex ⟨p,e,n⟩).elim⟩
  obtain ⟨d,r,c⟩ := aux
  refine ⟨d,r,?_⟩
  intro L l
  obtain ⟨H,_,m⟩ := mixed (M := M) L (br k) r
  have h := m.lo
  rw [bd k] at h
  have e : adj (vertex h) j := ⟨H,mem_vertex h,L,l,JointRed.symm ⟨_,r,m.hl⟩⟩
  have eq : vertex h = i := by
    by_contra n
    exact c L l _ e n H (mem_vertex h) m.hl
  exact ⟨H,eq ▸ mem_vertex h,m.hl⟩

theorem Terminal.choice [Nonempty X] (a : Terminal i j) (k : Blue b)
    (sep : JointSeparation M b) : Choice M b (probes i) (probes j) := by
  obtain ⟨H,h⟩ := inhabited i
  obtain ⟨L,l⟩ := inhabited j
  obtain ⟨S,f,hs,ls⟩ := sep H L h.1 l.1 ((adj_iff k h l).mp a.1)
  obtain ⟨d,r,next⟩ := a.right k sep
  refine choose_edge k f ?_ ?_ (starts_both (inhabited i) r (a.left k) next)
  · intro K p
    have sub := (p.2.trans h.2.symm).subset
    have comp (Y) (y : Y ∈ neighbours M (7 - b) L) :
        neighbours M b Y ⊆ neighbours M b H ∨ neighbours M b H ⊆ neighbours M b Y := by
      right
      intro Q q
      have u : Y ∈ neighbours M (7 - b) Q := by
        rwa [a.leaf h Q q L ⟨l.1,(adj_iff k h l).mp a.1⟩]
      exact ⟨q.1,u.2.symm⟩
    exact ⟨p.1,(leaf_separator k sep p.1 h.1 (a.leaf p)
      ⟨l.1,(adj_iff k p l).mp a.1⟩ sub comp f hs ls).1⟩
  intro Q q
  exact ⟨q.1,leaf_outer k sep h.1 (a.leaf h) ⟨l.1,(adj_iff k h l).mp a.1⟩
    f hs ls Q ⟨q.1,(adj_iff k h q).mp a.1⟩⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
