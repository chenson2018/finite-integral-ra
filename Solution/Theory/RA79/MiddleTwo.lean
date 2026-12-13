/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MiddleBounds

/-! # Two sets of return middles force complete red bipartite graphs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {G F : Finset X} {b d e : ℕ}
  {x y z w p q l h : X}

/-- Any assignment of the middles to two sets works. The sets of
extreme points beyond the respective middles need not be disjoint
by definition. Their disjointness follows from the red join below. -/
structure Split (M : code.Rep X) (G : Finset X) (S T : X → Prop) : Prop where
  cover : ∀ {l h w}, Return M G l h w → S w ∨ T w

def Beyond (M : code.Rep X) (G : Finset X) (b : ℕ) (S : X → Prop) (x : X) :=
  Extreme M G b x ∧ ∀ l h w, Return M G l h w → S w → M.L w x = b

def EndMiddle (M : code.Rep X) (G : Finset X) (b : ℕ) (x w : X) :=
  ∃ l h, Return M G l h w ∧ M.L x w = b ∧ (x = l ∨ x = h)

theorem endMiddle (k : Blue b) (a : Extreme M G b x) : ∃ w, EndMiddle M G b x w := by
  rcases k with rfl|rfl
  · obtain ⟨l,w,r,_⟩ := fromHigh a (.inl rfl)
    exact ⟨w,l,x,r,r.up,.inr rfl⟩
  obtain ⟨h,w,r,_⟩ := toLow a (.inl rfl)
  exact ⟨w,x,h,r,flip M (.inl rfl) r.down,.inl rfl⟩

theorem Window.beyond (a : Window M F G) (m : x ∈ F) (r : Red d)
    (xz : M.L x z = d) (k : Blue b) (hi : Extreme M G b z) :
    Beyond M G b (fun t ↦ M.L x t = d) z :=
  ⟨hi,fun _ _ _ ret e ↦ a.bound ret x m (e.symm ▸ r) z (xz.trans e.symm) b k hi⟩

variable {S T : X → Prop}

theorem Split.swap (a : Split M G S T) : Split M G T S :=
  ⟨fun p ↦ (a.cover p).symm⟩

theorem Split.cross (a : Split M G S T) (k : Blue b)
    (s : Beyond M G b S x) (t : Beyond M G b T y) (r : EndMiddle M G b x p) :
    M.L p y = b := by
  obtain ⟨l,h,ret,xp,_⟩ := r
  apply t.2 l h p ret
  refine (a.cover ret).resolve_left fun m ↦ ?_
  have g := s.2 l h p ret m
  rw [flip M k xp] at g
  unfold Blue at k
  omega

/-- A square for every pair of returns, forcing both red diagonals. -/
theorem Split.square (a : Split M G S T) (k : Blue b)
    (s : Beyond M G b S x) (t : Beyond M G b T y)
    (r : EndMiddle M G b x p) (u : EndMiddle M G b y q) :
    Red (M.L x y) ∧ Red (M.L p q) := by
  have py := a.cross k s t r
  have qx := a.swap.cross k t s u
  obtain ⟨_,_,_,xp,_⟩ := r
  obtain ⟨_,_,_,yq,_⟩ := u
  exact ⟨diagonal M k xp py yq qx,diagonal M k py yq qx xp⟩

theorem Split.join (a : Split M G S T) (k : Blue b)
    (s : Beyond M G b S x) (t : Beyond M G b T y) : Red (M.L x y) := by
  obtain ⟨_,r⟩ := endMiddle k s.1
  obtain ⟨_,u⟩ := endMiddle k t.1
  exact (a.square k s t r u).1

theorem Split.opposite (a : Split M G S T) (g : Window M F G)
    (s : Beyond M G 4 S l) (t : Beyond M G 3 T h) : M.L l h = 3 := by
  apply (g.order _ _ s.1 t.1).resolve_left
  intro red
  obtain ⟨w,u,v⟩ := middle M (.inl rfl) (reverseRed M red)
  have r : Return M G l h w := ⟨red,u,v,s.1,t.1⟩
  rcases a.cover r with m|m
  · have := s.2 l h w r m
    omega
  have := t.2 l h w r m
  rw [flip M (.inl rfl) u] at this
  contradiction

/-- A common successor of the two points cannot be extreme. -/
theorem Split.noSuccessor (a : Split M G S T) (k : Blue b)
    (s : Beyond M G b S x) (t : Beyond M G b T y)
    (xz : M.L x z = b) (yz : M.L y z = b) : ¬ Extreme M G b z := by
  intro hz
  obtain ⟨w,l,h,r,zw,_⟩ := endMiddle k hz
  rcases a.cover r with m|m
  · exact tri k xz zw (s.2 l h w r m)
  exact tri k yz zw (t.2 l h w r m)

/-- Any collection of high predecessors of a point which fails the
test has a common red neighbour in the test. -/
theorem failedTest (k : Blue b) (bad : ¬ Extreme M G b z) :
    ∃ f ∈ G, ∀ x, Extreme M G b x → M.L x z = b → Red (M.L x f) := by
  unfold Extreme at bad
  push Not at bad
  obtain ⟨f,m,nr,ne⟩ := bad
  refine ⟨f,m,fun x hi xz ↦ ?_⟩
  by_contra no
  have fx := (hi f m).resolve_left fun r ↦ no (reverseRed M r)
  exact ne (step M k fx xz nr)

/-- Every cross edge has a cyclic completer on the same finite test. -/
theorem Split.completer (a : Split M G S T) (k : Blue b)
    (s : Beyond M G b S x) (t : Beyond M G b T y) :
    ∃ f ∈ G, M.L x f = 3 - M.L x y ∧ M.L y f = M.L x y := by
  have red := a.join k s t
  have c : ∃ z, M.L x z = b ∧ M.L y z = b := by
    have bl : b < code.k := by rcases k with rfl|rfl <;> decide
    obtain ⟨z,xz,zy⟩ := M.wit x y b (code.conv b) bl (sound.lawful.conv_lt bl)
      (by rcases k with rfl|rfl <;> rcases red with e|e <;> rw [e] <;> decide)
    exact ⟨z,xz,by rw [M.L_conv sound.lawful z y,zy,sound.lawful.conv_conv bl]⟩
  obtain ⟨z,xz,yz⟩ := c
  obtain ⟨f,m,p⟩ := failedTest k (a.noSuccessor k s t xz yz)
  exact ⟨f,m,cyc red rfl (p x s.1 xz) (p y t.1 yz)⟩

theorem Split.rows (a : Split M G S T) (k : Blue b)
    (s : Beyond M G b S x) (s' : Beyond M G b S z)
    (eq : ∀ f ∈ G, M.L x f = M.L z f) (t : Beyond M G b T y) :
    M.L x y = M.L z y := by
  obtain ⟨f,m,p,q⟩ := a.completer k s t
  have zf : Red (M.L z f) := by rw [← eq f m,p]; exact rr (a.join k s t)
  exact q.symm.trans (cyc (a.join k s' t) rfl zf (q.symm ▸ a.join k s t)).2

end RACatalog.S0N2.RA79.PageCover
