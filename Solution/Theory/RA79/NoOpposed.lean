/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup

/-! # Opposing internal directions force a staircase -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B : Vertex M} {d : ℕ}

/-- If each side admits fresh points with a fixed incoming sign from
any finite subset of the other side, alternating choices give a staircase. -/
theorem steps (r : Red d) (P Q : X → Prop)
    (a : ∀ F S : Finset X, (∀ y ∈ S, Q y) → ∃ x ∉ F, P x ∧ ∀ y ∈ S, M.L y x = 3 - d)
    (c : ∀ F S : Finset X, (∀ y ∈ S, P y) → ∃ x ∉ F, Q x ∧ ∀ y ∈ S, M.L y x = 3 - d) :
    ∃ x y, Staircase M x y (3 - d) ∧ ∀ i, P (x i) ∧ Q (y i) := by
  classical
  let good (p : X × X) := P p.1 ∧ Q p.2 ∧ M.L p.1 p.2 = 3 - d
  let rel (p q : X × X) := p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ M.L p.2 q.1 = 3 - d ∧ M.L p.1 q.2 = 3 - d
  have more (S : Finset (X × X)) (h : ∀ p ∈ S, good p) :
      ∃ q, good q ∧ ∀ p ∈ S, rel p q := by
    obtain ⟨x,o,k,t⟩ := a (S.image Prod.fst) (S.image Prod.snd) (by
      intro y m
      obtain ⟨p,u,rfl⟩ := Finset.mem_image.mp m
      exact (h p u).2.1)
    obtain ⟨y,u,l,v⟩ := c (S.image Prod.snd) (insert x (S.image Prod.fst)) (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl | m
      · exact k
      obtain ⟨p,w,rfl⟩ := Finset.mem_image.mp m
      exact (h p w).1)
    refine ⟨(x,y),⟨k,l,v x (by simp)⟩,fun p m ↦ ?_⟩
    have i := Finset.mem_image_of_mem Prod.fst m
    have j := Finset.mem_image_of_mem Prod.snd m
    exact ⟨fun (e : p.1 = x) ↦ o (e ▸ i),fun (e : p.2 = y) ↦ u (e ▸ j),
      t _ j,v _ (Finset.mem_insert_of_mem i)⟩
  obtain ⟨p,h,s⟩ := exists_seq_of_forall_finset_exists good rel more
  let label (x y : X) : Fin 5 := ⟨M.L x y,M.lt _ _⟩
  obtain ⟨k,⟨b,e⟩,inc,hom⟩ := thin fun i j ↦
    (label (p i).1 (p j).1,label (p i).2 (p j).2)
  have chain {x : ℕ → X} {b : Fin 5} (ne : x 0 ≠ x 1)
      (eq : ∀ i j, i < j → M.L (x i) (x j) = b.val) : BlueChain M x := by
    have nz : b.val ≠ 0 := fun t ↦ ne ((M.eq_zero_iff _ _).mp ((eq 0 1 (by decide)).trans t))
    have nr : ¬ Red b.val := fun r ↦ comparable M r (eq 0 1 (by decide)) (eq 0 2 (by decide))
      (by rw [eq 1 2 (by decide)]; exact r)
    exact ⟨_,by unfold Red at nr; omega,eq⟩
  have n := s _ _ (inc (show 0 < 1 by decide))
  refine ⟨fun i ↦ (p (k i)).1,fun i ↦ (p (k i)).2,?_,
    fun i ↦ ⟨(h _).1,(h _).2.1⟩⟩
  refine ⟨chain (b := b) n.1 (fun i j l ↦ congrArg (fun z ↦ z.1.val) (hom i j l)),
    chain (b := e) n.2.1 (fun i j l ↦ congrArg (fun z ↦ z.2.val) (hom i j l)),rr r,?_,?_⟩
  · intro i j l
    rcases l.eq_or_lt with rfl | l
    · exact (h _).2.2
    exact (s _ _ (inc l)).2.2.2
  exact fun _ _ l ↦ (s _ _ (inc l)).2.2.1

theorem noSteps (fin : StraightEnds M) (r : Red d) (P Q : X → Prop)
    (a : ∀ F S : Finset X, (∀ y ∈ S, Q y) → ∃ x ∉ F, P x ∧ ∀ y ∈ S, M.L y x = 3 - d)
    (c : ∀ F S : Finset X, (∀ y ∈ S, P y) → ∃ x ∉ F, Q x ∧ ∀ y ∈ S, M.L y x = 3 - d) :
    False := by
  obtain ⟨x,y,k,_⟩ := steps r P Q a c
  exact fin.straight _ _ _ k

def Inside (A B : Vertex M) (d : ℕ) :=
  From M A.val (fun x ↦ B.val x ∧ ∃ p, B.val p ∧ M.L x p = d)

/-- Testing the two endpoints of each old internal edge fixes the
direction of every cross edge to the new point. -/
theorem Inside.staircase (a : A.Inside B d) (c : B.Inside A d)
    (r : Red d) (E : Finset X) :
    ∃ x y, Staircase M x y (3 - d) ∧ ∀ i, B.val (x i) ∧ A.val (y i) ∧
      ∀ t ∈ E, (A.val t ↔ Red (M.L t (x i))) ∧ (B.val t ↔ Red (M.L t (y i))) := by
  classical
  let edge (P : Vertex M) (x : X) := P.val x ∧ ∃ p, P.val p ∧ M.L x p = d
  let good (P Q : Vertex M) (x : X) :=
    edge Q x ∧ ∀ t ∈ E, P.val t ↔ Red (M.L t x)
  have step {P Q : Vertex M} (f : P.Inside Q d) (F S : Finset X)
      (h : ∀ y ∈ S, good Q P y) :
      ∃ x ∉ F, good P Q x ∧ ∀ y ∈ S, M.L y x = 3 - d := by
    choose p g using fun y : ↥S ↦ (h y y.property).1.2
    obtain ⟨x,o,k,test⟩ := f (F ∪ E ∪ S ∪ Finset.univ.image p)
    refine ⟨x,fun m ↦ o (by simp [m]),⟨k,fun t m ↦ test t (by simp [m])⟩,fun y m ↦ ?_⟩
    let i : ↥S := ⟨y,m⟩
    have u := (test y (by simp [m])).mp (h y m).1.1
    have v := (test (p i) (Finset.mem_union_right _
      (Finset.mem_image_of_mem p (Finset.mem_univ i)))).mp (g i).1
    exact (cyc r (g i).2 u v).1
  obtain ⟨x,y,k,h⟩ := steps r (good A B) (good B A) (step a) (step c)
  exact ⟨x,y,k,fun i ↦ ⟨(h i).1.1.1,(h i).2.1.1,fun t m ↦
    ⟨(h i).1.2 t m,(h i).2.2 t m⟩⟩⟩

/-- Two opposing internal signs already force an unsigned half-graph.
Choose finitely many testers with internal contacts in A covering B.
A sufficiently accurate realization of A has label d to all of them.
Its own internal witness in B must miss every tester. -/
theorem Inside.opposed (free : ∀ x y c e, ¬ HalfGraph M x y c e)
    (a : A.Inside B d) (c : B.Inside A d) (r : Red d) : False := by
  classical
  obtain ⟨F,h,t⟩ := From.positiveTest c free
  choose p g using fun y : ↥F ↦ (h y y.property).2
  obtain ⟨x,_,⟨_,z,bz,e⟩,u⟩ := a (F ∪ Finset.univ.image p)
  let : Nonempty X := ⟨x⟩
  obtain ⟨v,n⟩ := B.property.both.2
  obtain ⟨y,m,zy,_⟩ := t z v bz n
  let i : ↥F := ⟨y,m⟩
  have yx := (u y (Finset.mem_union_left _ m)).mp (h y m).1
  have px := (u (p i) (Finset.mem_union_right _
    (Finset.mem_image_of_mem p (Finset.mem_univ i)))).mp (g i).1
  have k : M.L y x = 3 - d := (cyc r (g i).2 yx px).1
  exact comparable M r e ((rev (rr r) k).trans (rd r)) zy

theorem Inside.disjoint (a : A.Inside B d) (c : B.Inside A d) (r : Red d)
    (t : X) (u : A.val t) (v : B.val t) : False := by
  classical
  obtain ⟨x,y,s,h⟩ := a.staircase c r {t}
  have hx (i) := ((h i).2.2 t (by simp)).1.mp u
  have hy := ((h 0).2.2 t (by simp)).2.mp v
  have q := (cyc s.red (s.earlier 0 0 le_rfl) (reverseRed M (hx 0)) (reverseRed M hy)).2
  have z := (cyc s.red (s.later 1 0 (by decide)) (reverseRed M hy) (reverseRed M (hx 1))).1
  have := s.red
  unfold Red at this
  omega

end RACatalog.S0N2.RA79.PageCover.Vertex
