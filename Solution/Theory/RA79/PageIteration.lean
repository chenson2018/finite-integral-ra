/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageGrid

/-!
# Iteration at a limit of pages

Two realizations agreeing on a test can be used alternately. A new
vertex is red to one and blue to the other. Each such vertex has two
children with opposite signs, both blue to the previous red anchor.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter

variable {X : Type*} {M : code.Rep X} {A : X → Prop}

abbrev Word := List Bool

def sign : Word → ℕ
  | true :: _ => 2
  | _ => 1

theorem redSign (s) : Red (sign s) := by
  cases s with
  | nil => exact .inl rfl
  | cons a _ => cases a <;> first | exact .inl rfl | exact .inr rfl

def Touch (M : code.Rep X) (x y u : X) (d : ℕ) :=
  M.L x u = d ∧ Blue (M.L y u) ∨ M.L y u = d ∧ Blue (M.L x u)

private theorem child {x y u : X} {d e : ℕ} (r : Red d) (s : Red e)
    (p : M.L x u = d) (q : Blue (M.L y u)) (k : Blue (M.L y x)) :
    ∃ v, M.L y v = e ∧ Blue (M.L x v) ∧ M.L v u = d := by
  have ok : code.cyc e d (M.L y u) = true := by
    rcases q with h|h <;> rw [h] <;> rcases r with rfl|rfl <;>
      rcases s with rfl|rfl <;> decide
  obtain ⟨v,a,b⟩ := M.wit y u e d
    (by change e < 5; unfold Red at s; omega)
    (by change d < 5; unfold Red at r; omega) ok
  have ne : x ≠ v := by
    rintro rfl
    exact rb s k a.symm
  have n := sameRed M (p.symm ▸ r) (p.trans b.symm)
  have z := mt (M.eq_zero_iff x v).mp ne
  have h : M.L x v < 5 := M.lt _ _
  exact ⟨v,a,by unfold Red at n; unfold Blue; omega,b⟩

private theorem tree {x y z : X} (k : Blue (M.L x y))
    (xz : M.L x z = 1) (zy : M.L z y = 1) :
    ∃ u : Word → X, (∀ i, Touch M x y (u i) (sign i)) ∧
      (∀ i a, M.L (u (a :: i)) (u i) = sign i) ∧ M.L y (u []) = 1 ∧ M.L (u []) z = 1 := by
  classical
  have yz := rev (.inl rfl) zy
  have ne : y ≠ z := by rintro rfl; rw [M.L_self] at zy; contradiction
  obtain ⟨w,p,q⟩ := redPath M (.inl rfl) ne (by omega)
  have blue : Blue (M.L x w) := by
    have r := sameRed M (.inl xz) (xz.trans q.symm)
    have g : x ≠ w := by
      rintro rfl
      exact rb (.inr (rev (.inl rfl) p)) k rfl
    have n := mt (M.eq_zero_iff x w).mp g
    have l : M.L x w < 5 := M.lt _ _
    unfold Red at r
    unfold Blue
    omega
  let T (i : Word) := {z // Touch M x y z (sign i)}
  have step (i : Word) (a : Bool) (z : T i) :
      ∃ t : T (a :: i), M.L t.val z.val = sign i := by
    rcases z.property with ⟨p,q⟩|⟨p,q⟩
    · obtain ⟨v,b,c,h⟩ := child (redSign i) (redSign (a :: i)) p q
        (by rw [flip M k rfl]; exact br k)
      exact ⟨⟨v,.inr ⟨b,c⟩⟩,h⟩
    obtain ⟨v,b,c,h⟩ := child (redSign i) (redSign (a :: i)) p q k
    exact ⟨⟨v,.inl ⟨b,c⟩⟩,h⟩
  choose next spec using step
  let u : (i : Word) → T i := List.rec (motive := T)
    ⟨w,.inr ⟨p,blue⟩⟩ (fun a i z ↦ next i a z)
  exact ⟨fun i ↦ (u i).val,fun i ↦ (u i).property,fun i a ↦ spec i a (u i),p,q⟩

structure Fan (M : code.Rep X) (A : X → Prop) (P : Word → X → Prop) : Prop where
  partner : ∃ B, Limit M B ∧ (∀ w, A w → ¬ B w) ∧ Independent M (fun w ↦ B w ∧ P [] w)
  test : ∀ G : Finset X, ∀ I : Finset Word, ∃ x y : X, ∃ u : Word → X,
    (∀ w ∈ G, (A w ↔ Red (M.L w x)) ∧ M.L w x = M.L w y) ∧
    (∀ i, Touch M x y (u i) (sign i)) ∧
    (∀ i a, M.L (u (a :: i)) (u i) = sign i) ∧
    ∀ i ∈ I, ∀ w ∈ G, P i w ↔ Red (M.L w (u i))

theorem fan (lim : Limit M A) (cover : PageCover M) : ∃ P, Fan M A P := by
  classical
  obtain ⟨_,cov⟩ := cover
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d⟩ := fixedEdges lim cov
  obtain ⟨B,limB,dis,_,_,_,_,dt⟩ := disjointLimit d
  choose x t diag matchB using dt
  have k (G) : Blue (M.L (x G 0) (x G 1)) := by
    obtain ⟨_,b,h⟩ := (diag G).chain
    rwa [h 0 1 (by decide)]
  choose u touch edge start stop using fun G ↦ tree (k G)
    ((diag G).path 0 1 (by decide)).1 ((diag G).path 0 1 (by decide)).2
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let P (i) (w : X) := ∀ᶠ G in f, Red (M.L w (u G i))
  have test (G : Finset X) (I : Finset Word) : ∃ D, G ⊆ D ∧
      ∀ i ∈ I, ∀ w ∈ G, P i w ↔ Red (M.L w (u D i)) := by
    have large : ∀ᶠ D in f, G ⊆ D := (eventually_ge_atTop G).filter_mono (Ultrafilter.of_le _)
    have good : ∀ᶠ D in f, ∀ i ∈ I, ∀ w ∈ G, P i w ↔ Red (M.L w (u D i)) := by
      apply (eventually_all_finset I).mpr
      intro i _
      apply (eventually_all_finset G).mpr
      intro w _
      by_cases h : P i w
      · exact (show ∀ᶠ D in f, Red (M.L w (u D i)) from h).mono fun _ r ↦ iff_of_true h r
      have m : ∀ᶠ D in f, ¬ Red (M.L w (u D i)) :=
        Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
      exact m.mono fun _ r ↦ iff_of_false h r
    exact (large.and good).exists
  refine ⟨P,⟨⟨B,limB,dis,?_⟩,fun G I ↦ ?_⟩⟩
  · rintro p q ⟨bp,ip⟩ ⟨bq,iq⟩
    obtain ⟨D,s,e⟩ := test {p,q} {[]}
    have hit (w) (m : w ∈ ({p,q} : Finset X)) (b : B w) (i : P [] w) :
        M.L (t D 0 1) w = 1 :=
      (redTriangle M (stop D) (reverseRed M ((e [] (by simp) w m).mp i))
        (reverseRed M ((matchB D w (s m) 0 1 (by decide)).mp b))).1
    exact comparable M (.inl rfl) (hit p (by simp) bp ip) (hit q (by simp) bq iq)
  obtain ⟨D,s,e⟩ := test G I
  exact ⟨_,_,_,fun w m ↦ ⟨((diag D).sample w (s m) 0 1 (by decide)).2.2.2.2.1,
    ((diag D).sample w (s m) 1 2 (by decide)).2.2.1.symm⟩,touch D,edge D,e⟩

variable {P : Word → X → Prop}

private theorem sides {w x y u : X} {d} (r : Red d) (h : Touch M x y u d)
    (a : Red (M.L w x)) (b : M.L w x = M.L w y) (c : Red (M.L w u)) :
    M.L w x = d ∧ M.L w u = 3-d := by
  have aux {z : X} (e : M.L z u = d) (t : M.L w x = M.L w z) :
      M.L w x = d ∧ M.L w u = 3-d := by
    obtain ⟨i,j⟩ := cyc r e (reverseRed M (t ▸ a : Red (M.L w z))) (reverseRed M c)
    exact ⟨t.trans ((rev (rr r) i).trans (rd r)),rev r j⟩
  exact h.elim (fun p ↦ aux p.1 rfl) (fun p ↦ aux p.1 b)

theorem Fan.limit (h : Fan M A P) (i : Word) : Limit M (P i) := by
  classical
  intro G
  obtain ⟨x,y,u,s,t,_,e⟩ := h.test G {i}
  refine ⟨u i,fun m ↦ ?_,e i (by simp)⟩
  have f := (s _ m).2
  rw [M.L_conv sound.lawful x (u i),M.L_conv sound.lawful y (u i)] at f
  have g := (sound.lawful.conv_conv (M.lt x (u i))).symm.trans
    ((congrArg code.conv f).trans (sound.lawful.conv_conv (M.lt y (u i))))
  rcases t i with ⟨a,b⟩|⟨a,b⟩
  · exact rb (redSign i) b (a.symm.trans g)
  exact rb (redSign i) b (a.symm.trans g.symm)

theorem Fan.opposite (h : Fan M A P) {i j : Word} (ne : sign i ≠ sign j)
    {w : X} (a : A w) (c : P i w) (d : P j w) : False := by
  classical
  obtain ⟨x,y,u,s,t,_,e⟩ := h.test {w} {i,j}
  obtain ⟨r,b⟩ := s w (by simp)
  exact ne ((sides (redSign i) (t i) (r.mp a) b ((e i (by simp) w (by simp)).mp c)).1.symm.trans
    (sides (redSign j) (t j) (r.mp a) b ((e j (by simp) w (by simp)).mp d)).1)

theorem Fan.triple (h : Fan M A P) {i : Word} {k : Bool} {w : X}
    (a : A w) (c : P i w) (d : P (k :: i) w) : False := by
  classical
  obtain ⟨x,y,u,s,t,f,e⟩ := h.test {w} {i,k :: i}
  obtain ⟨r,b⟩ := s w (by simp)
  have p := (e i (by simp) w (by simp)).mp c
  have q := (e (k :: i) (by simp) w (by simp)).mp d
  have l := sides (redSign i) (t i) (r.mp a) b p
  have m := sides (redSign (k :: i)) (t _) (r.mp a) b q
  have z := (cyc (redSign i) (f i k) (reverseRed M q) (reverseRed M p)).1
  have n := rev (rr (redSign i)) z
  have := redSign i
  unfold Red at this
  omega

theorem Fan.independent (h : Fan M A P) (i : Word) (k : Bool) :
    Independent M (fun w ↦ P i w ∧ P (k :: i) w) := by
  classical
  rintro w z ⟨p,q⟩ ⟨r,s⟩
  obtain ⟨x,y,u,_,_,f,e⟩ := h.test {w,z} {i,k :: i}
  have aux (v : X) (m : v ∈ ({w,z} : Finset X)) (a : P i v) (b : P (k :: i) v) :
      M.L v (u i) = 3 - sign i :=
    rev (redSign i) (cyc (redSign i) (f i k)
      (reverseRed M ((e _ (by simp) v m).mp b)) (reverseRed M ((e _ (by simp) v m).mp a))).2
  exact sameRed M ((e i (by simp) w (by simp)).mp p)
    ((aux w (by simp) p q).trans (aux z (by simp) r s).symm)

/-- The union over all nodes meets the original support in two
disjoint independent sets, distinguished by the sign at the node. -/
theorem Fan.oneSide (h : Fan M A P) (d : ℕ) :
    Independent M (fun w ↦ A w ∧ ∃ i, sign i = d ∧ P i w) := by
  classical
  rintro w z ⟨a,i,p,c⟩ ⟨b,j,q,r⟩
  obtain ⟨x,y,u,s,t,_,e⟩ := h.test {w,z} {i,j}
  obtain ⟨m,n⟩ := s w (by simp)
  obtain ⟨l,g⟩ := s z (by simp)
  have left := sides (redSign i) (t i) (m.mp a) n ((e i (by simp) w (by simp)).mp c)
  have right := sides (redSign j) (t j) (l.mp b) g ((e j (by simp) z (by simp)).mp r)
  exact sameRed M (m.mp a) ((left.1.trans p).trans (right.1.trans q).symm)

/-- Edges can be fixed for the whole tree simultaneously. Adjacent
nodes use different edges, and neither can reuse any edge inside A. -/
theorem Fan.edges (h : Fan M A P) {F : Finset X}
    (cov : ∀ z, ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1) :
    ∃ e : Word → X × X, ∀ i, (e i).1 ∈ F ∧ (e i).2 ∈ F ∧
      M.L (e i).1 (e i).2 = 1 ∧ P i (e i).1 ∧ P i (e i).2 ∧
      ¬ (A (e i).1 ∧ A (e i).2) ∧ ∀ k, e i ≠ e (k :: i) := by
  have edge (i) : Supports M F (P i) := by
    obtain ⟨z,_,r⟩ := h.limit i F
    obtain ⟨x,a,y,b,e,p,q⟩ := cov z
    exact ⟨x,a,y,b,e,(r x a).mpr (reverseRed M (.inl q)),(r y b).mpr (.inl p)⟩
  choose x a y b e p q using edge
  refine ⟨fun i ↦ (x i,y i),fun i ↦ ⟨a i,b i,e i,p i,q i,?_,?_⟩⟩
  · rintro ⟨u,v⟩
    exact h.oneSide (sign i) _ _ ⟨u,i,rfl,p i⟩ ⟨v,i,rfl,q i⟩ (.inl (e i))
  intro k eq
  obtain ⟨l,m⟩ := Prod.mk.inj eq
  exact h.independent i k _ _ ⟨p i,l.symm ▸ p (k :: i)⟩ ⟨q i,m.symm ▸ q (k :: i)⟩
    (.inl (e i))

end RACatalog.S0N2.RA79.PageCover
