/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathTipSigns
public import Solution.Theory.RA79.IslandRules
public import Mathlib.Tactic.FinCases

/-!
# Profile clauses for a path and one isolated edge

A profile records which signs and blue labels occur in each class.
The two endpoint samples in a joint comparison can retain their generic
profiles. A probe at a coordinate of the first profile can be taken
last, giving the matching requirement on the other profile.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ShortCell
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c d e a : ℕ}
  {x y z t : Node M b} {P Q H L S : Ultrafilter X}

theorem tip {m n : ℕ} {extra : Bool} {V : Fin (m + extra.toNat + 2 * n) → Node M b}
    (a : PathWithCells m extra n V c) (i j)
    (e : (graph M b).Adj (V i) (V j))
    (l : ∀ t : Fin (m + extra.toNat + 2 * n), cellsAdj m extra i.val t.val → t = j)
    (f : ∀ u v : Fin (m + extra.toNat + 2 * n),
      cellsAdj m extra j.val u.val → cellsAdj m extra j.val v.val → u ≠ i → v ≠ i → u = v) :
    Tip (V i) (V j) := by
  refine ⟨e,Islands.leaf a i j l,?_⟩
  intro x y h t
  obtain ⟨u,rfl⟩ := a.closed _ _ h
  obtain ⟨v,rfl⟩ := a.closed _ _ t
  intro p q
  exact congrArg V (f u v ((a.edges j u).mp h) ((a.edges j v).mp t)
    (mt (congrArg V) p) (mt (congrArg V) q))

theorem present (s : side x = c) (r : Red d) (P : Ultrafilter X) :
    ¬Occurs P x d → ¬Occurs P x (3 - d) → ¬Occurs P x c → False := by
  intro h l m
  obtain ⟨e,w⟩ := Occurs.nonempty P x
  rcases w.range with v|rfl
  · exact Rules.splitRed r v (fun e ↦ h (e ▸ w)) (fun e ↦ l (e ▸ w))
  exact m (s ▸ w)

theorem fromFirst (P : Ultrafilter X) (h : represents x H) (d : ℕ) :
    first M P H = d → ¬ Occurs P x d → False := fun e n ↦ n (.of_first h e)

theorem missing (k : Blue b) (p : represents x P) (s : Islands.Apart x y)
    (r : Red d) : Occurs P y d → False := by
  intro u
  obtain ⟨H,h,e⟩ := u.joint k
  exact s.miss p h ⟨_,r,e⟩

theorem blue (p : represents x P) (s : Islands.Apart x y) (e : side y = c) :
    ¬ Occurs P y c → False := by
  obtain ⟨Q,q⟩ := represents.exists y
  exact fun n ↦ n (.of_first q ((PathTests.missing q.atEnd (s.miss p q)).trans e))

theorem notBlue (k : Blue b) (p : represents x P) (s : (graph M b).Adj x y)
    (e : side y = c) : Occurs P y c → False := by
  subst c
  have h := side_blue k x
  have g : side x ≠ side y := by rw [opposite k s]; exact Rules.neqB h
  exact fun u ↦ (Occurs.opposite k p g).mp u s

theorem wrong (k : Blue b) (p : represents x P) (s : Fixed x y d)
    (n : e ≠ d) : Occurs P y e → False := fun u ↦ n (u.fixed k p s)

theorem edge (k : Blue b) (a : (graph M b).Adj x y) (r : Red d) (P : Ultrafilter X) :
    Occurs P x d → Occurs P y d → False :=
  fun u v ↦ Rules.neqR r (Occurs.local_signs k a r r u v).1

theorem fixed (k : Blue b) (t : (graph M b).Adj x y) (f : Fixed x y a)
    (r : Red d) (s : Red e) (n : d ≠ a) (P : Ultrafilter X) :
    Occurs P x d → Occurs P y e → False :=
  fun u v ↦ n ((Occurs.local_signs k t r s u v).2 _ f)

theorem blocked {f : ℕ} (k : Blue b) (w : (graph M b).Adj x y)
    (p : side x = c) (q : side y = f) (r : Red d)
    (h : Comparable x z ∨ Comparable y z) (l : Comparable x t ∨ Comparable y t)
    (P : Ultrafilter X) :
    Occurs P x c → Occurs P y f → Occurs P z d → Occurs P t (3 - d) → False := by
  subst c f
  intro u v g j
  obtain ⟨a,s,b⟩ := Occurs.blocked k w u v
  exact Rules.splitRed r s (fun e ↦ b _ h (e.symm ▸ g)) (fun e ↦ b _ l (e.symm ▸ j))

theorem noMark (k : Blue b) (s : side x = c) (h : represents x H)
    (win : Window M S c) (m : first M H S = c) (a : Comparable x y)
    (r : Red d) (P : Ultrafilter X) :
    first M P S = d → Occurs P y d → False := by
  subst c
  intro e t
  obtain ⟨u,⟨Q,q,g⟩,w⟩ := (t.and (read M P S)).exists
  have v := q.atEnd
  rw [← a.same k] at v
  have l := side_blue k x
  have n := win.mark l r v ((firstPureOfEventually w).trans e) g
  exact a.miss k h q (JointRed.symm ⟨_,opposite_marks l h.atEnd n m,separate M Q H⟩)

def Stamped (x : Node M b) (S : Ultrafilter X) (c : ℕ) :=
  ∀ H, represents x H → first M H S = c

theorem stamp [Nonempty X] (k : Blue b) (a : Tip x y ∨ Tip y x) (s : side x = c)
    (l : Blue c) (h : represents x H) (g : represents y L) (t : Separates M H L S c) :
    Stamped x S c ∧ Stamped y S (7 - c) :=
  ⟨fun _ u ↦ (TwoTrees.markedBoth k a h g u g s l t).1,
    fun _ u ↦ (TwoTrees.markedBoth k a h g h u s l t).2⟩

theorem forceBlue (p : Stamped x S c) (s : side x = c) (k : Blue c)
    (l : a = 7 - c) (P : Ultrafilter X) :
    first M P S = a → Occurs P x c → False := by
  intro m u
  obtain ⟨_,⟨H,h,e⟩,w⟩ := (u.and (read M P S)).exists
  have hi := h.atEnd
  rw [s] at hi
  exact rb (opposite_marks k hi ((firstPureOfEventually w).trans (m.trans l))
    (p _ h)) k e

theorem noTip (t : Blue b) (g : Tip x y) (r : Red d) (s : Red e) (P : Ultrafilter X) :
    Occurs P x d → Occurs P y e → False := g.no_occurs t r s

theorem against (g : ∀ {u v}, Occurs P x u → Occurs P y v → code.cyc u a v = true)
    (n : code.cyc d a e = false) : Occurs P x d → Occurs P y e → False := by
  intro p q
  exact Bool.false_ne_true (n.symm.trans (g p q))

theorem matchAt (g : Joint M P Q d) (u : Occurs P x a) :
    ∃ f, Occurs Q x f ∧ code.cyc d f a = true := by
  obtain ⟨D,rfl,rfl,t⟩ := g
  have pick : ∀ᶠ p : X × X in D, ∃ f : Fin 5,
      Occurs (pure p.2) x f.val ∧ code.cyc d f.val a = true := by
    apply (t.and (pull u)).mono
    rintro ⟨v,w⟩ ⟨h,i⟩
    obtain ⟨f,z,j⟩ := Occurs.compare (u := v) i w
    exact ⟨⟨_,z.bound⟩,z,h ▸ j⟩
  obtain ⟨f,j⟩ := Ultrafilter.eventually_exists_iff.mp pick
  exact ⟨f.val,j.mono fun _ z ↦ z.1,j.exists.choose_spec.2⟩

theorem need (r : Red d) (s : side x = c) (g : Joint M P Q d) :
    Occurs P x d → ¬Occurs Q x c → False := by
  intro u n
  obtain ⟨f,v,e⟩ := matchAt g u
  rcases v.range with t|rfl
  · exact Rules.neqR r (red_cycle r t r e).2
  exact n (s ▸ v)

theorem either (r : Red d) (w : Red a) (s : side x = c) (g : Joint M P Q d) :
    Occurs P x a → ¬Occurs Q x c → ¬Occurs Q x d → False := by
  intro u n m
  obtain ⟨f,v,e⟩ := matchAt g u
  rcases v.range with t|rfl
  · exact m ((red_cycle r t w e).1.symm ▸ v)
  exact n (s ▸ v)

theorem back {P Q : Ultrafilter X} (r : Red d) (n : d ≠ a) (s : Red a)
    (g : Joint M P Q d) : Joint M Q P a := by
  rw [show a = 3 - d by unfold Red at *; omega]
  exact g.revRed r

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ShortCell
