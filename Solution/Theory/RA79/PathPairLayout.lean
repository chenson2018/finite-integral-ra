/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ShortCellRules

/-!
# Numbering two paths of the same length and a possible single edge

Path positions alternate sides. For two five-vertex paths the
initial sides are opposite. For two six-vertex paths they agree.
The optional single edge comes last, in high-low order.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open SimpleGraph Deletion
variable {X : Type*} {M : code.Rep X} {b s m n : ℕ} {V : Fin n → Node M b}
  {p q r : ℕ → Node M b} {c d : Part M b}

def pairAdj (m i j : ℕ) :=
  (i + 1 = j ∨ j + 1 = i) ∧ (i < m ↔ j < m) ∧ (i < 2 * m ↔ j < 2 * m)

instance (m i j : ℕ) : Decidable (pairAdj m i j) := by unfold pairAdj; infer_instance

structure PairLayout (m : ℕ) (V : Fin n → Node M b) (s : ℕ) : Prop where
  blue : Blue s
  sides : ∀ i, side (V i) = directedEnd s i.val
  edges : ∀ i j, (graph M b).Adj (V i) (V j) ↔ pairAdj m i.val j.val
  injective : Function.Injective V
  full : Function.Surjective V

namespace PairLayout

theorem sub (a : PairLayout m V s) (i j)
    (h : ∀ t : Fin n, pairAdj m i.val t.val → pairAdj m j.val t.val) : Subrow (V i) (V j) := by
  intro x f
  obtain ⟨u,rfl⟩ := a.full x
  exact (a.edges j u).mpr (h u ((a.edges i u).mp f))

theorem tip (a : PairLayout m V s) (i j) (e : (graph M b).Adj (V i) (V j))
    (l : ∀ t : Fin n, pairAdj m i.val t.val → t = j)
    (f : ∀ u v : Fin n, pairAdj m j.val u.val → pairAdj m j.val v.val → u ≠ i → v ≠ i → u = v) :
    Tip (V i) (V j) := by
  refine ⟨e,?_,?_⟩
  · intro x y hx hy
    obtain ⟨u,rfl⟩ := a.full x
    obtain ⟨v,rfl⟩ := a.full y
    exact congrArg V ((l u ((a.edges _ _).mp hx)).trans (l v ((a.edges _ _).mp hy)).symm)
  intro x y hx hy
  obtain ⟨u,rfl⟩ := a.full x
  obtain ⟨v,rfl⟩ := a.full y
  intro a' b'
  exact congrArg V (f u v ((a.edges j u).mp hx) ((a.edges j v).mp hy)
    (mt (congrArg V) a') (mt (congrArg V) b'))

def join (m n : ℕ) (p q r : ℕ → Node M b) (i : Fin n) :=
  if i.val < m then p i else if i.val < 2 * m then q (i.val - m) else r (i.val - 2 * m)

private theorem inBlock (k : Blue b) (no : ¬ HasSix M b)
    (a : PathOrder c m false p) {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((graph M b).Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i) ∧ (p i = p j → i = j) := by
  refine ⟨?_,a.inj hi hj⟩
  rw [a.adj k no hi hj,pathAdj]
  omega

private theorem apart {l i j} (a : PathOrder c m false p) (u : PathOrder d l false q)
    (ne : c ≠ d) (hi : i < m) (hj : j < l) :
    ¬ (graph M b).Adj (p i) (q j) ∧ p i ≠ q j := by
  refine ⟨fun e ↦ ne ?_,fun e ↦ ne ?_⟩
  · exact (a.part hi).symm.trans ((ConnectedComponent.sound e.reachable).trans (u.part hj))
  exact (a.part hi).symm.trans ((congrArg (graph M b).connectedComponentMk e).trans (u.part hj))

theorem assemble (k : Blue b) (no : ¬ HasSix M b) (ne : c ≠ d)
    (a : PathOrder c m false p) (u : PathOrder d m false q)
    (sideQ : side (q 0) = directedEnd (side (p 0)) m)
    (size : n = 2 * m ∨ n = 2 * m + 2)
    (last : 2 * m < n → ∃ t, PathOrder t 2 false r ∧ c ≠ t ∧ d ≠ t ∧ side (r 0) = side (p 0))
    (cover : ∀ t : Part M b, t = c ∨ t = d ∨
      (2 * m < n ∧ t = (graph M b).connectedComponentMk (r 0))) :
    PairLayout m (join m n p q r) (side (p 0)) := by
  have l := side_blue k (p 0)
  have lim (i : Fin n) (h : 2 * m ≤ i.val) : i.val - 2 * m < 2 := by omega
  have data (i j : Fin n) :
      ((graph M b).Adj (join m n p q r i) (join m n p q r j) ↔ pairAdj m i.val j.val) ∧
      (join m n p q r i = join m n p q r j → i = j) := by
    suffices ∀ i j : Fin n, i.val ≤ j.val →
        ((graph M b).Adj (join m n p q r i) (join m n p q r j) ↔ pairAdj m i.val j.val) ∧
        (join m n p q r i = join m n p q r j → i = j) by
      rcases le_total i.val j.val with e|e
      · exact this i j e
      obtain ⟨t,h⟩ := this j i e
      rw [SimpleGraph.adj_comm,t]
      exact ⟨by unfold pairAdj; omega,fun e ↦ (h e.symm).symm⟩
    intro i j le
    unfold join pairAdj
    split_ifs with i₁ j₁ j₂ i₂ j₁ j₂ j₁ j₂
    · obtain ⟨t,h⟩ := inBlock k no a i₁ j₁
      rw [t]
      exact ⟨by omega,fun e ↦ Fin.ext (h e)⟩
    · obtain ⟨t,h⟩ := apart a u ne i₁ (show j.val - m < m by omega)
      exact ⟨⟨fun e ↦ (t e).elim,by omega⟩,fun e ↦ (h e).elim⟩
    · obtain ⟨_,v,s,_,_⟩ := last (by omega)
      obtain ⟨t,h⟩ := apart a v s i₁ (lim j (by omega))
      exact ⟨⟨fun e ↦ (t e).elim,by omega⟩,fun e ↦ (h e).elim⟩
    · omega
    · obtain ⟨t,h⟩ := inBlock k no u (show i.val - m < m by omega) (show j.val - m < m by omega)
      rw [t]
      exact ⟨by omega,fun e ↦ by have := h e; omega⟩
    · obtain ⟨_,v,_,s,_⟩ := last (by omega)
      obtain ⟨t,h⟩ := apart u v s (show i.val - m < m by omega) (lim j (by omega))
      exact ⟨⟨fun e ↦ (t e).elim,by omega⟩,fun e ↦ (h e).elim⟩
    · omega
    · omega
    obtain ⟨_,v,_⟩ := last (by omega)
    obtain ⟨t,h⟩ := inBlock k no v (lim i (by omega)) (lim j (by omega))
    rw [t]
    exact ⟨by omega,fun e ↦ by have := h e; omega⟩
  refine ⟨l,?_,fun i j ↦ (data i j).1,fun {i j} ↦ (data i j).2,?_⟩
  · intro i
    unfold join
    split_ifs with t h
    · exact a.main.parity k (by omega)
    · rw [u.main.parity k (by omega),sideQ]
      unfold Blue at l
      unfold directedEnd
      split_ifs <;> omega
    obtain ⟨_,v,_,_,s⟩ := last (by omega)
    rw [v.main.parity k (by omega),s]
    unfold directedEnd
    split_ifs <;> omega
  intro x
  rcases cover ((graph M b).connectedComponentMk x) with e|e|⟨f,e⟩
  · obtain ⟨i,h,rfl⟩ := a.covers x e
    change i < m at h
    exact ⟨⟨i,by omega⟩,by simp [join,h]⟩
  · obtain ⟨i,h,rfl⟩ := u.covers x e
    change i < m at h
    exact ⟨⟨m + i,by omega⟩,by simp [join,show m + i < 2 * m by omega]⟩
  obtain ⟨_,v,_⟩ := last f
  obtain ⟨i,h,rfl⟩ := v.covers x (e.trans v.start)
  change i < 2 at h
  exact ⟨⟨2 * m + i,by omega⟩,by simp [join,show ¬ 2 * m + i < m by omega]⟩

end PairLayout
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
