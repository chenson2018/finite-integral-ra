/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Biclique
public import Solution.Theory.RA79.NineProof
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Infinite complete bipartite red subgraphs in every representation of 79₈₃

Chain three families of returns, with each new high point on the upper side
of the previous limiting column. For two roles i,j in these nine positions,
first take the limit at j with a point in role i fixed, then take the limit
at i. The resulting array satisfies `Nine.Matrix`. Two mutually red entries
give common neighbours in both directions and hence an infinite biclique.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X)

/-- Any partition admits a return with its high point in the upper class. -/
theorem Partition.highReturn [Nonempty X] (P : Partition M) (F : Finset X) :
    ∃ l h w, Return M F l h w ∧ P.H h := by
  obtain ⟨_,h,_,hh,_,_,top⟩ := P.extremes F
  obtain ⟨l,hl,bot⟩ := extreme M (.inl rfl) (.inr rfl) h F
  obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (.inl hl)
  exact ⟨l,h,w,⟨reverseRed M (.inl hl),hw,wl,bot,top⟩,hh⟩

namespace Nine

private theorem chain [Nonempty X] :
    ∃ p : Finset X → I → X,
      (∀ F t, Return M F (p F (low t)) (p F (high t)) (p F (mid t))) ∧
      (∀ F D, p F 3 ∈ D → M.L (p F 3) (p D 2) = 4) ∧
      (∀ F D, p F 6 ∈ D → M.L (p F 6) (p D 5) = 4) := by
  classical
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w a _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,e⟩ := frameOfReturns M l h w a
  choose u su eu using e
  choose l' h' w' b hb using P.forward.highReturn M
  obtain ⟨Q,g⟩ := frameOfReturns M l' h' w' b
  choose v sv ev using g
  choose l'' h'' w'' c hc using Q.forward.highReturn M
  let p (F : Finset X) (i : I) :=
    match i.val with
    | 0 => h (u F)
    | 1 => l (u F)
    | 2 => w (u F)
    | 3 => h' (v F)
    | 4 => l' (v F)
    | 5 => w' (v F)
    | 6 => h'' F
    | 7 => l'' F
    | _ => w'' F
  refine ⟨p,fun F t ↦ ?_,fun F D e ↦ (eu D _ e).trans (hb (v F)),
    fun F D e ↦ (ev D _ e).trans (hc F)⟩
  have cases : ∀ t : G, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases cases t with rfl | rfl | rfl
  · have s := a (u F)
    exact ⟨s.edge,s.up,s.down,fun x e ↦ s.low x (su F e),fun x e ↦ s.high x (su F e)⟩
  · have s := b (v F)
    exact ⟨s.edge,s.up,s.down,fun x e ↦ s.low x (sv F e),fun x e ↦ s.high x (sv F e)⟩
  · exact c F

private theorem fresh {p : I → X} {F : Finset X}
    (a : ∀ t, Return M F (p (low t)) (p (high t)) (p (mid t))) (i : I) : p i ∉ F := by
  have all : ∀ i : I, ∃ t, i = high t ∨ i = low t ∨ i = mid t := by decide
  obtain ⟨t,rfl | rfl | rfl⟩ := all i
  · intro e
    have z := (a t).high _ e
    rw [M.L_self] at z
    unfold Red at z
    omega
  · intro e
    have z := (a t).low _ e
    rw [M.L_self] at z
    unfold Red at z
    omega
  · intro e
    have z := (a t).high _ e
    rw [flip M (.inl rfl) (a t).up] at z
    unfold Red at z
    omega

/-- Each side can be restricted to arbitrarily accurate realizations of
one role. The red labels towards the other side are fixed in each direction. -/
theorem reciprocalRoles [Nonempty X] :
    ∃ A B : X → Prop, RichIn M A B ∧ RichIn M B A := by
  classical
  obtain ⟨p,r,first,second⟩ := chain M
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (F : Finset X) : ∀ᶠ D in f, F ⊆ D :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have mem (x : X) : ∀ᶠ D in f, x ∈ D :=
    (large {x}).mono fun _ h ↦ h (Finset.mem_singleton_self _)
  have pick (x : X) (j : I) : ∃ a : Label, ∀ᶠ D in f, M.L x (p D j) = a.val :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun D ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)
  choose col ev using pick
  have pick' (i j : I) : ∃ a : Label, ∀ᶠ F in f, col (p F i) j = a :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)
  choose m outer using pick'
  have edge (F t b) : M.L (p F (start t b)) (p F (stop t b)) = 3 := by
    cases b
    · exact (r F t).up
    · exact (r F t).down
  have next (i j : I) (a : ∀ F D, p F i ∈ D → M.L (p F i) (p D j) = 4) :
      (m i j).val = 4 := by
    obtain ⟨F,e⟩ := (outer i j).exists
    obtain ⟨D,h,u⟩ := ((mem (p F i)).and (ev (p F i) j)).exists
    rw [← e,← u,a F D h]
  have range (i j) : 0 < (m i j).val ∧ (m i j).val < 5 := by
    refine ⟨Nat.pos_of_ne_zero fun z ↦ ?_,(m i j).isLt⟩
    obtain ⟨F,e⟩ := (outer i j).exists
    obtain ⟨D,h,u⟩ := ((mem (p F i)).and (ev (p F i) j)).exists
    rw [e,z,M.eq_zero_iff] at u
    exact fresh M (r D) j (u ▸ h)
  have upper (i t) : (m i (high t)).val ≠ 4 := by
    obtain ⟨F,e⟩ := (outer i (high t)).exists
    obtain ⟨D,h,u⟩ := ((mem (p F i)).and (ev (p F i) (high t))).exists
    have z := (r D t).high _ h
    rw [u,e] at z
    unfold Red at z
    omega
  have lower (i t) : (m i (low t)).val ≠ 3 := by
    obtain ⟨F,e⟩ := (outer i (low t)).exists
    obtain ⟨D,h,u⟩ := ((mem (p F i)).and (ev (p F i) (low t))).exists
    have z := (r D t).low _ h
    rw [u,e] at z
    unfold Red at z
    omega
  -- Sample in the order of the three roles, even if some roles coincide.
  have tri (i j k) : code.cyc (m i j) (m j k) (m i k) = true := by
    obtain ⟨F,a,b⟩ := ((outer i j).and (outer i k)).exists
    obtain ⟨G,c,d⟩ := ((ev (p F i) j).and (outer j k)).exists
    obtain ⟨D,e,g⟩ := ((ev (p F i) k).and (ev (p G j) k)).exists
    have t := M.cyc (p F i) (p D k) (p G j)
    rwa [c,a,g,d,e,b] at t
  have early (t b i) :
      code.cyc 3 (m (stop t b) i) (m (start t b) i) = true := by
    obtain ⟨F,a,c⟩ := ((outer (start t b) i).and (outer (stop t b) i)).exists
    obtain ⟨D,d,e⟩ := ((ev (p F (start t b)) i).and (ev (p F (stop t b)) i)).exists
    have h := M.cyc (p F (start t b)) (p D i) (p F (stop t b))
    rwa [edge,e,c,d,a] at h
  have late (t b i) :
      code.cyc (m i (start t b)) 3 (m i (stop t b)) = true := by
    obtain ⟨F,a,c⟩ := ((outer i (start t b)).and (outer i (stop t b))).exists
    obtain ⟨D,d,e⟩ := ((ev (p F i) (start t b)).and (ev (p F i) (stop t b))).exists
    have h := M.cyc (p F i) (p D (stop t b)) (p D (start t b))
    rwa [d,a,edge,e,c] at h
  let mat : Matrix := ⟨fun i j ↦ (m i j).val,range,upper,lower,tri,early,late,
    next 3 2 first,next 6 5 second⟩
  obtain ⟨i,j,ij,ji⟩ := reciprocal mat
  let side (i j) (x : X) := col x j = m i j
  have hit (i j) (red : Red (mat.m i j)) : RichIn M (side i j) (side j i) := by
    intro F
    have agree : ∀ᶠ D in f, ∀ x ∈ F, M.L x (p D j) = (col x j).val :=
      (eventually_all_finset F).mpr (fun x _ ↦ ev x j)
    obtain ⟨D,t,u,v⟩ := ((large F).and ((outer j i).and agree)).exists
    refine ⟨p D j,fun e ↦ fresh M (r D) j (t e),u,fun x fx hx ↦ ?_⟩
    rw [v x fx,show col x j = m i j from hx]
    exact red
  exact ⟨_,_,hit i j ij,hit j i ji⟩

end Nine

/-- The two infinite vertex sets can be fixed simultaneously. -/
theorem infiniteBiclique [Nonempty X] : Biclique M := by
  obtain ⟨_,_,a,b⟩ := Nine.reciprocalRoles M
  exact bicliqueOfMutual M a b

theorem catalogInfiniteBiclique {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ S T : Set X, S.Infinite ∧ T.Infinite ∧ ∀ x ∈ S, ∀ y ∈ T, Red (R.L x y) := by
  have : Nonempty X := ⟨root⟩
  exact infiniteBiclique _

end RACatalog.S0N2.RA79
