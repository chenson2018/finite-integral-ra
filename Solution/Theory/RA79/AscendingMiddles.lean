/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MinimalRow
public import Solution.Theory.RA79.PrivateCompletion
public import Solution.Theory.RA79.OrderCycle
public import Solution.Theory.RA79.ThinPoint

/-! # An increasing sequence of middles between two low parts -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K U V A B : Vertex M}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d)

section
variable (fin : EndSetup M)

/-- The middle sees the entire low part of I and some low vertex in
the part of K. -/
def Across (I K A : Vertex M) : Prop :=
  (∀ U : Vertex M, U.EndAt 4 → ¬ U.Adj I → U.Adj A) ∧
    ∃ V : Vertex M, V.EndAt 4 ∧ ¬ V.Adj K ∧ V.Adj A

include free fin in
theorem Across.disjoint (i : I.EndAt 4) (k : K.EndAt 4) (ik : I.Adj K)
    (a : Across I K A) (b : Across I K B ∨ Across K I B) : ¬ A.Adj B := by
  intro ab
  obtain ⟨G⟩ := diagram free I
  obtain ⟨V,v,vk,va⟩ := a.2
  have vi := lowEdge free fin k v vk i (ik.symm free)
  have ia := a.1 I i (irreflexive free _)
  rcases b with b|b
  · obtain ⟨W,w,wk,wb⟩ := b.2
    have wi := lowEdge free fin k w wk i (ik.symm free)
    have ib := b.1 I i (irreflexive free _)
    have s := G.sameSource free fin k v i vk (ik.symm free) vi
    have t := G.sameSource free fin k w i wk (ik.symm free) wi
    have l := G.reverse vi
    have m := G.reverse wi
    have u := G.cycSign (vi.symm free) ia va
    have z := G.cycSign (wi.symm free) ib wb
    have y := G.cycSign ia ib ab
    clear * - s t l m u z y
    tauto
  obtain ⟨W,w,wi,wb⟩ := b.2
  have wa := a.1 W w wi
  have vb := b.1 V v vk
  have wv := lowEdge free fin i w wi v (vi.symm free)
  have u := G.cycSign wv wa va
  have z := G.cycSign wv wb vb
  have y := G.cycSign wa wb ab
  clear * - u z y
  tauto

include free fin in
/-- From any low in the first part we can reach a low in the second
part, with a return middle between their chosen thin points. -/
theorem advance (i : I.EndAt 4) (k : K.EndAt 4) (ik : I.Adj K)
    (v : V.EndAt 4) (vi : ¬ V.Adj I) :
    ∃ W A : Vertex M, W.EndAt 4 ∧ ¬ W.Adj K ∧ Across I K A ∧
      ∃ U J : Vertex M, V.Adj J ∧ V.Adj A ∧ W.Adj U ∧ W.Adj A ∧
        ∀ x y, ¬ J.val x → ¬ A.val x → ¬ U.val y → ¬ A.val y →
          From M A.val (fun a ↦ M.L x a = 3 ∧ M.L a y = 3) := by
  have blue : Blue 3 := .inl rfl
  obtain ⟨G⟩ := diagram free I
  obtain ⟨U,J,u,j,uv,uj,vj,sign,minim⟩ := G.minimalRow free fin v (G.arrow I K)
  have ui := independentOutside free fin blue v u i uv (fun e ↦ vi (e.symm free))
  have uk := lowEdge free fin i u ui k ik
  have eq := sign.trans (G.sameSource free fin i u k ui ik uk)
  obtain ⟨C,real,n,o,h,c⟩ := fin.sample u j uj true
  change Centre M U.val J.val C at c
  let A : Vertex M := ⟨C,c.right.limit⟩
  have a : Mid U J A 3 := ⟨c,h,n,o⟩
  obtain ⟨W,w,wa,wu⟩ := a.escape free fin u j minim
  obtain ⟨D,_,ud,jd⟩ := triangle free fin blue u j uj
  have t := G.transfer a uj a.right wa (wu.symm free) ud (jd.symm free)
  have wk : ¬ W.Adj K := by
    intro r
    have y := G.cycSign (wu.symm free) uk r
    clear * - eq t y
    tauto
  have all (P : Vertex M) (p : P.EndAt 4) (pi : ¬ P.Adj I) :=
    a.sameEnd free blue p (independentOutside free fin blue i p u pi ui)
  exact ⟨W,A,w,wk,⟨all,W,w,wk,wa⟩,U,J,vj,all _ v vi,wu,wa,real⟩

include free fin in
/-- Alternating between two finite low parts produces a forbidden ascent. -/
theorem noPair (i : I.EndAt 4) (k : K.EndAt 4) (ik : I.Adj K) : False := by
  classical
  let S := {V : Vertex M | V.EndAt 4 ∧ (¬ V.Adj I ∨ ¬ V.Adj K)}
  have small : S.Finite := (fin.finite 4 (.inr rfl)).subset fun _ h ↦ h.1
  let := small.fintype
  let : Nonempty ↥S := ⟨⟨I,i,.inl (irreflexive free _)⟩⟩
  have walk (V : ↥S) : ∃ W : ↥S, ∃ A U J : Vertex M, (Across I K A ∨ Across K I A) ∧
      V.val.Adj J ∧ V.val.Adj A ∧ W.val.Adj U ∧ W.val.Adj A ∧
        ∀ x y, ¬ J.val x → ¬ A.val x → ¬ U.val y → ¬ A.val y →
          From M A.val (fun a ↦ M.L x a = 3 ∧ M.L a y = 3) := by
    obtain ⟨v,vi|vk⟩ := V.property
    · obtain ⟨W,A,w,wk,g,U,J,e⟩ := advance free fin i k ik v vi
      exact ⟨⟨W,w,.inr wk⟩,A,U,J,.inl g,e⟩
    obtain ⟨W,A,w,wi,g,U,J,e⟩ := advance free fin k i (ik.symm free) v vk
    exact ⟨⟨W,w,.inl wi⟩,A,U,J,.inr g,e⟩
  choose next A U J good vj va wu wa real using walk
  let T := Finset.univ.biUnion fun V : ↥S ↦ ({A V,U V,J V} : Finset (Vertex M))
  choose f miss using fun V : ↥S ↦ thinOn free V.val T
  apply noAscent free A f next
  · intro V W
    rcases good V with a|a
    · exact a.disjoint free fin i k ik (good W)
    exact a.disjoint free fin k i (ik.symm free) (good W).symm
  intro V
  have sub : ({A V,U V,J V} : Finset (Vertex M)) ⊆ T :=
    fun _ m ↦ Finset.mem_biUnion.mpr ⟨V,Finset.mem_univ _,m⟩
  exact real V _ _ (miss V _ (sub (by simp)) (vj V)) (miss V _ (sub (by simp)) (va V))
    (miss (next V) _ (sub (by simp)) (wu V)) (miss (next V) _ (sub (by simp)) (wa V))

include free fin in
theorem noEndSetup [Nonempty X] : False := by
  obtain ⟨I,K,_,i,k,_,ik,_⟩ := threeParts free fin (show Blue 4 from .inr rfl)
  exact noPair free fin i k ik

end

variable (fin : Set.Finite {S | Limit M S})

include free fin in
/-- A point in a cell thin at I misses every limit adjacent to I. -/
theorem thinPoint (I : Vertex M) : ∃ x, ∀ J : Vertex M, I.Adj J → ¬ J.val x := by
  obtain ⟨B,b,dis,_,_⟩ := I.property.thinContact free fin
  obtain ⟨x,_,h,_⟩ := (b.cellTest free fin).fromLimit b ∅
  refine ⟨x,fun J ij jx ↦ ?_⟩
  have bj := (h.2 _ J.property).mp jx
  obtain ⟨t,it,bt⟩ := (ij.symm free).overlap ((contact free b J.property).mp bj) b free
  exact dis t it bt

include free fin in
theorem noFiniteLimits [Nonempty X] : False :=
  noEndSetup free (EndSetup.ofFinite free fin)

end RACatalog.S0N2.RA79.PageCover.Vertex

namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PageCover

/-- A representation either has an infinite half-graph or infinitely
many distinct unsigned red neighbourhood limits. -/
theorem catalogHalfOrInfiniteLimits {X : Type*} {N : AtomicNetwork ra79 X}
    (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ x y a b, HalfGraph R x y a b) ∨ Set.Infinite {P | Limit R P} := by
  let : Nonempty X := ⟨root⟩
  dsimp only
  by_cases h : ∃ x y a b, HalfGraph (sound.repOfNetwork sat) x y a b
  · exact .inl h
  push Not at h
  exact .inr (fun fin ↦ Vertex.noFiniteLimits h fin)

end RACatalog.S0N2.RA79
