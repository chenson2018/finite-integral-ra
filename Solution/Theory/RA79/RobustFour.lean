/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffBad
import Solution.Theory.RA79.OffTable
import Solution.Theory.RA79.Four

/-! # Deleting a vertex of 79₈₃ still leaves a four-chromatic obstruction -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Cslib.RelationAlgebra
variable {X : Type*} (M : code.Rep X)

/-- The red graph of a representation cannot be three-coloured off one point. -/
theorem noOffPoint (e : X) (k : X → Fin 3) : ¬ OffPoint M e k :=
  fun p ↦ p.impossible (p.twoColours fun N f ↦ OffTable.independent N e f)

/-- One finite sample works simultaneously for every possible deletion. -/
theorem robustFour [Nonempty X] :
    ∃ F : Finset X, ∀ (e : X) (k : X → Fin 3),
      ∃ x ∈ F, ∃ y ∈ F, x ≠ e ∧ y ≠ e ∧ Red (M.L x y) ∧ k x = k y := by
  classical
  obtain ⟨D,hit⟩ := finiteObstruction M (noProperThree M)
  by_contra! no
  choose e col good using no
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (G : Finset X) : ∀ᶠ F in f, G ⊆ F :=
    (eventually_ge_atTop G).filter_mono (Ultrafilter.of_le _)
  have mem (x : X) : ∀ᶠ F in f, x ∈ F :=
    (large {x}).mono fun _ h ↦ h (Finset.mem_singleton_self x)
  have bound : ∀ᶠ F in f, ∃ i : D, e F = i.val := by
    filter_upwards [large D] with F sub
    obtain ⟨x,s,y,t,r,h⟩ := hit (col F)
    by_cases a : x = e F
    · exact ⟨⟨x,s⟩,a.symm⟩
    exact ⟨⟨y,t⟩,Eq.symm (of_not_not fun b ↦ good F x (sub s) y (sub t) a b r h)⟩
  obtain ⟨i,eq⟩ := Ultrafilter.eventually_exists_iff.mp bound
  have pick (x : X) : ∃ j, ∀ᶠ F in f, col F x = j :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨_,rfl⟩)
  choose k val using pick
  apply noOffPoint M i.val k
  intro x y ox oy r same
  obtain ⟨F,z,hx,hy,a,b⟩ := (eq.and ((mem x).and ((mem y).and ((val x).and (val y))))).exists
  exact good F x hx y hy (fun t ↦ ox (t.trans z)) (fun t ↦ oy (t.trans z)) r
    (a.trans (same.trans b.symm))

/-- Every pair of colour classes contains two disjoint red edges between
them, simultaneously on one finite sample for all four-colourings. -/
theorem fourPairMatching [Nonempty X] :
    ∃ F : Finset X, ∀ k : X → Fin 4,
      (∀ x ∈ F, ∀ y ∈ F, Red (M.L x y) → k x ≠ k y) →
      ∀ i j, i ≠ j → ∃ x ∈ F, ∃ y ∈ F, ∃ u ∈ F, ∃ v ∈ F,
        k x = i ∧ k y = j ∧ k u = i ∧ k v = j ∧ x ≠ u ∧ y ≠ v ∧
        Red (M.L x y) ∧ Red (M.L u v) := by
  obtain ⟨F,hit⟩ := robustFour M
  refine ⟨F,fun k p i j ij ↦ ?_⟩
  let merge (t : Fin 4) := if t = i then j else t
  have miss (t) : merge t ≠ i := by unfold merge; split <;> omega
  let f (t : Fin 4) : Fin 3 :=
    ⟨if merge t < i then (merge t).val else (merge t).val-1,by split <;> omega⟩
  have edge (e : X) : ∃ x ∈ F, ∃ y ∈ F,
      k x = i ∧ k y = j ∧ x ≠ e ∧ y ≠ e ∧ Red (M.L x y) := by
    obtain ⟨x,m,y,n,o,q,r,h⟩ := hit e (fun z ↦ f (k z))
    have same : merge (k x) = merge (k y) := by
      have := miss (k x)
      have := miss (k y)
      have eq := congrArg Fin.val h
      simp only [f] at eq
      split_ifs at eq <;> omega
    have ne := p x m y n r
    unfold merge at same
    split_ifs at same with a b
    · exact (ne (a.trans b.symm)).elim
    · exact ⟨x,m,y,n,a,same.symm,o,q,r⟩
    · exact ⟨y,n,x,m,by assumption,same,q,o,reverseRed M r⟩
    exact (ne same).elim
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨x,m,y,n,a,b,_,_,r⟩ := edge root
  obtain ⟨u,l,v,t,c,d,ux,_,s⟩ := edge x
  by_cases vy : v = y
  · obtain ⟨w,g,z,h,f,jz,_,zy,q⟩ := edge y
    by_cases wx : w = x
    · exact ⟨u,l,v,t,w,g,z,h,c,d,f,jz,fun e ↦ ux (e.trans wx),
        fun e ↦ zy (e.symm.trans vy),s,q⟩
    exact ⟨x,m,y,n,w,g,z,h,a,b,f,jz,Ne.symm wx,Ne.symm zy,r,q⟩
  exact ⟨x,m,y,n,u,l,v,t,a,b,c,d,ux.symm,Ne.symm vy,r,s⟩

/-- In any proper four-colouring of this sample every colour occurs at least twice. -/
theorem twiceFour [Nonempty X] :
    ∃ F : Finset X, ∀ k : X → Fin 4,
      (∀ x ∈ F, ∀ y ∈ F, Red (M.L x y) → k x ≠ k y) →
      ∀ i, ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ k x = i ∧ k y = i := by
  obtain ⟨F,hit⟩ := fourPairMatching M
  refine ⟨F,fun k p i ↦ ?_⟩
  obtain ⟨j,ij⟩ := (show ∀ i : Fin 4, ∃ j, i ≠ j by decide) i
  obtain ⟨x,m,_,_,u,n,_,_,a,_,b,_,ne,_⟩ := hit k p i j ij
  exact ⟨x,m,u,n,ne,a,b⟩

/-- Catalog form of the simultaneous finite obstruction. -/
theorem catalogRobustFour {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ F : Finset X, ∀ (e : X) (k : X → Fin 3),
      ∃ x ∈ F, ∃ y ∈ F, x ≠ e ∧ y ≠ e ∧ Red (R.L x y) ∧ k x = k y := by
  have : Nonempty X := ⟨root⟩
  exact robustFour _

end RACatalog.S0N2.RA79
