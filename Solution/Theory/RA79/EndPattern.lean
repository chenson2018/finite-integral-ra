/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedAtEnd

/-! # Two sources of mixed half-graphs at an end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J A : Vertex M} {b : ℕ}

/-- Both ends can be tested for contact in the extreme direction alone. -/
def AcrossEnds (A B : Vertex M) (b : ℕ) :=
  EndForces M A.val B.val (7 - b) ∧ EndForces M B.val A.val b

theorem EndReturn.oneSideAtEnd {d : ℕ} (m : EndReturn I J A b d) (nm : ¬ MixedAtEnd M) :
    EndForces M I.val A.val (7 - b) ∨ EndForces M J.val A.val b := by
  by_cases l : EndFrom M I.val (fun z ↦ ¬ A.val z) (7 - b)
  · right
    apply endForcesOfNoMiss
    intro h
    have k := m.blue
    by_cases v : From M A.val (fun z ↦ I.val z ∧ J.val z)
    · obtain ⟨f,c,q⟩ := v.firstColumn
      have u := q.chain (C := I.val) fun _ a ↦ a.1
      have t := q.chain (C := J.val) fun _ a ↦ a.2
      have blue : Blue c := by
        obtain ⟨x,y,r,w,i,j,F,G,o,a,b⟩ := Samples.asymmetric
          (show Samples M A.val J.val (fun F z ↦ f z = c ∧ ∀ t ∈ F, M.L t z = f t) from by
            intro F
            obtain ⟨z,o,w,e,r⟩ := q F
            exact ⟨z,o,w.2,e,r⟩) h
        have eq := (a 1).1.2 _ (b 0 1 (by decide)).1.1
        rw [(o.chains 0 1 (by decide)).1,(a 0).1.1] at eq
        exact eq ▸ o.first
      by_cases e : c = b
      · exact nm ⟨_,_,_,br k,by rw [bd k,← e]; exact u,l⟩
      exact nm ⟨_,_,_,k,by rw [show 7 - b = c by omega]; exact t,h⟩
    rcases m.leafSample v with x|x
    · have z : ChainFrom M A.val J.val (7 - b) := by
        refine ⟨fun t ↦ ¬ I.val t,fun F ↦ ?_⟩
        obtain ⟨w,o,j,f,i,_,u⟩ := x F
        exact ⟨w,o,j,f,i,u⟩
      exact nm ⟨_,_,_,k,z,h⟩
    have z : ChainFrom M A.val I.val (7 - (7 - b)) := by
      refine ⟨fun t ↦ ¬ J.val t,fun F ↦ ?_⟩
      obtain ⟨w,o,j,f,i,_,u⟩ := x F
      exact ⟨w,o,j,f,i,u⟩
    exact nm ⟨_,_,_,br k,z,l⟩
  exact .inl (endForcesOfNoMiss l)

/-- The two opposite ends make an asymmetric pair directly. -/
def OppositeAsymmetry (M : code.Rep X) :=
  ∃ (P Q : X → Prop) (b : ℕ), Blue b ∧ EndFrom M P Q (7 - b) ∧
    EndFrom M Q (fun z ↦ ¬ P z) b

theorem OppositeAsymmetry.mixed (h : OppositeAsymmetry M) : MixedAtEnd M := by
  obtain ⟨P,Q,b,k,x,y⟩ := h
  exact ⟨P,Q,b,k,x.chain,y⟩

/-- The two end contacts are forced, but each endpoint can
independently be sampled outside the middle support. -/
def MissedMiddle (M : code.Rep X) :=
  ∃ (A B C : Vertex M) (b d : ℕ), EndReturn A B C b d ∧ AcrossEnds A B b ∧
    EndFrom M A.val (fun z ↦ ¬ C.val z) (7 - b) ∧ EndFrom M B.val (fun z ↦ ¬ C.val z) b

def EndPattern (M : code.Rep X) :=
  OppositeAsymmetry M ∨ MissedMiddle M

theorem EndPattern.mixed (h : EndPattern M) : MixedAtEnd M := by
  rcases h with p|⟨A,B,C,b,d,m,_,x,y⟩
  · exact p.mixed
  by_contra n
  rcases m.oneSideAtEnd n with t|t
  · obtain ⟨_,_,⟨u,v⟩,_⟩ := x.meet t ∅
    exact u v
  obtain ⟨_,_,⟨u,v⟩,_⟩ := y.meet t ∅
  exact u v

theorem EndReturn.forcedSide {d : ℕ} (m : EndReturn I J A b d) (e : AcrossEnds I J b)
    (no : ¬ EndPattern M) :
    EndForces M I.val A.val (7 - b) ∨ EndForces M J.val A.val b := by
  by_cases x : EndFrom M I.val (fun z ↦ ¬ A.val z) (7 - b)
  · exact .inr (endForcesOfNoMiss fun y ↦ no (.inr ⟨I,J,A,b,d,m,e,x,y⟩))
  exact .inl (endForcesOfNoMiss x)

end RACatalog.S0N2.RA79.PageCover.Vertex
