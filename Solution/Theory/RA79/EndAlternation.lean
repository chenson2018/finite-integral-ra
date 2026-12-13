/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PreserveReturn
public import Solution.Theory.RA79.ManyRoots
public import Solution.Theory.RA79.EndPattern

/-! # An asymmetric contact starting at an end forces an opposite contact -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {P Q : X → Prop} {b : ℕ}

theorem EndFrom.opposite (a : EndFrom M P Q (7 - b)) (k : Blue b)
    (no : ¬ Vertex.OppositeAsymmetry M) :
    EndForces M Q P b := by
  apply endForcesOfNoMiss
  intro m
  exact no ⟨P,Q,b,k,a,m⟩

namespace Vertex
variable {A B C D : Vertex M} {d : ℕ}

theorem acrossOfHit (k : Blue b) (no : ¬ Vertex.OppositeAsymmetry M) (e : B.EndAt b)
    (h : EndFrom M A.val B.val (7 - b)) : AcrossEnds A B b := by
  have v := h.opposite k no
  have w := v.sample e
  have t := EndFrom.opposite (b := 7 - b) (by rwa [bd k] : EndFrom M B.val A.val
    (7 - (7 - b))) (br k) no
  exact ⟨t,v⟩

theorem noOpposite (no : ¬ MixedHalf M ∨ EndReflection M) : ¬ OppositeAsymmetry M := by
  intro h
  rcases no with p|p
  · exact p h.mixed.mixed
  obtain ⟨P,Q,b,k,a,m⟩ := h
  obtain ⟨_,_,⟨n,r⟩,_⟩ := m.meet (a.fromSupport.forceEnd p k) ∅
  exact n r

/-- If the two extreme roles miss one another, a later sample of Q
has to hit the opposite end. Otherwise the middle support roots
the half-graph. Alternating two asymmetric contacts is then impossible. -/
theorem EndReturn.transfer (m : EndReturn A B C b d)
    (no : ¬ MixedHalf M ∨ EndReflection M)
    (nr : ¬ ManyRootExtension M) (x : EndFrom M A.val Q (7 - b))
    (y : From M Q (fun u ↦ ¬ A.val u)) (miss : ¬ AcrossEnds A B b) :
    EndForces M B.val Q b := by
  classical
  have nb : ¬ EndFrom M A.val B.val (7 - b) :=
    fun h ↦ miss (acrossOfHit m.blue (noOpposite no) m.rightEnd h)
  have f : EndForces M A.val (fun z ↦ ¬ B.val z) (7 - b) := by
    apply endForcesOfNoMiss
    simpa using nb
  obtain ⟨E,e⟩ := forcesNotOfNotFrom (noSelf A)
  have a : From M A.val (fun z ↦ Q z ∧ C.val z) := by
    intro F
    obtain ⟨z,o,⟨q,j⟩,u,_⟩ := (x.meet f) (F ∪ E)
    have i := e z (fun l ↦ o (by simp [l])) (fun t l ↦ u t (by simp [l]))
    exact ⟨z,fun l ↦ o (by simp [l]),⟨q,((m.cover z).resolve_left i).resolve_left j⟩,
      fun t l ↦ u t (by simp [l])⟩
  apply endForcesOfNoMiss
  intro bad
  have n : ¬ From M Q (fun z ↦ ¬ A.val z ∧ B.val z) :=
    fun h ↦ no.elim (fun p ↦ p (mixedOfChain m.blue x h bad)) (fun p ↦ by
      have v : From M Q B.val := by
        intro F
        obtain ⟨u,o,g,t⟩ := h F
        exact ⟨u,o,g.2,t⟩
      obtain ⟨F,f⟩ := v.forceEnd p m.blue
      obtain ⟨z,o,j,t,s⟩ := bad F
      exact j (f z o fun u l ↦ ⟨t u l,s u l⟩))
  obtain ⟨G,g⟩ := forcesNotOfNotFrom n
  apply nr (manySuccessors a _ C.property)
  intro F
  obtain ⟨z,o,i,u⟩ := y (F ∪ G)
  have j := g z (fun l ↦ o (by simp [l])) (fun t l ↦ u t (by simp [l]))
  exact ⟨z,fun l ↦ o (by simp [l]),⟨i,((m.cover z).resolve_left i).resolve_left
    (fun h ↦ j ⟨i,h⟩)⟩,fun t l ↦ u t (by simp [l])⟩

private theorem EndReturn.missed (m : EndReturn A B C b d)
    (no : ¬ OppositeAsymmetry M) (miss : ¬ AcrossEnds A B b) :
    EndForces M A.val C.val (7 - b) ∧ EndForces M B.val (fun z ↦ ¬ A.val z ∧ C.val z) b := by
  have nb : ¬ EndFrom M A.val B.val (7 - b) :=
    fun h ↦ miss (acrossOfHit m.blue no m.rightEnd h)
  have na : ¬ EndFrom M B.val A.val b := by
    intro v
    have w : EndFrom M B.val A.val (7 - (7 - b)) := by rwa [bd m.blue]
    exact nb ((w.opposite (br m.blue) no).sample m.leftEnd)
  have f : EndForces M A.val (fun z ↦ ¬ B.val z) (7 - b) :=
    endForcesOfNoMiss (by simpa using nb)
  have g : EndForces M B.val (fun z ↦ ¬ A.val z) b :=
    endForcesOfNoMiss (by simpa using na)
  constructor
  · apply endForcesOfNoMiss
    intro h
    obtain ⟨z,_,⟨⟨c,b⟩,a⟩,_⟩ := (h.meet f).fromSupport.meetTest
      (forcesNotOfNotFrom (noSelf A)) ∅
    exact c (((m.cover z).resolve_left a).resolve_left b)
  refine g.pair (endForcesOfNoMiss ?_)
  intro h
  obtain ⟨z,_,⟨⟨c,a⟩,b⟩,_⟩ := (h.meet g).fromSupport.meetTest
    (forcesNotOfNotFrom (noSelf B)) ∅
  exact c (((m.cover z).resolve_left a).resolve_left b)

private theorem EndReturn.forward (m : EndReturn A B C b d)
    (nr : ¬ ManyRootExtension M) (x : EndFrom M A.val Q (7 - b))
    (f : EndForces M A.val C.val (7 - b)) :
    Forces M Q (fun z ↦ ¬ A.val z → B.val z) := by
  have n : ¬ From M Q (fun z ↦ ¬ A.val z ∧ C.val z) :=
    fun h ↦ nr (manySuccessors (x.meet f).fromSupport h C.property)
  obtain ⟨F,t⟩ := forcesNotOfNotFrom n
  exact ⟨F,fun z o p a ↦ ((m.cover z).resolve_left a).resolve_right
    fun c ↦ t z o p ⟨a,c⟩⟩

private theorem backAtOther (nr : ¬ ManyRootExtension M)
    (h : From M Q (fun z ↦ B.val z ∧ D.val z)) :
    Forces M B.val (fun z ↦ D.val z → Q z) := by
  have n : ¬ From M B.val (fun z ↦ ¬ Q z ∧ D.val z) :=
    fun g ↦ nr (manySuccessors h g D.property)
  obtain ⟨F,t⟩ := forcesNotOfNotFrom n
  exact ⟨F,fun z o p d ↦ by_contra fun q ↦ t z o p ⟨q,d⟩⟩

private theorem noFork {l h j : X} (lh : M.L l h = 1) (lj : M.L l j = 2)
    (q : Limit M Q) (ql : Q l) (qh : Q h) (qj : Q j) : False := by
  classical
  obtain ⟨w,_,t⟩ := q {l,h,j}
  have lw := (t l (by simp)).mp ql
  have i := (cyc (.inl rfl) lh lw ((t h (by simp)).mp qh)).1
  have r := (cyc (.inr rfl) lj lw ((t j (by simp)).mp qj)).1
  omega

/-- Two signed returns at the same sample cannot both miss. The two
other ends must then sample inside one another, and a common successor
forces both samples into Q, contradicting the opposite red signs. -/
theorem acrossOfAsymmetry (no : ¬ OppositeAsymmetry M) (nr : ¬ ManyRootExtension M)
    (k : Blue b) (x : EndFrom M A.val Q (7 - b)) (y : From M Q (fun u ↦ ¬ A.val u)) :
    ∃ B C d, EndReturn A B C b d ∧ AcrossEnds A B b := by
  classical
  obtain ⟨B,C,H,D,m,n,s⟩ := x.bothReturns k (.inl rfl : Red 1)
  by_contra! miss
  obtain ⟨ac,bc⟩ := m.missed no (miss B C _ m)
  obtain ⟨ad,hd⟩ := n.missed no (miss H D _ n)
  have q : From M Q (fun z ↦ B.val z ∧ H.val z) := by
    intro F
    obtain ⟨z,o,⟨a,f,g⟩,t⟩ := y.meetTest
      ((m.forward nr x ac).both (n.forward nr x ad)) F
    exact ⟨z,o,⟨f a,g a⟩,t⟩
  have q' : From M Q (fun z ↦ H.val z ∧ B.val z) := by
    intro F
    obtain ⟨z,o,⟨f,g⟩,t⟩ := q F
    exact ⟨z,o,⟨g,f⟩,t⟩
  obtain ⟨E,e⟩ := ac.pair ad
  obtain ⟨F,f⟩ := bc
  obtain ⟨G,g⟩ := hd
  obtain ⟨U,u⟩ := backAtOther nr q
  obtain ⟨V,v⟩ := backAtOther nr q'
  obtain ⟨l,lo,ql,p,r,⟨h,o,_,_,lh,_,_,t,_⟩,j,w,_,_,lj,_,_,z,_⟩ :=
    s (E ∪ F ∪ G ∪ U ∪ V)
  obtain ⟨cl,dl⟩ := e l (fun a ↦ lo (by simp [a]))
    (fun i a ↦ ⟨p i (by simp [a]),r i (by simp [a])⟩)
  obtain ⟨ah,ch⟩ := f h (fun a ↦ o (by simp [a])) (fun i a ↦ t i (by simp [a]))
  obtain ⟨aj,dj⟩ := g j (fun a ↦ w (by simp [a])) (fun i a ↦ z i (by simp [a]))
  have qh := u h (fun a ↦ o (by simp [a])) (fun i a ↦ (t i (by simp [a])).1)
    (((n.cover h).resolve_left ah).resolve_right fun dh ↦
      noFork lh lj D.property dl dh dj)
  have qj := v j (fun a ↦ w (by simp [a])) (fun i a ↦ (z i (by simp [a])).1)
    (((m.cover j).resolve_left aj).resolve_right fun cj ↦
      noFork lh lj C.property cl ch cj)
  exact noFork lh lj y.limit ql qh qj

end Vertex
end RACatalog.S0N2.RA79.PageCover
