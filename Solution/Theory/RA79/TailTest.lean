/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IndependentEnds

/-!
# A finite test for points completing no red triangle

The finite sample for the tail may depend on its proposed centre
and first point. One enlargement works simultaneously for all outside
points completing no red triangle there.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion

variable {X : Type*} (M : code.Rep X) {b : ℕ}

/-- A sampled tail at l starting after t. Its members are red to z.
All tested blue midpoints from a member back to l lie on l's side
of z. At least one such path occurs with an extreme starting point. -/
def TailTest (T : X → X → Finset X) (F G : Finset X) (b : ℕ) (z : X) :=
  ∃ l ∈ G, ∃ t ∈ G, M.L l z = b ∧ Red (M.L t z) ∧ Red (M.L l t) ∧ T l t ⊆ G ∧
    (∀ h ∈ T l t, M.L l h = M.L l t → M.L t h = b →
      Red (M.L h z) ∧ ∀ p ∈ T l t, M.L h p = b → M.L p l = b → M.L p z = b) ∧
    ∃ h ∈ G, ∃ p ∈ G, Extreme M F b h ∧ M.L l h = M.L l t ∧ M.L t h = b ∧
      Red (M.L h z) ∧ M.L h p = b ∧ M.L p l = b ∧ M.L p z = b

theorem tailTest [Nonempty X] (k : Blue b) (T : X → X → Finset X) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      (∃ x ∈ F, M.L x z = b) → (∃ u ∈ F, M.L u z = 7 - b) →
      TailTest M T F G b z := by
  classical
  by_contra! no
  choose z out sparse low high bad using fun D : Finset X ↦ no (F ∪ D) Finset.subset_union_left
  obtain ⟨f,cov,cut,ind,sample⟩ := independentLimit M k F z out sparse
  obtain ⟨E,_,dom⟩ := dominatingAway M ∅
  obtain ⟨D,_,agree⟩ := sample (F ∪ E)
  obtain ⟨x,i,a⟩ := low D
  obtain ⟨u,j,c⟩ := high D
  obtain ⟨y,e,r⟩ := dom (z D)
  have g : f x = b := (agree x (by simp [i])).symm.trans a
  have m : f u = 7 - b := (agree u (by simp [j])).symm.trans c
  have w : Red (f y) := by rw [← agree y (by simp [e])]; exact reverseRed M r
  obtain ⟨l,t,s,d,v,tail⟩ := IndependentCut.signedTail k cov cut ind g w
    (fun eq ↦ rb w k (eq.symm ▸ g)) m (fun eq ↦ rb w (br k) (eq.symm ▸ m))
  obtain ⟨h,lh,top⟩ := extreme M v k l (insert t F)
  have th := (top t (by simp)).resolve_left (comparable M v rfl lh)
  obtain ⟨wh,mid⟩ := tail h lh th
  obtain ⟨p,hp,pl⟩ := middle M k (reverseRed M (lh.symm ▸ v))
  let A := insert l (insert t (insert h (insert p (T l t))))
  obtain ⟨B,sub,eq⟩ := sample A
  have mem (q) (q' : q ∈ A) := sub q'
  have hit (q) (q' : q ∈ A) (bq : Red (f q)) : Red (M.L q (z B)) := by rwa [eq q q']
  refine bad B ⟨l,mem _ (by simp [A]),t,mem _ (by simp [A]),(eq l (by simp [A])).trans s,
    hit t (by simp [A]) d,v,fun q q' ↦ mem q (by simp [A,q']),?_,
    h,mem _ (by simp [A]),p,mem _ (by simp [A]),
    fun q q' ↦ top q (Finset.mem_insert_of_mem q'),lh,th,hit h (by simp [A]) wh,hp,pl,
    (eq p (by simp [A])).trans (mid p hp pl)⟩
  intro q q' lq tq
  obtain ⟨rq,u'⟩ := tail q lq tq
  exact ⟨hit q (by simp [A,q']) rq,fun o i' qh ol ↦
    (eq o (by simp [A,i'])).trans (u' o qh ol)⟩

/-- In the six-colour case the two blue contacts can be forced,
so the tail test applies without side hypotheses. -/
theorem catalogTailTest [Nonempty X] {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (k : Blue b) (T : X → X → Finset X) (F : Finset X) :
    let R := sound.repOfNetwork sat
    ExactPalette R 6 → ∃ G : Finset X, F ⊆ G ∧
      ∀ z ∉ G, NoPage R G z → TailTest R T F G b z := by
  classical
  intro R six
  obtain ⟨E,force⟩ := twoExits R six ∅
  obtain ⟨G,sub,test⟩ := tailTest R k T (F ∪ E)
  refine ⟨G,Finset.subset_union_left.trans sub,fun z out no ↦ ?_⟩
  have inc : E ⊆ G := Finset.subset_union_right.trans sub
  obtain ⟨⟨x,i,_,a,_⟩,⟨y,j,_,c,_⟩⟩ := force z (fun h ↦ out (inc h))
    (fun s t h u ↦ no s t ⟨inc h.1,h.2⟩ ⟨inc u.1,u.2⟩)
  have both (d) (r : Blue d) : ∃ p ∈ F ∪ E, R.L p z = d := by
    rcases r with rfl|rfl
    · exact ⟨x,Finset.mem_union_right _ i,a⟩
    exact ⟨y,Finset.mem_union_right _ j,c⟩
  obtain ⟨l,lg,t,tg,o,p,q,r,u,h,hg,v,vg,hi,m⟩ :=
    test z out no (both b k) (both _ (br k))
  exact ⟨l,lg,t,tg,o,p,q,r,u,h,hg,v,vg,fun e g ↦ hi e (Finset.mem_union_left _ g),m⟩

end RACatalog.S0N2.RA79
