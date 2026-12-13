/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Crossing
public import Solution.Theory.RA79.Tripartite
public import Solution.Theory.RA79.WallColour

/-!
# Extreme common neighbours of a wall in 79₈₃

Either some pair in a rich set has infinitely many common red neighbours
in that set, or all walls have low and high leaves. In the latter case a
return from a high leaf puts almost the entire wall in a new lower class.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

def ThinRich (M : code.Rep X) := ∀ A, Rich M A → ThinPairs M A

theorem ThinRich.dual (few : ThinRich M) : ThinRich (BlueDual.dual M) := by
  intro A r
  simpa only [ThinPairs,BlueDual.dual,BlueDual.red] using few A ((BlueDual.rich M).mp r)

namespace Frame

variable (P : Frame M) (few : ThinRich M)

include few in
theorem lowLeavesOfThin [Nonempty X] : ∃ p, P.LowLeaves p :=
  P.existsLowLeaves (few _ (P.colourRich (.inl rfl))) (few _ P.richW)
    (P.lowAvailableOfThin few)

include few in
theorem highLeavesOfThin [Nonempty X] : ∃ p, P.HighLeaves p := by
  obtain ⟨p,h⟩ := (BlueDual.reflect P).lowLeavesOfThin few.dual
  exact ⟨p,(P.dualLow _).mp h⟩

/-- At most two points of the old wall are outside the new lower class,
one on the new upper side and one in the new wall. -/
structure BelowWall (Q : Frame M) : Prop where
  ll : Set.Subsingleton {x | P.forward.L x ∧ Q.forward.L x}
  wh : Set.Subsingleton {x | P.W x ∧ Q.forward.H x}
  ww : Set.Subsingleton {x | P.W x ∧ Q.W x}
  contacts : Q.LowContacts
  supply : ∀ F : Finset X, ∃ l, P.forward.L l ∧
    (∀ x ∈ F, Q.forward.L x → Red (M.L x l)) ∧
    ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4

include few in
/-- Take a high wall neighbour and use the missing wall sign at this
neighbour to choose the low point of the return in L. -/
theorem belowWallOfThin [Nonempty X] : ∃ Q : Frame M, P.BelowWall Q := by
  classical
  obtain ⟨p,_,get⟩ := P.highLeavesOfThin few
  have pick (F : Finset X) : ∃ l h w, Return M F l h w ∧ P.forward.L l ∧ P.W h := by
    obtain ⟨h,wh,_,hi⟩ := get F
    obtain ⟨d,rd,no⟩ := P.wall h wh
    obtain ⟨E,rule⟩ := P.forward.control rd no
    obtain ⟨l,hl,lo⟩ := extreme M rd (.inr rfl) h (E ∪ F)
    have ll := ((rule l hl).1 (fun _ m ↦ lo _ (Finset.mem_union_left _ m))).1
    have r : Red (M.L h l) := hl.symm ▸ rd
    obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) r
    exact ⟨l,h,w,⟨reverseRed M r,hw,wl,fun _ m ↦ lo _ (Finset.mem_union_right _ m),hi⟩,ll,wh⟩
  choose l h w ret old wh using pick
  obtain ⟨Q,hit⟩ := frameOfReturns M l h w ret
  have fl : ThinPairs M P.forward.L := few _ (P.colourRich (.inl rfl))
  have fw := few _ P.richW
  refine ⟨Q,P.oneLower Q ret old hit fl,?_,
    P.oneWall Q ret old hit fl fw (Q.lowAvailableOfThin few),Q.lowContactsOfReturns ret hit,?_⟩
  · apply fw.oneMeet
    intro F
    obtain ⟨D,s,e⟩ := hit F
    refine ⟨h D,fun m ↦ ?_,wh D,fun x m b ↦ ((ret D).sides (s m)).2 ((e _ m).trans b)⟩
    have := (ret D).high _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  intro F
  obtain ⟨D,s,e⟩ := hit F
  exact ⟨l D,old D,fun x m b ↦ ((ret D).sides (s m)).1 ((e _ m).trans b),
    fun x m ↦ (ret D).low _ (s m)⟩

namespace BelowWall

variable {P Q : Frame M} (r : P.BelowWall Q)

include r in
theorem exceptions : ∃ E : Finset X, E.card ≤ 2 ∧ ∀ x, P.W x → x ∉ E → Q.forward.L x := by
  classical
  have one {A : Set X} (a : A.Subsingleton) : a.finite.toFinset.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact a (a.finite.mem_toFinset.mp hx) (a.finite.mem_toFinset.mp hy)
  refine ⟨_,(Finset.card_union_le _ _).trans (Nat.add_le_add (one r.wh) (one r.ww)),?_⟩
  intro x w n
  apply (Q.forward.cover x).resolve_right
  rintro (h | h)
  · exact n (Finset.mem_union_left _ (r.wh.finite.mem_toFinset.mpr ⟨w,h⟩))
  exact n (Finset.mem_union_right _ (r.ww.finite.mem_toFinset.mpr ⟨w,h⟩))

include r in
/-- Without a half-graph the new frame is necessarily forward. -/
theorem orientation (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    {p} (g : P.HighLeaves p) : Q.b = 3 := by
  classical
  rcases Q.blue with a|a
  · exact a
  obtain ⟨E,_,e⟩ := r.exceptions
  obtain ⟨F,t⟩ := Q.excludeHighTest none
  obtain ⟨h,w,_,s⟩ := g.2 (E ∪ F)
  have out : h ∉ E := by
    intro m
    have := s h (Finset.mem_union_left _ m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have u : Q.f h = 3 := e h w out
  have v := t h (fun _ m ↦ by rw [a]; exact s _ (Finset.mem_union_right _ m))
  rcases (Q.cover h).resolve_right (fun q ↦ q.elim v (fun z ↦ by
      have := Q.fw h z
      unfold Red at this
      omega)) with l
  have := Q.fl h l
  omega

end BelowWall

include few in
/-- Every finite sample of the wall outside at most two points can
be seen in red by an arbitrarily low point of L. -/
theorem lowWallTest [Nonempty X] :
    ∃ E : Finset X, E.card ≤ 2 ∧ ∀ F : Finset X, ∃ l, P.forward.L l ∧
      (∀ x ∈ F, P.W x → x ∉ E → Red (M.L x l)) ∧
      ∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4 := by
  obtain ⟨_,r⟩ := P.belowWallOfThin few
  obtain ⟨E,m,b⟩ := r.exceptions
  refine ⟨E,m,fun F ↦ ?_⟩
  obtain ⟨l,ll,a,lo⟩ := r.supply F
  exact ⟨l,ll,fun x h w n ↦ a x h (b x w n),lo⟩

include few in
theorem highWallTest [Nonempty X] :
    ∃ E : Finset X, E.card ≤ 2 ∧ ∀ F : Finset X, ∃ h, P.forward.H h ∧
      (∀ x ∈ F, P.W x → x ∉ E → Red (M.L x h)) ∧
      ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3 := by
  obtain ⟨E,m,a⟩ := (BlueDual.reflect P).lowWallTest few.dual
  refine ⟨E,m,fun F ↦ ?_⟩
  obtain ⟨h,hh,b,hi⟩ := a F
  refine ⟨h,(BlueDual.low P _).mp hh,fun x t w n ↦ (BlueDual.red _).mp (b x t w n),?_⟩
  intro t u
  rcases hi t u with r|e
  · exact .inl ((BlueDual.red _).mp r)
  exact .inr ((BlueDual.invol _).symm.trans (congrArg BlueDual.swap e))

end Frame

def PairedLayers (M : code.Rep X) := ∃ I : Finset X, I.card = 2 ∧ Layers M I

theorem thinOrPair (M : code.Rep X) : ThinRich M ∨ PairedLayers M := by
  classical
  by_cases h : ThinRich M
  · exact .inl h
  unfold ThinRich ThinPairs at h
  push Not at h
  obtain ⟨A,r,x,y,ax,ay,ne,inf⟩ := h
  right
  refine ⟨{x,y},by simp [ne],(layers_iff M _).mpr ⟨A,r,?_,?_⟩⟩
  · simp [ax,ay]
  simpa [Finset.forall_mem_insert] using inf

theorem catalogWallExtremes {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    PairedLayers R ∨ ∀ P : Frame R, (∃ p, P.LowLeaves p) ∧ (∃ p, P.HighLeaves p) ∧
      ∃ Q, P.BelowWall Q := by
  have : Nonempty X := ⟨root⟩
  rcases thinOrPair (sound.repOfNetwork sat) with few | pair
  · exact .inr fun P ↦ ⟨P.lowLeavesOfThin few,P.highLeavesOfThin few,P.belowWallOfThin few⟩
  exact .inl pair

end RACatalog.S0N2.RA79
