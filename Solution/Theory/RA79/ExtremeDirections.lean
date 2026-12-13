/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeColumn

/-! # Keeping an extreme chain and a reversed chain in the same half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b c : ℕ} {f : X → ℕ}

/-- If the first column ascends in the direction b, test whether
the extreme points see that column in the same direction. -/
theorem FirstColumn.alternatives (a : FirstColumn M A B f c) (k : Blue b)
    (y : EndFrom M B (fun z ↦ ¬ A z) b) (dis : ∀ x, A x → ¬ B x) :
    EarlierExtreme M B b ∨ EndFrom M B (fun z ↦ ¬ A z ∧ (c ≠ b ∨ f z = b)) b := by
  classical
  by_cases e : c = b
  · subst c
    by_cases h : EndFrom M B (fun z ↦ ¬ A z ∧ f z = 7 - b) b
    · exact .inl (a.rotate k h dis)
    obtain ⟨E,u⟩ := not_forall.mp h
    right
    intro F
    obtain ⟨z,o,q,t,v⟩ := y (F ∪ E)
    refine ⟨z,fun i ↦ o (by simp [i]),⟨q,.inr ?_⟩,fun x i ↦ t x (by simp [i]),
      fun x i ↦ v x (by simp [i])⟩
    by_contra n
    have := a.outside q
    exact u ⟨z,fun i ↦ o (by simp [i]),⟨q,by omega⟩,fun x i ↦ t x (by simp [i]),
      fun x i ↦ v x (by simp [i])⟩
  right
  intro F
  obtain ⟨z,o,q,t,v⟩ := y F
  exact ⟨z,o,⟨q,.inl e⟩,t,v⟩

theorem FirstColumn.forcedAtEnd (a : FirstColumn M A B f c)
    (nm : ¬ MixedHalf M) (nr : ¬ RootInExtension M) (k : Blue b)
    (x : From M A B) (y : EndFrom M B (fun z ↦ ¬ A z) b)
    (h : ¬ EarlierExtreme M B b) :
    c = b ∧ EndForces M B (fun z ↦ ¬ A z → f z = b) b := by
  have e := a.direction y nm
  subst c
  refine ⟨rfl, ?_⟩
  have dis (z) (p : A z) (q : B z) : False :=
    nr (AnchoredHalf.extension (x.sharedRoot y.fromSupport p q))
  by_contra bad
  unfold EndForces at bad
  push Not at bad
  apply h
  apply a.rotate k _ dis
  intro F
  obtain ⟨z,o,t,n,v⟩ := bad F
  have := a.outside n
  exact ⟨z,o,⟨n,by omega⟩,fun w m ↦ (t w m).1,fun w m ↦ (t w m).2⟩

theorem FirstColumn.outsideBoth (a : FirstColumn M A B f c)
    (nm : ¬ MixedHalf M) (nr : ¬ RootInExtension M) (k : Blue b)
    (x : From M A B) (y : EndFrom M B (fun z ↦ ¬ A z) b)
    (h : ¬ EarlierExtreme M B b) {z : X} (na : ¬ A z) (nb : ¬ B z) : f z = b := by
  classical
  obtain ⟨F,t⟩ := (a.forcedAtEnd nm nr k x y h).2
  obtain ⟨w,o,n,u,v⟩ := y (insert z F)
  have fw := t w (fun m ↦ o (by simp [m])) (fun r m ↦ ⟨u r (by simp [m]),v r (by simp [m])⟩) n
  have zw := (v z (by simp)).resolve_left (mt (u z (by simp)).mpr nb)
  obtain ⟨s,_,_,p,_,g⟩ := a {z,w}
  rw [← g z (by simp)]
  exact step M k zw ((g w (by simp)).trans fw) (mt (p z (by simp)).mpr na)

/-- The limits and the extreme direction are fixed before any extra
tests are chosen. The side sampled at the end is also fixed. -/
def DirectedAsymmetry (M : code.Rep X) (A B : X → Prop) (b : ℕ) :=
  (EndFrom M A B b ∧ From M B (fun z ↦ ¬ A z)) ∨
  ∃ f c, FirstColumn M A B f c ∧
    EndFrom M B (fun z ↦ ¬ A z ∧ (c ≠ b ∨ f z = b)) b

theorem forcedDirectedAsymmetry [Nonempty X] (M : code.Rep X) (nr : ¬ RootInExtension M) :
    ∃ A B b, Blue b ∧ DirectedAsymmetry M A B b := by
  obtain ⟨A,B,b,k,x,y⟩ := forcedLater M nr
  have dis (z) (a : A z) (p : B z) : False :=
    nr (AnchoredHalf.extension (x.sharedRoot y.fromSupport a p))
  obtain ⟨f,c,h⟩ := x.firstColumn
  rcases h.alternatives k y dis with ⟨W,v⟩|t
  · exact ⟨B,W,b,k,.inl v⟩
  exact ⟨A,B,b,k,.inr ⟨f,c,h,t⟩⟩

theorem DirectedAsymmetry.realize (h : DirectedAsymmetry M A B b)
    (extra : Finset X → Finset X) (keep : ∀ F, F ⊆ extra F) :
    ∃ (x y : ℕ → X) (a l c d : ℕ) (F G : ℕ → Finset X),
      OrderedHalfGraph M x y a l c d ∧ (c ≠ l ∨ d ≠ l) ∧
      (∀ i j, i < j → (x i ∈ F j ∧ y i ∈ F j) ∧ x i ∈ G j ∧ y i ∈ G j) ∧
      (∀ i, Tracks M A B extra (F i) (x i) ∧ Tracks M B (fun z ↦ ¬ A z) extra (G i) (y i)) ∧
      ((c = b ∧ l = 7 - b ∧ ∀ i, ExtremeOver M b extra (F i) (x i)) ∨
       (d = b ∧ ∀ i, ExtremeOver M b extra (G i) (y i))) := by
  classical
  rcases h with ⟨u,v⟩|⟨f,c,u,v⟩
  · obtain ⟨x,y,a,l,c,d,F,G,o,t,m⟩ := (u.trackExtreme extra).asymmetric (v.track extra)
    have e := (t 1).1.2 _ (keep _ (m 0 1 (by decide)).1.1)
    have w := (t 1).1.2 _ (keep _ (m 0 1 (by decide)).1.2)
    rw [(o.chains 0 1 (by decide)).1] at e
    rw [flip M o.blue (o.late 1 0 (by decide))] at w
    have := o.first
    have := o.blue
    unfold Red at e w
    exact ⟨x,y,a,l,c,d,F,G,o,.inl (by omega),m,fun i ↦ ⟨(t i).1.1,(t i).2⟩,
      .inl ⟨by omega,by omega,fun i ↦ (t i).1.2⟩⟩
  have sx : Samples M A B (fun F z ↦ Tracks M A B extra F z ∧ f z = c ∧
      ∀ t ∈ F, M.L t z = f t) := by
    intro F
    obtain ⟨z,o,p,t,r,w⟩ := u (extra F)
    exact ⟨z,fun m ↦ o (keep F m),p,fun x m ↦ t x (keep F m),⟨p,o,t⟩,
      r,fun x m ↦ w x (keep F m)⟩
  have sy : Samples M B (fun z ↦ ¬ A z) (fun F z ↦ Tracks M B (fun z ↦ ¬ A z) extra F z ∧
      (c ≠ b ∨ f z = b) ∧ ExtremeOver M b extra F z) := by
    intro F
    obtain ⟨z,o,⟨p,r⟩,t,w⟩ := v (extra F)
    exact ⟨z,fun m ↦ o (keep F m),p,fun x m ↦ t x (keep F m),⟨p,o,t⟩,r,w⟩
  obtain ⟨x,y,a,l,i,j,F,G,o,t,m⟩ := sx.asymmetric sy
  obtain ⟨⟨v,w⟩,_,s⟩ := m 0 1 (by decide)
  have e := (t 1).1.2.2 _ v
  have g := (t 1).1.2.2 _ w
  have r := (t 1).2.2.2 _ (keep _ s)
  have := (t 0).2.2.1
  rw [(o.chains 0 1 (by decide)).1,(t 0).1.2.1] at e
  rw [flip M o.blue (o.late 1 0 (by decide))] at g
  rw [(o.chains 0 1 (by decide)).2] at r
  have := o.second
  unfold Red at r
  exact ⟨x,y,a,l,i,j,F,G,o,by omega,m,fun n ↦ ⟨(t n).1.1,(t n).2.1⟩,
    .inr ⟨by omega,fun n ↦ (t n).2.2.2⟩⟩

/-- The first alternative permits an extension. In the second the
limits and all the half-graphs live in the original network. -/
theorem catalogExtremeDirections {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    RootInExtension R ∨ ∃ A B b, Blue b ∧ DirectedAsymmetry R A B b := by
  let : Nonempty X := ⟨root⟩
  exact or_iff_not_imp_left.mpr (forcedDirectedAsymmetry _)

end RACatalog.S0N2.RA79
