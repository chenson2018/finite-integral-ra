/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleParts
public import Solution.Theory.RA79.SingleSink
public import Solution.Theory.RA79.SingleExtend

/-! # Sharing a colour with shifted upper points -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}
include k cov cut ind apart disj wy hz lx

/-- Shifted upper points and the lower nonsources, including the
double-returning contacts of the distinguished class, share a colour. -/
theorem shiftFree (six : ExactPalette M 6) (r : Red d)
    (a : SignedCover M L H W b (3 - d) A) (c : SignedCover M H L W (7 - b) d B)
    (reg : RegularSide M L W (7 - b) B) :
    Independent M (fun v ↦ Shift M L H W A b d v ∨
      (Rest M L W (7 - b) d v ∧ ((HasPrev M L W b d v ∧ ¬ MeetsClass M H A v) ∨
        (MeetsClass M H A v ∧ Both M L W b v)))) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  have orient {u v} (e : Red (M.L u v)) : M.L u v = d ∨ M.L v u = d := by
    by_cases g : M.L u v = d
    · exact .inl g
    exact .inr ((rev (rr r) (show M.L u v = 3 - d by unfold Red at e r; omega)).trans (rd r))
  have inside {u} (l : Rest M L W (7 - b) d u) : B u :=
    by_contra fun n ↦ l.2 (c.sign u l.1 n)
  have prev {u} (l : Rest M L W (7 - b) d u) (m : HasPrev M L W b d u) :
      Outside M L W (7 - b) u := by
    obtain ⟨v,g,e⟩ := m
    refine ⟨l.1,fun rep ↦ l.2 ⟨l.1,rep,?_,?_⟩⟩
    · have ret := reg u ⟨l.1,rep⟩ (inside l) v g.1 (inside g) _ (rr r) (rev r e)
      rwa [rd r] at ret
    exact noFullCore (br k) swap rc ind disj apart wy lx hz six ⟨l.1,rep⟩
  let S := fun v ↦ Rest M L W (7 - b) d v ∧
    ((HasPrev M L W b d v ∧ ¬ MeetsClass M H A v) ∨ (MeetsClass M H A v ∧ Both M L W b v))
  have lower {u v} (f : S u) (g : S v) (e : M.L u v = d) : False := by
    rcases f.2 with ⟨⟨t,l,m⟩,_⟩|⟨⟨i,hi,n,iu⟩,_⟩
    · exact BlockPath c.block r m e (inside l) (inside f.1) (inside g.1)
    rcases orient iu with h|h
    · exact (singleSink k cov cut ind apart disj wy hz lx r (a.sign i hi n) f.1.1 h).2.2
        v (prev g.1 ⟨u,f.1,e⟩) e
    have s := singleContact k cov cut ind apart disj wy hz lx six (rr r)
      (a.sign i hi n) f.1.1 (rev r h)
    rw [rd r] at s
    exact f.1.2 s
  have cross {u v} (f : Shift M L H W A b d u) (g : S v) (e : Red (M.L u v)) : False := by
    obtain ⟨hu,_,no,p,s,up⟩ := f
    rcases orient up with h|h
    · have sp : Single M L W (7 - b) (3 - (3 - d)) p := by rwa [rd r]
      have ph := rev r h
      have out := (singleSink (br k) swap rc ind disj apart wy lx hz (rr r) sp hu ph).1
      rw [bd k] at out
      have ov : Outside M L W (7 - b) v := by
        rcases g.2 with m|m
        · exact prev g.1 m.1
        refine ⟨g.1.1, fun rep ↦ ?_⟩
        have miss := noFullCore (br k) swap rc ind disj apart wy lx hz six
          (h := v) ⟨g.1.1,rep⟩
        rw [bd k] at miss
        exact miss m.2
      obtain ⟨uv,nu,nv⟩ := singleSinkContact (br k) swap rc ind disj apart wy lx hz
        (rr r) sp hu ph ov e
      rw [bd k] at nv
      obtain ⟨⟨t,l,m⟩,_⟩ := g.2.resolve_right (fun b ↦ nv b.2)
      have block := (singleExtend (br k) swap rc ind disj apart wy lx hz six r c
        (p := u) (by rwa [bd k]) nu s ph).1
      exact BlockPath block r m ((rev (rr r) uv).trans (rd r))
        (.inl ⟨l.1,inside l⟩) (.inl ⟨g.1.1,inside g.1⟩) (.inr rfl)
    exact no (singleSource k cov cut ind apart disj wy hz lx six r a s hu h)
  intro u v f g e
  rcases f with f|f <;> rcases g with g|g
  · rcases orient e with h|h
    · exact f.2.2.1 ⟨v,g.1,g.2.1,h⟩
    exact g.2.2.1 ⟨u,f.1,f.2.1,h⟩
  · exact cross f g e
  · exact cross g f (reverseRed M e)
  exact (orient e).elim (lower f g) (lower g f)

end RACatalog.S0N2.RA79.IndependentCut
