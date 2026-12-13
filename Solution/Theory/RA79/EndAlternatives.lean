/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedExceptions
public import Solution.Theory.RA79.FiveEnds
public import Solution.Theory.RA79.NoSixCycle
public import Solution.Theory.RA79.JointNumbering

/-! # A red half-graph or infinitely many limits at one end -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PageCover Deletion

namespace PageCover
variable {X : Type*} {M : code.Rep X}

/-- The argument of b indicates the end of B. In either orientation
only B can be the centre of a sampled return. -/
def OnlyCentre (M : code.Rep X) (b : ℕ) (A B C : X → Prop) :=
  if b = 3 then Sampling M A B C false ∧ ¬ ∃ D, Sampling M A B D true
  else Sampling M B A C true ∧ ¬ ∃ D, Sampling M B A D false

/-- An accumulation at the opposite centre, with the endpoints retained
so that the ordered array can be extracted. -/
def EndAccumulation (M : code.Rep X) :=
  ∃ b A B C, Blue b ∧ EndLimit M A (7 - b) ∧ EndLimit M B b ∧ From M A B ∧
    OnlyCentre M b A B C ∧ Accumulation M b A B C

theorem endSetupOrAccumulation (free : ∀ x y c e, ¬ HalfGraph M x y c e)
    (finite : ∀ b, Blue b → Set.Finite {I : Vertex M | I.EndAt b}) :
    EndSetup M ∨ EndAccumulation M := by
  classical
  by_cases h : EndAccumulation M
  · exact .inr h
  refine .inl ⟨finite,fun {A B} a l adj first ↦ ?_⟩
  cases first
  · by_contra fail
    obtain ⟨C,s,p⟩ := (highCentreOrAccumulation free a l adj).resolve_left fail
    exact h ⟨4,B,A,C,.inr rfl,l,a,(contact free a.limit l.limit).mp adj,
      by simp [OnlyCentre,s,fail],p⟩
  by_contra fail
  obtain ⟨C,s,p⟩ := (lowCentreOrAccumulation free a l adj).resolve_left fail
  exact h ⟨3,A,B,C,.inl rfl,a,l,adj,by simp [OnlyCentre,s,fail],p⟩

/-- The finite ascent rules out simultaneous sampling at both ends.
There is no restriction on the signs or the number of interior limits. -/
theorem finiteEndsAccumulate [Nonempty X] (free : ∀ x y c e, ¬ HalfGraph M x y c e)
    (finite : ∀ b, Blue b → Set.Finite {I : Vertex M | I.EndAt b}) :
    EndAccumulation M :=
  (endSetupOrAccumulation free finite).resolve_left (fun fin ↦ Vertex.noEndSetup free fin)

/-- Finiteness of the two ends alone suffices for the contradiction.
No restriction is imposed on the interior limits. -/
theorem infiniteEnd [Nonempty X] (free : ∀ x y c e, ¬ HalfGraph M x y c e) :
    ∃ b, Blue b ∧ Set.Infinite {I : Vertex M | I.EndAt b} := by
  by_contra! h
  exact Vertex.noFiniteEnds free h

namespace Vertex

variable (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- If the mixed neighbours of I do not contain an edge, a whole
direction is absent. It still occurs in simultaneous samples. -/
theorem missingLink {I : Vertex M} {b : ℕ} (G : Diagram M)
    (blue : Blue b) (i : I.EndAt (7 - b)) (n : ¬ I.HasLink b) :
    Set.Infinite {P : Vertex M | P.EndAt b} ∧ ¬ I.Active b ∧
    ∃ d, Red d ∧ (∀ P : Vertex M, P.EndAt b → I.Adj P → G.label I P ≠ d) ∧
      ∃ P E : Vertex M, P.EndAt b ∧ Bridge I P E b d := by
  refine ⟨fun sm ↦ n (linkAtFinite free sm blue i),?_,?_⟩
  · rintro ⟨_,_,p,m⟩
    exact n (m.hasLink free blue i p)
  have lack : ∃ d, Red d ∧ ∀ P : Vertex M, P.EndAt b → I.Adj P → G.label I P ≠ d := by
    by_contra! h
    obtain ⟨P,p,ip,a⟩ := h 1 (.inl rfl)
    obtain ⟨Q,q,iq,c⟩ := h 2 (.inr rfl)
    refine n ⟨P,Q,p,q,ip,iq,(G.fullLink free blue i p q ip iq).mpr ?_⟩
    unfold Diagram.arrow
    omega
  obtain ⟨d,r,no⟩ := lack
  obtain ⟨P,p,j⟩ := i.jointEdge blue r
  obtain ⟨E,m⟩ := j.bridge free blue r (fun e ↦ no P p e (j.sign free blue i p r e G))
  exact ⟨d,r,no,P,E,p,m⟩

include free in
/-- The colour alternatives require no cardinality bound. The remaining
case supplies a specific inactive vertex and a missed simultaneous edge. -/
theorem endCases [Nonempty X] (G : Diagram M) :
    (∃ (b : ℕ) (I : Vertex M), Blue b ∧ I.EndAt (7 - b) ∧ ¬ I.HasLink b ∧
      Set.Infinite {P : Vertex M | P.EndAt b} ∧ ¬ I.Active b ∧
      ∃ d, Red d ∧ (∀ P : Vertex M, P.EndAt b → I.Adj P → G.label I P ≠ d) ∧
        ∃ P E : Vertex M, P.EndAt b ∧ Bridge I P E b d) ∨
    (LinkedEnds M ∧ ((∃ f g, TwoColours M 4 f ∧ TwoColours M 3 g) ∨
      (TriangleAt M 4 ∧ ∃ k, EndNumbering G k))) := by
  by_cases links : LinkedEnds M
  · refine .inr ⟨links,?_⟩
    by_cases t : TriangleAt M 4
    · exact .inr ⟨t,endNumberingOfTriangle free links G t⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨_,i,_⟩ := signedEnd (M := M) (show Blue 4 from .inr rfl) x (.inl rfl)
    obtain ⟨_,j,_⟩ := signedEnd (M := M) (show Blue 3 from .inl rfl) x (.inl rfl)
    obtain ⟨f,c⟩ := endColours free links (show Blue 4 from .inr rfl) j
    obtain ⟨g,d⟩ := endColours free links (show Blue 3 from .inl rfl) i
    exact .inl ⟨f,g,⟨c,t⟩,d,mt (sameTriangleStatus free links (show Blue 3 from .inl rfl)).mp t⟩
  unfold LinkedEnds at links
  push Not at links
  obtain ⟨b,blue,I,i,n⟩ := links
  exact .inl ⟨b,I,blue,i,n,missingLink free G blue i n⟩

end Vertex

end PageCover

/-- Without a red half-graph, infinitely many distinct limiting red
neighbourhoods occur at a single end. -/
theorem catalogEndAlternatives {X : Type*} {N : AtomicNetwork ra79 X}
    (sat : N.Saturated) (root : X) :
    let M := sound.repOfNetwork sat
    (∃ x y c e, HalfGraph M x y c e) ∨
      ∃ b, Blue b ∧ Set.Infinite {I : Vertex M | I.EndAt b} := by
  let : Nonempty X := ⟨root⟩
  dsimp only
  by_cases h : ∃ x y c e, HalfGraph (sound.repOfNetwork sat) x y c e
  · exact .inl h
  push Not at h
  exact .inr (infiniteEnd h)

/-- Without an unsigned red half-graph, one end is infinite and
each end has at least five limits. Some mixed edge has a common
neighbour at each end. -/
theorem catalogEndStructure {X : Type*} {N : AtomicNetwork ra79 X}
    (sat : N.Saturated) (root : X) :
    let M := sound.repOfNetwork sat
    (∃ x y c e, HalfGraph M x y c e) ∨
      (∃ b, Blue b ∧ Set.Infinite {I : Vertex M | I.EndAt b}) ∧
      (∀ b, Blue b → Vertex.FiveAt M b) ∧ Vertex.MixedDiamond M := by
  let : Nonempty X := ⟨root⟩
  dsimp only
  by_cases h : ∃ x y c e, HalfGraph (sound.repOfNetwork sat) x y c e
  · exact .inl h
  push Not at h
  exact .inr ⟨infiniteEnd h,fun _ blue ↦ Vertex.fiveAtEachEnd h blue,Vertex.mixedDiamond h⟩

end RACatalog.S0N2.RA79
