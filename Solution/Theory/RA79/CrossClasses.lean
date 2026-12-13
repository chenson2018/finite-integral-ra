/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossRows

/-!
# The vertices of the reduced crossing graph

A class is determined by its whole set of neighbours among the opposite
end probes. For a generic ordinary point of a probe, the set of probes it
hits agrees with this neighbourhood simultaneously at all opposite probes.
The only extra hypothesis used to get finiteness is joint separation.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H K L : Ultrafilter X}

def neighbours (M : code.Rep X) (b : ℕ) (H : Ultrafilter X) :=
  {L | AtEnd M (7 - b) L ∧ JointRed M H L}

def hitsAcross (M : code.Rep X) (b : ℕ) (x : X) :=
  {L | AtEnd M (7 - b) L ∧ ∀ᶠ y in L, Red (M.L x y)}

theorem neighbours_nonempty (M : code.Rep X) (k : Blue b) (H : Ultrafilter X) :
    (neighbours M b H).Nonempty := by
  obtain ⟨L,_,m⟩ := mixed (M := M) H k (show Red 1 from Or.inl rfl)
  exact ⟨L,m.lo,1,Or.inl rfl,m.hl⟩

theorem hitsAcross_inclusion (k : Blue b) {x y : X}
    (h : hitsAcross M b x ⊆ hitsAcross M b y) : ¬ Red (M.L x y) := by
  intro r
  obtain ⟨P,f,e⟩ := UnsignedEnd.extremeProbe (M := M) (br k) r x
  let Q := (PageCover.Probe.U X).map P.val
  have t : ∀ᶠ z in Q, M.L x z = M.L x y :=
    (EndColumn.read P x).mono fun _ a ↦ a.trans e
  have m : Q ∈ hitsAcross M b x := ⟨fun F ↦ f F, t.mono fun _ a ↦ a.symm ▸ r⟩
  obtain ⟨z,p,q⟩ := (t.and (h m).2).exists
  exact comparable M r rfl p q

theorem finiteHits [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    ∃ F : Finset X, (hitsAcross M b '' {x | Extreme M F b x}).Finite := by
  obtain ⟨F,s,_⟩ := finiteFarRows k sep
  let g (R : Set X) := {L : Ultrafilter X | AtEnd M (7 - b) L ∧ R ∈ L}
  refine ⟨F,(s.image g).subset ?_⟩
  rintro _ ⟨x,h,rfl⟩
  refine ⟨_,⟨x,h,rfl⟩,?_⟩
  ext L
  apply and_congr_right
  intro a
  exact ⟨fun (m : ∀ᶠ y in L, y ∈ farRow M F (7 - b) x) ↦ m.mono fun _ p ↦ p.2,
    fun m ↦ (a F).and m⟩

theorem generic_neighbours [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (hi : AtEnd M b H) :
    ∀ᶠ x in H, hitsAcross M b x = neighbours M b H := by
  classical
  obtain ⟨F,s⟩ := finiteHits k sep
  let S := hitsAcross M b '' {x | Extreme M F b x}
  have : Finite ↥S := s
  have one : ∀ᶠ x in H, ∃ R : ↥S, hitsAcross M b x = R.val :=
    (hi F).mono fun x p ↦ ⟨⟨_,x,p,rfl⟩,rfl⟩
  obtain ⟨R,t⟩ := Ultrafilter.eventually_exists_iff.mp one
  suffices eq : R.val = neighbours M b H from t.mono fun _ e ↦ e.trans eq
  ext L
  constructor
  · intro m
    obtain ⟨x,e,u⟩ := (t.and (read M H L)).exists
    rw [← e] at m
    obtain ⟨y,r,d⟩ := (m.2.and u).exists
    exact ⟨m.1,_,d ▸ r,separate M H L⟩
  rintro ⟨l,j⟩
  obtain ⟨W,_,a,c⟩ := sep H L hi l j
  obtain ⟨A,u,B,v,g⟩ := eventually_prod_iff.mp (redRectangle k hi l a c)
  obtain ⟨x,e,m⟩ := (t.and u).exists
  rw [← e]
  exact ⟨l,(show ∀ᶠ y in L, B y from v).mono fun _ p ↦ g m p⟩

theorem finite_neighbours [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    (neighbours M b '' {H | AtEnd M b H}).Finite := by
  obtain ⟨F,s⟩ := finiteHits k sep
  apply s.subset
  rintro _ ⟨H,h,rfl⟩
  exact ((h F).and (generic_neighbours k sep h)).exists

theorem comparable_neighbours [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (h : AtEnd M b H) (g : AtEnd M b K)
    (sub : neighbours M b H ⊆ neighbours M b K) :
    ∀ᶠ p in (H : Filter X) ×ˢ (K : Filter X), ¬ Red (M.L p.1 p.2) := by
  apply ((generic_neighbours k sep h).prod_mk (generic_neighbours k sep g)).mono
  rintro ⟨x,y⟩ ⟨a,c⟩
  apply hitsAcross_inclusion k
  change hitsAcross M b x ⊆ hitsAcross M b y
  rwa [a,c]

end RACatalog.S0N2.RA79.PairSamples
