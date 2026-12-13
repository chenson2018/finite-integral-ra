/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IncidenceCount

/-!
# Counting incoming incidences without a hypothesis on the size of the ends

A low support receives at most four lines from high probes, counting
each twice if its two low targets coincide.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn Filter
variable {X I : Type*} {M : code.Rep X} {b : ℕ} {x : X} {j : Index M (7 - b)}

theorem redAtIndex {i : Index M b} (hx : i.val x) : Red ((atPoint M x).L (pick i)) := by
  rw [← picked i] at hx
  obtain ⟨_,u,e⟩ := (hx.and (read (pick i) x)).exists
  change Red (col (pick i) x)
  exact e ▸ u

theorem Hits.red {i : Index M b} (h : Hits i j) : Red ((pick i).L (pick j)) := by
  apply (pick j).tests.hit.mpr
  rwa [picked j]

variable (k : Blue b) (no : ¬ FixedAnchor M b)

include k no in
theorem Hits.unique {a d : Index M b} (ha : Hits a j) (hd : Hits d j)
    (u : j.val x) (v : a.val x) (w : d.val x) : a = d := by
  have m := (cycle (redAtIndex v) (redAtIndex u) ha.red).1
  have n := (cycle (redAtIndex w) (redAtIndex u) hd.red).1
  have r := redAtIndex v
  have s := redAtIndex w
  have eq : (atPoint M x).L (pick d) = (atPoint M x).L (pick a) := by
    unfold Red at r s
    omega
  exact UnsignedEnd.ext (fixedUnique k no (far a) (far d) x (redAtIndex v) rfl eq)

/-- Any ordinary point isolated in the low support misses all the
incoming high supports. -/
theorem Hits.miss {i : Index M b} (h : Hits i j)
    (one : ∀ y, Red (M.L x y) → ¬ j.val y) : ¬ i.val x := by
  intro m
  rw [← picked i] at m
  obtain ⟨_,r,v⟩ := (m.and h).exists
  exact one _ r v

variable [Fintype I] {f : I → Index M b}
  (inj : Function.Injective f) (hit : ∀ i, Hits (f i) j)

open Classical in
private noncomputable def indices (f : I → Index M b) (x : X) :=
  Finset.univ.filter fun i ↦ (f i).val x

private theorem memIndices (i : I) : i ∈ indices f x ↔ (f i).val x := by
  simp [indices]

include k no inj in
private theorem sizeIndices (x : X) : (indices f x).card ≤ 2 := by
  classical
  have bound := fixedAtMostTwo k no (fun i ↦ far (f i))
    (fun _ _ h ↦ inj (UnsignedEnd.ext h)) x
  refine (Finset.card_le_card ?_).trans bound
  intro i m
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [picked]; exact (memIndices i).mp m⟩

variable (C : ∀ i, IncidenceCut (f i) j)

open Classical in
/-- All points above the middle of cut i must lie in every support
whose index belongs to this set. -/
private noncomputable def required (i : I) :=
  Finset.univ.filter fun a ↦ ∀ z, (C i).upper z → (f a).val z

private theorem reqSelf (i : I) : i ∈ required C i := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(C i).high⟩

private theorem contains {i : I} (h : (C i).upper x) :
    required C i ⊆ indices f x := by
  classical
  intro a u
  exact (memIndices a).mpr ((Finset.mem_filter.mp u).2 x h)

include k in
private theorem reqOfLower {i a : I}
    (l : ∀ᶠ r in U X, (C i).lower ((pick (f a)).val r)) :
    a ∈ required C i := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z m ↦ ?_⟩
  obtain ⟨r,u,_,t⟩ := (l.and ((far (f a)).ext k {z})).exists
  obtain ⟨e,d⟩ := t z (Finset.mem_singleton_self _)
  rw [← picked (f a)]
  exact e.mpr (d.resolve_right ((C i).order z _ m u))

include k no inj hit in
private theorem reqRow (a : I) :
    ∃ P T : Finset I, P.card ≤ 1 ∧ T.card ≤ 2 ∧
      ∀ i, a ∈ required C i ∨ required C i ⊆ P ∨ required C i ⊆ T := by
  classical
  let p := pick (f a)
  let G (x : X) := j.val x ∧ ∀ i, ((C i).lower x → a ∈ required C i) ∧
    ((C i).W x ↔ ∀ᶠ r in U X, (C i).W (p.val r))
  have many : ∀ᶠ r in U X, G (p.val r) := by
    apply (hit a).and
    apply eventually_all.mpr
    intro i
    apply Eventually.and
    · by_cases l : ∀ᶠ r in U X, (C i).lower (p.val r)
      · exact Eventually.of_forall fun _ _ ↦ reqOfLower k C l
      exact (Ultrafilter.eventually_not.mpr l).mono fun _ v l ↦ (v l).elim
    by_cases w : ∀ᶠ r in U X, (C i).W (p.val r)
    · exact w.mono fun _ v ↦ iff_of_true v w
    exact (Ultrafilter.eventually_not.mpr w).mono fun _ v ↦ iff_of_false v w
  obtain ⟨x,y,t,_,_,_,_,gx,gy,_,_,yt,_,_,_,_,tx,_,_,_⟩ :=
    markedSix (fun i ↦ (C i).block) (fun _ ↦ idxBlock (br k) j)
      ((far (f a)).fresh k) (P := G) many
  have nt := (idxBlock (br k) j).forbids yt tx gy.1
  refine ⟨indices f x,indices f t,Finset.card_le_one.mpr ?_,sizeIndices k no inj t,?_⟩
  · intro i u h v
    exact inj (Hits.unique k no (hit i) (hit h) gx.1 ((memIndices i).mp u) ((memIndices h).mp v))
  intro i
  rcases (C i).cover x with l|u|w
  · exact .inl ((gx.2 i).1 l)
  · exact .inr (.inl (contains C u))
  have wy := (gy.2 i).2.mpr ((gx.2 i).2.mp w)
  have up := ((C i).cover t).resolve_left (fun l ↦ nt ((C i).low t l) gx.1)
  exact .inr (.inr (contains C (up.resolve_right
    (fun m ↦ (C i).block.forbids yt tx wy m w))))

include k no inj hit in
/-- For any list of different high supports hitting j, count twice those
whose late samples have no red neighbour in j. -/
theorem incomingCapacity [Nonempty X] (D : Finset I)
    (one : ∀ a ∈ D, ∀ᶠ r in U X, ∀ y, Red (M.L ((pick (f a)).val r) y) → ¬ j.val y) :
    Fintype.card I + D.card ≤ 4 := by
  classical
  let C (i : I) := Classical.choice ((hit i).separate k)
  have size (i : I) : (required C i).card ≤ 2 := by
    obtain ⟨z,u⟩ := (C i).outside k
    exact (Finset.card_le_card (contains C u)).trans (sizeIndices k no inj z)
  let T : IncidenceCount I := ⟨required C,reqSelf C,size,reqRow k no inj hit C⟩
  apply T.capacity D
  intro a m i
  apply reqOfLower k C
  apply (one a m).mono
  intro r v
  exact ((C i).cover _).resolve_right fun e ↦
    e.elim (mt ((C i).high _) ((hit i).miss v)) ((C i).isolated k v)

end RACatalog.S0N2.RA79.UnsignedEnd
