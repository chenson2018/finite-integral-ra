/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailForcing
public import Solution.Theory.RA79.ReturnMatching

/-!
# Three points hit all but one support in a finite list

Choose an inclusion-minimal support G and a late sample u of it.
Every other support missing u contains a final segment of one of the
two signed neighbourhoods of u. One point in each therefore suffices.
All three points may avoid any prescribed finite set.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn
variable {X I : Type*} {M : code.Rep X} {b : ℕ}

private theorem allIndices [Finite I] {P : I → Finset X → Prop}
    (h : ∀ i, ∀ᶠ j in U X, P i j) : ∀ᶠ j in U X, ∀ i, P i j := by
  let := Fintype.ofFinite I
  simpa only [Finset.mem_univ,forall_const] using
    (eventually_all_finset (Finset.univ : Finset I) (p := P)).mpr (fun i _ ↦ h i)

/-- Every support has a red incoming comparison from the same end. -/
theorem incoming [Nonempty X] (k : Blue b) {H : Probe M} (f : Far H b) :
    ∃ K : Probe M, Far K b ∧ Red (K.L H) := by
  obtain ⟨_,test⟩ := hitSupports M
  obtain ⟨p,_,hp⟩ := test b k H f
  have block : Block M H.support := limitBlock M H.val (fun _ h ↦ h)
  have out : ∃ u, M.L p u = b ∧ ¬ H.support u := by
    by_contra! no
    apply notBlockAbove M k p
    intro u pu
    obtain ⟨d,r,miss⟩ := block u (no u pu)
    exact ⟨d,r,fun v pv ↦ miss v (no v pv)⟩
  obtain ⟨u,pu,miss⟩ := out
  have anySign {a : ℕ} (r : Red a) (c : CoversTail H u a b) :
      ∃ K : Probe M, Far K b ∧ Red (K.L H) := by
    obtain ⟨K,v,w⟩ := extremeProbe (M := M) k r u
    exact ⟨K,v,(coversTail_iff k r).mp c K v w⟩
  exact (tailAbove k f hp pu miss).elim (anySign (.inl rfl)) (anySign (.inr rfl))

/-- The exceptional support has a fourth high point hitting it,
red to the centre of the other three. -/
theorem highStar [Finite I] [Nonempty X] [Nonempty I] (k : Blue b) {P : I → Probe M}
    (f : ∀ i, Far (P i) b) (E : Finset X) :
    ∃ (g : I) (t u v w : X), Extreme M E b t ∧ Extreme M E b u ∧
      Extreme M E b v ∧ Extreme M E b w ∧ (P g).support t ∧
      Red (M.L t u) ∧ M.L u v = 1 ∧ M.L u w = 2 ∧
      (∀ x ∈ E, (P g).support x ↔ Red (M.L x u)) ∧
      ∀ i, (P i).support = (P g).support ∨ (P i).support u ∨
        (P i).support v ∨ (P i).support w := by
  classical
  let := Fintype.ofFinite I
  let S (i : I) := (P i).support
  obtain ⟨_,m,minimal⟩ := (Finset.univ.image S).exists_minimal
    (Finset.univ_nonempty.image S)
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp m
  have one (i : I) : ∀ᶠ j in U X, S i = S g ∨
      ∃ p, S i p ∧ M.L p ((P g).val j) = b := by
    by_cases sub : S i ≤ S g
    · have eq : S i = S g := (le_antisymm sub (minimal (Finset.mem_image_of_mem S
        (Finset.mem_univ i)) sub))
      exact Eventually.of_forall fun _ ↦ .inl eq
    have diff : ∃ p, S i p ∧ ¬ S g p := by
      by_contra! no
      exact sub fun p ↦ no p
    obtain ⟨p,ip,gp⟩ := diff
    exact (((f g) {p}).and (neg gp)).mono fun j h ↦ .inr
      ⟨p,ip,(h.1 _ (Finset.mem_singleton_self _)).resolve_left h.2⟩
  obtain ⟨K,fk,kg⟩ := incoming k (f g)
  obtain ⟨l,ht,gt⟩ := ((fk E).and ((tests (P g)).hit.mp kg)).exists
  have old : ∀ᶠ j in U X, ∀ x ∈ E, S g x ↔ Red (M.L x ((P g).val j)) :=
    (eventually_all_finset _).mpr fun x _ ↦ tests (P g) x
  obtain ⟨j,out,red,check,test⟩ := (((f g) E).and (gt.and (old.and (allIndices one)))).exists
  let u := (P g).val j
  have choosePoint {a : ℕ} (r : Red a) : ∃ v, Extreme M E b v ∧ M.L u v = a ∧
      ∀ i, CoversTail (P i) u a b → S i v := by
    obtain ⟨K,l,e⟩ := extremeProbe (M := M) k r u
    have good (i : I) : ∀ᶠ n in U X, CoversTail (P i) u a b → S i (K.val n) := by
      by_cases c : CoversTail (P i) u a b
      · exact ((tests (P i)).hit.mp ((coversTail_iff k r).mp c K l e)).mono fun _ h _ ↦ h
      exact Eventually.of_forall fun _ h ↦ (c h).elim
    obtain ⟨n,o,t,v⟩ := ((l E).and ((read K u).and (allIndices good))).exists
    exact ⟨_,o,t.trans e,v⟩
  obtain ⟨v,ov,uv,hv⟩ := choosePoint (.inl rfl)
  obtain ⟨w,ow,uw,hw⟩ := choosePoint (.inr rfl)
  refine ⟨g,_,u,v,w,ht,out,ov,ow,gt,red,uv,uw,check,fun i ↦ ?_⟩
  rcases test i with eq | ⟨p,ip,pu⟩
  · exact .inl eq
  refine .inr (or_iff_not_imp_left.mpr fun miss ↦ ?_)
  exact (tailAbove k (f i) ip pu miss).imp (hv i) (hw i)

open Classical in
/-- A uniform bound off a finite exceptional set suffices. -/
theorem threeHitBound [Fintype I] (k : Blue b) {P : I → Probe M} (f : ∀ i, Far (P i) b)
    (inj : Function.Injective fun i ↦ (P i).support) (E : Finset X) {d : ℕ}
    (bound : ∀ x ∉ E, (Finset.univ.filter fun i ↦ (P i).support x).card ≤ d) :
    Fintype.card I ≤ 3 * d + 1 := by
  cases isEmpty_or_nonempty I with
  | inl empty => simp
  | inr has =>
    have : Nonempty X := ⟨(P (Classical.arbitrary I)).val E⟩
    obtain ⟨g,_,u,v,w,_,ou,ov,ow,_,_,_,_,_,hits⟩ := highStar k f E
    have out {x : X} (h : Extreme M E b x) : x ∉ E := by
      intro e
      have t := h x e
      rw [M.L_self] at t
      unfold Blue at k
      unfold Red at t
      omega
    let A (x : X) := Finset.univ.filter fun i ↦ (P i).support x
    have all : Finset.univ ⊆ insert g (A u ∪ (A v ∪ A w)) := by
      intro i _
      simpa only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] using (hits i).imp_left (@inj i g)
    have c := Finset.card_le_card all
    rw [Finset.card_univ] at c
    have t := Finset.card_insert_le g (A u ∪ (A v ∪ A w))
    have l := Finset.card_union_le (A u) (A v ∪ A w)
    have m := Finset.card_union_le (A v) (A w)
    have cu : (A u).card ≤ d := bound u (out ou)
    have cv : (A v).card ≤ d := bound v (out ov)
    have cw : (A w).card ≤ d := bound w (out ow)
    omega

/-- No hypothesis at the opposite blue end is needed. -/
theorem atMostSevenAtEnd [Nonempty X] (k : Blue b) (no : ¬ FixedAnchor M b) :
    Nat.card (Index M b) ≤ 7 := by
  classical
  let := finiteOfNoFixed k no
  let := Fintype.ofFinite (Index M b)
  have inj : Function.Injective (fun i : Index M b ↦ (pick i).support) :=
    fun _ _ h ↦ ext h
  rw [Nat.card_eq_fintype_card]
  exact threeHitBound k far inj ∅ (d := 2) fun x _ ↦ fixedAtMostTwo k no far inj x

end RACatalog.S0N2.RA79.UnsignedEnd
