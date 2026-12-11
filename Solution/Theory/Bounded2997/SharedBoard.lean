/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Shared

/-!
# Shared boards of $2997_{3013}$

Selections with shared points (`Solution.Theory.Bounded2997.Shared`) give a `SharedFrame` with
some `Profile` (`frames`). Its names have the atoms `sharedAllowed` between them in every
representation (`allowed_ok`), so that a board whose names are numbered by a `SharedIndex`,
whose cells allow these atoms (`sharedCells`) and whose stars are those of the root and of the
far points (`sharedStars`), has a model (`rawModel`).

The method is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded Finset

theorem frames {X : Type} [Fintype X] [DecidableEq X] {R : C.Rep X}
    {x : X} {f k g : ℕ} {P : Pairs f k} (H : Selections R x (sketchShape f g)) (J : Selection H P) :
    ∃ Q : Profile f k, Nonempty (SharedFrame R P g Q) := by
  classical
  let G := graph R laws
  let F := shell R x 4
  let N := fun t => shell R t 3
  let a (i : Fin f) := H.far.val i
  let U (i : Fin f) := (N (a i) \ F) \ univ.image J.point
  have rootF (i : Fin f) : R.L x (a i) = 4 := (mem_filter.mp (H.far.mem i i.isLt)).2
  have rootN (i : Fin 5) : R.L x (H.near.val i) = 3 := (mem_filter.mp (H.near.mem i i.isLt)).2
  have mid {t : X} {i : Fin f} (out : t ∉ F) (edge : t ∈ N (a i)) : R.L x t = 1 ∨ R.L x t = 2 := by
    have c := R.cyc x (a i) t
    have e : R.L (a i) t = 3 := (mem_filter.mp edge).2
    rw [G.sym t _, e, rootF] at c
    have four : R.L x t ≠ 4 := fun h => out (mem_filter.mpr ⟨mem_univ _, h⟩)
    have chk : ∀ u : Fin 5, C.cyc u 3 4 = true → u.val ≠ 4 → u.val = 1 ∨ u.val = 2 := by decide
    exact chk ⟨_, R.lt x t⟩ c four
  have midJ (j : Fin k) : R.L x (J.point j) = 1 ∨ R.L x (J.point j) = 2 :=
    mid (J.exterior j) ((J.meets (P.lo j) j).2 (Or.inl rfl))
  have midU (i : Fin f) (z : X) (h : z ∈ U i) := mid (mem_sdiff.mp (mem_sdiff.mp h).1).2
      (mem_sdiff.mp (mem_sdiff.mp h).1).1
  choose l V prop using (fun i => sortedSeq (U i) (R.L x) x (midU i))
  have size (i : Fin f) : (U i).card = privateCount P g i := by
    let Q := J.rest i
    let v (j : Fin (privateCount P g i)) : ↑(U i) := ⟨Q.val j, Q.mem j j.isLt⟩
    have bij : Function.Bijective v := by
      refine ⟨fun j h eq => Fin.ext (Q.inj _ j.isLt _ h.isLt (congrArg Subtype.val eq)), ?_⟩
      intro z; obtain ⟨j, hj, eq⟩ := Q.onto z.val z.property; exact ⟨⟨j, hj⟩, Subtype.ext eq⟩
    simpa using (Fintype.card_congr (Equiv.ofBijective v bij)).symm
  let Q : Profile f k := ⟨fun j => decide (R.L x (J.point j) = 1), l⟩
  let pt : Name f k → X
    | .root => x | .near i => H.near.val i | .far i => a i
    | .joint j => J.point j | .privatePt i j => (V i).val j
  have root (t : Name f k) (ht : live P g t) : R.L x (pt t) = Q.color t := by
    cases t with
    | root => exact (R.eq_zero_iff _ _).2 rfl
    | near i => exact rootN _
    | far i => exact rootF _
    | joint j => rcases midJ j with h | h <;> simp [pt, Q, Profile.color, h]
    | privatePt i j => exact prop i j (by rw [size]; exact ht)
  have memU (i : Fin f) (j : ℕ) (h : j < privateCount P g i) : (V i).val j ∈ U i :=
    (V i).mem _ (by rwa [size])
  have diff (i : Fin f) (j : ℕ) (v : Fin k) (h : j < privateCount P g i) :
      (V i).val j ≠ J.point v := by
    intro eq; exact (mem_sdiff.mp (memU i j h)).2 (mem_image.mpr ⟨v, mem_univ _, eq.symm⟩)
  have aliasRule (u v : Name f k) (hu : live P g u) (hv : live P g v)
      (eq : pt u = pt v) : mayAgree u v := by
    have h := (root u hu).symm.trans ((congrArg (R.L x) eq).trans (root v hv))
    cases u <;> cases v <;> simp only [pt] at eq <;> simp only [mayAgree] at *
    all_goals try tauto
    all_goals try (simp only [Profile.color] at h; (try split_ifs at h) <;> omega)
    case near.near i j => exact Or.inl (congrArg _ (Fin.ext (H.near.inj _ i.isLt _ j.isLt eq)))
    case far.far i j => exact Or.inl (congrArg _ (Fin.ext (H.far.inj _ i.isLt _ j.isLt eq)))
    case joint.joint i j => exact Or.inl (congrArg _ (J.inject eq))
    case privatePt.privatePt i j t m =>
      by_cases same : i = t
      · subst t
        have jj := (V i).inj j (by rw [size]; exact hu) m (by rw [size]; exact hv) eq
        subst m; exact Or.inl rfl
      · exact Or.inr same
  have farCover (i : Fin f) (z : X) (edge : R.L (a i) z = 3) :
      ∃ t, live P g t ∧ spoke P g i t ∧ pt t = z := by
    by_cases hf : z ∈ F
    · obtain ⟨j, hj, v⟩ := H.far.onto z hf
      refine ⟨.far ⟨j, hj⟩, trivial, (H.edges _ i.isLt _ hj).1 ?_, v⟩
      rw [v]; exact edge
    by_cases joint : z ∈ univ.image J.point
    · obtain ⟨j, _, rfl⟩ := mem_image.mp joint
      exact ⟨.joint j, trivial, (J.meets i j).1 (mem_filter.mpr ⟨mem_univ _, edge⟩), rfl⟩
    have hz : z ∈ U i := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, edge⟩, hf⟩,
        joint⟩
    obtain ⟨j, hj, eq⟩ := (V i).onto z hz
    exact ⟨.privatePt i j, by change j < privateCount P g i; rwa [←size], rfl, eq⟩
  have viaFar (z : X) (m : R.L x z = 1 ∨ R.L x z = 2) : ∃ t, live P g t ∧ pt t = z := by
    obtain ⟨w, wf, we⟩ := R.wit x z 4 3 (by decide) (by decide)
      (by rcases m with m | m <;> rw [m] <;> decide)
    obtain ⟨i, hi, ei⟩ := H.far.onto w (mem_filter.mpr ⟨mem_univ _, wf⟩)
    obtain ⟨t, h, _, e⟩ := farCover ⟨i, hi⟩ z (by
      change R.L (H.far.val i) z = 3
      rwa [ei])
    exact ⟨t, h, e⟩
  refine ⟨Q, ⟨⟨pt, root, ?_, ?_, ?_, ?_, aliasRule, ?_, ?_, farCover⟩⟩⟩
  · intro i j
    simpa [Fin.ext_iff] using H.pentagon i i.isLt j j.isLt
  · intro i j
    exact H.edges i i.isLt j j.isLt
  · intro i j
    change (R.L (H.far.val i) (J.point j) = 3 ↔ _)
    simpa [shell] using J.meets i j
  · intro i j hj
    exact (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (memU i j hj)).1).1).2
  · intro z
    rcases G.palette x z with zero | three | one | two | four
    · exact ⟨.root, trivial, (R.eq_zero_iff _ _).1 zero⟩
    · obtain ⟨i, hi, ei⟩ := H.near.onto z (mem_filter.mpr ⟨mem_univ _, three⟩)
      exact ⟨.near ⟨i, hi⟩, trivial, ei⟩
    · exact viaFar z (.inl one)
    · exact viaFar z (.inr two)
    · obtain ⟨i, hi, ei⟩ := H.far.onto z (mem_filter.mpr ⟨mem_univ _, four⟩)
      exact ⟨.far ⟨i, hi⟩, trivial, ei⟩
  · intro z h
    obtain ⟨i, hi, eq⟩ := H.near.onto z (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact ⟨⟨i, hi⟩, eq⟩



def rootMask {f k} : Name f k → ℕ
  | .root => 1 | .near _ => 8 | .far _ => 16 | _ => 6

def special {f k} (P : Pairs f k) (g : ℕ) : Name f k → Name f k → ℕ → Bool
  | .root, t, c => (rootMask t).testBit c
  | .near i, .near j, c => c==(if i = j then 0 else pent i j)
  | .near _, .far _, c => c==1 || c==2 || c==4
  | .far i, .far j, c => if i = j then c==0 else if edge g i j then c==3 else c==1 || c==2
  | .far i, .joint j, c => decide (c = 3 ↔ P.inc i j)
  | .far i, .privatePt j _, c => decide (i = j → c = 3)
  | _, _, _ => true

def sharedAllowed {f k} (P : Pairs f k) (g : ℕ) (u v : Name f k) (c : ℕ) :=
  decide ((u = v → c = 0) ∧ (c = 0 → mayAgree u v)) &&
  special P g u v c && special P g v u c &&
  (decide (c = 0 ∨ c = 1 ∨ c = 2) || decide (∀ i : Fin f, ¬(spoke P g i u ∧ spoke P g i v)))

section Sound
variable {f k g : ℕ} {P : Pairs f k} {X : Type*} {Q : Profile f k} {R : C.Rep X}

private theorem special_ok (F : SharedFrame R P g Q) (u v : Name f k) (hu : live P g u)
    (hv : live P g v) :
    special P g u v (R.L (F.pt u) (F.pt v)) = true := by
  cases u with
  | root =>
    rw [F.rootColor _ hv]
    cases v <;> simp only [special, rootMask, Profile.color]
    all_goals first | decide | (split <;> decide)
  | near i =>
    cases v with
    | near j => simp [special, F.nearEdge]
    | far j =>
      have q := R.cyc (F.pt (.root)) (F.pt (.far j)) (F.pt (.near i))
      rw [F.rootColor (.near i) trivial, F.rootColor (.far j) trivial] at q
      have test : ∀ a : Fin 5, C.cyc 3 a 4 = true → a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by decide
      simpa [special, or_assoc] using test ⟨_, R.lt _ _⟩ q
    | _ => rfl
  | far i =>
    cases v with
    | far j =>
      by_cases ij : i = j
      · subst j; simp [special, (R.eq_zero_iff _ _).2 rfl]
      by_cases e : edge g i j = true
      · simp [special, ij, e, (F.farEdge i j).2 e]
      have nz : R.L (F.pt (.far i)) (F.pt (.far j)) ≠ 0 := by
        intro zero; have h := F.unique (.far i) (.far j) trivial trivial
            ((R.eq_zero_iff _ _).1 zero)
        simp [mayAgree, ij] at h
      have nc := mt (F.farEdge i j).1 e
      have t := R.cyc (F.pt (.far i)) (F.pt (.far j)) (F.pt (.root))
      rw [(graph R laws).sym _ (F.pt .root), F.rootColor (.far i) trivial, F.rootColor
          (.far j) trivial] at t
      have test : ∀ a : Fin 5, C.cyc 4 4 a = true → a.val ≠ 0 → a.val ≠ 3 → a.val = 1
          ∨ a.val = 2 := by decide
      simpa [special, ij, e] using test ⟨_, R.lt _ _⟩ t nz nc
    | joint j => simpa [special] using F.jointEdge i j
    | privatePt j m =>
      simp only [special, decide_eq_true_eq]; rintro rfl; exact F.privEdge i m hv
    | _ => rfl
  | joint _ => rfl
  | privatePt _ _ => rfl

private theorem inside (F : SharedFrame R P g Q) {i : Fin f} {t : Name f k} (ht : live P g t)
    (sp : spoke P g i t) : R.L (F.pt (.far i)) (F.pt t) = 3 := by
  cases t with
  | far j => exact (F.farEdge _ _).2 sp
  | joint j => exact (F.jointEdge _ _).2 sp
  | privatePt j m => change i = j at sp; subst j; exact F.privEdge _ _ ht
  | _ => contradiction

theorem allowed_ok (F : SharedFrame R P g Q) {u v : Name f k} (hu : live P g u) (hv : live P g v) :
    sharedAllowed P g u v (R.L (F.pt u) (F.pt v)) = true := by
  simp only [sharedAllowed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨fun e => (R.eq_zero_iff _ _).2 (congrArg F.pt e), fun h => F.unique _ _ hu hv
      ((R.eq_zero_iff _ _).1 h)⟩,
      special_ok F _ _ hu hv⟩, by rw [(graph R laws).sym]; exact special_ok F _ _ hv hu⟩, ?_⟩
  by_cases pair : ∃ i : Fin f, spoke P g i u ∧ spoke P g i v
  · obtain ⟨i, a, b⟩ := pair
    by_cases eq : F.pt u = F.pt v
    · exact Or.inl (.inl ((R.eq_zero_iff _ _).2 eq))
    · exact Or.inl (.inr ((graph R laws).two _ _ _ eq (inside F hu a) (inside F hv b)))
  · exact Or.inr (by simpa only [not_exists] using pair)
end Sound

/-- A numbering of the names of a board by the names of a shared frame. -/
structure SharedIndex (f k : ℕ) (P : Pairs f k) (g : ℕ) (B : Board) where
  /-- The name of the frame of a name of the board. -/
  tag : Fin B.n → Name f k
  valid : ∀ z, live P g (tag z)
  onto : ∀ t, live P g t → ∃ z, tag z = t

/-- The neighbours of the root and of the far points, the complete stars of the boards. -/
def neigh {f k : ℕ} (P : Pairs f k) (g : ℕ) : Name f k → Name f k → Bool
  | .root, .near _ => true
  | .far i, t => decide (spoke P g i t)
  | _, _ => false

/-- The names with complete stars. -/
def sharedCenter {f k : ℕ} : Name f k → Bool
  | .root | .far _ => true
  | _ => false

/-- The board allows every atom of `sharedAllowed`. -/
def sharedCells {f k : ℕ} {P : Pairs f k} {g : ℕ} {B : Board} (I : SharedIndex f k P g B) :
    Prop :=
  ∀ u v : Fin B.n, ∀ c : Fin 5, sharedAllowed P g (I.tag u) (I.tag v) c = true →
    B.allowed C u v c = true

/-- The stars of the board are those of the root and of the far points, for the atom `3`, and
are complete. -/
def sharedStars {f k : ℕ} {P : Pairs f k} {g : ℕ} {B : Board} (I : SharedIndex f k P g B) :
    Prop :=
  ∀ x : Fin B.n, ∀ a : Fin 5, (∃ j : Fin B.n, B.member C x a j = true) →
    a.val = 3 ∧ sharedCenter (I.tag x) = true ∧
      ∀ t : Fin B.n, neigh P g (I.tag x) (I.tag t) = true → B.member C x a t = true

instance {f k : ℕ} {P : Pairs f k} {g : ℕ} {B : Board} (I : SharedIndex f k P g B) :
    Decidable (sharedCells I) := by
  unfold sharedCells
  infer_instance

instance {f k : ℕ} {P : Pairs f k} {g : ℕ} {B : Board} (I : SharedIndex f k P g B) :
    Decidable (sharedStars I) := by
  unfold sharedStars
  infer_instance

/-- A shared frame gives a model of a board that passes the checks. -/
def rawModel {f k : ℕ} {P : Pairs f k} {g : ℕ} {B : Board} (I : SharedIndex f k P g B)
    {X : Type*} {R : C.Rep X} {Q : Profile f k} (F : SharedFrame R P g Q) (cell : sharedCells I)
    (star : sharedStars I) : B.Model C R := by
  let use (n : ℕ) := if h : n < B.n then F.pt (I.tag ⟨n, h⟩) else F.pt .root
  have fits (u v : Fin B.n) : B.allowed C u v (R.L (F.pt (I.tag u)) (F.pt (I.tag v))) = true :=
    cell u v ⟨_, R.lt _ _⟩ (allowed_ok F (I.valid u) (I.valid v))
  refine { name := use, symm := (graph R laws).sym, covers := ?_, fits := ?_, complete := ?_ }
  · intro z
    obtain ⟨t, ht, eq⟩ := F.covers z
    obtain ⟨j, hj⟩ := I.onto t ht
    exact ⟨j, j.isLt, by simp [use, j.isLt, hj, eq]⟩
  · intro x y hx hy
    simpa [use, hx, hy] using fits ⟨x, hx⟩ ⟨y, hy⟩
  · intro x a hx ha active t edge
    let i : Fin B.n := ⟨x, hx⟩
    obtain ⟨j, hj, mem⟩ := active
    obtain ⟨av, ct, all⟩ := star i ⟨a, ha⟩ ⟨⟨j, hj⟩, mem⟩
    change a = 3 at av
    have eq : R.L (F.pt (I.tag i)) t = 3 := by simpa [use, hx, i] using edge.trans av
    have dest : ∃ u, live P g u ∧ neigh P g (I.tag i) u = true ∧ F.pt u = t := by
      cases tag : I.tag i with
      | root =>
        rw [tag] at eq
        obtain ⟨z, hz⟩ := F.nearOnto t eq
        exact ⟨.near z, trivial, rfl, hz⟩
      | far h =>
        rw [tag] at eq
        obtain ⟨u, hu, sp, e⟩ := F.farOnto h t eq
        exact ⟨u, hu, decide_eq_true sp, e⟩
      | _ => simp [tag, sharedCenter] at ct
    obtain ⟨u, hu, n, e⟩ := dest
    obtain ⟨z, hz⟩ := I.onto u hu
    exact ⟨z, z.isLt, all z (hz ▸ n), by simp [use, z.isLt, hz, e]⟩

end Bounded2997

end Cslib.RelationAlgebra
