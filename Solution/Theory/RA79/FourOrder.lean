/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CofiniteHub
public import Solution.Theory.RA79.Splitters

/-! # A partial order from a missing red direction in four colours -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFour
open Deletion
variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 4}
  {S : Set X} {d : ℕ} {i j a b : Fin 4} {x y : X}

/-- The points of S have colour i and agree on E. The sign d is absent
from i to j outside E. The remaining colours are a and b. -/
structure Gap (M : code.Rep X) (E : Finset X) (k : X → Fin 4)
    (S : Set X) (d : ℕ) (i j a b : Fin 4) : Prop where
  proper : OffFour M E k
  red : Red d
  miss : ∀ x y, x ∉ E → y ∉ E → k x = i → k y = j → M.L x y ≠ d
  source : ∀ x ∈ S, x ∉ E ∧ k x = i
  agree : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ E, M.L x t = M.L y t
  diff : a ≠ b
  rest : ∀ t, t ≠ i → t ≠ j → t = a ∨ t = b

/-- A point of colour a reached from x with sign d and blue to y. -/
def Distinguish (M : code.Rep X) (k : X → Fin 4) (d : ℕ) (a : Fin 4) (x y : X) :=
  ∃ z, k z = a ∧ M.L x z = d ∧ Blue (M.L y z)

/-- Red neighbours of x of the given colour, restricted to points
reached from somewhere in S with sign d. -/
def support (M : code.Rep X) (k : X → Fin 4) (S : Set X) (d : ℕ) (a : Fin 4) (x : X) :=
  {z | k z = a ∧ (∃ t ∈ S, M.L t z = d) ∧ Red (M.L x z)}

namespace Gap
variable (p : Gap M E k S d i j a b)
include p

theorem swap : Gap M E k S d i j b a :=
  ⟨p.proper,p.red,p.miss,p.source,p.agree,p.diff.symm,fun t u v ↦ (p.rest t u v).symm⟩

private theorem target {z} (sx : x ∈ S) (oz : z ∉ E) (xz : M.L x z = d) :
    k z = a ∨ k z = b := by
  obtain ⟨ox,h⟩ := p.source x sx
  exact p.rest _ (fun e ↦ p.proper ox oz (xz.symm ▸ p.red) (h.trans e.symm))
    (fun e ↦ p.miss _ _ ox oz h e xz)

private theorem hit (sx : x ∈ S) (sy : y ∈ S) (ne : x ≠ y) :
    Distinguish M k d a x y ∨ Distinguish M k d b x y := by
  obtain ⟨z,xz,yz⟩ := bracket M p.red (.inl rfl) ne
  have oz : z ∉ E := fun m ↦ rb p.red (.inl rfl)
    (xz.symm.trans ((p.agree x sx y sy z m).trans yz))
  exact (p.target sx oz xz).imp (fun e ↦ ⟨z,e,xz,.inl yz⟩) (fun e ↦ ⟨z,e,xz,.inl yz⟩)

/-- An exceptional witness would have sign d at the original source
too, impossible since it is red to another point of that signed side. -/
private theorem contact {z e} (sy : y ∈ S) (hz : k z = a) (oz : z ∉ E)
    (reach : ∃ t ∈ S, M.L t z = d) (blue : Blue (M.L y z)) (r : Red e) :
    ∃ w, k w = b ∧ M.L y w = d ∧ M.L z w = e := by
  obtain ⟨t,st,tz⟩ := reach
  obtain ⟨w,yw,zw⟩ := both p.red r
    (mt (M.eq_zero_iff y z).mpr (by unfold Blue at blue; omega))
    (fun h ↦ rb h blue rfl)
  have rw' : Red (M.L z w) := zw.symm ▸ r
  have ow : w ∉ E := fun m ↦ comparable M p.red tz
    ((p.agree t st y sy w m).trans yw) rw'
  exact ⟨w,(p.target sy ow yw).resolve_left fun h ↦
    p.proper oz ow rw' (hz.trans h.symm),yw,zw⟩

private theorem blueOf {w} (sx : x ∈ S) (sy : y ∈ S) (yw : M.L y w = d)
    (n : ¬ Red (M.L x w)) : Blue (M.L x w) := by
  have ne : x ≠ w := by
    intro e
    rw [← e] at yw
    exact p.proper (p.source y sy).1 (p.source x sx).1 (yw.symm ▸ p.red)
      ((p.source y sy).2.trans (p.source x sx).2.symm)
  have no := mt (M.eq_zero_iff x w).mp ne
  have lt : M.L x w < 5 := M.lt x w
  unfold Blue
  unfold Red at n
  omega

theorem opposite (sx : x ∈ S) (sy : y ∈ S) (h : Distinguish M k d a x y) :
    Distinguish M k d b y x := by
  obtain ⟨z,hz,xz,yz⟩ := h
  have oz : z ∉ E := fun m ↦ rb p.red yz (xz.symm.trans (p.agree x sx y sy z m))
  obtain ⟨w,hw,yw,zw⟩ := p.contact sy hz oz ⟨x,sx,xz⟩ yz (rr p.red)
  have wz := (rev (rr p.red) zw).trans (rd p.red)
  have n := sameRed M (show Red (M.L x z) from xz.symm ▸ p.red) (xz.trans wz.symm)
  exact ⟨w,hw,yw,p.blueOf sx sy yw n⟩

private theorem subset (sx : x ∈ S) (sy : y ∈ S)
    (h : ¬ Distinguish M k d a x y) :
    support M k S d a x ⊆ support M k S d a y := by
  rintro z ⟨hz,⟨t,st,tz⟩,xz⟩
  refine ⟨hz,⟨t,st,tz⟩,?_⟩
  by_contra n
  have oz : z ∉ E := fun m ↦ n (((p.agree y sy t st z m).trans tz).symm ▸ p.red)
  have blue := p.blueOf sy st tz n
  have diff : M.L x z ≠ d := fun f ↦ h ⟨z,hz,f,blue⟩
  have zx : M.L z x = d := by
    rw [rev xz rfl]
    have := p.red
    unfold Red at *
    omega
  obtain ⟨w,hw,yw,zw⟩ := p.contact sy hz oz ⟨t,st,tz⟩ blue p.red
  have xw := comparable M p.red zx zw
  exact h (p.swap.opposite sy sx ⟨w,hw,yw,p.blueOf sx sy yw xw⟩)

theorem order (sx : x ∈ S) (sy : y ∈ S) (ne : x ≠ y) :
    support M k S d a x ⊂ support M k S d a y ↔
      Distinguish M k d b x y ∧ ¬ Distinguish M k d a x y := by
  constructor
  · intro lt
    have n : ¬ Distinguish M k d a x y := by
      rintro ⟨z,hz,xz,yz⟩
      exact rb (lt.1 (show z ∈ support M k S d a x from
        ⟨hz,⟨x,sx,xz⟩,xz.symm ▸ p.red⟩)).2.2 yz rfl
    exact ⟨(p.hit sx sy ne).resolve_left n,n⟩
  rintro ⟨h,n⟩
  obtain ⟨z,hz,yz,xz⟩ := p.swap.opposite sx sy h
  exact ⟨p.subset sx sy n,fun sub ↦ rb (sub (show z ∈ support M k S d a y from
    ⟨hz,⟨y,sy,yz⟩,yz.symm ▸ p.red⟩)).2.2 xz rfl⟩

omit p in
private theorem blueRow {u : ℕ → X} {c : Fin 5} (ne : u 0 ≠ u 1)
    (h : ∀ m n, m < n → M.L (u m) (u n) = c.val) : BlueChain M u := by
  have nz : c.val ≠ 0 := fun e ↦ ne ((M.eq_zero_iff _ _).mp ((h 0 1 (by decide)).trans e))
  have nr : ¬ Red c.val := fun r ↦ comparable M r (h 0 1 (by decide)) (h 0 2 (by decide))
    (by rw [h 1 2 (by decide)]; exact r)
  exact ⟨_,by unfold Red at nr; omega,h⟩

/-- Differences between successive supports give the other side of a
half-graph, with red and blue on opposite sides of the diagonal. -/
theorem noIncreasing (free : ∀ u v c e, ¬ HalfGraph M u v c e)
    (u : ℕ → X) (s : ∀ n, u n ∈ S)
    (inc : ∀ m n, m < n → support M k S d a (u m) ⊂ support M k S d a (u n)) :
    False := by
  let U (n) := support M k S d a (u n)
  have mono : Monotone U := fun m n le ↦ by
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (inc m n lt).1
  have witness (n : ℕ) : ∃ z, z ∈ U (n+1) ∧ z ∉ U n := by
    by_contra! no
    exact (inc n (n+1) (by omega)).2 (fun z h ↦ no z h)
  choose v mem out using witness
  have red (m n) (lt : m < n) : Red (M.L (v m) (u n)) :=
    reverseRed M (mono (show m+1 ≤ n by omega) (mem m)).2.2
  have blue (m n) (le : m ≤ n) : Blue (M.L (u m) (v n)) := by
    obtain ⟨hz,⟨t,st,tz⟩,_⟩ := mem n
    exact p.blueOf (s m) st tz fun r ↦ out n (mono le ⟨hz,⟨t,st,tz⟩,r⟩)
  let label (r t : X) : Fin 5 := ⟨M.L r t,M.lt _ _⟩
  obtain ⟨g,⟨l,r,c,e⟩,up,eq⟩ := thin fun m n ↦
    (label (u m) (u n),label (v m) (v n),label (u m) (v n),label (v m) (u n))
  simp only [Prod.mk.injEq] at eq
  have lt := up (show 0 < 1 by decide)
  have ne : u (g 0) ≠ u (g 1) := fun h ↦ (inc _ _ lt).2 (by rw [h])
  have diff : v (g 0) ≠ v (g 1) := fun h ↦ out _ (h ▸
    (mono (show g 0 + 1 ≤ g 1 by omega) (mem (g 0))))
  have bu := blueRow (M := M) (u := u ∘ g) (c := l) ne
    fun m n h ↦ congrArg Fin.val (eq _ _ h).1
  have bv := blueRow (M := M) (u := v ∘ g) (c := r) diff
    fun m n h ↦ congrArg Fin.val (eq _ _ h).2.1
  have bc : Blue c.val := (congrArg Fin.val (eq 0 1 (by decide)).2.2.1) ▸ blue _ _ lt.le
  have re : Red e.val := (congrArg Fin.val (eq 0 1 (by decide)).2.2.2) ▸ red _ _ lt
  have sym := halfGraphSymmetry free bu bv (a := c) (b := e)
    (by unfold Blue at bc; omega) (by unfold Red at re; omega)
    (fun m n h ↦ congrArg Fin.val (eq _ _ h).2.2.1)
    (fun m n h ↦ congrArg Fin.val (eq _ _ h).2.2.2)
  exact rb (sym.mpr re) bc rfl

/-- Without half-graphs, every infinite source set with a common profile
contains an infinite sequence with both distinguishing colours for
every ordered pair of distinct terms. -/
theorem bothColours (free : ∀ u v c e, ¬ HalfGraph M u v c e) (inf : S.Infinite) :
    ∃ u : ℕ → X, Function.Injective u ∧ (∀ n, u n ∈ S) ∧
      ∀ m n, m ≠ n → Distinguish M k d a (u m) (u n) ∧ Distinguish M k d b (u m) (u n) := by
  classical
  let v := inf.natEmbedding S
  let f (n) := (v n).val
  obtain ⟨g,⟨c,e⟩,up,eq⟩ := thin fun m n ↦
    (decide (Distinguish M k d a (f m) (f n)),decide (Distinguish M k d b (f m) (f n)))
  let u := f ∘ g
  have inj : Function.Injective u := fun _ _ h ↦ up.injective (v.injective (Subtype.ext h))
  have s (n) : u n ∈ S := (v (g n)).property
  have pair (m n) (lt : m < n) :
      Distinguish M k d a (u m) (u n) ∧ Distinguish M k d b (u m) (u n) := by
    constructor
    · by_contra bad
      apply p.noIncreasing free u s
      intro i j h
      have ne := mt (@inj i j) h.ne
      have no : ¬ Distinguish M k d a (u i) (u j) := fun t ↦ bad (of_decide_eq_true
        ((congrArg Prod.fst ((eq m n lt).trans (eq i j h).symm)).trans (decide_eq_true t)))
      exact (p.order (s i) (s j) ne).mpr ⟨(p.hit (s i) (s j) ne).resolve_left no,no⟩
    · by_contra bad
      apply p.swap.noIncreasing free u s
      intro i j h
      have ne := mt (@inj i j) h.ne
      have no : ¬ Distinguish M k d b (u i) (u j) := fun t ↦ bad (of_decide_eq_true
        ((congrArg Prod.snd ((eq m n lt).trans (eq i j h).symm)).trans (decide_eq_true t)))
      exact (p.swap.order (s i) (s j) ne).mpr ⟨(p.hit (s i) (s j) ne).resolve_right no,no⟩
  refine ⟨u,inj,s,fun m n h ↦ ?_⟩
  rcases h.lt_or_gt with l|l
  · exact pair m n l
  obtain ⟨r,t⟩ := pair n m l
  exact ⟨p.swap.opposite (s n) (s m) t,p.opposite (s n) (s m) r⟩

end Gap
end RACatalog.S0N2.RA79.OffFour
