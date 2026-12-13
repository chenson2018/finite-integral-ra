/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ThreeHits

/-!
# A seven-element row obstruction

Each minimal index o has two targets a,b. Their rows together cover
all four remaining indices. At least one of a,b is minimal, say a.
Writing c,d for its targets with c pointing back to o, we obtain
a directed triangle o,a,c. One of the remaining minimal rows has
to take both its targets from that triangle, which is impossible.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.SevenRows

variable {I : Type*} {R : I → I → Prop} {m : I → Prop} {o a b c d e f : I}

/-- A row with precisely two entries. -/
structure Pair (R : I → I → Prop) (x y z : I) : Prop where
  ne : y ≠ z
  left : R x y
  right : R x z
  only : ∀ t, R x t → t = y ∨ t = z

theorem Pair.swap (h : Pair R o a b) : Pair R o b a :=
  ⟨h.ne.symm,h.right,h.left,fun t r ↦ (h.only t r).symm⟩

/-- The partition at a minimal index with its two targets. -/
structure Split (R : I → I → Prop) (o a b : I) : Prop where
  back : ∀ i, R o i → ¬ R i o
  skip : ∀ i j, R o i → R o j → ¬ R i j
  apart : ∀ i, R a i → ¬ R b i
  cover : ∀ i, i = o ∨ R o i ∨ R a i ∨ R b i

/-- Only three consequences of strict containment are needed. -/
structure Rules (R : I → I → Prop) (m : I → Prop) : Prop where
  base : ∃ i, m i
  child : ∀ i, ¬ m i → ∃ j, j ≠ i ∧ ∀ t, R t j → R t i
  start : ∀ i, m i → ∃ j k, Pair R i j k ∧ m j
  split : ∀ i j k, m i → Pair R i j k → Split R i j k
  next : ∀ i j, m i → R i j → ∃ l n, Pair R j l n ∧ (m l ∨ m n)

variable (h : Rules R m)
include h

/-- A minimal row cannot point back or shortcut an arrow between
two of its targets. -/
private theorem clean (x : I) (mx : m x) :
    (∀ i, R x i → ¬ R i x) ∧ (∀ i j, R x i → R x j → ¬ R i j) := by
  obtain ⟨j,k,p,_⟩ := h.start x mx
  have s := h.split x j k mx p
  exact ⟨s.back,s.skip⟩

/-- At most one target of a minimal row lies in a red triangle
of the row relation, regardless of the signs on it. -/
private theorem triangle (mf : m f) (oa : R o a) (ac : R a c) (co : R c o)
    (df : R d f)
    (outside : ¬ R f e) (cov : ∀ i, i = o ∨ R o i ∨ R a i ∨ R b i)
    (u : Pair R o a b) (v : Pair R a c d) (w : Pair R b e f) : False := by
  obtain ⟨x,y,p,_⟩ := h.start f mf
  obtain ⟨back,skip⟩ := clean h f mf
  have bf := w.right
  have only (i) (r : R f i) : i = o ∨ i = a ∨ i = c := by
    rcases cov i with t | t | t | t
    · exact .inl t
    · rcases u.only i t with rfl | rfl
      · exact .inr (.inl rfl)
      exact (back _ r bf).elim
    · rcases v.only i t with rfl | rfl
      · exact .inr (.inr rfl)
      exact (back _ r df).elim
    rcases w.only i t with rfl | rfl
    · exact (outside r).elim
    exact (back _ r r).elim
  have ne := p.ne
  have fx := p.left
  have fy := p.right
  rcases only x fx with rfl|rfl|rfl <;> rcases only y fy with rfl|rfl|rfl <;>
    first | exact ne rfl | exact skip _ _ fx fy (by assumption)
          | exact skip _ _ fy fx (by assumption)


private theorem forced (mo : m o) (ma : m a) (u : Pair R o a b)
    (v : Pair R a c d) (w : Pair R b e f) (cd : m c ∨ m d)
    (ef : m e ∨ m f) (co : R c o) : False := by
  have s := h.split o a b mo u
  have t := h.split a c d ma v
  have above (x : I) (bx : R b x) : R c x ∨ R d x :=
    (t.cover x).resolve_left (fun eq ↦ s.skip b a u.right u.left (eq ▸ bx)) |>.resolve_left
      (s.apart x · bx)
  have finish {i j : I} (pair : Pair R b i j) (dj : R d j) (mj : m j)
      (no : ¬ R j i) : False :=
    triangle h mj u.left v.left co dj no s.cover u v pair
  by_cases cb : R c b
  · have md := cd.resolve_left fun mc ↦ (clean h c mc).2 _ _ co cb u.right
    have miss := (clean h d md).2
    obtain ⟨x,y,p,_⟩ := h.next a c ma v.left
    have both (j) (bj : R b j) : R d j := by
      apply (above _ bj).resolve_left
      intro cj
      have e₀ := p.only o co
      have e₁ := p.only b cb
      have e₂ := p.only j cj
      have jo : j ≠ o := fun e ↦ s.back _ u.right (e ▸ bj)
      have jb : j ≠ b := fun e ↦ s.skip _ _ u.right u.right (e ▸ bj)
      have bo : b ≠ o := fun e ↦ s.back _ u.right (e.symm ▸ u.right)
      grind
    have de := both _ w.left
    have df := both _ w.right
    exact ef.elim (fun me ↦ finish w.swap de me (miss _ _ de df))
      (fun mf ↦ finish w df mf (miss _ _ df de))
  have db := ((t.cover b).resolve_left (fun eq ↦ u.ne eq.symm) |>.resolve_left
    (s.skip _ _ u.left u.right)).resolve_left cb
  have mc := cd.resolve_right fun md ↦ by
    obtain ⟨x,y,p,_⟩ := h.start d md
    have ne := p.ne
    have other : ∃ j, R d j ∧ j ≠ b := by
      by_cases xb : x = b
      · exact ⟨y,p.right,fun t ↦ ne (xb.trans t.symm)⟩
      exact ⟨x,p.left,xb⟩
    obtain ⟨j,dj,n⟩ := other
    have bj := ((s.cover j).resolve_left (fun eq ↦ t.apart o co (eq ▸ dj)) |>.resolve_left
      (fun oj ↦ (u.only _ oj).elim (fun eq ↦ t.back d v.right (eq ▸ dj)) n)).resolve_left
        (fun aj ↦ t.skip d j v.right aj dj)
    exact (clean h d md).2 _ _ db dj bj
  obtain ⟨i,j,pair,ci,dj⟩ : ∃ i j, Pair R b i j ∧ R c i ∧ R d j := by
    obtain ⟨x,y,p,_⟩ := h.start c mc
    obtain ⟨i,ci,neq⟩ : ∃ i, R c i ∧ i ≠ o := by
      by_cases xo : x = o
      · exact ⟨y,p.right,fun t ↦ p.ne (xo.trans t.symm)⟩
      exact ⟨x,p.left,xo⟩
    have bi := ((s.cover i).resolve_left neq |>.resolve_left fun oi ↦
      (u.only _ oi).elim (fun eq ↦ t.back c v.left (eq ▸ ci)) (fun eq ↦ cb (eq ▸ ci))).resolve_left
        (fun ai ↦ t.skip c i v.left ai ci)
    have next (j : I) (bj : R b j) (ne : i ≠ j) : R d j := by
      apply (above j bj).resolve_left
      intro cj
      have e₀ := p.only o co
      have e₁ := p.only i ci
      have e₂ := p.only j cj
      have jo : j ≠ o := fun e ↦ s.back _ u.right (e ▸ bj)
      grind
    rcases w.only i bi with rfl|rfl
    · exact ⟨_,_,w,ci,next _ w.right w.ne⟩
    exact ⟨_,_,w.swap,ci,next _ w.left w.ne.symm⟩
  have nj : ¬ R c j := fun cj ↦ t.apart _ cj dj
  have mj : m j := by
    by_contra n
    obtain ⟨l,ne,sub⟩ := h.child _ n
    rcases s.cover l with rfl|ol|al|bl
    · exact nj (sub _ co)
    · exact s.skip _ _ u.right (sub _ ol) pair.right
    · exact s.apart _ (sub _ al) pair.right
    exact nj (sub _ ((pair.only l bl).resolve_right ne ▸ ci))
  have ri := h.split c o i mc (by
    obtain ⟨x,y,p,_⟩ := h.start _ mc
    have ne : o ≠ i := fun e ↦ s.back _ u.right (e.symm ▸ pair.left)
    refine ⟨ne,co,ci,fun q cq ↦ ?_⟩
    have l := p.only o co
    have r := p.only i ci
    have w := p.only q cq
    grind)
  have ij := ((ri.cover j).resolve_left (fun eq ↦ s.apart _ v.left (eq ▸ pair.right))
    |>.resolve_left nj).resolve_left (fun oj ↦ s.skip _ _ u.right oj pair.right)
  exact finish pair dj mj fun ji ↦ (clean h j mj).1 _ ji ij

theorem Rules.impossible : False := by
  obtain ⟨o,mo⟩ := h.base
  obtain ⟨a,b,u,ma⟩ := h.start _ mo
  obtain ⟨c,d,v,cd⟩ := h.next _ _ mo u.left
  obtain ⟨e,f,w,ef⟩ := h.next _ _ mo u.right
  have s := h.split _ _ _ mo u
  have t := h.split _ _ _ ma v
  have back := ((t.cover o).resolve_left (fun eq ↦ s.back _ u.left (eq ▸ u.left))).resolve_left
    (s.back _ u.left)
  exact back.elim (forced h mo ma u v w cd ef) (forced h mo ma u v.swap w cd.symm ef)

end RACatalog.S0N2.RA79.UnsignedEnd.SevenRows
