/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionMarkers

/-!
# Excluding ordered sums with arbitrarily high and low nonblock pieces

Choose two high pairs with opposite first roles. In a common initial
segment `jointMarker` gives a point in the block free for the second
pair and for an additional pair chosen using an omitted contact.
Comparing such points in two pieces excludes a mixed witness.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion.Sum
variable {X I : Type*} [LinearOrder I] {M : code.Rep X} {a b d : ℕ} {x y z : X} {S : Sum M I}

variable {P Q : S.Pair 3} {j l : I}

theorem Pair.jointMarker (p : P.Clear j) (q : Q.Clear j) (ne : P.d ≠ Q.d)
    (o : S.Active x) (i : S.i x = j) :
    ∃ t, S.Has t P.d ∧ S.Located t j ∧ Q.Free t ∧
      ∃ U : S.Pair 3, U.d = P.d ∧ U.Free t := by
  obtain ⟨y,t,m,v,u,e,r⟩ := Pair.marker p q ne o i
  obtain ⟨U,d,n⟩ := v.omitted (.inl rfl) u.red
  have z : S.Has t U.d := d.symm ▸ u
  have a := P.first.red
  have b := Q.first.red
  have h := Q.opposite t
  have eq : Q.e = P.d := by unfold Red at a b; omega
  have free : Q.Free t := by
    refine ⟨fun f ↦ ?_,Q.second.diff (eq.symm ▸ u)⟩
    have c := (Q.first.common u.1 f r (e.symm ▸ a)).2
    exact ne (e.symm.trans c)
  exact ⟨t,u,m ▸ v.located u e,free,U,d,
    U.freeOf z ((U.cover v.1.1).resolve_left n) (e.trans d.symm)⟩

/-- Two markers in the same clear tail give conflicting requirements
on a mixed witness in an earlier piece. -/
theorem Pair.conflict (ne : P.d ≠ Q.d) (hi : S.i x < S.i y)
    (ox : S.Active x) (oy : S.Active y)
    (p : ∀ l, l ≤ S.i y → P.Clear l) (q : ∀ l, l ≤ S.i y → Q.Clear l) : False := by
  obtain ⟨t,u,c,f,U,d,g⟩ := Pair.jointMarker (p _ hi.le) (q _ hi.le) ne ox rfl
  obtain ⟨s,v,h,_,V,e,m⟩ := Pair.jointMarker (p _ le_rfl) (q _ le_rfl) ne oy rfl
  obtain ⟨a,oa,ia,ta⟩ := c _ (.inl rfl)
  obtain ⟨b,ob,ib,sb⟩ := h _ (.inr rfl)
  have bs := flip M (.inr rfl) sb
  have ord : Before 3 (S.i a) (S.i b) := .inl ⟨rfl,by rw [ia,ib]; exact hi⟩
  have diff : s ≠ t := by
    rintro rfl
    exact tri (.inl rfl) ta (S.ordered oa ob ord) bs
  obtain ⟨z,sz,tz⟩ := bracket M v.red (.inr rfl) diff
  have zt := flip M (.inr rfl) tz
  have oz := v.out sz
  have az : S.Active z := by
    obtain ⟨w,k,_,r⟩ := S.outs u oz (by rw [tz]; exact fun r ↦ rb r (.inr rfl) rfl) v.red
    exact ⟨oz,w,k,r.symm ▸ v.red⟩
  have lo := beforeOf (.inl rfl) oa oz ta zt ord
  have lt : S.i z < S.i y := by
    rw [ib] at lo
    exact (lo.resolve_right (by simp)).2
  have cv := V.clearBelow (e.symm ▸ v) m h lt
  have r := V.inside (e.symm ▸ v) m az (highOf (.inl rfl) ob lo bs) (sz.trans e.symm)
  have n := U.behind g oz zt
  have core : S.Core z := by
    refine ⟨az,fun w hw ↦ ?_⟩
    by_cases l : V.d = w
    · exact U.disjoint az (hw.all U (d.trans (e.symm.trans l))) n
    · exact hw.other V l r
  have j : Q.d ≠ V.d := by rw [e]; exact ne.symm
  exact Q.disjoint az (Pair.includeCore (q _ lt.le) cv j core r) (Q.behind f oz zt)

theorem activeBelow (S : Sum M I) (j : I) : ∃ x, S.Active x ∧ S.i x < j := by
  obtain ⟨x,y,_,u,v,_,i,e,_⟩ := S.far j (.inr rfl)
  exact ⟨x,⟨u,y,v,.inl e⟩,(i.resolve_left (by simp)).2⟩

/-- There is no ordered sum with arbitrarily high and low nonblock
pieces outside a block. -/
theorem impossible (S : Sum M I) (j : I) : False := by
  obtain ⟨t,o,_⟩ := S.activeBelow j
  obtain ⟨P,p⟩ := roleProfile o (.inl rfl) (.inl rfl)
  obtain ⟨Q,q⟩ := roleProfile o (.inl rfl) (.inr rfl)
  obtain ⟨a,h⟩ := P.tail j
  obtain ⟨b,k⟩ := Q.tail j
  obtain ⟨y,v,l⟩ := S.activeBelow (min a b)
  obtain ⟨x,u,m⟩ := S.activeBelow (S.i y)
  exact Pair.conflict (P := P) (Q := Q) (by omega) m u v
    (fun _ e ↦ h _ (lt_of_le_of_lt e (lt_of_lt_of_le l (min_le_left _ _))))
    (fun _ e ↦ k _ (lt_of_le_of_lt e (lt_of_lt_of_le l (min_le_right _ _))))

end RACatalog.S0N2.RA79.Deletion.Sum
