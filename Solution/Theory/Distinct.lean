/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Classification
public import Solution.Theory.CycleCode

/-!
# Listings of isomorphism classes

An isomorphism between the complex algebras of two integral atom structures is induced by a
bijection of the atoms that fixes the identity atom and preserves the cycles. For an atom structure
coded by the mask `m` of its cycles, `CycleCode.canon k m` is the least mask among those obtained
from `m` by an injective map of the `k` atoms that fixes the identity atom. Isomorphic atom
structures have the same `canon`, so a list of atom structures with distinct values of `canon`,
which `CycleCode.checkDistinct` checks, has pairwise non-isomorphic complex algebras.

`IntegralAtom.IsoClass.injective_of_checkDistinct` concludes that a listing of isomorphism
classes has no repetition, and `IntegralAtom.IsoClass.bijective_of_checkDistinct` that it is a
bijection when it has as many entries as there are classes. For long listings whose entries are
the least labellings of their classes, `CycleCode.isLeast`, `CycleCode.checkIncreasing` and
`IntegralAtom.IsoClass.bijective_of_least` do the same in linear time.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

/-- The map of atoms coded by the number `t`: it fixes `0`, and its value at `a + 1` is the digit
`a` of `t` in base `k`. -/
def mapOf (k t a : ℕ) : ℕ := if a = 0 then 0 else t / k ^ (a - 1) % k

/-- Whether the map of the `k` atoms coded by `t` is injective. -/
def isInjMap (k t : ℕ) : Bool :=
  (List.range k).all fun a => (List.range k).all fun b =>
    decide (a = b) || !(mapOf k t a == mapOf k t b)

/-- The codes of the injective maps of `k` atoms that fix `0`. -/
def injMaps (k : ℕ) : List ℕ := (List.range (k ^ (k - 1))).filter (isInjMap k)

/-- The mask of the triples `(a, b, c)` of atoms whose images under the map coded by `t` are in
the mask `m`. -/
def pull (k m t : ℕ) : ℕ :=
  bits (fun i => m.testBit
    ((mapOf k t (i / k / k) * k + mapOf k t (i / k % k)) * k + mapOf k t (i % k))) (k * k * k)

/-- The least element of a list of numbers. -/
def minList : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: l => min x (minList (y :: l))

/-- The least mask obtained from `m` by an injective map of the `k` atoms that fixes `0`. -/
def canon (k m : ℕ) : ℕ := minList ((injMaps k).map (pull k m))

/-- Whether the numbers in a list are distinct. -/
def nodup : List ℕ → Bool
  | [] => true
  | x :: l => !l.contains x && nodup l

/-- Whether the atom structures on `k` atoms with the given masks have distinct values of
`canon`. -/
def checkDistinct (k : ℕ) (masks : List ℕ) : Bool := nodup (masks.map (canon k))

theorem mapOf_zero (k t : ℕ) : mapOf k t 0 = 0 := rfl

theorem mapOf_lt {k : ℕ} (hk : 0 < k) (t a : ℕ) : mapOf k t a < k := by
  unfold mapOf
  split_ifs
  · exact hk
  · exact Nat.mod_lt _ hk

/-- The number with digits `G 0, …, G (m - 1)` in base `k`. -/
private def digits (k : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => digits k G m + G m * k ^ m

private theorem digits_lt {k : ℕ} {G : ℕ → ℕ} (hG : ∀ a, G a < k) (m : ℕ) :
    digits k G m < k ^ m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    calc digits k G m + G m * k ^ m < k ^ m + G m * k ^ m := Nat.add_lt_add_right ih _
      _ = (G m + 1) * k ^ m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ k * k ^ m := Nat.mul_le_mul_right _ (hG m)
      _ = k ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem digits_div_mod {k : ℕ} {G : ℕ → ℕ} (hG : ∀ a, G a < k) {a m : ℕ} (h : a < m) :
    digits k G m / k ^ a % k = G a := by
  have hk : 0 < k := Nat.zero_lt_of_lt (hG 0)
  induction m with
  | zero => omega
  | succ m ih =>
    rw [digits]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have hpow : k ^ m = k ^ (m - a - 1) * k * k ^ a := by
        rw [Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add]
        congr 1
        omega
      rw [hpow, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos hk),
        Nat.add_mul_mod_self_right, ih h]
    · rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hk), Nat.div_eq_of_lt (digits_lt hG a),
        Nat.zero_add, Nat.mod_eq_of_lt (hG a)]

/-- Every injective map of atoms that fixes `0` is coded by a number in `injMaps`. -/
theorem exists_mapOf_eq {k : ℕ} (F : ℕ → ℕ) (h0 : F 0 = 0) (hF : ∀ a, F a < k)
    (hinj : ∀ a < k, ∀ b < k, F a = F b → a = b) :
    ∃ t ∈ injMaps k, ∀ a < k, mapOf k t a = F a := by
  have hG : ∀ a, F (a + 1) < k := fun a => hF _
  have hmap : ∀ a < k, mapOf k (digits k (fun a => F (a + 1)) (k - 1)) a = F a := by
    intro a ha
    unfold mapOf
    split_ifs with h
    · rw [h, h0]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [Nat.succ_sub_one, digits_div_mod hG (by omega)]
  refine ⟨_, List.mem_filter.mpr ⟨List.mem_range.mpr (digits_lt hG _), ?_⟩, hmap⟩
  simp only [isInjMap, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  intro a ha b hb
  by_cases hab : a = b
  · exact .inl hab
  · exact .inr (by rw [hmap a ha, hmap b hb]; exact fun h => hab (hinj a ha b hb h))

theorem mapOf_injective {k t : ℕ} (ht : t ∈ injMaps k) {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : mapOf k t a = mapOf k t b) : a = b := by
  have := (List.mem_filter.mp ht).2
  simp only [isInjMap, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at this
  exact (this a ha b hb).resolve_right (not_not.mpr h)

private theorem bits_congr {f f' : ℕ → Bool} : ∀ {m : ℕ}, (∀ i < m, f i = f' i) →
    bits f m = bits f' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [bits, bits, bits_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)]

/-- Two pulled back masks agree when the masks agree on the images of all triples. -/
theorem pull_eq_pull {k m m' t t' : ℕ}
    (h : ∀ a < k, ∀ b < k, ∀ c < k,
      m.testBit ((mapOf k t a * k + mapOf k t b) * k + mapOf k t c) =
        m'.testBit ((mapOf k t' a * k + mapOf k t' b) * k + mapOf k t' c)) :
    pull k m t = pull k m' t' := by
  refine bits_congr fun i hi => ?_
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hi
    · exact hk
  have h₁ : i / k < k * k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm k (k * k)])
  exact h _ (Nat.div_lt_of_lt_mul h₁) _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk)

private theorem minList_mem : ∀ {l : List ℕ}, l ≠ [] → minList l ∈ l
  | [], h => absurd rfl h
  | [x], _ => List.mem_singleton.mpr rfl
  | x :: y :: l, _ => by
    rw [minList]
    rcases Nat.le_total x (minList (y :: l)) with h | h
    · rw [Nat.min_eq_left h]
      exact List.mem_cons_self
    · rw [Nat.min_eq_right h]
      exact List.mem_cons_of_mem _ (minList_mem (List.cons_ne_nil y l))

private theorem minList_le : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → minList l ≤ x
  | [y], x, h => by
    rw [List.mem_singleton.mp h]
    exact Nat.le_refl _
  | y :: z :: l, x, h => by
    rw [minList]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minList_le h)

/-- If an injective map `F` of the atoms that fixes `0` carries the cycles in the mask `m₁` to
those in the mask `m₂`, then the canonical mask of `m₂` is at most that of `m₁`. -/
theorem canon_le_canon {k m₁ m₂ : ℕ} (F : ℕ → ℕ) (h0 : F 0 = 0) (hF : ∀ a, F a < k)
    (hinj : ∀ a < k, ∀ b < k, F a = F b → a = b)
    (hcyc : ∀ a < k, ∀ b < k, ∀ c < k,
      m₁.testBit ((a * k + b) * k + c) = m₂.testBit ((F a * k + F b) * k + F c)) :
    canon k m₂ ≤ canon k m₁ := by
  have hk : 0 < k := Nat.zero_lt_of_lt (hF 0)
  obtain ⟨t₀, ht₀, -⟩ := exists_mapOf_eq (k := k) (fun a => if a < k then a else 0)
    (by simp [hk]) (fun a => by split_ifs <;> assumption)
    (fun a ha b hb h => by simpa [ha, hb] using h)
  have hne : (injMaps k).map (pull k m₁) ≠ [] :=
    List.ne_nil_of_mem (List.mem_map.mpr ⟨t₀, ht₀, rfl⟩)
  obtain ⟨t₁, ht₁, heq⟩ := List.mem_map.mp (minList_mem hne)
  have hlt := mapOf_lt hk t₁
  obtain ⟨t', ht', hmap⟩ := exists_mapOf_eq (k := k) (fun a => F (mapOf k t₁ a))
    (by rw [mapOf_zero, h0]) (fun a => hF _)
    (fun a ha b hb h => mapOf_injective ht₁ ha hb (hinj _ (hlt a) _ (hlt b) h))
  have hpull : pull k m₁ t₁ = pull k m₂ t' := pull_eq_pull fun a ha b hb c hc => by
    rw [hmap a ha, hmap b hb, hmap c hc]
    exact hcyc _ (hlt a) _ (hlt b) _ (hlt c)
  rw [canon, canon, ← heq, hpull]
  exact minList_le (List.mem_map.mpr ⟨t', ht', rfl⟩)

theorem ne_of_nodup : ∀ {l : List ℕ}, nodup l = true → ∀ {i j : ℕ} {x y : ℕ}, i < j →
    l[i]? = some x → l[j]? = some y → x ≠ y
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | x₀ :: l, h, i, j, x, y, hij, hi, hj => by
    simp only [nodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      cases i with
      | zero =>
        obtain rfl : x₀ = x := by simpa using hi
        exact fun hxy => h.1 (hxy ▸ List.mem_of_getElem? hj)
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        exact ne_of_nodup h.2 (Nat.lt_of_succ_lt_succ hij) hi hj

/-! ### Listings by least labellings

A longer listing is checked in linear time when every entry is given by the labelling that is
least in its isomorphism class, for the number formed by the cycles of a list of triples, and
these numbers increase along the list. -/

/-- The index of the image of the triple with index `i` under the map of atoms coded by `t`. -/
def srcIndex (k t i : ℕ) : ℕ :=
  (mapOf k t (i / k / k) * k + mapOf k t (i / k % k)) * k + mapOf k t (i % k)

/-- The number whose binary digit `j` is the bit `idx[j]` of the mask `m`. -/
def numOf (m : ℕ) (idx : List ℕ) : ℕ := idx.foldr (fun i acc => 2 * acc + (m.testBit i).toNat) 0

/-- Whether the map of atoms coded by `t` commutes with converse. -/
def isConvMap (k : ℕ) (conv : ℕ → ℕ) (t : ℕ) : Bool :=
  (List.range k).all fun a => mapOf k t (conv a) == conv (mapOf k t a)

/-- The codes of the injective maps of `k` atoms that fix `0` and commute with converse. -/
def convMaps (k : ℕ) (conv : ℕ → ℕ) : List ℕ := (injMaps k).filter (isConvMap k conv)

/-- The images of the triples `cols` under each map of `convMaps`. -/
def colTables (k : ℕ) (conv : ℕ → ℕ) (cols : List ℕ) : List (List ℕ) :=
  (convMaps k conv).map fun t => cols.map (srcIndex k t)

/-- Whether a list of numbers is strictly increasing. -/
def increasing : List ℕ → Bool
  | a :: b :: l => decide (a < b) && increasing (b :: l)
  | _ => true

/-- Whether the mask `m` has the least number, over the triples `cols`, among its images under
the maps of `convMaps`. -/
def isLeast (k : ℕ) (conv : ℕ → ℕ) (cols : List ℕ) (m : ℕ) : Bool :=
  (colTables k conv cols).all fun idx => decide (numOf m cols ≤ numOf m idx)

/-- Whether `cols` are indices of triples of `k` atoms, and the numbers of the masks over `cols`
increase along the list. -/
def checkIncreasing (k : ℕ) (cols masks : List ℕ) : Bool :=
  cols.all (fun i => decide (i < k * k * k)) && increasing (masks.map fun m => numOf m cols)

private theorem index_eq {k i : ℕ} : (i / k / k * k + i / k % k) * k + i % k = i := by
  rw [Nat.mul_comm (i / k / k) k, Nat.div_add_mod, Nat.mul_comm (i / k) k, Nat.div_add_mod]

private theorem foldr_congr {f g : ℕ → ℕ → ℕ} : ∀ {l : List ℕ},
    (∀ i ∈ l, ∀ acc, f i acc = g i acc) → l.foldr f 0 = l.foldr g 0
  | [], _ => rfl
  | i :: l, h => by
    rw [List.foldr_cons, List.foldr_cons, foldr_congr fun j hj => h j (List.mem_cons_of_mem _ hj),
      h i List.mem_cons_self]

/-- If an injective map `F` of the atoms that fixes `0` and commutes with converse carries the
cycles in the mask `m₁` to those in the mask `m₂`, and `m₂` is least, then the number of `m₂` is
at most that of `m₁`. -/
theorem numOf_le_numOf {k : ℕ} {conv : ℕ → ℕ} {cols : List ℕ} {m₁ m₂ : ℕ}
    (hcols : ∀ i ∈ cols, i < k * k * k)
    (hleast : ∀ idx ∈ colTables k conv cols, numOf m₂ cols ≤ numOf m₂ idx)
    (F : ℕ → ℕ) (h0 : F 0 = 0) (hF : ∀ a, F a < k)
    (hinj : ∀ a < k, ∀ b < k, F a = F b → a = b)
    (hconv : ∀ a < k, conv a < k ∧ F (conv a) = conv (F a))
    (hcyc : ∀ a < k, ∀ b < k, ∀ c < k,
      m₁.testBit ((a * k + b) * k + c) = m₂.testBit ((F a * k + F b) * k + F c)) :
    numOf m₂ cols ≤ numOf m₁ cols := by
  have hk : 0 < k := Nat.zero_lt_of_lt (hF 0)
  obtain ⟨t, ht, hmap⟩ := exists_mapOf_eq F h0 hF hinj
  have ht' : t ∈ convMaps k conv := by
    refine List.mem_filter.mpr ⟨ht, ?_⟩
    simp only [isConvMap, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro a ha
    rw [hmap _ (hconv a ha).1, hmap a ha, (hconv a ha).2]
  have heq : numOf m₂ (cols.map (srcIndex k t)) = numOf m₁ cols := by
    rw [numOf, numOf, List.foldr_map]
    refine foldr_congr fun i hi acc => ?_
    have hi := hcols i hi
    have h₁ : i / k < k * k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm k (k * k)])
    have ha : i / k / k < k := Nat.div_lt_of_lt_mul h₁
    have hb : i / k % k < k := Nat.mod_lt _ hk
    have hc : i % k < k := Nat.mod_lt _ hk
    have := hcyc _ ha _ hb _ hc
    rw [index_eq] at this
    simp only [srcIndex, hmap _ ha, hmap _ hb, hmap _ hc, this]
  exact heq ▸ hleast _ (List.mem_map.mpr ⟨t, ht', rfl⟩)

theorem lt_of_increasing : ∀ {l : List ℕ}, increasing l = true → ∀ {i j : ℕ} {x y : ℕ}, i < j →
    l[i]? = some x → l[j]? = some y → x < y
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | [a], _, i, j, x, y, hij, hi, hj => by
    cases j with
    | zero => omega
    | succ j => simp at hj
  | a :: b :: l, h, i, j, x, y, hij, hi, hj => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      cases i with
      | zero =>
        obtain rfl : a = x := by simpa using hi
        cases j with
        | zero =>
          obtain rfl : b = y := by simpa using hj
          exact h.1
        | succ j =>
          exact h.1.trans (lt_of_increasing h.2 (Nat.succ_pos j) rfl hj)
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        exact lt_of_increasing h.2 (Nat.lt_of_succ_lt_succ hij) hi hj

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

private theorem canon_le_of_equiv {g₁ g₂ : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g₁ : Set (Cycle (Fin s) (Fin n))))]
    [LawfulAtomStructure (ofCycles (g₂ : Set (Cycle (Fin s) (Fin n))))]
    (e : RelationAlgebraEquiv (ComplexAlgebra (ofCycles (g₁ : Set (Cycle (Fin s) (Fin n)))))
      (ComplexAlgebra (ofCycles (g₂ : Set (Cycle (Fin s) (Fin n)))))) :
    CycleCode.canon (1 + s + 2 * n) (cycleCode g₂).mask ≤
      CycleCode.canon (1 + s + 2 * n) (cycleCode g₁).mask := by
  obtain ⟨φ, -, -, hid, hcyc⟩ := ComplexAlgebra.exists_equiv_of_relationAlgebraEquiv e
  let F : ℕ → ℕ := fun c => code (φ (decode s n c))
  have h0 : F 0 = 0 := by
    have h : φ one = one := (hid one).mpr rfl
    change code (φ (decode s n 0)) = 0
    rw [show decode s n 0 = one from by simp [decode], h]
    rfl
  have hinj : ∀ a < 1 + s + 2 * n, ∀ b < 1 + s + 2 * n, F a = F b → a = b := by
    intro a ha b hb hab
    have := φ.injective ((cycleCodeSound g₂).enc_injective hab)
    rw [← code_decode ha, ← code_decode hb, this]
  refine CycleCode.canon_le_canon F h0 (fun _ => code_lt _) hinj fun a ha b hb c hc => ?_
  change (cycleCode g₁).cyc a b c = (cycleCode g₂).cyc (F a) (F b) (F c)
  conv_lhs => rw [← code_decode ha, ← code_decode hb, ← code_decode hc]
  rw [cycleCode_cyc, cycleCode_cyc]
  apply Bool.eq_iff_iff.mpr
  rw [memCycles_iff, memCycles_iff]
  exact (hcyc _ _ _).symm

/-- Atom structures with isomorphic complex algebras have the same canonical mask. -/
theorem canon_eq_of_equiv {g₁ g₂ : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g₁ : Set (Cycle (Fin s) (Fin n))))]
    [LawfulAtomStructure (ofCycles (g₂ : Set (Cycle (Fin s) (Fin n))))]
    (e : RelationAlgebraEquiv (ComplexAlgebra (ofCycles (g₁ : Set (Cycle (Fin s) (Fin n)))))
      (ComplexAlgebra (ofCycles (g₂ : Set (Cycle (Fin s) (Fin n)))))) :
    CycleCode.canon (1 + s + 2 * n) (cycleCode g₁).mask =
      CycleCode.canon (1 + s + 2 * n) (cycleCode g₂).mask :=
  Nat.le_antisymm (canon_le_of_equiv e.symm) (canon_le_of_equiv e)

private theorem numOf_le_of_equiv {g₁ g₂ : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g₁ : Set (Cycle (Fin s) (Fin n))))]
    [LawfulAtomStructure (ofCycles (g₂ : Set (Cycle (Fin s) (Fin n))))] {cols : List ℕ}
    (hcols : ∀ i ∈ cols, i < (1 + s + 2 * n) * (1 + s + 2 * n) * (1 + s + 2 * n))
    (hleast : ∀ idx ∈ CycleCode.colTables (1 + s + 2 * n) (convCode s) cols,
      CycleCode.numOf (cycleCode g₂).mask cols ≤ CycleCode.numOf (cycleCode g₂).mask idx)
    (e : RelationAlgebraEquiv (ComplexAlgebra (ofCycles (g₁ : Set (Cycle (Fin s) (Fin n)))))
      (ComplexAlgebra (ofCycles (g₂ : Set (Cycle (Fin s) (Fin n)))))) :
    CycleCode.numOf (cycleCode g₂).mask cols ≤ CycleCode.numOf (cycleCode g₁).mask cols := by
  obtain ⟨φ, -, hconv, hid, hcyc⟩ := ComplexAlgebra.exists_equiv_of_relationAlgebraEquiv e
  let F : ℕ → ℕ := fun c => code (φ (decode s n c))
  have h0 : F 0 = 0 := by
    have h : φ one = one := (hid one).mpr rfl
    change code (φ (decode s n 0)) = 0
    rw [show decode s n 0 = one from by simp [decode], h]
    rfl
  have hinj : ∀ a < 1 + s + 2 * n, ∀ b < 1 + s + 2 * n, F a = F b → a = b := by
    intro a ha b hb hab
    have := φ.injective ((cycleCodeSound g₂).enc_injective hab)
    rw [← code_decode ha, ← code_decode hb, this]
  have hconv' : ∀ a < 1 + s + 2 * n,
      convCode s a < 1 + s + 2 * n ∧ F (convCode s a) = convCode s (F a) := by
    intro a ha
    refine ⟨(cycleCodeSound g₁).lawful.conv_lt ha, ?_⟩
    change code (φ (decode s n (convCode s a))) = convCode s (code (φ (decode s n a)))
    rw [← code_conv, ← code_decode ha, ← code_conv, decode_code, decode_code]
    exact congrArg code (hconv _)
  refine CycleCode.numOf_le_numOf hcols hleast F h0 (fun _ => code_lt _) hinj hconv'
    fun a ha b hb c hc => ?_
  change (cycleCode g₁).cyc a b c = (cycleCode g₂).cyc (F a) (F b) (F c)
  conv_lhs => rw [← code_decode ha, ← code_decode hb, ← code_decode hc]
  rw [cycleCode_cyc, cycleCode_cyc]
  apply Bool.eq_iff_iff.mpr
  rw [memCycles_iff, memCycles_iff]
  exact (hcyc _ _ _).symm

namespace IsoClass

/-- A listing of isomorphism classes has no repetition when the masks of its entries are least
and pass `CycleCode.checkIncreasing`. -/
theorem injective_of_least {N : ℕ} (f : Fin N → ofSymmNsymm s n) (cols masks : List ℕ)
    (hf : ∀ i : Fin N, ∃ (g : Finset (Cycle (Fin s) (Fin n)))
      (h : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))),
        f i = ⟦⟨g, h⟩⟧ ∧ masks[i.val]? = some (cycleCode g).mask ∧
          CycleCode.isLeast (1 + s + 2 * n) (convCode s) cols (cycleCode g).mask = true)
    (hc : CycleCode.checkIncreasing (1 + s + 2 * n) cols masks = true) :
    Function.Injective f := by
  simp only [CycleCode.checkIncreasing, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hcols, hinc⟩ := hc
  have hleast {g : Finset (Cycle (Fin s) (Fin n))}
      (h : CycleCode.isLeast (1 + s + 2 * n) (convCode s) cols (cycleCode g).mask = true) :
      ∀ idx ∈ CycleCode.colTables (1 + s + 2 * n) (convCode s) cols,
        CycleCode.numOf (cycleCode g).mask cols ≤ CycleCode.numOf (cycleCode g).mask idx := by
    simpa only [CycleCode.isLeast, List.all_eq_true, decide_eq_true_eq] using h
  have key : ∀ i j : Fin N, i < j → f i ≠ f j := by
    intro i j hij heq
    obtain ⟨g₁, h₁, hf₁, hc₁, hl₁⟩ := hf i
    obtain ⟨g₂, h₂, hf₂, hc₂, hl₂⟩ := hf j
    rw [hf₁, hf₂] at heq
    obtain ⟨e⟩ := Quotient.exact heq
    have hlt : CycleCode.numOf (cycleCode g₁).mask cols <
        CycleCode.numOf (cycleCode g₂).mask cols :=
      CycleCode.lt_of_increasing hinc hij
        (by rw [List.getElem?_map, hc₁]; rfl) (by rw [List.getElem?_map, hc₂]; rfl)
    have h₁₂ := numOf_le_of_equiv hcols (hleast hl₂) e
    have h₂₁ := numOf_le_of_equiv hcols (hleast hl₁) e.symm
    omega
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (key i j h)
  · exact h
  · exact absurd heq.symm (key j i h)

/-- A listing of isomorphism classes has no repetition when the masks of its entries pass
`CycleCode.checkDistinct`. -/
theorem injective_of_checkDistinct {N : ℕ} (f : Fin N → ofSymmNsymm s n) (masks : List ℕ)
    (hf : ∀ i : Fin N, ∃ (g : Finset (Cycle (Fin s) (Fin n)))
      (h : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))),
        f i = ⟦⟨g, h⟩⟧ ∧ masks[i.val]? = some (cycleCode g).mask)
    (hc : CycleCode.checkDistinct (1 + s + 2 * n) masks = true) : Function.Injective f := by
  have key : ∀ i j : Fin N, i < j → f i ≠ f j := by
    intro i j hij heq
    obtain ⟨g₁, h₁, hf₁, hc₁⟩ := hf i
    obtain ⟨g₂, h₂, hf₂, hc₂⟩ := hf j
    rw [hf₁, hf₂] at heq
    obtain ⟨e⟩ := Quotient.exact heq
    refine CycleCode.ne_of_nodup hc hij ?_ ?_ (canon_eq_of_equiv e)
    · rw [List.getElem?_map, hc₁]
      rfl
    · rw [List.getElem?_map, hc₂]
      rfl
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (key i j h)
  · exact h
  · exact absurd heq.symm (key j i h)

/-- The isomorphism class `q` contains an atom structure whose cycles have the mask `m`. -/
def HasMask (q : ofSymmNsymm s n) (m : ℕ) : Prop :=
  ∃ (g : Finset (Cycle (Fin s) (Fin n)))
    (h : LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))),
      q = ⟦⟨g, h⟩⟧ ∧ (cycleCode g).mask = m

private theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (i : ℕ) (h : i < l₁.length),
      ∃ c, l₂[i]? = some c ∧ R l₁[i] c
  | _, _, .nil, _, h => absurd h (Nat.not_lt_zero _)
  | _, _, .cons hr _, 0, _ => ⟨_, rfl, hr⟩
  | _, _, .cons _ ht, i + 1, h => exists_of_forall₂ ht i (Nat.lt_of_succ_lt_succ h)

/-- A listing of isomorphism classes without repetition is a bijection when it has as many
entries as there are classes. The entries are listed with the masks of the cycles of atom
structures in them, which pass `CycleCode.checkDistinct`. -/
theorem bijective_of_checkDistinct {N : ℕ} (v : Vector (ofSymmNsymm s n) N) (masks : List ℕ)
    (hv : List.Forall₂ HasMask v.toList masks)
    (hc : CycleCode.checkDistinct (1 + s + 2 * n) masks = true)
    (hN : Nat.card (ofSymmNsymm s n) = N) (hpos : 0 < N) : Function.Bijective v.get := by
  have : Finite (ofSymmNsymm s n) := Nat.finite_of_card_ne_zero (by omega)
  refine (injective_of_checkDistinct v.get masks (fun i => ?_) hc).bijective_of_nat_card_le
    (by simp [hN])
  obtain ⟨m, hm, g, h, hq, rfl⟩ := exists_of_forall₂ hv i.val (by simp)
  exact ⟨g, h, by simpa [Vector.get] using hq, hm⟩

/-- The isomorphism class `q` contains an atom structure whose cycles have the mask `m`, and
`m` is least over the triples `cols`. -/
def HasLeastMask (cols : List ℕ) (q : ofSymmNsymm s n) (m : ℕ) : Prop :=
  HasMask q m ∧ CycleCode.isLeast (1 + s + 2 * n) (convCode s) cols m = true

/-- A listing of isomorphism classes by least labellings is a bijection when it has as many
entries as there are classes. The entries are listed with the masks of the cycles of atom
structures in them, which are least and pass `CycleCode.checkIncreasing`. -/
theorem bijective_of_least {N : ℕ} (v : Vector (ofSymmNsymm s n) N) (cols masks : List ℕ)
    (hv : List.Forall₂ (HasLeastMask cols) v.toList masks)
    (hc : CycleCode.checkIncreasing (1 + s + 2 * n) cols masks = true)
    (hN : Nat.card (ofSymmNsymm s n) = N) (hpos : 0 < N) : Function.Bijective v.get := by
  have : Finite (ofSymmNsymm s n) := Nat.finite_of_card_ne_zero (by omega)
  refine (injective_of_least v.get cols masks (fun i => ?_) hc).bijective_of_nat_card_le
    (by simp [hN])
  obtain ⟨m, hm, ⟨g, h, hq, rfl⟩, hl⟩ := exists_of_forall₂ hv i.val (by simp)
  exact ⟨g, h, by simpa [Vector.get] using hq, hm, hl⟩

/-- The classes of one type among the classes with a given number of atoms. -/
theorem sigma_mk_injective (s n : ℕ) {k : ℕ} (h : 1 + s + 2 * n = k) :
    Function.Injective fun q : ofSymmNsymm s n => (⟨s, ⟨n, h⟩, q⟩ : ofAtoms k) := by
  intro q q' heq
  simpa using heq

/-- If `f` lists the isomorphism classes of a type bijectively, then every finite integral relation
algebra of the type is isomorphic to the algebras of exactly one listed class. -/
theorem existsUnique_of_bijective {ι : Type*} (f : ι → ofSymmNsymm s n)
    (hf : Function.Bijective f) {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      f i = ⟦⟨g, h⟩⟧ ∧ Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  obtain ⟨g, h, ⟨e⟩⟩ := exists_ofCycles_of_isIntegral hA hs hn
  obtain ⟨i, hi⟩ := hf.2 ⟦⟨g, h⟩⟧
  refine ⟨i, ⟨g, h, hi, ⟨e⟩⟩, ?_⟩
  rintro j ⟨g', h', hj, ⟨e'⟩⟩
  have hq : (⟦⟨g', h'⟩⟧ : ofSymmNsymm s n) = ⟦⟨g, h⟩⟧ := Quotient.sound ⟨e'.symm.trans e⟩
  exact hf.1 (hj.trans (hq.trans hi.symm))

/-- If `f` lists the isomorphism classes with `k` atoms bijectively, then every finite integral
relation algebra with `k` atoms is isomorphic to the algebras of exactly one listed class. -/
theorem existsUnique_of_bijective_ofAtoms {ι : Type*} {k : ℕ} (f : ι → ofAtoms k)
    (hf : Function.Bijective f) {A : Type*} [RelationAlgebra A] [Finite A] (hA : IsIntegral A)
    (hs : (symmetricDiversityAtoms A).ncard = s)
    (hn : (nonsymmetricDiversityAtoms A).ncard = 2 * n) (hk : 1 + s + 2 * n = k) :
    ∃! i, ∃ (g : Set (Cycle (Fin s) (Fin n))) (h : LawfulAtomStructure (ofCycles g)),
      f i = ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩ ∧
        Nonempty (RelationAlgebraEquiv A (ComplexAlgebra (ofCycles g))) := by
  obtain ⟨g, h, ⟨e⟩⟩ := exists_ofCycles_of_isIntegral hA hs hn
  obtain ⟨i, hi⟩ := hf.2 ⟨s, ⟨n, hk⟩, ⟦⟨g, h⟩⟧⟩
  refine ⟨i, ⟨g, h, hi, ⟨e⟩⟩, ?_⟩
  rintro j ⟨g', h', hj, ⟨e'⟩⟩
  have hq : (⟦⟨g', h'⟩⟧ : ofSymmNsymm s n) = ⟦⟨g, h⟩⟧ := Quotient.sound ⟨e'.symm.trans e⟩
  exact hf.1 (hj.trans ((congrArg (fun q => (⟨s, ⟨n, hk⟩, q⟩ : ofAtoms k)) hq).trans hi.symm))

end IsoClass

end IntegralAtom

end Cslib.RelationAlgebra
