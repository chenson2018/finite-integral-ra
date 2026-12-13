/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFourCheck
public import Solution.Theory.RA79.UnsignedFourNumbering

/-! # Exhaustive enumeration of four-support arrays

Use the canonical high block and number each low row by its first high
target. First enumerate the remaining permutation of high targets and
the two low permutations on the low rows. Then each high row can be
tested independently against all four low rows. Only the permutations
and compatibility among high rows need checking after this step.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four
open Function
namespace Cases

abbrev Block := Fin 4 → Side
abbrev Perm4 := Fin 4 → Fin 4

def perms : List Perm4 :=
  [![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1],
   ![0,3,1,2], ![0,3,2,1], ![1,0,2,3], ![1,0,3,2],
   ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0],
   ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0],
   ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1],
   ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]]

-- Four finite quantifiers and the six inequalities require nested instances.
set_option synthInstance.maxSize 512 in
private theorem memPerm (f : Perm4) (h : Injective f) : f ∈ perms := by
  have test : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      perms.any (fun g ↦ g 0 == a && g 1 == b && g 2 == c && g 3 == d) = true := by
    decide +kernel
  obtain ⟨g,m,e⟩ := List.any_eq_true.mp (test (f 0) (f 1) (f 2) (f 3)
    (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
    (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)))
  have eq : g = f := by
    apply funext
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨e.1.1.1,e.1.1.2,e.1.2,e.2⟩
  exact eq ▸ m

def all4 (p : Fin 4 → Bool) := p 0 && p 1 && p 2 && p 3

private theorem pass {p : Fin 4 → Bool} (e : ∀ i, p i = true) : all4 p = true := by
  simp [all4,e]

def combine (f g : Perm4) : Block := fun i ↦ (f i,g i)

def coversAll (L : Block) : Bool :=
  all4 fun i ↦ all4 fun j ↦ i == j || hits (L i) j || hits (L j) i

def linked (B C : Block) : Bool :=
  all4 fun i ↦ arrow (C i) (C (B i).1) && arrow (C (B i).2) (C i)

def lowHigh (H F : Block) : Bool :=
  all4 fun i ↦ arrow (F i) (H (F i).1) && arrow (H (F i).2) (F i)

def cross (H F L : Block) (i : Fin 4) (p : Side) : Bool :=
  let x := (H i,p)
  let y := fun j ↦ (F j,L j)
  onRow x (y p.1) 1 && onRow x (y p.2) 2 &&
    all4 fun j ↦ ((F j).1 != i || onRow (y j) x 1) && ((F j).2 != i || onRow (y j) x 2)

def distinct4 (p : Perm4) : Bool :=
  p 0 != p 1 && p 0 != p 2 && p 0 != p 3 && p 1 != p 2 && p 1 != p 3 && p 2 != p 3

private theorem distinctTest {p : Perm4} (h : Injective p) : distinct4 p = true := by
  simp [distinct4,h.eq_iff]

def choices (O : Fin 4 → List Side) : List Block :=
  (O 0).flatMap fun a ↦ (O 1).flatMap fun b ↦ (O 2).flatMap fun c ↦
    (O 3).map fun d ↦ ![a,b,c,d]

private theorem memChoices (O : Fin 4 → List Side) (K : Block)
    (m : ∀ i, K i ∈ O i) : K ∈ choices O := by
  refine List.mem_flatMap.mpr ⟨_,m 0,List.mem_flatMap.mpr ⟨_,m 1,
    List.mem_flatMap.mpr ⟨_,m 2,List.mem_map.mpr ⟨_,m 3,?_⟩⟩⟩⟩
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

def join (H K F L : Block) : Array4 :=
  ![(H 0,K 0),(H 1,K 1),(H 2,K 2),(H 3,K 3),
    (F 0,L 0),(F 1,L 1),(F 2,L 2),(F 3,L 3)]

def diagonals : List Block :=
  ((List.finRange 9).flatMap fun i ↦
    (List.finRange 9).map fun j ↦ combine (der i) (der j)).filter coversAll

def options (H F L : Block) (i : Fin 4) := Check.sides.filter (cross H F L i)

def arrays (H : Block) : List Array4 :=
  ((perms.map (combine id)).filter (lowHigh H)).flatMap fun F ↦
    (diagonals.filter fun L ↦ linked L F).flatMap fun L ↦
      ((choices (options H F L)).filter fun K ↦
        distinct4 (fun i ↦ (K i).1) && distinct4 (fun i ↦ (K i).2) && linked H K).map
          fun K ↦ join H K F L

private theorem lowDiag {L : Block}
    (u : Injective fun i ↦ (L i).1) (v : Injective fun i ↦ (L i).2)
    (fu : ∀ i, (L i).1 ≠ i) (fv : ∀ i, (L i).2 ≠ i)
    (pairs : ∀ i j, i ≠ j → (L i).1 = j ∨ (L i).2 = j ∨ (L j).1 = i ∨ (L j).2 = i) :
    L ∈ diagonals := by
  obtain ⟨i,e⟩ := derangements _ u fu
  obtain ⟨j,f⟩ := derangements _ v fv
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_map.mpr ⟨j,List.mem_finRange _,?_⟩⟩,pass fun a ↦ pass fun b ↦ ?_⟩
  · rw [← e,← f]
    rfl
  simp only [hits,Bool.or_eq_true,beq_iff_eq]
  by_cases eq : a = b
  · exact .inl (.inl eq)
  rcases pairs a b eq with h|h|h|h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr (.inl h)
  exact .inr (.inr h)

theorem included (g : Array4) (H K F L : Block)
    (high : ∀ i, g (hi i) = (H i, K i)) (low : ∀ i, g (lo i) = (F i, L i))
    (idF : ∀ i, (F i).1 = i) (injF : Injective fun i ↦ (F i).2)
    (ku : Injective fun i ↦ (K i).1) (kv : Injective fun i ↦ (K i).2)
    (lu : Injective fun i ↦ (L i).1) (lv : Injective fun i ↦ (L i).2)
    (fu : ∀ i, (L i).1 ≠ i) (fv : ∀ i, (L i).2 ≠ i)
    (pairs : ∀ i j, i ≠ j → (L i).1 = j ∨ (L i).2 = j ∨ (L j).1 = i ∨ (L j).2 = i)
    (real : Feasible g) : g ∈ arrays H := by
  have fit (j : Fin 8) : fits g (g j) = true := by
    have m : mixed g (0,0) = true := by
      simp [mixed,low,hits,idF]
    obtain ⟨live,start,v,_⟩ := real (0,0) (0,0) m m
    obtain ⟨r,w⟩ := start j
    exact (v _ r w).2
  have hh (i : Fin 4) := fit (hi i)
  have ll (i : Fin 4) := fit (lo i)
  simp only [fits,high,low,onRow,onSide,ite_true,show (2 : Fin 5) ≠ 1 by decide,
    ite_false,Bool.and_eq_true] at hh ll
  have memF : F ∈ (perms.map (combine id)).filter (lowHigh H) := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,memPerm _ injF,?_⟩,pass fun i ↦ ?_⟩
    · funext i
      exact Prod.ext (idF i).symm rfl
    exact Bool.and_eq_true_iff.mpr ⟨(ll i).1.1.1.1,(ll i).1.1.2.1⟩
  have memL : L ∈ diagonals.filter fun B ↦ linked B F := by
    refine List.mem_filter.mpr ⟨lowDiag lu lv fu fv pairs,pass fun i ↦ ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨(ll i).1.2.1,(ll i).2.1⟩
  have memK : K ∈ choices (options H F L) := by
    apply memChoices
    intro i
    refine List.mem_filter.mpr ⟨(by decide +kernel : ∀ x, x ∈ Check.sides) (K i),?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,pass fun j ↦ ?_⟩
    · simpa only [onRow,onSide,ite_true,show (2 : Fin 5) ≠ 1 by decide,ite_false,
        Bool.and_eq_true] using And.intro (hh i).1.2 (hh i).2
    simp only [onRow,onSide,ite_true,show (2 : Fin 5) ≠ 1 by decide,ite_false,
      Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
    constructor
    · by_cases e : (F j).1 = i
      · subst i
        exact .inr (ll j).1.1.1
      exact .inl e
    by_cases e : (F j).2 = i
    · subst i
      exact .inr (ll j).1.1.2
    exact .inl e
  refine List.mem_flatMap.mpr ⟨_,memF,List.mem_flatMap.mpr ⟨_,memL,
    List.mem_map.mpr ⟨K,List.mem_filter.mpr ⟨memK,?_⟩,?_⟩⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨distinctTest ku,distinctTest kv⟩,
      pass fun i ↦ Bool.and_eq_true_iff.mpr ⟨(hh i).1.1.1.2,(hh i).1.1.2.2⟩⟩
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨(high 0).symm,(high 1).symm,(high 2).symm,(high 3).symm,
    (low 0).symm,(low 1).symm,(low 2).symm,(low 3).symm⟩

end Cases
end RACatalog.S0N2.RA79.UnsignedEnd.Four
