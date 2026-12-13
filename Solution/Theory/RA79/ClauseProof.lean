/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public meta import Lean.Elab.Tactic.ElabTerm
public import Lean.Elab.Tactic.ElabTerm

/-!
# Reconstructing clause deductions as Lean proof terms

A clause represents a function taking a refutation of each literal to
`False`. For a positive literal P the input is P → False, and for a
negative literal it is P. The roots are ordinary Lean proofs. A hint
gives the assumptions and an ordered list of applications of previous
clauses, with one open argument in each application except the last.
Each open argument yields a new fact by negation introduction or
classical double negation elimination. All references are untrusted.
The result sent to the kernel is made of applications, lambdas and lets.
-/

public meta section
namespace RACatalog.S0N2.RA79.ClauseProof
open Lean Meta Elab Tactic

private abbrev Atoms := Std.HashMap Nat Expr

private def inputType (atoms : Atoms) (x : Int) : Expr :=
  let a := atoms.getD x.natAbs (mkConst ``False)
  if x > 0 then mkNot a else a

private def splitLine (s : String) : TacticM (Array Int) := do
  let mut out := #[]
  for t in s.splitOn " " do
    if t.isEmpty then continue
    let some i := t.toInt? | throwError "invalid proof token {t}"
    out := out.push i
  return out

private structure Clause where
  lits : Array Int
  term : Expr
  deriving Inhabited

private def recordAtoms (atoms : Atoms) (root : Clause) : TacticM Atoms := do
  let mut atoms := atoms
  let mut ty ← inferType root.term
  for x in root.lits do
    unless ty.isForall do ty ← whnf ty
    unless ty.isForall do throwError "expected a clause argument in {ty}"
    if !atoms.contains x.natAbs then
      let mut a := ty.bindingDomain!
      if x > 0 then
        unless a.isForall do a ← whnf a
        unless a.isForall do throwError "expected a negative input in {a}"
        a := a.bindingDomain!
      atoms := atoms.insert x.natAbs a
    ty := ty.bindingBody!
  return atoms

private def deduction (atoms : Atoms) (cs : Array Clause) (base : Nat) (line : Array Int) :
    TacticM Clause := do
  let sep := line.idxOf 0
  let lits := line.extract 0 sep
  let mut known : Std.HashMap Int Nat := {}
  for i in [:lits.size] do
    known := known.insert (-lits[i]!) i
  let mut steps : Array (Expr × Expr) := #[]
  let mut term := mkConst ``False
  for i in [sep+1:line.size:2] do
    let c := cs[line[i]!.toNat]!
    let hole := line[i+1]!.toNat
    let count := lits.size + steps.size
    let extra := if hole < c.lits.size then 1 else 0
    let id := line[i]!.toNat
    let mut t := if id < base then c.term else mkBVar (cs.size + count + extra - id - 1)
    for j in [:c.lits.size] do
      if j == hole then
        t := mkApp t (mkBVar 0)
      else
        let some index := known[-c.lits[j]!]?
          | throwError "missing premise for {c.lits[j]!} at {i}"
        t := mkApp t (mkBVar (count + extra - index - 1))
    if hole == c.lits.size then
      term := t
      break
    let x := c.lits[hole]!
    t := mkLambda `h .default (inputType atoms x) t
    if x > 0 then
      t := mkApp2 (mkConst ``Classical.byContradiction) (inputType atoms (-x)) t
    known := known.insert x count
    steps := steps.push (inputType atoms (-x),t)
  for (ty,val) in steps.reverse do
    term := mkLet `h ty val term true
  for x in lits.reverse do
    term := mkLambda `a .default (inputType atoms x) term
  return ⟨lits,term⟩

elab "closeRup" "[" roots:term,* "]" data:str : tactic => withMainContext do
  let lines := (data.getString.splitOn "\n").filter (!·.isEmpty) |>.toArray
  let mut cs := #[]
  let mut atoms : Atoms := {}
  for stx in roots.getElems do
    let t ← withoutModifyingState <| Term.elabTermAndSynthesize stx none
    let c : Clause := ⟨← splitLine lines[cs.size]!,← instantiateMVars t⟩
    atoms ← recordAtoms atoms c
    cs := cs.push c
  let base := cs.size
  for i in [base:lines.size] do
    cs := cs.push (← deduction atoms cs base (← splitLine lines[i]!))
  let mut t := cs.back!.term
  for i in [1:cs.size-base] do
    let c := cs[cs.size - i - 1]!
    let mut ty := mkConst ``False
    for x in c.lits.reverse do
      ty := mkForall `a .default (inputType atoms x) ty
    t := mkLet `h ty c.term t true
  let g ← getMainGoal
  g.assign t
  replaceMainGoal []

end RACatalog.S0N2.RA79.ClauseProof
