import BoundedPrimes.LK.Provability

/-!
Test data for check-lk-schemas.py. Print two small instances in negation
normal form, numbering each binder by its distance from the root.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic BoundedPrimes.Relativized BoundedPrimes.LKSum

private def term {n : ℕ} : Semiterm lang ℕ n → String
  | .bvar i => " v" ++ toString (n - 1 - i.val)
  | .fvar i => " f" ++ toString i
  | .func .zero _ => " 0"
  | .func .one _ => " 1"
  | .func .add ts => " +" ++ term (ts 0) ++ term (ts 1)
  | .func .mul ts => " *" ++ term (ts 0) ++ term (ts 1)

private def literal {n k : ℕ} (r : Relation k) (ts : Fin k → Semiterm lang ℕ n) : String :=
  match r with
  | .old .eq => " =" ++ term (ts 0) ++ term (ts 1)
  | .old .lt => " <" ++ term (ts 0) ++ term (ts 1)
  | .query => " R" ++ term (ts 0) ++ term (ts 1)

private def formula {n : ℕ} : Semiformula lang ℕ n → String
  | .verum => " T"
  | .falsum => " F"
  | .rel r ts => literal r ts
  | .nrel r ts => " !" ++ literal r ts
  | .and p q => " &" ++ formula p ++ formula q
  | .or p q => " |" ++ formula p ++ formula q
  | .exs p => " E" ++ formula p
  | .all p => " A" ++ formula p

def main : IO Unit := do
  for d in [0, 1] do
    IO.println (formula (rule atom d))
