import C2Prop

def vec_minmax_swapPre (a : List C2Prop.I32) : Prop :=
  ∃ (hLen2 : 2 ≤ a.length),
    a.length ≤ 1000 ∧
    -1000000 ≤ (a[0]'(by omega)).toInt ∧ (a[0]'(by omega)).toInt ≤ 1000000 ∧
    -1000000 ≤ (a[1]'(by omega)).toInt ∧ (a[1]'(by omega)).toInt ≤ 1000000

def vec_minmax_swapSpec (a : List C2Prop.I32) : Int :=
  (a.length + 1 : Int)

def vec_minmax_swapPost (a : List C2Prop.I32) (env : C2Prop.Env) : Prop :=
  match a with
  | x :: y :: rest =>
    let diff := max x.toInt y.toInt - min x.toInt y.toInt
    env.lookup "a" = some (.arrI32 (y :: x :: (rest ++ [BitVec.ofInt 32 diff])))
  | _ => False
