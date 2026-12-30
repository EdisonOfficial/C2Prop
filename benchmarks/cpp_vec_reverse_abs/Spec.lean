import C2Prop

def vec_reverse_absPre (a : List C2Prop.I32) : Prop :=
  ∃ (hLen : 2 ≤ a.length),
    a.length ≤ 1000 ∧
    -1000000 ≤ (a[a.length - 1]'(by omega)).toInt ∧
    (a[a.length - 1]'(by omega)).toInt ≤ 1000000

def vec_reverse_absSpec (a : List C2Prop.I32) : Int :=
  if h : 2 ≤ a.length then
    let last := a[a.length - 1]'(by omega)
    (if last.toInt < 0 then -last.toInt else last.toInt) + (a.length - 1 : Int)
  else 0

def vec_reverse_absPost (a : List C2Prop.I32) (env : C2Prop.Env) : Prop :=
  env.lookup "a" = some (.arrI32 a.reverse.dropLast)
