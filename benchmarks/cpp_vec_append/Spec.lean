import C2Prop

def append_sizePre (a : List C2Prop.I32) : Prop := a.length < 2^64 - 1

def append_sizeSpec (a : List C2Prop.I32) : Nat := a.length + 1

def append_sizePost (a : List C2Prop.I32) (env : C2Prop.Env) : Prop :=
  env.lookup "a" = some (.arrI32 (a ++ [7]))
