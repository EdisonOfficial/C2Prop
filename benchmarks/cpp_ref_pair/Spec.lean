import C2Prop

def clear_pairSpec (_a _b : C2Prop.I32) (env : C2Prop.Env) : Prop :=
  env.lookup "a" = some (.i32 0) ∧ env.lookup "b" = some (.i32 0)
