import C2Prop

def gatedSpec (enabled flag : Bool) := enabled && !flag

def gatedPost (enabled flag : Bool) (env : C2Prop.Env) : Prop :=
  env.lookup "flag" = some (C2Prop.boolToI32 (if enabled then !flag else flag))
