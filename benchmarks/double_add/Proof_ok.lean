import C2Prop
import Spec
import Generated

theorem verified : C2Prop.Generated.obligation := by
  intro a b hPre
  rcases hPre with ⟨rfl, rfl⟩
  refine ⟨.f64 0x3FD3333333333334#64, 4, ?_, ?_⟩
  · apply C2Prop.Exec.call
      (env := [("a", .f64 0x3FB999999999999A#64), ("b", .f64 0x3FC999999999999A#64)])
    · rfl
    · apply C2Prop.ExecStmt.ret (c := 3)
      simp only [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOpAll, bind, Except.bind]
      rfl
    · rfl
  · refine ⟨rfl, by decide, rfl⟩
