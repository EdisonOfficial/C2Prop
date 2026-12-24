import C2Prop
import Spec
import Generated

theorem verified : C2Prop.Generated.obligation := by
  intro a b
  refine ⟨.u32 (C2Prop.u32Add a b), 4, ?_, ?_⟩
  · apply C2Prop.Exec.call (env := [("a", .u32 a), ("b", .u32 b)])
    · rfl
    · apply C2Prop.ExecStmt.ret
      simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp, bind, Except.bind]
    · rfl
  · exact C2Prop.u32Add_toNat a b
