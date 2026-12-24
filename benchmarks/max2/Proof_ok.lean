import C2Prop
import Spec
import Generated

theorem verified : C2Prop.Generated.obligation := by
  intro a b
  by_cases h : a.toInt ≥ b.toInt
  · refine ⟨.i32 a, 6, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("a", .i32 a), ("b", .i32 b)])
      · rfl
      · apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 2)
        · simp [C2Prop.Generated.compiled, C2Prop.evalExpr, C2Prop.Env.lookup,
                C2Prop.evalCmpOp, C2Prop.boolToI32, h, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.ret
          simp [C2Prop.evalExpr, C2Prop.Env.lookup]
      · rfl
    · simp [C2Prop.Val.toBitVec, max2Spec, h]
  · refine ⟨.i32 b, 6, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("a", .i32 a), ("b", .i32 b)])
      · rfl
      · apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 3) (c2 := 2)
        · simp [C2Prop.Generated.compiled, C2Prop.evalExpr, C2Prop.Env.lookup,
                C2Prop.evalCmpOp, C2Prop.boolToI32, h, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.ret
          simp [C2Prop.evalExpr, C2Prop.Env.lookup]
      · rfl
    · simp [C2Prop.Val.toBitVec, max2Spec, h]
