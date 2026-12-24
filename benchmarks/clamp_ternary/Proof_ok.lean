import C2Prop
import Spec
import Generated

theorem verified : C2Prop.Generated.obligation := by
  intro x lo hi _hPre
  by_cases h1 : x.toInt < lo.toInt
  · refine ⟨.i32 lo, 6, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("x", .i32 x), ("lo", .i32 lo), ("hi", .i32 hi)])
      · rfl
      · apply C2Prop.ExecStmt.ret (v := .i32 lo) (c := 5)
        simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, C2Prop.Val.isTruthy, h1, bind, Except.bind]
      · rfl
    · simp [C2Prop.Val.toBitVec, clamp_i32Spec, h1]
  · by_cases h2 : x.toInt > hi.toInt
    · refine ⟨.i32 hi, 10, ?_, ?_⟩
      · apply C2Prop.Exec.call (env := [("x", .i32 x), ("lo", .i32 lo), ("hi", .i32 hi)])
        · rfl
        · apply C2Prop.ExecStmt.ret (v := .i32 hi) (c := 9)
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, C2Prop.Val.isTruthy, h1, h2, bind, Except.bind]
        · rfl
      · simp [C2Prop.Val.toBitVec, clamp_i32Spec, h1, h2]
    · refine ⟨.i32 x, 10, ?_, ?_⟩
      · apply C2Prop.Exec.call (env := [("x", .i32 x), ("lo", .i32 lo), ("hi", .i32 hi)])
        · rfl
        · apply C2Prop.ExecStmt.ret (v := .i32 x) (c := 9)
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.boolToI32, C2Prop.Val.isTruthy, h1, h2, bind, Except.bind]
        · rfl
      · simp [C2Prop.Val.toBitVec, clamp_i32Spec, h1, h2]
