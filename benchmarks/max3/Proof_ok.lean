import C2Prop
import Spec
import Generated

theorem verified : C2Prop.Generated.obligation := by
  intro a b c
  let env0 : C2Prop.Env := [("a", .i32 a), ("b", .i32 b), ("c", .i32 c)]
  have hBind0 : C2Prop.Env.bindParams C2Prop.Generated.compiled.params [.i32 a, .i32 b, .i32 c] = .ok env0 := rfl
  let env1 : C2Prop.Env := ("m", .i32 a) :: env0
  have hDecl : C2Prop.ExecStmt env0 (.decl .i32 "m" (some (.var "a"))) (.normal env1) 2 := by
    apply C2Prop.ExecStmt.declSome
    · simp [C2Prop.evalExpr, C2Prop.Env.lookup, env0]
    · rfl
  let m1 : BitVec 32 := if b.toInt > a.toInt then b else a
  have hIf1 : ∃ k1, C2Prop.ExecStmt env1
      (.ite (.gt (.var "b") (.var "m")) (.assign "m" (.var "b")) .skip)
      (.normal (("m", .i32 m1) :: env0)) k1 := by
    by_cases h1 : b.toInt > a.toInt
    · refine ⟨6, ?_⟩
      apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 2)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32,
              env1, env0, h1, bind, Except.bind]
      · decide
      · apply C2Prop.ExecStmt.assign (v := .i32 b) (c := 1)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, env1, env0]
        · simp [C2Prop.Env.update, C2Prop.Val.type, env1, m1, h1]
          rfl
    · refine ⟨4, ?_⟩
      apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 3) (c2 := 0)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32,
              env1, env0, h1, bind, Except.bind]
      · decide
      · simp [m1, h1]; exact C2Prop.ExecStmt.skip
  obtain ⟨k1, hk1⟩ := hIf1
  let m2 : BitVec 32 := if c.toInt > m1.toInt then c else m1
  have hIf2 : ∃ k2, C2Prop.ExecStmt (("m", .i32 m1) :: env0)
      (.ite (.gt (.var "c") (.var "m")) (.assign "m" (.var "c")) .skip)
      (.normal (("m", .i32 m2) :: env0)) k2 := by
    by_cases h2 : c.toInt > m1.toInt
    · refine ⟨6, ?_⟩
      apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 2)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32,
              env0, h2, bind, Except.bind]
      · decide
      · apply C2Prop.ExecStmt.assign (v := .i32 c) (c := 1)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, env0]
        · simp [C2Prop.Env.update, C2Prop.Val.type, m2, h2]
          rfl
    · refine ⟨4, ?_⟩
      apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 3) (c2 := 0)
      · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp, C2Prop.boolToI32,
              env0, h2, bind, Except.bind]
      · decide
      · simp [m2, h2]; exact C2Prop.ExecStmt.skip
  obtain ⟨k2, hk2⟩ := hIf2
  have hRet : C2Prop.ExecStmt (("m", .i32 m2) :: env0) (.ret (.var "m")) (.returned (.i32 m2)) 2 := by
    apply C2Prop.ExecStmt.ret
    simp [C2Prop.evalExpr, C2Prop.Env.lookup]
  refine ⟨.i32 m2, ((2 + k1) + k2) + 2, ?_, ?_⟩
  · apply C2Prop.Exec.call hBind0
    · exact C2Prop.ExecStmt.seqNormal
        (C2Prop.ExecStmt.seqNormal (C2Prop.ExecStmt.seqNormal hDecl hk1) hk2) hRet
    · rfl
  · simp [C2Prop.Val.toBitVec, max3Spec, m2, m1]
    split <;> split <;> omega
