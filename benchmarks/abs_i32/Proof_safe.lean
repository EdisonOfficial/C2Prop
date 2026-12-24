import C2Prop
import Spec
import Generated

theorem verified : C2Prop.Generated.obligation := by
  intro x hPre
  unfold abs_i32Pre at hPre
  have hge := C2Prop.i32_toInt_ge x
  have hle := C2Prop.i32_toInt_le x
  by_cases hneg : x.toInt < 0
  · have hNegLo : -2147483648 ≤ -x.toInt := by omega
    have hNegHi : -x.toInt ≤ 2147483647 := by omega
    have hRange : C2Prop.inI32Range (-x.toInt) = true :=
      C2Prop.inI32Range_of_bounds hNegLo hNegHi
    refine ⟨.i32 (BitVec.ofInt 32 (-x.toInt)), 7, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("x", .i32 x)])
      · rfl
      · apply C2Prop.ExecStmt.iteTrue (v := .i32 (1 : BitVec 32)) (c1 := 3) (c2 := 3)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                C2Prop.boolToI32, hneg, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.ret
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.i32NegChecked,
                hRange, bind, Except.bind]
      · rfl
    · simp [C2Prop.Val.toBitVec, abs_i32Spec, hneg, C2Prop.bitVec_ofInt_toInt hNegLo hNegHi]
  · refine ⟨.i32 x, 6, ?_, ?_⟩
    · apply C2Prop.Exec.call (env := [("x", .i32 x)])
      · rfl
      · apply C2Prop.ExecStmt.iteFalse (v := .i32 (0 : BitVec 32)) (c1 := 3) (c2 := 2)
        · simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
                C2Prop.boolToI32, hneg, bind, Except.bind]
        · decide
        · apply C2Prop.ExecStmt.ret
          simp [C2Prop.evalExpr, C2Prop.Env.lookup]
      · rfl
    · simp [C2Prop.Val.toBitVec, abs_i32Spec, hneg]
