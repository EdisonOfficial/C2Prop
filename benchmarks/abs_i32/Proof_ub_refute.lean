import C2Prop
import Spec
import Generated

theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  obtain ⟨out, cost, hExec, _⟩ := h (BitVec.ofInt 32 (-2147483648))
  cases hExec with
  | call hBind hStmt hTy =>
      change Except.ok [("x", C2Prop.Val.i32 (BitVec.ofInt 32 (-2147483648)))] = Except.ok _ at hBind
      injection hBind with hEnv
      subst hEnv
      cases hStmt with
      | iteTrue hCond hTrue hBody =>
          cases hBody with
          | ret hEval =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.i32NegChecked,
                    C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX,
                    bind, Except.bind] at hEval
      | iteFalse hCond hFalse hBody =>
          simp [C2Prop.evalExpr, C2Prop.Env.lookup,
                C2Prop.evalCmpOp, C2Prop.boolToI32, bind, Except.bind] at hCond
          rcases hCond with ⟨rfl, _⟩
          simp [C2Prop.Val.isTruthy] at hFalse
