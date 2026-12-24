import C2Prop
import Spec
import Generated

theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  obtain ⟨out, cost, hExec, _⟩ := h (BitVec.ofInt 32 1) (BitVec.ofInt 32 0)
  cases hExec with
  | call hBind hStmt hTy =>
      change Except.ok [("a", C2Prop.Val.i32 (BitVec.ofInt 32 1)),
                        ("b", C2Prop.Val.i32 (BitVec.ofInt 32 0))] = Except.ok _ at hBind
      injection hBind with hEnv
      subst hEnv
      cases hStmt with
      | ret hEval =>
          simp [C2Prop.Generated.compiled, C2Prop.evalExpr, C2Prop.Env.lookup,
                C2Prop.evalBinOp, C2Prop.i32DivChecked, bind, Except.bind] at hEval
