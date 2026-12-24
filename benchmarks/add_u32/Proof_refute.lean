import C2Prop
import Spec
import Generated

theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  obtain ⟨out, cost, hExec, hPost⟩ := h (1 : BitVec 32) (1 : BitVec 32)
  cases hExec with
  | call hBind hStmt hTy =>
      change Except.ok [("a", C2Prop.Val.u32 1), ("b", C2Prop.Val.u32 1)] = Except.ok _ at hBind
      injection hBind with hEnv
      subst hEnv
      cases hStmt with
      | ret hEval =>
          simp [C2Prop.Generated.compiled, C2Prop.evalExpr, C2Prop.Env.lookup,
                C2Prop.evalBinOp, C2Prop.u32Sub, bind, Except.bind] at hEval
          rcases hEval with ⟨rfl, _⟩
          simp [C2Prop.Val.toBitVec, addSpec] at hPost
