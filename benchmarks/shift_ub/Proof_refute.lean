import C2Prop
import Spec
import Generated

theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  obtain ⟨out, cost, hExec, _⟩ := h (1 : BitVec 32) (32 : BitVec 32) trivial
  cases hExec with
  | call hBind hStmt hTy =>
      cases hStmt with
      | ret hEval =>
          have h0 : C2Prop.Env.bindParams C2Prop.Generated.compiled.params [C2Prop.Val.u32 1, C2Prop.Val.u32 32]
              = .ok [("x", C2Prop.Val.u32 1#32), ("s", C2Prop.Val.u32 32#32)] := rfl
          rw [h0] at hBind
          cases hBind
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.u32ShlChecked, bind, Except.bind] at hEval
