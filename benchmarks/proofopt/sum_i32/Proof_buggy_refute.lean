import C2Prop
import Spec
import Generated

theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  let n : C2Prop.I32 := BitVec.ofInt 32 65536
  have hPre : sum_i32Pre n := by
    unfold sum_i32Pre; constructor <;> decide
  obtain ⟨out, c1, c2, _, hOpt, _⟩ := h n hPre
  cases hOpt with
  | call hBind hStmt _ =>
      change Except.ok [("n", C2Prop.Val.i32 n)] = Except.ok _ at hBind
      injection hBind with hEnv
      subst hEnv
      cases hStmt with
      | ret hEval =>
          simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                C2Prop.i32SubChecked, C2Prop.i32MulChecked, C2Prop.i32DivChecked,
                C2Prop.inI32Range, C2Prop.I32_MIN, C2Prop.I32_MAX,
                n, bind, Except.bind] at hEval
