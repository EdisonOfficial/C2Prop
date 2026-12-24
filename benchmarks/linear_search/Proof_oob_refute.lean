import C2Prop
import Spec
import Generated

private def oobBody : C2Prop.CStmt :=
  .seq (.ite (.eq (.index "a" (.var "i")) (.var "target")) (.ret (.var "i")) .skip)
       (.assign "i" (.add (.var "i") (.litI32 (BitVec.ofInt 32 1))))

private def oobLoop : C2Prop.CStmt :=
  .whileLoop (.le (.var "i") (.var "n")) oobBody

private theorem no_exec_at_1 :
    let a : List C2Prop.I32 := [BitVec.ofInt 32 10]
    let n : C2Prop.I32 := BitVec.ofInt 32 1
    let target : C2Prop.I32 := BitVec.ofInt 32 20
    ∀ outcome cost, ¬ C2Prop.ExecStmt
      [("i", C2Prop.Val.i32 (BitVec.ofInt 32 1)), ("a", C2Prop.Val.arrI32 a),
       ("n", C2Prop.Val.i32 n), ("target", C2Prop.Val.i32 target)]
      oobLoop outcome cost := by
  intro a n target outcome cost hExec
  cases hExec with
  | whileFalse hCond1 hFalse1 =>
      simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
            C2Prop.boolToI32, n, bind, Except.bind] at hCond1
      rcases hCond1 with ⟨rfl, _⟩
      simp [C2Prop.Val.isTruthy] at hFalse1
  | whileTrueNormal hCond1 _ hBody1 _ =>
      cases hBody1 with
      | seqNormal hIf1 _ =>
          cases hIf1 with
          | iteTrue hC1 _ _ =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.arrayGetChecked,
                    a, bind, Except.bind] at hC1
          | iteFalse hC1 _ _ =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.arrayGetChecked,
                    a, bind, Except.bind] at hC1
  | whileTrueReturn hCond1 _ hBody1 =>
      cases hBody1 with
      | seqNormal _ hInc => cases hInc
      | seqReturn hIf1 =>
          cases hIf1 with
          | iteTrue hC1 _ _ =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.arrayGetChecked,
                    a, bind, Except.bind] at hC1
          | iteFalse hC1 _ _ =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.arrayGetChecked,
                    a, bind, Except.bind] at hC1
  | whileTrueContinued _ _ hBody1 _ =>
      cases hBody1 with
      | seqNormal _ hInc => cases hInc
      | seqContinued hIf1 =>
          cases hIf1 with
          | iteTrue _ _ hR => cases hR
          | iteFalse _ _ hS => cases hS
  | whileTrueBroke _ _ hBody1 =>
      cases hBody1 with
      | seqNormal _ hInc => cases hInc
      | seqBroke hIf1 =>
          cases hIf1 with
          | iteTrue _ _ hR => cases hR
          | iteFalse _ _ hS => cases hS

private theorem no_exec_at_0 :
    let a : List C2Prop.I32 := [BitVec.ofInt 32 10]
    let n : C2Prop.I32 := BitVec.ofInt 32 1
    let target : C2Prop.I32 := BitVec.ofInt 32 20
    ∀ outcome cost, ¬ C2Prop.ExecStmt
      [("i", C2Prop.Val.i32 (BitVec.ofInt 32 0)), ("a", C2Prop.Val.arrI32 a),
       ("n", C2Prop.Val.i32 n), ("target", C2Prop.Val.i32 target)]
      oobLoop outcome cost := by
  intro a n target outcome cost hExec
  cases hExec with
  | whileFalse hCond0 hFalse0 =>
      simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalCmpOp,
            C2Prop.boolToI32, n, bind, Except.bind] at hCond0
      rcases hCond0 with ⟨rfl, _⟩
      simp [C2Prop.Val.isTruthy] at hFalse0
  | whileTrueNormal hCond0 _ hBody0 hRest1 =>
      cases hBody0 with
      | seqNormal hIf0 hInc0 =>
          cases hIf0 with
          | iteTrue hC0 hT0 _ =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.arrayGetChecked,
                    C2Prop.evalCmpOp, C2Prop.boolToI32, a, target,
                    bind, Except.bind] at hC0
              rcases hC0 with ⟨rfl, _⟩
              simp [C2Prop.Val.isTruthy] at hT0
          | iteFalse _ _ hSk0 =>
              cases hSk0
              cases hInc0 with
              | assign hAdd0 hUpd0 =>
                  simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.evalBinOp,
                        C2Prop.i32AddChecked, C2Prop.inI32Range,
                        C2Prop.I32_MIN, C2Prop.I32_MAX,
                        bind, Except.bind] at hAdd0
                  rcases hAdd0 with ⟨rfl, _⟩
                  change Except.ok [("i", C2Prop.Val.i32 (BitVec.ofInt 32 1)),
                                    ("a", C2Prop.Val.arrI32 a),
                                    ("n", C2Prop.Val.i32 n),
                                    ("target", C2Prop.Val.i32 target)] = Except.ok _ at hUpd0
                  injection hUpd0 with hEnv1
                  subst hEnv1
                  exact no_exec_at_1 _ _ hRest1
  | whileTrueContinued _ _ hBody0 _ =>
      cases hBody0 with
      | seqNormal _ hInc => cases hInc
      | seqContinued hIf0 =>
          cases hIf0 with
          | iteTrue _ _ hR => cases hR
          | iteFalse _ _ hS => cases hS
  | whileTrueBroke _ _ hBody0 =>
      cases hBody0 with
      | seqNormal _ hInc => cases hInc
      | seqBroke hIf0 =>
          cases hIf0 with
          | iteTrue _ _ hR => cases hR
          | iteFalse _ _ hS => cases hS
  | whileTrueReturn hCond0 _ hBody0 =>
      cases hBody0 with
      | seqNormal _ hInc => cases hInc
      | seqReturn hIf0 =>
          cases hIf0 with
          | iteTrue hC0 hT0 _ =>
              simp [C2Prop.evalExpr, C2Prop.Env.lookup, C2Prop.arrayGetChecked,
                    C2Prop.evalCmpOp, C2Prop.boolToI32, a, target,
                    bind, Except.bind] at hC0
              rcases hC0 with ⟨rfl, _⟩
              simp [C2Prop.Val.isTruthy] at hT0
          | iteFalse _ _ hSk0 => cases hSk0

theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  let a : List C2Prop.I32 := [BitVec.ofInt 32 10]
  let n : C2Prop.I32 := BitVec.ofInt 32 1
  let target : C2Prop.I32 := BitVec.ofInt 32 20
  have hPre : linear_searchPre a n target := by
    unfold linear_searchPre; constructor <;> decide
  obtain ⟨out, cost, hExec, _⟩ := h a n target hPre
  cases hExec with
  | call hBind hStmt _ =>
      change Except.ok [("a", C2Prop.Val.arrI32 a), ("n", C2Prop.Val.i32 n), ("target", C2Prop.Val.i32 target)] = Except.ok _ at hBind
      injection hBind with hEnv
      subst hEnv
      cases hStmt with
      | seqNormal hS1 _ =>
          cases hS1 with
          | seqNormal hDecl hLoop =>
              cases hDecl with
              | declSome hEvalD _ =>
                  simp [C2Prop.evalExpr] at hEvalD
                  rcases hEvalD with ⟨rfl, _⟩
                  exact no_exec_at_0 _ _ hLoop
      | seqReturn hS1 =>
          cases hS1 with
          | seqNormal hDecl hLoop =>
              cases hDecl with
              | declSome hEvalD _ =>
                  simp [C2Prop.evalExpr] at hEvalD
                  rcases hEvalD with ⟨rfl, _⟩
                  exact no_exec_at_0 _ _ hLoop
          | seqReturn hD => cases hD
