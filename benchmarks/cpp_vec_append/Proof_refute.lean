import C2Prop
import Spec
import Generated

open C2Prop

-- The length is correct. The new element already disagrees on the empty input.
theorem refuted : ¬ C2Prop.Generated.obligation := by
  intro h
  obtain ⟨out, frame, cost, hRun, _, hPost⟩ := h [] (by unfold append_sizePre; decide)
  cases hRun with
  | fallthrough hFn _ _ hTy =>
    injection hFn
    subst_vars
    contradiction
  | call hFn hBind hStmt _ =>
    injection hFn
    subst_vars
    injection hBind
    subst_vars
    cases hStmt with
    | seqNormal hPush hRet =>
      cases hPush with
      | vecPush hVal hArr hAdd hUpd =>
        cases hVal
        injection hArr
        subst_vars
        injection hAdd
        subst_vars
        injection hUpd
        subst_vars
        cases hRet with
        | ret hSize =>
          cases hSize
          change some (Val.arrI32 [0]) = some (Val.arrI32 [7]) at hPost
          exact (by decide : some (Val.arrI32 [0]) ≠ some (Val.arrI32 [7])) hPost
    | seqReturn hFirst => cases hFirst
