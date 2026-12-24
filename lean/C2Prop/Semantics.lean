import C2Prop.Integer
import C2Prop.Int64
import C2Prop.Float
import C2Prop.Syntax

namespace C2Prop

/-- Variable environment mapping identifiers to typed runtime values. -/
abbrev Env := List (VarName × Val)

/-- Look up the most recent binding for a variable name. -/
def Env.lookup : Env → VarName → Option Val
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else Env.lookup rest name

/-- Update an existing variable binding, checking type agreement. -/
def Env.update : Env → VarName → Val → Except ExecError Env
  | [], name, _ => .error (.unboundVar name)
  | (k, oldVal) :: rest, name, newVal =>
      if k == name then
        if oldVal.type == newVal.type then .ok ((k, newVal) :: rest)
        else .error (.typeMismatch oldVal.type newVal.type)
      else do
        let rest' ← Env.update rest name newVal
        .ok ((k, oldVal) :: rest')

/-- Bind formal parameters to argument values, enforcing arity and type equality. -/
def Env.bindParams : List (VarName × CType) → List Val → Except ExecError Env
  | [], [] => .ok []
  | (p, ty) :: ps, v :: vs =>
      if v.type == ty then do
        let rest ← Env.bindParams ps vs
        .ok ((p, v) :: rest)
      else .error (.typeMismatch ty v.type)
  | ps, vs => .error (.arityMismatch ps.length vs.length)

def evalCast (toTy : CType) (v : Val) : Except ExecError Val :=
  match v, toTy with
  | .u32 x, .u32 => .ok (.u32 x)
  | .i32 x, .i32 => .ok (.i32 x)
  | .u64 x, .u64 => .ok (.u64 x)
  | .i64 x, .i64 => .ok (.i64 x)
  | .f64 x, .f64 => .ok (.f64 x)
  | .i32 x, .i64 => .ok (.i64 (i32ToI64 x))
  | .u32 x, .u64 => .ok (.u64 (u32ToU64 x))
  | .i32 x, .u64 => .ok (.u64 (x.signExtend 64))
  | .u32 x, .i64 => .ok (.i64 (x.zeroExtend 64))
  | .i64 x, .i32 =>
      match i64ToI32Checked x with
      | .ok r => .ok (.i32 r)
      | .error e => .error e
  | .u64 x, .u32 => .ok (.u32 (x.truncate 32))
  | .i32 x, .u32 => .ok (.u32 x)
  | .u32 x, .i32 => .ok (.i32 x)
  | .i64 x, .u64 => .ok (.u64 x)
  | .u64 x, .i64 => .ok (.i64 x)
  | a, b => .error (.unsupportedCast a.type b)

def evalBinOp (fU : U32 → U32 → Except ExecError Val)
              (fI : I32 → I32 → Except ExecError Val)
              (lv rv : Val) : Except ExecError Val :=
  match lv, rv with
  | .u32 a, .u32 b => fU a b
  | .i32 a, .i32 b => fI a b
  | a, b => .error (.typeMismatch a.type b.type)

def evalBinOpAll
    (fU32 : U32 → U32 → Except ExecError Val)
    (fI32 : I32 → I32 → Except ExecError Val)
    (fU64 : U64 → U64 → Except ExecError Val)
    (fI64 : I64 → I64 → Except ExecError Val)
    (fF64 : F64 → F64 → Except ExecError Val)
    (lv rv : Val) : Except ExecError Val :=
  match lv, rv with
  | .u32 a, .u32 b => fU32 a b
  | .i32 a, .i32 b => fI32 a b
  | .u64 a, .u64 b => fU64 a b
  | .i64 a, .i64 b => fI64 a b
  | .f64 a, .f64 b => fF64 a b
  | a, b => .error (.typeMismatch a.type b.type)

def evalCmpOp (fU : U32 → U32 → Bool)
              (fI : I32 → I32 → Bool)
              (lv rv : Val) : Except ExecError Val :=
  match lv, rv with
  | .u32 a, .u32 b => .ok (boolToI32 (fU a b))
  | .i32 a, .i32 b => .ok (boolToI32 (fI a b))
  | a, b => .error (.typeMismatch a.type b.type)

def evalCmpOpAll
    (fU32 : U32 → U32 → Bool)
    (fI32 : I32 → I32 → Bool)
    (fU64 : U64 → U64 → Bool)
    (fI64 : I64 → I64 → Bool)
    (fF64 : F64 → F64 → Bool)
    (lv rv : Val) : Except ExecError Val :=
  match lv, rv with
  | .u32 a, .u32 b => .ok (boolToI32 (fU32 a b))
  | .i32 a, .i32 b => .ok (boolToI32 (fI32 a b))
  | .u64 a, .u64 b => .ok (boolToI32 (fU64 a b))
  | .i64 a, .i64 b => .ok (boolToI32 (fI64 a b))
  | .f64 a, .f64 b => .ok (boolToI32 (fF64 a b))
  | a, b => .error (.typeMismatch a.type b.type)

@[simp] theorem evalBinOpAll_u32
    (fU32 : U32 → U32 → Except ExecError Val) (fI32 : I32 → I32 → Except ExecError Val)
    (fU64 : U64 → U64 → Except ExecError Val) (fI64 : I64 → I64 → Except ExecError Val)
    (fF64 : F64 → F64 → Except ExecError Val) (a b : U32) :
    evalBinOpAll fU32 fI32 fU64 fI64 fF64 (.u32 a) (.u32 b) = fU32 a b := rfl

@[simp] theorem evalBinOpAll_i32
    (fU32 : U32 → U32 → Except ExecError Val) (fI32 : I32 → I32 → Except ExecError Val)
    (fU64 : U64 → U64 → Except ExecError Val) (fI64 : I64 → I64 → Except ExecError Val)
    (fF64 : F64 → F64 → Except ExecError Val) (a b : I32) :
    evalBinOpAll fU32 fI32 fU64 fI64 fF64 (.i32 a) (.i32 b) = fI32 a b := rfl

@[simp] theorem evalBinOpAll_u64
    (fU32 : U32 → U32 → Except ExecError Val) (fI32 : I32 → I32 → Except ExecError Val)
    (fU64 : U64 → U64 → Except ExecError Val) (fI64 : I64 → I64 → Except ExecError Val)
    (fF64 : F64 → F64 → Except ExecError Val) (a b : U64) :
    evalBinOpAll fU32 fI32 fU64 fI64 fF64 (.u64 a) (.u64 b) = fU64 a b := rfl

@[simp] theorem evalBinOpAll_i64
    (fU32 : U32 → U32 → Except ExecError Val) (fI32 : I32 → I32 → Except ExecError Val)
    (fU64 : U64 → U64 → Except ExecError Val) (fI64 : I64 → I64 → Except ExecError Val)
    (fF64 : F64 → F64 → Except ExecError Val) (a b : I64) :
    evalBinOpAll fU32 fI32 fU64 fI64 fF64 (.i64 a) (.i64 b) = fI64 a b := rfl

@[simp] theorem evalBinOpAll_f64
    (fU32 : U32 → U32 → Except ExecError Val) (fI32 : I32 → I32 → Except ExecError Val)
    (fU64 : U64 → U64 → Except ExecError Val) (fI64 : I64 → I64 → Except ExecError Val)
    (fF64 : F64 → F64 → Except ExecError Val) (a b : F64) :
    evalBinOpAll fU32 fI32 fU64 fI64 fF64 (.f64 a) (.f64 b) = fF64 a b := rfl

@[simp] theorem evalCmpOpAll_u32
    (fU32 : U32 → U32 → Bool) (fI32 : I32 → I32 → Bool)
    (fU64 : U64 → U64 → Bool) (fI64 : I64 → I64 → Bool)
    (fF64 : F64 → F64 → Bool) (a b : U32) :
    evalCmpOpAll fU32 fI32 fU64 fI64 fF64 (.u32 a) (.u32 b) = .ok (boolToI32 (fU32 a b)) := rfl

@[simp] theorem evalCmpOpAll_i32
    (fU32 : U32 → U32 → Bool) (fI32 : I32 → I32 → Bool)
    (fU64 : U64 → U64 → Bool) (fI64 : I64 → I64 → Bool)
    (fF64 : F64 → F64 → Bool) (a b : I32) :
    evalCmpOpAll fU32 fI32 fU64 fI64 fF64 (.i32 a) (.i32 b) = .ok (boolToI32 (fI32 a b)) := rfl

@[simp] theorem evalCmpOpAll_u64
    (fU32 : U32 → U32 → Bool) (fI32 : I32 → I32 → Bool)
    (fU64 : U64 → U64 → Bool) (fI64 : I64 → I64 → Bool)
    (fF64 : F64 → F64 → Bool) (a b : U64) :
    evalCmpOpAll fU32 fI32 fU64 fI64 fF64 (.u64 a) (.u64 b) = .ok (boolToI32 (fU64 a b)) := rfl

@[simp] theorem evalCmpOpAll_i64
    (fU32 : U32 → U32 → Bool) (fI32 : I32 → I32 → Bool)
    (fU64 : U64 → U64 → Bool) (fI64 : I64 → I64 → Bool)
    (fF64 : F64 → F64 → Bool) (a b : I64) :
    evalCmpOpAll fU32 fI32 fU64 fI64 fF64 (.i64 a) (.i64 b) = .ok (boolToI32 (fI64 a b)) := rfl

@[simp] theorem evalCmpOpAll_f64
    (fU32 : U32 → U32 → Bool) (fI32 : I32 → I32 → Bool)
    (fU64 : U64 → U64 → Bool) (fI64 : I64 → I64 → Bool)
    (fF64 : F64 → F64 → Bool) (a b : F64) :
    evalCmpOpAll fU32 fI32 fU64 fI64 fF64 (.f64 a) (.f64 b) = .ok (boolToI32 (fF64 a b)) := rfl

@[simp] theorem isTruthy_boolToI32_true : Val.isTruthy (boolToI32 true) = true := rfl
@[simp] theorem isTruthy_boolToI32_false : Val.isTruthy (boolToI32 false) = false := rfl

/-- Big-step expression evaluation with explicit abstract cost and C short-circuiting. -/
def evalExpr (env : Env) : CExpr → Except ExecError (Val × Nat)
  | .litU32 v => .ok (.u32 v, 1)
  | .litI32 v => .ok (.i32 v, 1)
  | .litU64 v => .ok (.u64 v, 1)
  | .litI64 v => .ok (.i64 v, 1)
  | .litF64 bits => .ok (.f64 bits, 1)
  | .var name =>
      match env.lookup name with
      | some v => .ok (v, 1)
      | none => .error (.unboundVar name)
  | .cast toTy e => do
      let (v, c) ← evalExpr env e
      let r ← evalCast toTy v
      .ok (r, c + 1)
  | .neg e => do
      let (v, c) ← evalExpr env e
      match v with
      | .i32 a =>
          let r ← i32NegChecked a
          .ok (r, c + 1)
      | .u32 a => .ok (.u32 (-a), c + 1)
      | .i64 a =>
          let r ← i64NegChecked a
          .ok (.i64 r, c + 1)
      | .u64 a => .ok (.u64 (-a), c + 1)
      | .f64 a => .ok (.f64 (f64Neg a), c + 1)
      | other => .error (.typeMismatch .i32 other.type)
  | .lnot e => do
      let (v, c) ← evalExpr env e
      match v with
      | .i32 _ | .u32 _ | .i64 _ | .u64 _ | .f64 _ => .ok (boolToI32 (!v.isTruthy), c + 1)
      | other => .error (.typeMismatch .i32 other.type)
  | .bitNot e => do
      let (v, c) ← evalExpr env e
      match v with
      | .i32 a => .ok (.i32 (~~~a), c + 1)
      | .u32 a => .ok (.u32 (~~~a), c + 1)
      | .i64 a => .ok (.i64 (~~~a), c + 1)
      | .u64 a => .ok (.u64 (~~~a), c + 1)
      | other => .error (.typeMismatch .i32 other.type)
  | .add lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        (fun a b => .ok (.u32 (u32Add a b)))
        i32AddChecked
        (fun a b => .ok (.u64 (u64Add a b)))
        (fun a b => .i64 <$> i64AddChecked a b)
        (fun a b => .ok (.f64 (f64Add a b)))
        lv rv
      .ok (r, lc + rc + 1)
  | .sub lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        (fun a b => .ok (.u32 (u32Sub a b)))
        i32SubChecked
        (fun a b => .ok (.u64 (u64Sub a b)))
        (fun a b => .i64 <$> i64SubChecked a b)
        (fun a b => .ok (.f64 (f64Sub a b)))
        lv rv
      .ok (r, lc + rc + 1)
  | .mul lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        (fun a b => .ok (.u32 (u32Mul a b)))
        i32MulChecked
        (fun a b => .ok (.u64 (u64Mul a b)))
        (fun a b => .i64 <$> i64MulChecked a b)
        (fun a b => .ok (.f64 (f64Mul a b)))
        lv rv
      .ok (r, lc + rc + 1)
  | .div lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        u32DivChecked
        i32DivChecked
        (fun a b => .u64 <$> u64DivChecked a b)
        (fun a b => .i64 <$> i64DivChecked a b)
        (fun a b => .ok (.f64 (f64Div a b)))
        lv rv
      .ok (r, lc + rc + 1)
  | .mod lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        u32ModChecked
        i32ModChecked
        (fun a b => .u64 <$> u64ModChecked a b)
        (fun a b => .i64 <$> i64ModChecked a b)
        (fun _ _ => .error (.typeMismatch .i32 .f64))
        lv rv
      .ok (r, lc + rc + 1)
  | .bitAnd lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        (fun a b => .ok (.u32 (a &&& b)))
        (fun a b => .ok (.i32 (a &&& b)))
        (fun a b => .ok (.u64 (a &&& b)))
        (fun a b => .ok (.i64 (a &&& b)))
        (fun _ _ => .error (.typeMismatch .i32 .f64))
        lv rv
      .ok (r, lc + rc + 1)
  | .bitOr lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        (fun a b => .ok (.u32 (a ||| b)))
        (fun a b => .ok (.i32 (a ||| b)))
        (fun a b => .ok (.u64 (a ||| b)))
        (fun a b => .ok (.i64 (a ||| b)))
        (fun _ _ => .error (.typeMismatch .i32 .f64))
        lv rv
      .ok (r, lc + rc + 1)
  | .bitXor lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        (fun a b => .ok (.u32 (a ^^^ b)))
        (fun a b => .ok (.i32 (a ^^^ b)))
        (fun a b => .ok (.u64 (a ^^^ b)))
        (fun a b => .ok (.i64 (a ^^^ b)))
        (fun _ _ => .error (.typeMismatch .i32 .f64))
        lv rv
      .ok (r, lc + rc + 1)
  | .shl lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        u32ShlChecked
        i32ShlChecked
        (fun a b => .u64 <$> u64ShlChecked a b)
        (fun a b => .i64 <$> i64ShlChecked a b)
        (fun _ _ => .error (.typeMismatch .i32 .f64))
        lv rv
      .ok (r, lc + rc + 1)
  | .shr lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalBinOpAll
        u32ShrChecked
        i32ShrChecked
        (fun a b => .u64 <$> u64ShrChecked a b)
        (fun a b => .i64 <$> i64ShrChecked a b)
        (fun _ _ => .error (.typeMismatch .i32 .f64))
        lv rv
      .ok (r, lc + rc + 1)
  | .eq lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalCmpOpAll
        (fun a b => a == b) (fun a b => a.toInt == b.toInt)
        (fun a b => a == b) (fun a b => a.toInt == b.toInt)
        f64Eq lv rv
      .ok (r, lc + rc + 1)
  | .ne lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalCmpOpAll
        (fun a b => a != b) (fun a b => a.toInt != b.toInt)
        (fun a b => a != b) (fun a b => a.toInt != b.toInt)
        f64Ne lv rv
      .ok (r, lc + rc + 1)
  | .lt lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalCmpOpAll
        (fun a b => a < b) (fun a b => decide (a.toInt < b.toInt))
        (fun a b => a < b) (fun a b => decide (a.toInt < b.toInt))
        f64Lt lv rv
      .ok (r, lc + rc + 1)
  | .le lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalCmpOpAll
        (fun a b => a ≤ b) (fun a b => decide (a.toInt ≤ b.toInt))
        (fun a b => a ≤ b) (fun a b => decide (a.toInt ≤ b.toInt))
        f64Le lv rv
      .ok (r, lc + rc + 1)
  | .gt lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalCmpOpAll
        (fun a b => a > b) (fun a b => decide (a.toInt > b.toInt))
        (fun a b => a > b) (fun a b => decide (a.toInt > b.toInt))
        f64Gt lv rv
      .ok (r, lc + rc + 1)
  | .ge lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      let (rv, rc) ← evalExpr env rhs
      let r ← evalCmpOpAll
        (fun a b => a ≥ b) (fun a b => decide (a.toInt ≥ b.toInt))
        (fun a b => a ≥ b) (fun a b => decide (a.toInt ≥ b.toInt))
        f64Ge lv rv
      .ok (r, lc + rc + 1)
  | .land lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      if lv.isTruthy then
        let (rv, rc) ← evalExpr env rhs
        .ok (boolToI32 rv.isTruthy, lc + rc + 1)
      else
        .ok (boolToI32 false, lc + 1)
  | .lor lhs rhs => do
      let (lv, lc) ← evalExpr env lhs
      if lv.isTruthy then
        .ok (boolToI32 true, lc + 1)
      else
        let (rv, rc) ← evalExpr env rhs
        .ok (boolToI32 rv.isTruthy, lc + rc + 1)
  | .cond cExpr tExpr fExpr => do
      let (cv, cc) ← evalExpr env cExpr
      if cv.isTruthy then
        let (tv, tc) ← evalExpr env tExpr
        .ok (tv, cc + tc + 1)
      else
        let (fv, fc) ← evalExpr env fExpr
        .ok (fv, cc + fc + 1)
  | .index arrName idxExpr => do
      match env.lookup arrName with
      | none => .error (.unboundVar arrName)
      | some arrVal =>
          let (idxVal, ic) ← evalExpr env idxExpr
          let elem ← arrayGetChecked arrVal idxVal
          .ok (elem, ic + 2)

/-- Statement execution outcome (supports normal, break, continue, and return). -/
inductive Outcome where
  | normal (env : Env)
  | broke (env : Env)
  | continued (env : Env)
  | returned (val : Val)
  deriving Repr, DecidableEq, BEq

/-- Inductive big-step operational semantics for C statements. -/
inductive ExecStmt : Env → CStmt → Outcome → Nat → Prop where
  | skip {env : Env} :
      ExecStmt env .skip (.normal env) 0
  | brk {env : Env} :
      ExecStmt env .brk (.broke env) 1
  | cont {env : Env} :
      ExecStmt env .cont (.continued env) 1
  | declNone {env : Env} {ty : CType} {name : VarName} :
      ExecStmt env (.decl ty name none) (.normal ((name, Val.default ty) :: env)) 1
  | declSome {env : Env} {ty : CType} {name : VarName} {e : CExpr} {v : Val} {c : Nat}
      (hEval : evalExpr env e = .ok (v, c))
      (hTy : v.type = ty) :
      ExecStmt env (.decl ty name (some e)) (.normal ((name, v) :: env)) (c + 1)
  | assign {env : Env} {name : VarName} {rhs : CExpr} {v : Val} {c : Nat} {env' : Env}
      (hEval : evalExpr env rhs = .ok (v, c))
      (hUpd : Env.update env name v = .ok env') :
      ExecStmt env (.assign name rhs) (.normal env') (c + 1)
  | arrayAssign {env env' : Env} {arrName : VarName} {idx rhs : CExpr}
      {arrVal arrVal' idxVal rhsVal : Val} {ci cr : Nat}
      (hLookup : env.lookup arrName = some arrVal)
      (hIdx : evalExpr env idx = .ok (idxVal, ci))
      (hRhs : evalExpr env rhs = .ok (rhsVal, cr))
      (hSet : arraySetChecked arrVal idxVal rhsVal = .ok arrVal')
      (hUpd : Env.update env arrName arrVal' = .ok env') :
      ExecStmt env (.arrayAssign arrName idx rhs) (.normal env') (ci + cr + 2)
  | seqNormal {env env1 : Env} {s1 s2 : CStmt} {out : Outcome} {c1 c2 : Nat}
      (h1 : ExecStmt env s1 (.normal env1) c1)
      (h2 : ExecStmt env1 s2 out c2) :
      ExecStmt env (.seq s1 s2) out (c1 + c2)
  | seqBroke {env env1 : Env} {s1 s2 : CStmt} {c1 : Nat}
      (h1 : ExecStmt env s1 (.broke env1) c1) :
      ExecStmt env (.seq s1 s2) (.broke env1) c1
  | seqContinued {env env1 : Env} {s1 s2 : CStmt} {c1 : Nat}
      (h1 : ExecStmt env s1 (.continued env1) c1) :
      ExecStmt env (.seq s1 s2) (.continued env1) c1
  | seqReturn {env : Env} {s1 s2 : CStmt} {v : Val} {c1 : Nat}
      (h1 : ExecStmt env s1 (.returned v) c1) :
      ExecStmt env (.seq s1 s2) (.returned v) c1
  | iteTrue {env : Env} {cond : CExpr} {t f : CStmt} {v : Val} {out : Outcome} {c1 c2 : Nat}
      (hCond : evalExpr env cond = .ok (v, c1))
      (hTrue : v.isTruthy = true)
      (hBody : ExecStmt env t out c2) :
      ExecStmt env (.ite cond t f) out (c1 + c2 + 1)
  | iteFalse {env : Env} {cond : CExpr} {t f : CStmt} {v : Val} {out : Outcome} {c1 c2 : Nat}
      (hCond : evalExpr env cond = .ok (v, c1))
      (hFalse : v.isTruthy = false)
      (hBody : ExecStmt env f out c2) :
      ExecStmt env (.ite cond t f) out (c1 + c2 + 1)
  | whileFalse {env : Env} {cond : CExpr} {body : CStmt} {v : Val} {c1 : Nat}
      (hCond : evalExpr env cond = .ok (v, c1))
      (hFalse : v.isTruthy = false) :
      ExecStmt env (.whileLoop cond body) (.normal env) (c1 + 1)
  | whileTrueNormal {env env1 : Env} {cond : CExpr} {body : CStmt}
      {vc : Val} {out : Outcome} {c1 c2 c3 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.normal env1) c2)
      (hRest : ExecStmt env1 (.whileLoop cond body) out c3) :
      ExecStmt env (.whileLoop cond body) out (c1 + c2 + c3 + 1)
  | whileTrueContinued {env env1 : Env} {cond : CExpr} {body : CStmt}
      {vc : Val} {out : Outcome} {c1 c2 c3 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.continued env1) c2)
      (hRest : ExecStmt env1 (.whileLoop cond body) out c3) :
      ExecStmt env (.whileLoop cond body) out (c1 + c2 + c3 + 1)
  | whileTrueBroke {env env1 : Env} {cond : CExpr} {body : CStmt}
      {vc : Val} {c1 c2 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.broke env1) c2) :
      ExecStmt env (.whileLoop cond body) (.normal env1) (c1 + c2 + 1)
  | whileTrueReturn {env : Env} {cond : CExpr} {body : CStmt}
      {vc v : Val} {c1 c2 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.returned v) c2) :
      ExecStmt env (.whileLoop cond body) (.returned v) (c1 + c2 + 1)
  | doWhileNormalFalse {env env1 : Env} {body : CStmt} {cond : CExpr}
      {vc : Val} {c1 c2 : Nat}
      (hBody : ExecStmt env body (.normal env1) c1)
      (hCond : evalExpr env1 cond = .ok (vc, c2))
      (hFalse : vc.isTruthy = false) :
      ExecStmt env (.doWhile body cond) (.normal env1) (c1 + c2 + 1)
  | doWhileNormalTrue {env env1 : Env} {body : CStmt} {cond : CExpr}
      {vc : Val} {out : Outcome} {c1 c2 c3 : Nat}
      (hBody : ExecStmt env body (.normal env1) c1)
      (hCond : evalExpr env1 cond = .ok (vc, c2))
      (hTrue : vc.isTruthy = true)
      (hRest : ExecStmt env1 (.doWhile body cond) out c3) :
      ExecStmt env (.doWhile body cond) out (c1 + c2 + c3 + 1)
  | doWhileContinuedFalse {env env1 : Env} {body : CStmt} {cond : CExpr}
      {vc : Val} {c1 c2 : Nat}
      (hBody : ExecStmt env body (.continued env1) c1)
      (hCond : evalExpr env1 cond = .ok (vc, c2))
      (hFalse : vc.isTruthy = false) :
      ExecStmt env (.doWhile body cond) (.normal env1) (c1 + c2 + 1)
  | doWhileContinuedTrue {env env1 : Env} {body : CStmt} {cond : CExpr}
      {vc : Val} {out : Outcome} {c1 c2 c3 : Nat}
      (hBody : ExecStmt env body (.continued env1) c1)
      (hCond : evalExpr env1 cond = .ok (vc, c2))
      (hTrue : vc.isTruthy = true)
      (hRest : ExecStmt env1 (.doWhile body cond) out c3) :
      ExecStmt env (.doWhile body cond) out (c1 + c2 + c3 + 1)
  | doWhileBroke {env env1 : Env} {body : CStmt} {cond : CExpr} {c1 : Nat}
      (hBody : ExecStmt env body (.broke env1) c1) :
      ExecStmt env (.doWhile body cond) (.normal env1) (c1 + 1)
  | doWhileReturn {env : Env} {body : CStmt} {cond : CExpr} {v : Val} {c1 : Nat}
      (hBody : ExecStmt env body (.returned v) c1) :
      ExecStmt env (.doWhile body cond) (.returned v) (c1 + 1)
  | forFalse {env : Env} {cond : CExpr} {body step : CStmt} {v : Val} {c1 : Nat}
      (hCond : evalExpr env cond = .ok (v, c1))
      (hFalse : v.isTruthy = false) :
      ExecStmt env (.forLoop cond body step) (.normal env) (c1 + 1)
  | forTrueNormal {env env1 env2 : Env} {cond : CExpr} {body step : CStmt}
      {vc : Val} {out : Outcome} {c1 c2 c3 c4 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.normal env1) c2)
      (hStep : ExecStmt env1 step (.normal env2) c3)
      (hRest : ExecStmt env2 (.forLoop cond body step) out c4) :
      ExecStmt env (.forLoop cond body step) out (c1 + c2 + c3 + c4 + 1)
  | forTrueContinued {env env1 env2 : Env} {cond : CExpr} {body step : CStmt}
      {vc : Val} {out : Outcome} {c1 c2 c3 c4 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.continued env1) c2)
      (hStep : ExecStmt env1 step (.normal env2) c3)
      (hRest : ExecStmt env2 (.forLoop cond body step) out c4) :
      ExecStmt env (.forLoop cond body step) out (c1 + c2 + c3 + c4 + 1)
  | forTrueBroke {env env1 : Env} {cond : CExpr} {body step : CStmt}
      {vc : Val} {c1 c2 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.broke env1) c2) :
      ExecStmt env (.forLoop cond body step) (.normal env1) (c1 + c2 + 1)
  | forTrueReturn {env : Env} {cond : CExpr} {body step : CStmt}
      {vc v : Val} {c1 c2 : Nat}
      (hCond : evalExpr env cond = .ok (vc, c1))
      (hTrue : vc.isTruthy = true)
      (hBody : ExecStmt env body (.returned v) c2) :
      ExecStmt env (.forLoop cond body step) (.returned v) (c1 + c2 + 1)
  | ret {env : Env} {e : CExpr} {v : Val} {c : Nat}
      (hEval : evalExpr env e = .ok (v, c)) :
      ExecStmt env (.ret e) (.returned v) (c + 1)
  | retVoid {env : Env} :
      ExecStmt env .retVoid (.returned .unit) 1

/-- Inductive execution relation for scalar-returning functions. -/
inductive Exec : CFunc → List Val → Val → Nat → Prop where
  | call {fn : CFunc} {args : List Val} {env : Env} {out : Val} {cost : Nat}
      (hBind : Env.bindParams fn.params args = .ok env)
      (hStmt : ExecStmt env fn.body (.returned out) cost)
      (hTy : out.type = fn.retType) :
      Exec fn args out cost

/-- Inductive execution relation for void / array-mutating functions:
    exposes final environment `envOut` so postconditions can inspect mutated arrays. -/
inductive ExecVoid : CFunc → List Val → Env → Nat → Prop where
  | normalEnd {fn : CFunc} {args : List Val} {env envOut : Env} {cost : Nat}
      (hRet : fn.retType = .void)
      (hBind : Env.bindParams fn.params args = .ok env)
      (hStmt : ExecStmt env fn.body (.normal envOut) cost) :
      ExecVoid fn args envOut cost

end C2Prop
