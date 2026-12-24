import C2Prop.Integer
import C2Prop.Int64
import C2Prop.Float
import C2Prop.Semantics

namespace C2Prop

/-- Binary arithmetic/bitwise operators for `ProgExpr`. -/
inductive ProgBinOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | shr
  deriving Repr, DecidableEq, BEq

/-- Comparison operators for `ProgExpr`. -/
inductive ProgCmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, BEq

/-- Deep-embedded expression AST for C++17 OI/CP subset with function calls,
    recursion, `std::min`/`std::max`/`std::abs`, and `std::vector` queries. -/
inductive ProgExpr where
  | litU32 (value : U32)
  | litI32 (value : I32)
  | litU64 (value : BitVec 64)
  | litI64 (value : BitVec 64)
  | litF64 (bits : BitVec 64)
  | var (name : VarName)
  | cast (ty : CType) (operand : ProgExpr)
  | neg (operand : ProgExpr)
  | lnot (operand : ProgExpr)
  | bitNot (operand : ProgExpr)
  | bin (op : ProgBinOp) (lhs rhs : ProgExpr)
  | cmp (op : ProgCmpOp) (lhs rhs : ProgExpr)
  | land (lhs rhs : ProgExpr)
  | lor (lhs rhs : ProgExpr)
  | index (arrName : VarName) (idx : ProgExpr)
  | cond (c t f : ProgExpr)
  -- C++ OI/CP & function call extensions
  | call (fnName : String) (args : List ProgExpr)
  | minOp (lhs rhs : ProgExpr)
  | maxOp (lhs rhs : ProgExpr)
  | absOp (operand : ProgExpr)
  | vecSize (arrName : VarName)
  deriving Repr

/-- Deep-embedded statement AST for C++17 OI/CP subset with function calls,
    recursion, `std::swap`, and `std::vector` mutators. -/
inductive ProgStmt where
  | skip
  | decl (ty : CType) (name : VarName) (init : Option ProgExpr)
  | assign (name : VarName) (rhs : ProgExpr)
  | arrayAssign (arrName : VarName) (idx rhs : ProgExpr)
  | seq (first second : ProgStmt)
  | ite (cond : ProgExpr) (thenBranch elseBranch : ProgStmt)
  | whileLoop (cond : ProgExpr) (body : ProgStmt)
  | doWhile (body : ProgStmt) (cond : ProgExpr)
  | forLoop (cond : ProgExpr) (body step : ProgStmt)
  | brk
  | cont
  | ret (expr : ProgExpr)
  | retVoid
  -- C++ OI/CP extensions
  | swapVar (a b : VarName)
  | swapElem (arrName : VarName) (i j : ProgExpr)
  | vecPush (arrName : VarName) (val : ProgExpr)
  | vecPop (arrName : VarName)
  | vecReverse (arrName : VarName)
  | callVoid (fnName : String) (args : List ProgExpr)
  deriving Repr

/-- Function definition in a multi-function C++17 OI/CP program. -/
structure ProgFunc where
  name : String
  retType : CType
  params : List (VarName × CType)
  body : ProgStmt
  deriving Repr

/-- Multi-function program table. -/
abbrev CProg := List ProgFunc

/-- Look up a function by name in a program table. -/
def CProg.lookup (prog : CProg) (name : String) : Option ProgFunc :=
  prog.find? (fun f => f.name == name)

/-- Reuse the exact checked unary negation semantics from `C2Prop`. -/
def evalProgNeg : Val → Except ExecError Val
  | .i32 a => i32NegChecked a
  | .u32 a => .ok (.u32 (-a))
  | .i64 a => .i64 <$> i64NegChecked a
  | .u64 a => .ok (.u64 (-a))
  | .f64 a => .ok (.f64 (f64Neg a))
  | other => .error (.typeMismatch .i32 other.type)

/-- Reuse the exact bitwise NOT semantics from `C2Prop`. -/
def evalProgBitNot : Val → Except ExecError Val
  | .i32 a => .ok (.i32 (~~~a))
  | .u32 a => .ok (.u32 (~~~a))
  | .i64 a => .ok (.i64 (~~~a))
  | .u64 a => .ok (.u64 (~~~a))
  | other => .error (.typeMismatch .i32 other.type)

/-- Reuse the exact checked binary operator semantics from `C2Prop`. -/
def evalProgBinOp : ProgBinOp → Val → Val → Except ExecError Val
  | .add, lv, rv => evalBinOpAll (fun a b => .ok (.u32 (u32Add a b))) i32AddChecked
      (fun a b => .ok (.u64 (u64Add a b))) (fun a b => .i64 <$> i64AddChecked a b)
      (fun a b => .ok (.f64 (f64Add a b))) lv rv
  | .sub, lv, rv => evalBinOpAll (fun a b => .ok (.u32 (u32Sub a b))) i32SubChecked
      (fun a b => .ok (.u64 (u64Sub a b))) (fun a b => .i64 <$> i64SubChecked a b)
      (fun a b => .ok (.f64 (f64Sub a b))) lv rv
  | .mul, lv, rv => evalBinOpAll (fun a b => .ok (.u32 (u32Mul a b))) i32MulChecked
      (fun a b => .ok (.u64 (u64Mul a b))) (fun a b => .i64 <$> i64MulChecked a b)
      (fun a b => .ok (.f64 (f64Mul a b))) lv rv
  | .div, lv, rv => evalBinOpAll u32DivChecked i32DivChecked
      (fun a b => .u64 <$> u64DivChecked a b) (fun a b => .i64 <$> i64DivChecked a b)
      (fun a b => .ok (.f64 (f64Div a b))) lv rv
  | .mod, lv, rv => evalBinOpAll u32ModChecked i32ModChecked
      (fun a b => .u64 <$> u64ModChecked a b) (fun a b => .i64 <$> i64ModChecked a b)
      (fun _ _ => .error (.typeMismatch .i32 .f64)) lv rv
  | .bitAnd, lv, rv => evalBinOpAll (fun a b => .ok (.u32 (a &&& b))) (fun a b => .ok (.i32 (a &&& b)))
      (fun a b => .ok (.u64 (a &&& b))) (fun a b => .ok (.i64 (a &&& b)))
      (fun _ _ => .error (.typeMismatch .i32 .f64)) lv rv
  | .bitOr, lv, rv => evalBinOpAll (fun a b => .ok (.u32 (a ||| b))) (fun a b => .ok (.i32 (a ||| b)))
      (fun a b => .ok (.u64 (a ||| b))) (fun a b => .ok (.i64 (a ||| b)))
      (fun _ _ => .error (.typeMismatch .i32 .f64)) lv rv
  | .bitXor, lv, rv => evalBinOpAll (fun a b => .ok (.u32 (a ^^^ b))) (fun a b => .ok (.i32 (a ^^^ b)))
      (fun a b => .ok (.u64 (a ^^^ b))) (fun a b => .ok (.i64 (a ^^^ b)))
      (fun _ _ => .error (.typeMismatch .i32 .f64)) lv rv
  | .shl, lv, rv => evalBinOpAll u32ShlChecked i32ShlChecked
      (fun a b => .u64 <$> u64ShlChecked a b) (fun a b => .i64 <$> i64ShlChecked a b)
      (fun _ _ => .error (.typeMismatch .i32 .f64)) lv rv
  | .shr, lv, rv => evalBinOpAll u32ShrChecked i32ShrChecked
      (fun a b => .u64 <$> u64ShrChecked a b) (fun a b => .i64 <$> i64ShrChecked a b)
      (fun _ _ => .error (.typeMismatch .i32 .f64)) lv rv

/-- Reuse the exact comparison operator semantics from `C2Prop`. -/
def evalProgCmpOp : ProgCmpOp → Val → Val → Except ExecError Val
  | .eq, lv, rv => evalCmpOpAll (fun a b => a.toNat == b.toNat) (fun a b => a.toInt == b.toInt)
      (fun a b => a.toNat == b.toNat) (fun a b => a.toInt == b.toInt) f64Eq lv rv
  | .ne, lv, rv => evalCmpOpAll (fun a b => a.toNat != b.toNat) (fun a b => a.toInt != b.toInt)
      (fun a b => a.toNat != b.toNat) (fun a b => a.toInt != b.toInt) (fun a b => !f64Eq a b) lv rv
  | .lt, lv, rv => evalCmpOpAll (fun a b => a.toNat < b.toNat) (fun a b => a.toInt < b.toInt)
      (fun a b => a.toNat < b.toNat) (fun a b => a.toInt < b.toInt) f64Lt lv rv
  | .le, lv, rv => evalCmpOpAll (fun a b => a.toNat ≤ b.toNat) (fun a b => a.toInt ≤ b.toInt)
      (fun a b => a.toNat ≤ b.toNat) (fun a b => a.toInt ≤ b.toInt) f64Le lv rv
  | .gt, lv, rv => evalCmpOpAll (fun a b => a.toNat > b.toNat) (fun a b => a.toInt > b.toInt)
      (fun a b => a.toNat > b.toNat) (fun a b => a.toInt > b.toInt) (fun a b => f64Lt b a) lv rv
  | .ge, lv, rv => evalCmpOpAll (fun a b => a.toNat ≥ b.toNat) (fun a b => a.toInt ≥ b.toInt)
      (fun a b => a.toNat ≥ b.toNat) (fun a b => a.toInt ≥ b.toInt) (fun a b => f64Le b a) lv rv

/-- Length of a vector/array value. -/
def valVecLen : Val → Except ExecError Nat
  | .arrU32 xs => .ok xs.length
  | .arrI32 xs => .ok xs.length
  | .arrU64 xs => .ok xs.length
  | .arrI64 xs => .ok xs.length
  | .arrF64 xs => .ok xs.length
  | _ => .error (.typeMismatch .arrI32 .u32)

/-- `push_back` on an array/vector value with element type check. -/
def valVecPush : Val → Val → Except ExecError Val
  | .arrU32 xs, .u32 v => .ok (.arrU32 (xs ++ [v]))
  | .arrI32 xs, .i32 v => .ok (.arrI32 (xs ++ [v]))
  | .arrU64 xs, .u64 v => .ok (.arrU64 (xs ++ [v]))
  | .arrI64 xs, .i64 v => .ok (.arrI64 (xs ++ [v]))
  | .arrF64 xs, .f64 v => .ok (.arrF64 (xs ++ [v]))
  | a, v => .error (.typeMismatch a.type v.type)

/-- `pop_back` on a non-empty array/vector value (empty pop is UB). -/
def valVecPop : Val → Except ExecError Val
  | .arrU32 [] => .error (.outOfBounds 0 0)
  | .arrU32 xs => .ok (.arrU32 xs.dropLast)
  | .arrI32 [] => .error (.outOfBounds 0 0)
  | .arrI32 xs => .ok (.arrI32 xs.dropLast)
  | .arrU64 [] => .error (.outOfBounds 0 0)
  | .arrU64 xs => .ok (.arrU64 xs.dropLast)
  | .arrI64 [] => .error (.outOfBounds 0 0)
  | .arrI64 xs => .ok (.arrI64 xs.dropLast)
  | .arrF64 [] => .error (.outOfBounds 0 0)
  | .arrF64 xs => .ok (.arrF64 xs.dropLast)
  | v => .error (.typeMismatch .arrI32 v.type)

/-- Reverse an array/vector value (`std::reverse`). -/
def valVecReverse : Val → Except ExecError Val
  | .arrU32 xs => .ok (.arrU32 xs.reverse)
  | .arrI32 xs => .ok (.arrI32 xs.reverse)
  | .arrU64 xs => .ok (.arrU64 xs.reverse)
  | .arrI64 xs => .ok (.arrI64 xs.reverse)
  | .arrF64 xs => .ok (.arrF64 xs.reverse)
  | v => .error (.typeMismatch .arrI32 v.type)

/-- Checked `std::min` on matching integer types. -/
def evalMinVal : Val → Val → Except ExecError Val
  | .u32 a, .u32 b => .ok (.u32 (if a.toNat ≤ b.toNat then a else b))
  | .i32 a, .i32 b => .ok (.i32 (if a.toInt ≤ b.toInt then a else b))
  | .u64 a, .u64 b => .ok (.u64 (if a.toNat ≤ b.toNat then a else b))
  | .i64 a, .i64 b => .ok (.i64 (if a.toInt ≤ b.toInt then a else b))
  | a, b => .error (.typeMismatch a.type b.type)

/-- Checked `std::max` on matching integer types. -/
def evalMaxVal : Val → Val → Except ExecError Val
  | .u32 a, .u32 b => .ok (.u32 (if a.toNat ≥ b.toNat then a else b))
  | .i32 a, .i32 b => .ok (.i32 (if a.toInt ≥ b.toInt then a else b))
  | .u64 a, .u64 b => .ok (.u64 (if a.toNat ≥ b.toNat then a else b))
  | .i64 a, .i64 b => .ok (.i64 (if a.toInt ≥ b.toInt then a else b))
  | a, b => .error (.typeMismatch a.type b.type)

/-- Checked `std::abs` on signed 32/64-bit integers (negating `MIN` is UB). -/
def evalAbsVal : Val → Except ExecError Val
  | .i32 a =>
      if a.toInt < 0 then i32NegChecked a else .ok (.i32 a)
  | .i64 a =>
      if a.toInt < 0 then .i64 <$> i64NegChecked a else .ok (.i64 a)
  | v => .error (.typeMismatch .i32 v.type)

mutual

/-- Relational big-step expression evaluator supporting arbitrary function calls and recursion. -/
inductive EvalProgExpr (prog : CProg) : Env → ProgExpr → Val → Nat → Prop where
  | litU32 {env v} : EvalProgExpr prog env (.litU32 v) (.u32 v) 1
  | litI32 {env v} : EvalProgExpr prog env (.litI32 v) (.i32 v) 1
  | litU64 {env v} : EvalProgExpr prog env (.litU64 v) (.u64 v) 1
  | litI64 {env v} : EvalProgExpr prog env (.litI64 v) (.i64 v) 1
  | litF64 {env b} : EvalProgExpr prog env (.litF64 b) (.f64 b) 1
  | var {env name v}
      (hLk : env.lookup name = some v) :
      EvalProgExpr prog env (.var name) v 1
  | cast {env ty e v v' c}
      (hE : EvalProgExpr prog env e v c)
      (hCast : evalCast ty v = .ok v') :
      EvalProgExpr prog env (.cast ty e) v' (c + 1)
  | neg {env e v v' c}
      (hE : EvalProgExpr prog env e v c)
      (hNeg : evalProgNeg v = .ok v') :
      EvalProgExpr prog env (.neg e) v' (c + 1)
  | lnot {env e v c}
      (hE : EvalProgExpr prog env e v c) :
      EvalProgExpr prog env (.lnot e) (boolToI32 (!v.isTruthy)) (c + 1)
  | bitNot {env e v v' c}
      (hE : EvalProgExpr prog env e v c)
      (hNot : evalProgBitNot v = .ok v') :
      EvalProgExpr prog env (.bitNot e) v' (c + 1)
  | bin {env op l r lv rv v c1 c2}
      (hL : EvalProgExpr prog env l lv c1) (hR : EvalProgExpr prog env r rv c2)
      (hOp : evalProgBinOp op lv rv = .ok v) :
      EvalProgExpr prog env (.bin op l r) v (c1 + c2 + 1)
  | cmp {env op l r lv rv v c1 c2}
      (hL : EvalProgExpr prog env l lv c1) (hR : EvalProgExpr prog env r rv c2)
      (hOp : evalProgCmpOp op lv rv = .ok v) :
      EvalProgExpr prog env (.cmp op l r) v (c1 + c2 + 1)
  | landTrue {env l r lv rv c1 c2}
      (hL : EvalProgExpr prog env l lv c1) (hTrue : lv.isTruthy = true)
      (hR : EvalProgExpr prog env r rv c2) :
      EvalProgExpr prog env (.land l r) (boolToI32 rv.isTruthy) (c1 + c2 + 1)
  | landFalse {env l r lv c1}
      (hL : EvalProgExpr prog env l lv c1) (hFalse : lv.isTruthy = false) :
      EvalProgExpr prog env (.land l r) (boolToI32 false) (c1 + 1)
  | lorTrue {env l r lv c1}
      (hL : EvalProgExpr prog env l lv c1) (hTrue : lv.isTruthy = true) :
      EvalProgExpr prog env (.lor l r) (boolToI32 true) (c1 + 1)
  | lorFalse {env l r lv rv c1 c2}
      (hL : EvalProgExpr prog env l lv c1) (hFalse : lv.isTruthy = false)
      (hR : EvalProgExpr prog env r rv c2) :
      EvalProgExpr prog env (.lor l r) (boolToI32 rv.isTruthy) (c1 + c2 + 1)
  | index {env arrName idx arrVal iv elem ci}
      (hArr : env.lookup arrName = some arrVal)
      (hIdx : EvalProgExpr prog env idx iv ci)
      (hGet : arrayGetChecked arrVal iv = .ok elem) :
      EvalProgExpr prog env (.index arrName idx) elem (ci + 2)
  | condTrue {env c t f cv tv cc ct}
      (hC : EvalProgExpr prog env c cv cc) (hTrue : cv.isTruthy = true)
      (hT : EvalProgExpr prog env t tv ct) :
      EvalProgExpr prog env (.cond c t f) tv (cc + ct + 1)
  | condFalse {env c t f cv fv cc cf}
      (hC : EvalProgExpr prog env c cv cc) (hFalse : cv.isTruthy = false)
      (hF : EvalProgExpr prog env f fv cf) :
      EvalProgExpr prog env (.cond c t f) fv (cc + cf + 1)
  | minOp {env l r lv rv v c1 c2}
      (hL : EvalProgExpr prog env l lv c1) (hR : EvalProgExpr prog env r rv c2)
      (hMin : evalMinVal lv rv = .ok v) :
      EvalProgExpr prog env (.minOp l r) v (c1 + c2 + 1)
  | maxOp {env l r lv rv v c1 c2}
      (hL : EvalProgExpr prog env l lv c1) (hR : EvalProgExpr prog env r rv c2)
      (hMax : evalMaxVal lv rv = .ok v) :
      EvalProgExpr prog env (.maxOp l r) v (c1 + c2 + 1)
  | absOp {env e v v' c}
      (hE : EvalProgExpr prog env e v c)
      (hAbs : evalAbsVal v = .ok v') :
      EvalProgExpr prog env (.absOp e) v' (c + 1)
  | vecSize {env arrName arrVal n}
      (hArr : env.lookup arrName = some arrVal)
      (hLen : valVecLen arrVal = .ok n) :
      EvalProgExpr prog env (.vecSize arrName) (.i32 (BitVec.ofInt 32 (n : Int))) 1
  | call {env fnName argExprs argVals fn calleeEnv out cArgs cBody}
      (hArgs : EvalProgArgs prog env argExprs argVals cArgs)
      (hFn : prog.lookup fnName = some fn)
      (hBind : Env.bindParams fn.params argVals = .ok calleeEnv)
      (hBody : ExecProgStmt prog calleeEnv fn.body (.returned out) cBody)
      (hTy : out.type = fn.retType) :
      EvalProgExpr prog env (.call fnName argExprs) out (cArgs + cBody + 1)

/-- Evaluate argument list left-to-right. -/
inductive EvalProgArgs (prog : CProg) : Env → List ProgExpr → List Val → Nat → Prop where
  | nil {env} : EvalProgArgs prog env [] [] 0
  | cons {env e es v vs c cs}
      (hHead : EvalProgExpr prog env e v c)
      (hTail : EvalProgArgs prog env es vs cs) :
      EvalProgArgs prog env (e :: es) (v :: vs) (c + cs)

/-- Relational big-step statement evaluator supporting function calls, recursion,
    `std::swap`, and `std::vector` mutations. -/
inductive ExecProgStmt (prog : CProg) : Env → ProgStmt → Outcome → Nat → Prop where
  | skip {env} : ExecProgStmt prog env .skip (.normal env) 0
  | declNone {env ty name} :
      ExecProgStmt prog env (.decl ty name none) (.normal env) 1
  | declSome {env ty name e v c}
      (hEval : EvalProgExpr prog env e v c)
      (hTy : v.type = ty) :
      ExecProgStmt prog env (.decl ty name (some e)) (.normal ((name, v) :: env)) (c + 1)
  | assign {env name rhs v env' c}
      (hEval : EvalProgExpr prog env rhs v c)
      (hUpd : env.update name v = .ok env') :
      ExecProgStmt prog env (.assign name rhs) (.normal env') (c + 1)
  | arrayAssign {env arrName idx rhs arrVal iv rv arrVal' env' ci cr}
      (hLookup : env.lookup arrName = some arrVal)
      (hIdx : EvalProgExpr prog env idx iv ci)
      (hRhs : EvalProgExpr prog env rhs rv cr)
      (hSet : arraySetChecked arrVal iv rv = .ok arrVal')
      (hUpd : env.update arrName arrVal' = .ok env') :
      ExecProgStmt prog env (.arrayAssign arrName idx rhs) (.normal env') (ci + cr + 2)
  | seqNormal {env env1 s1 s2 out c1 c2}
      (h1 : ExecProgStmt prog env s1 (.normal env1) c1)
      (h2 : ExecProgStmt prog env1 s2 out c2) :
      ExecProgStmt prog env (.seq s1 s2) out (c1 + c2)
  | seqBroke {env env1 s1 s2 c1}
      (h1 : ExecProgStmt prog env s1 (.broke env1) c1) :
      ExecProgStmt prog env (.seq s1 s2) (.broke env1) c1
  | seqContinued {env env1 s1 s2 c1}
      (h1 : ExecProgStmt prog env s1 (.continued env1) c1) :
      ExecProgStmt prog env (.seq s1 s2) (.continued env1) c1
  | seqReturn {env s1 s2 v c1}
      (h1 : ExecProgStmt prog env s1 (.returned v) c1) :
      ExecProgStmt prog env (.seq s1 s2) (.returned v) c1
  | iteTrue {env cond t f v out c1 c2}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env t out c2) :
      ExecProgStmt prog env (.ite cond t f) out (c1 + c2 + 1)
  | iteFalse {env cond t f v out c1 c2}
      (hCond : EvalProgExpr prog env cond v c1)
      (hFalse : v.isTruthy = false)
      (hBody : ExecProgStmt prog env f out c2) :
      ExecProgStmt prog env (.ite cond t f) out (c1 + c2 + 1)
  | whileFalse {env cond body v c1}
      (hCond : EvalProgExpr prog env cond v c1)
      (hFalse : v.isTruthy = false) :
      ExecProgStmt prog env (.whileLoop cond body) (.normal env) (c1 + 1)
  | whileTrueNormal {env env1 cond body v out c1 c2 c3}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.normal env1) c2)
      (hRest : ExecProgStmt prog env1 (.whileLoop cond body) out c3) :
      ExecProgStmt prog env (.whileLoop cond body) out (c1 + c2 + c3 + 1)
  | whileTrueContinued {env env1 cond body v out c1 c2 c3}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.continued env1) c2)
      (hRest : ExecProgStmt prog env1 (.whileLoop cond body) out c3) :
      ExecProgStmt prog env (.whileLoop cond body) out (c1 + c2 + c3 + 1)
  | whileTrueBroke {env env1 cond body v c1 c2}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.broke env1) c2) :
      ExecProgStmt prog env (.whileLoop cond body) (.normal env1) (c1 + c2 + 1)
  | whileTrueReturn {env cond body v rv c1 c2}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.returned rv) c2) :
      ExecProgStmt prog env (.whileLoop cond body) (.returned rv) (c1 + c2 + 1)
  | doWhileNormalFalse {env env1 body cond v c1 c2}
      (hBody : ExecProgStmt prog env body (.normal env1) c1)
      (hCond : EvalProgExpr prog env1 cond v c2)
      (hFalse : v.isTruthy = false) :
      ExecProgStmt prog env (.doWhile body cond) (.normal env1) (c1 + c2 + 1)
  | doWhileNormalTrue {env env1 body cond v out c1 c2 c3}
      (hBody : ExecProgStmt prog env body (.normal env1) c1)
      (hCond : EvalProgExpr prog env1 cond v c2)
      (hTrue : v.isTruthy = true)
      (hRest : ExecProgStmt prog env1 (.doWhile body cond) out c3) :
      ExecProgStmt prog env (.doWhile body cond) out (c1 + c2 + c3 + 1)
  | doWhileBroke {env env1 body cond c1}
      (hBody : ExecProgStmt prog env body (.broke env1) c1) :
      ExecProgStmt prog env (.doWhile body cond) (.normal env1) c1
  | doWhileReturn {env body cond rv c1}
      (hBody : ExecProgStmt prog env body (.returned rv) c1) :
      ExecProgStmt prog env (.doWhile body cond) (.returned rv) c1
  | forFalse {env cond body step v c1}
      (hCond : EvalProgExpr prog env cond v c1)
      (hFalse : v.isTruthy = false) :
      ExecProgStmt prog env (.forLoop cond body step) (.normal env) (c1 + 1)
  | forTrueNormal {env env1 env2 cond body step v out c1 c2 c3 c4}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.normal env1) c2)
      (hStep : ExecProgStmt prog env1 step (.normal env2) c3)
      (hRest : ExecProgStmt prog env2 (.forLoop cond body step) out c4) :
      ExecProgStmt prog env (.forLoop cond body step) out (c1 + c2 + c3 + c4 + 1)
  | forTrueContinued {env env1 env2 cond body step v out c1 c2 c3 c4}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.continued env1) c2)
      (hStep : ExecProgStmt prog env1 step (.normal env2) c3)
      (hRest : ExecProgStmt prog env2 (.forLoop cond body step) out c4) :
      ExecProgStmt prog env (.forLoop cond body step) out (c1 + c2 + c3 + c4 + 1)
  | forTrueBroke {env env1 cond body step v c1 c2}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.broke env1) c2) :
      ExecProgStmt prog env (.forLoop cond body step) (.normal env1) (c1 + c2 + 1)
  | forTrueReturn {env cond body step v rv c1 c2}
      (hCond : EvalProgExpr prog env cond v c1)
      (hTrue : v.isTruthy = true)
      (hBody : ExecProgStmt prog env body (.returned rv) c2) :
      ExecProgStmt prog env (.forLoop cond body step) (.returned rv) (c1 + c2 + 1)
  | brk {env} : ExecProgStmt prog env .brk (.broke env) 1
  | cont {env} : ExecProgStmt prog env .cont (.continued env) 1
  | ret {env e v c}
      (hEval : EvalProgExpr prog env e v c) :
      ExecProgStmt prog env (.ret e) (.returned v) (c + 1)
  | retVoid {env} :
      ExecProgStmt prog env .retVoid (.normal env) 1
  | swapVar {env a b va vb env1 env2}
      (hA : env.lookup a = some va)
      (hB : env.lookup b = some vb)
      (hU1 : env.update a vb = .ok env1)
      (hU2 : env1.update b va = .ok env2) :
      ExecProgStmt prog env (.swapVar a b) (.normal env2) 3
  | swapElem {env arrName i j arrVal iv jv vi vj arr1 arr2 env' ci cj}
      (hArr : env.lookup arrName = some arrVal)
      (hI : EvalProgExpr prog env i iv ci)
      (hJ : EvalProgExpr prog env j jv cj)
      (hGetI : arrayGetChecked arrVal iv = .ok vi)
      (hGetJ : arrayGetChecked arrVal jv = .ok vj)
      (hSet1 : arraySetChecked arrVal iv vj = .ok arr1)
      (hSet2 : arraySetChecked arr1 jv vi = .ok arr2)
      (hUpd : env.update arrName arr2 = .ok env') :
      ExecProgStmt prog env (.swapElem arrName i j) (.normal env') (ci + cj + 3)
  | vecPush {env arrName valExpr arrVal v arrVal' env' cv}
      (hArr : env.lookup arrName = some arrVal)
      (hVal : EvalProgExpr prog env valExpr v cv)
      (hPush : valVecPush arrVal v = .ok arrVal')
      (hUpd : env.update arrName arrVal' = .ok env') :
      ExecProgStmt prog env (.vecPush arrName valExpr) (.normal env') (cv + 2)
  | vecPop {env arrName arrVal arrVal' env'}
      (hArr : env.lookup arrName = some arrVal)
      (hPop : valVecPop arrVal = .ok arrVal')
      (hUpd : env.update arrName arrVal' = .ok env') :
      ExecProgStmt prog env (.vecPop arrName) (.normal env') 2
  | vecReverse {env arrName arrVal arrVal' env'}
      (hArr : env.lookup arrName = some arrVal)
      (hRev : valVecReverse arrVal = .ok arrVal')
      (hUpd : env.update arrName arrVal' = .ok env') :
      ExecProgStmt prog env (.vecReverse arrName) (.normal env') 2
  | callVoid {env fnName argExprs argVals fn calleeEnv envOut cArgs cBody}
      (hArgs : EvalProgArgs prog env argExprs argVals cArgs)
      (hFn : prog.lookup fnName = some fn)
      (hRet : fn.retType = .void)
      (hBind : Env.bindParams fn.params argVals = .ok calleeEnv)
      (hBody : ExecProgStmt prog calleeEnv fn.body (.normal envOut) cBody) :
      ExecProgStmt prog env (.callVoid fnName argExprs) (.normal env) (cArgs + cBody + 1)

end

/-- Top-level execution of a value-returning function in a multi-function program. -/
inductive ExecProgCall (prog : CProg) (fnName : String) (args : List Val) (out : Val) (cost : Nat) : Prop where
  | call {fn env}
      (hFn : prog.lookup fnName = some fn)
      (hBind : Env.bindParams fn.params args = .ok env)
      (hStmt : ExecProgStmt prog env fn.body (.returned out) cost)
      (hTy : out.type = fn.retType) :
      ExecProgCall prog fnName args out cost

/-- Top-level execution of a `void` function in a multi-function program. -/
inductive ExecProgCallVoid (prog : CProg) (fnName : String) (args : List Val) (envOut : Env) (cost : Nat) : Prop where
  | normalEnd {fn env}
      (hFn : prog.lookup fnName = some fn)
      (hRet : fn.retType = .void)
      (hBind : Env.bindParams fn.params args = .ok env)
      (hStmt : ExecProgStmt prog env fn.body (.normal envOut) cost) :
      ExecProgCallVoid prog fnName args envOut cost

end C2Prop
