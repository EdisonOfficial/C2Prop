import C2Prop.Integer

namespace C2Prop

/-- Deep-embedded expression AST (32/64-bit ints, IEEE 754 f64, casts, logic, bitwise/shift, array read). -/
inductive CExpr where
  | litU32 (value : U32)
  | litI32 (value : I32)
  | litU64 (value : BitVec 64)
  | litI64 (value : BitVec 64)
  | litF64 (bits : BitVec 64)
  | var (name : VarName)
  | cast (ty : CType) (operand : CExpr)
  | neg (operand : CExpr)
  | lnot (operand : CExpr)    -- C logical `!`
  | bitNot (operand : CExpr)  -- C bitwise `~`
  | add (lhs rhs : CExpr)
  | sub (lhs rhs : CExpr)
  | mul (lhs rhs : CExpr)
  | div (lhs rhs : CExpr)
  | mod (lhs rhs : CExpr)
  | bitAnd (lhs rhs : CExpr)  -- C bitwise `&`
  | bitOr (lhs rhs : CExpr)   -- C bitwise `|`
  | bitXor (lhs rhs : CExpr)  -- C bitwise `^`
  | shl (lhs rhs : CExpr)     -- C left shift `<<` (checked UB)
  | shr (lhs rhs : CExpr)     -- C right shift `>>` (checked UB)
  | eq (lhs rhs : CExpr)
  | ne (lhs rhs : CExpr)
  | lt (lhs rhs : CExpr)
  | le (lhs rhs : CExpr)
  | gt (lhs rhs : CExpr)
  | ge (lhs rhs : CExpr)
  | land (lhs rhs : CExpr)    -- C short-circuit `&&`
  | lor (lhs rhs : CExpr)     -- C short-circuit `||`
  | index (arrName : VarName) (idx : CExpr)
  | cond (c t f : CExpr)      -- C ternary `c ? t : f` (short-circuit)
  deriving Repr, DecidableEq, BEq

/-- Deep-embedded statement AST (adds break/continue, array write, and void return). -/
inductive CStmt where
  | skip
  | decl (ty : CType) (name : VarName) (init : Option CExpr)
  | assign (name : VarName) (rhs : CExpr)
  | arrayAssign (arrName : VarName) (idx rhs : CExpr)
  | seq (first second : CStmt)
  | ite (cond : CExpr) (thenBranch elseBranch : CStmt)
  | whileLoop (cond : CExpr) (body : CStmt)
  | doWhile (body : CStmt) (cond : CExpr)
  | forLoop (cond : CExpr) (body step : CStmt)
  | brk
  | cont
  | ret (expr : CExpr)
  | retVoid
  deriving Repr, DecidableEq, BEq

/-- Deep-embedded single-function representation. -/
structure CFunc where
  name : String
  retType : CType
  params : List (VarName × CType)
  body : CStmt
  deriving Repr, DecidableEq, BEq

end C2Prop
