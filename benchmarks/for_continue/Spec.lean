import C2Prop

def sumOddNat : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddNat n + (if n % 2 = 1 then n else 0)

def sum_oddSpec (n : C2Prop.U32) : Nat :=
  sumOddNat n.toNat % 4294967296
