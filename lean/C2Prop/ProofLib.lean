import C2Prop.Integer
import C2Prop.Syntax
import C2Prop.Semantics

namespace C2Prop

theorem u32Add_toNat (a b : U32) :
    (u32Add a b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := by
  exact BitVec.toNat_add a b

theorem u32Sub_toNat (a b : U32) :
    (u32Sub a b).toNat = (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 := by
  exact BitVec.toNat_sub a b

theorem inI32Range_of_bounds {n : Int} (hlo : -2147483648 ≤ n) (hhi : n ≤ 2147483647) :
    inI32Range n = true := by
  unfold inI32Range I32_MIN I32_MAX
  exact decide_eq_true ⟨hlo, hhi⟩

theorem bitVec_ofInt_toInt {n : Int} (hlo : -2147483648 ≤ n) (hhi : n ≤ 2147483647) :
    (BitVec.ofInt 32 n).toInt = n := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
  dsimp only
  omega

theorem i32_toInt_ge (a : I32) : -2147483648 ≤ a.toInt := by
  have := a.isLt
  have h := BitVec.toInt_eq_toNat_cond a
  omega

theorem i32_toInt_le (a : I32) : a.toInt ≤ 2147483647 := by
  have := a.isLt
  have h := BitVec.toInt_eq_toNat_cond a
  omega

theorem u32_toNat_lt (a : U32) : a.toNat < 4294967296 := by
  exact a.isLt

end C2Prop
