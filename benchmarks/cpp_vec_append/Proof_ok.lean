import C2Prop
import Spec
import Generated

open C2Prop

theorem verified : C2Prop.Generated.obligation := by
  intro a h
  have append : ExecProgCall Generated.compiledProg "append" [.arrI32 a] [("dst", "a")]
      .unit ⟨[("dst", .arrI32 (a ++ [7]))], [("dst", "a")]⟩ _ :=
    .fallthrough rfl rfl (.vecPush .litI32 rfl rfl rfl) rfl
  refine ⟨.u64 (BitVec.ofNat 64 (a ++ [7]).length), _, _, .call rfl rfl
    (.seqNormal (.callVoid (.call (.cons (.var rfl) .nil) append rfl))
      (.ret (.vecSize rfl rfl))) rfl, ?_, rfl⟩
  unfold append_sizePre at h
  simp only [Val.toBitVec64, BitVec.toNat_ofNat, List.length_append, List.length_cons,
    List.length_nil, append_sizeSpec]
  exact Nat.mod_eq_of_lt (by omega)
