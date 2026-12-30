import C2Prop
import Spec
import Generated

open C2Prop

-- Unary plus materializes the old value before the increment.
theorem verified : C2Prop.Generated.obligation := by
  intro x
  let z := x + 1 + x
  have addOld : ExecProgCall Generated.compiledProg "add_old" [.u32 x, .u32 x]
      [("dst", "x")] .unit ⟨[("dst", .u32 z), ("old", .u32 x)], [("dst", "x")]⟩ _ :=
    .fallthrough rfl rfl (.seqNormal
      (.assign (.bin (.var rfl) .litU32 rfl) rfl)
      (.assign (.bin (.var rfl) (.var rfl) rfl) rfl)) rfl
  exact ⟨.u32 z, _, _, .call rfl rfl
    (.seqNormal
      (.callVoid (.call (.cons (.var rfl) (.cons (.cast (.var rfl) rfl) .nil)) addOld rfl))
      (.ret (.var rfl))) rfl, rfl⟩
