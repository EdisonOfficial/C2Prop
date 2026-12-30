import C2Prop
import Spec
import Generated

open C2Prop

theorem verified : C2Prop.Generated.obligation := by
  intro x
  let y := x + 1
  let z := y + y
  have mix : ExecProgCall Generated.compiledProg "mix" [.u32 x, .u32 x, .i32 1]
      [("dst", "x"), ("src", "x")] .unit
      ⟨[("dst", .u32 z), ("src", .u32 x), ("stop", .i32 1)], [("dst", "x"), ("src", "x")]⟩ _ :=
    .call rfl rfl
      (.seqReturn (.seqNormal
        (.seqNormal
          (.assign (.bin (.var rfl) .litU32 rfl) rfl)
          (.assign (.bin (.var rfl) (.var rfl) rfl) rfl))
        (.iteTrue (.var rfl) rfl .retVoid))) rfl
  have forwardMix : ExecProgCall Generated.compiledProg "forward_mix" [.u32 x, .u32 x]
      [("x", "x"), ("y", "x")] (.u32 z)
      ⟨[("x", .u32 z), ("y", .u32 x)], [("x", "x"), ("y", "x")]⟩ _ :=
    .call rfl rfl
      (.seqNormal
        (.callVoid (.call (.cons (.var rfl) (.cons (.var rfl) (.cons .litI32 .nil))) mix rfl))
        (.ret (.var rfl))) rfl
  exact ⟨.u32 (z + z), _, _, .call rfl rfl
    (.seqNormal
      (.declSome (.call (.cons (.var rfl) (.cons (.var rfl) .nil)) forwardMix rfl) rfl)
      (.ret (.bin (.var rfl) (.var rfl) rfl))) rfl, rfl⟩
