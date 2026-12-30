import C2Prop
import Spec
import Generated

open C2Prop

theorem verified : C2Prop.Generated.obligation := by
  have truth : ExecProgCall Generated.compiledProg "truth" [.i32 2] [] (.i32 1)
      ⟨[("x", .i32 2)], []⟩ _ :=
    .call rfl rfl (.ret (.toBool (v := .i32 2) (.var rfl))) rfl
  have localMax : ExecProgCall Generated.compiledProg "max" [.i32 2, .i32 1] [] (.i32 3)
      ⟨[("a", .i32 2), ("b", .i32 1)], []⟩ _ :=
    .call rfl rfl (.ret (.bin (.var rfl) (.var rfl) rfl)) rfl
  exact ⟨.i32 3, _, _, .call rfl rfl
    (.seqNormal
      (.seqNormal (.declSome .litI32 rfl)
        (.doWhileContinuedTrue
          (.seqNormal (.assign (.bin (.var rfl) .litI32 rfl) rfl) .cont)
          (.cmp (.var rfl) .litI32 rfl) rfl
          (.doWhileContinuedFalse
            (.seqNormal (.assign (.bin (.var rfl) .litI32 rfl) rfl) .cont)
            (.cmp (.var rfl) .litI32 rfl) rfl)))
      (.ret (.call (.cons (.var rfl) (.cons (.call (.cons (.var rfl) .nil) truth rfl) .nil))
        localMax rfl))) rfl, rfl⟩
