import C2Prop
import Spec
import Generated

open C2Prop

theorem verified : C2Prop.Generated.obligation := by
  intro enabled flag
  cases enabled with
  | false =>
    exact ⟨.i32 0, _, _, .call rfl rfl (.ret (.landFalse (.var rfl) rfl)) rfl, rfl, rfl⟩
  | true =>
    cases flag <;>
      exact ⟨_, _, _, .call rfl rfl
        (.ret (.landTrue (.var rfl) rfl
          (.call (.cons (.var rfl) .nil) (.call rfl rfl
            (.seqNormal (.assign (.lnot (.var rfl)) rfl) (.ret (.var rfl))) rfl) rfl)))
        rfl, rfl, rfl⟩
