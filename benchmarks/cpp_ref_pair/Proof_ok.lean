import C2Prop
import Spec
import Generated

open C2Prop

-- Prove the same contract for one shared object and two separate objects.
theorem verified : C2Prop.Generated.obligation := by
  intro a b loc _
  let l := "int:" ++ loc "a"
  let r := "int:" ++ loc "b"
  let refs : RefLinks := [("a", l), ("b", r)]
  let first : ProgFrame := ⟨[("a", .i32 0), ("b", .i32 b)], refs⟩
  let last : ProgFrame := if l = r then first else ⟨[("a", .i32 0), ("b", .i32 0)], refs⟩
  refine ⟨last, _, .fallthrough rfl rfl
    (.seqNormal (.assign (env' := first) .litI32 ?_) (.assign .litI32 ?_)) rfl, ?_⟩
  · change (ProgFrame.mk [("a", .i32 a), ("b", .i32 b)] refs).update "a" (.i32 0) = .ok first
    simp [ProgFrame.update, ProgFrame.slot, first, refs, List.lookup]
    rfl
  · by_cases h : l = r <;>
      simp [ProgFrame.update, ProgFrame.slot, first, last, refs, List.lookup, h] <;> rfl
  · by_cases h : l = r <;>
      simp [clear_pairSpec, ProgFrame.snapshot, ProgFrame.lookup, ProgFrame.slot,
        first, last, refs, Env.lookup, List.lookup, h]
