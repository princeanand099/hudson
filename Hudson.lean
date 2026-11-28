/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Challenge

/-!
# Hudson — Root Module

Temporarily imports `Challenge` to verify via CI that `ChallengeDefs.lean` and
`Challenge.lean` compile cleanly on Lean v4.35.0 / Mathlib v4.35.0.
Once verified, `import Challenge` will be removed from `Hudson.lean` so the main
library remains sorry-free while `comparator/Challenge.lean` stays locked.
-/
