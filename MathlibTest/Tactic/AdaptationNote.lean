module

import Mathlib.Tactic.AdaptationNote

/-! # Tests for the `#adaptation_note` command -/

set_option trace.adaptationNote true

/-- trace: [adaptationNote] /-- After {url}`https://example.com` this broke. -/ -/
#guard_msgs in
set_option doc.verso true in
#adaptation_note /-- After {url}`https://example.com` this broke. -/

/-- trace: [adaptationNote] /-- After `foo` this broke. -/ -/
#guard_msgs in
set_option doc.verso false in
#adaptation_note /-- After `foo` this broke. -/
