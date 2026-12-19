module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs

variable {α β : Type*} [Lattice α] [Lattice β] [Group α] [AddGroup β] {a a' : α} {b b' : β}

/-- info: |a|ₘ : α -/
#guard_msgs in
#check |a|ₘ

/-- info: |b| : β -/
#guard_msgs in
#check |b|

/-- info: |(|b|)| : β -/
#guard_msgs in
#check |(|b|)|

/-- info: |(|a|ₘ)|ₘ : α -/
#guard_msgs in
#check |(|a|ₘ)|ₘ

/-- info: |(-b)| : β -/
#guard_msgs in
#check |(-b)|

/-! Parentheses are also needed if the argument only starts or ends with `|`,
since `||` is a single token. -/

/-- info: |(|b| - |b'|)| : β -/
#guard_msgs in
#check |(|b| - |b'|)|

/-- info: |(|b| + b')| : β -/
#guard_msgs in
#check |(|b| + b')|

/-- info: |(b + |b'|)| : β -/
#guard_msgs in
#check |(b + |b'|)|

/-- info: |(2 • |b|)| : β -/
#guard_msgs in
#check |(2 • |b|)|

/-- info: |(|(|b| - |b'|)| - |b|)| : β -/
#guard_msgs in
#check |(|(|b| - |b'|)| - |b|)|

/-- info: |(|a|ₘ / |a'|ₘ)|ₘ : α -/
#guard_msgs in
#check |(|a|ₘ / |a'|ₘ)|ₘ

/-! No parentheses are added if they are not needed. -/

/-- info: |b - b'| : β -/
#guard_msgs in
#check |b - b'|

/-- info: |b + |b'| + b| : β -/
#guard_msgs in
#check |b + |b'| + b|

/-- info: |a / |a'|ₘ|ₘ : α -/
#guard_msgs in
#check |a / |a'|ₘ|ₘ
