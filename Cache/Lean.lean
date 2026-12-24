/-
Copyright (c) 2025 Jon Eugster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Eugster, Arthur Paulino
-/
module

public import Lean.Data.Json
public import Lean.Util.Path

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Helper Functions

This file contains helper functions that could potentially be upstreamed to Lean
or replaced by an appropriate function from Lean.

Some functions here are duplicates from the folder `Mathlib/Lean/`.
-/

public section

/-- Format as hex digit string. Used by `Cache` to format hashes. -/
def Nat.toHexDigits (n : Nat) : Nat → (res : String := "") → String
  | 0, s => s
  | len + 1, s =>
    let b := UInt8.ofNat (n >>> (len * 8))
    Nat.toHexDigits n len <|
      s.push (Nat.digitChar (b >>> 4).toNat) |>.push (Nat.digitChar (b &&& 15).toNat)

/-- The bytes of `data` as lowercase hexadecimal digits. -/
def ByteArray.toHex (data : ByteArray) : String :=
  data.foldl (init := "") fun s b =>
    s.push (Nat.digitChar (b >>> 4).toNat) |>.push (Nat.digitChar (b &&& 15).toNat)

/-- Parse a single hex digit character to its numeric value. -/
def Char.hexDigitToNat? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a 16-character hex string (like "4bd6700ff435e8d0") to a UInt64. -/
def String.parseHexToUInt64? (s : String) : Option UInt64 := do
  if s.length != 16 then failure
  let mut result : UInt64 := 0
  for c in s.toList do
    let digit ← c.hexDigitToNat?
    result := (result <<< 4) ||| digit.toUInt64
  return result

-- copied from Mathlib
/-- Create a `Name` from a list of components. -/
def Lean.Name.fromComponents : List Name → Name := go .anonymous where
  go : Name → List Name → Name
  | n, []        => n
  | n, s :: rest => go (s.updatePrefix n) rest

namespace Lean.SearchPath

open System in

/--
Find the source directory for a module. This could be `.`
(or in fact also something uncleaned like `./././.`) if the
module is part of the current package, or something like `.lake/packages/mathlib` if the
module is from a dependency.

The result is the first entry of `sp` that has the file `mod.<ext>`, or else the first entry
that has the directory `mod/`.

Dependencies come before the root package in `sp`. A dependency can have a top-level directory
with the name of a downstream package, for example `DownstreamTest/` in Mathlib. Thus
`findWithExtBase` selects the entry by the file of the module first.
-/
def findWithExtBase (sp : SearchPath) (ext : String) (mod : Name) :
    BaseIO (Option FilePath) := do
  if let some p ← sp.findM? (fun p => (modToFilePath p mod ext).pathExists) then return some p
  sp.findM? fun p => (modToFilePath p mod "").isDir

/-- The source file of `mod` in the entry of `sp` that `findWithExtBase` finds, if any. -/
def findLeanSource? (sp : SearchPath) (mod : Name) : BaseIO (Option System.FilePath) :=
  return (← sp.findWithExtBase "lean" mod).map (modToFilePath · mod "lean")

/-- `findLeanSource?`, or else `Lean.findLean`, which throws for an unknown package. -/
def findLeanSource (sp : SearchPath) (mod : Name) : IO System.FilePath := do
  (← sp.findLeanSource? mod).getDM (findLean sp mod)

end Lean.SearchPath

namespace System.FilePath

/-- Removes a parent path from the beginning of a path -/
def withoutParent (path parent : FilePath) : FilePath :=
  mkFilePath <| go path.components parent.components
where
  go : List String → List String → List String
  | path@(x :: xs), y :: ys => if x == y then go xs ys else path
  | [], _ => []
  | path, [] => path

end System.FilePath
