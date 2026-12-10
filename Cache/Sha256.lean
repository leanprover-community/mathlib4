/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

/-!
# SHA-256

`Cache.Sha256.hash` computes the SHA-256 digest of a byte array (FIPS 180-4).
The Lean toolchain has no cryptographic hash, and `cache` must not depend on a
program outside the toolchain.

Each array access has a proof that its index is in range. An access without a
proof gives a default value for an index out of range, which would give a wrong
digest and no error.
-/

public section

namespace Cache.Sha256

/-- The round constants: the first 32 bits of the fractional parts of the cube
roots of the first 64 primes. -/
private def roundConstants : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rotr (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- The eight working words of the hash. -/
private structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The initial hash value: the first 32 bits of the fractional parts of the
square roots of the first 8 primes. -/
private def State.init : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- The big-endian 32-bit word at byte `i` of `data`. -/
@[inline] private def word (data : ByteArray) (i : Nat) (h : i + 4 ≤ data.size) : UInt32 :=
  data[i].toUInt32 <<< 24 ||| data[i + 1].toUInt32 <<< 16 |||
    data[i + 2].toUInt32 <<< 8 ||| data[i + 3].toUInt32

/-- Write the message schedule of the 64-byte block at `off` into `w`. -/
private def schedule (data : ByteArray) (off : Nat) (h : off + 64 ≤ data.size)
    (w : Vector UInt32 64) : Vector UInt32 64 := Id.run do
  let mut w := w
  for hi : i in [0:16] do
    have : i < 16 := hi.upper
    w := w.set i (word data (off + 4 * i) (by omega))
  for hi : i in [16:64] do
    have : 16 ≤ i := hi.lower
    have : i < 64 := hi.upper
    let x := w[i - 15]
    let y := w[i - 2]
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.set i (w[i - 16] + s0 + w[i - 7] + s1)
  return w

/-- The 64 rounds of the compression function, from round `i`. -/
private def rounds (w : Vector UInt32 64) (i : Nat) (a b c d e f g h : UInt32) : State :=
  if _ : i < 64 then
    let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      roundConstants[i] + w[i]
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    rounds w (i + 1) (t1 + t2) a b c (d + t1) e f g
  else
    ⟨a, b, c, d, e, f, g, h⟩
termination_by 64 - i

/-- Mix the 64-byte block at `off` of `data` into `s`. `w` is scratch space. -/
private def compress (data : ByteArray) (off : Nat) (h : off + 64 ≤ data.size) (s : State)
    (w : Vector UInt32 64) : State × Vector UInt32 64 :=
  let w := schedule data off h w
  let r := rounds w 0 s.a s.b s.c s.d s.e s.f s.g s.h
  (⟨s.a + r.a, s.b + r.b, s.c + r.c, s.d + r.d, s.e + r.e, s.f + r.f, s.g + r.g, s.h + r.h⟩, w)

/-- The SHA-256 digest of `data`: 32 bytes. -/
def hash (data : ByteArray) : ByteArray := Id.run do
  let mut s := State.init
  let mut w : Vector UInt32 64 := .replicate 64 0
  for hb : block in [0:data.size / 64] do
    have : block < data.size / 64 := hb.upper
    (s, w) := compress data (64 * block) (by omega) s w
  -- The padding: the bit 1, zeros, and the bit length of `data` as 64 bits, big-endian.
  let mut tail := (data.extract (64 * (data.size / 64)) data.size).push 0x80
  while tail.size % 64 != 56 do
    tail := tail.push 0
  let bits := data.size.toUInt64 * 8
  for i in [0:8] do
    tail := tail.push (bits >>> (56 - 8 * i).toUInt64).toUInt8
  let padded := tail
  for hb : block in [0:padded.size / 64] do
    have : block < padded.size / 64 := hb.upper
    (s, w) := compress padded (64 * block) (by omega) s w
  let mut digest := ByteArray.emptyWithCapacity 32
  for x in [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h] do
    digest := digest.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8
      |>.push (x >>> 8).toUInt8 |>.push x.toUInt8
  return digest

/-- The bytes of `data` as lowercase hexadecimal digits. -/
def toHex (data : ByteArray) : String :=
  data.foldl (init := "") fun s b =>
    s.push (Nat.digitChar (b >>> 4).toNat) |>.push (Nat.digitChar (b &&& 15).toNat)

end Cache.Sha256
