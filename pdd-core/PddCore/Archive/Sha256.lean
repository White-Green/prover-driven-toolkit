/-! SHA-256 executable definitions from The Fold Lab lean4-hash, commit
ab7eda433f0390fde7aa240189761540c9744c79, Hash/Sha256/{Fast,Impl,Vec}.lean.
https://github.com/pure-algebra/lean4-hash/tree/ab7eda433f0390fde7aa240189761540c9744c79
Upstream proves sha256_eq_impl for these definitions. Only the runtime and
its directly used helpers are needed to check archive bytes.

MIT License

Copyright (c) 2026 The Fold Lab

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace PddCore.Archive.Sha256

private abbrev Word := UInt32
private abbrev St := Vector Word 8

private def ofFn {α : Type} {n : Nat} (f : Fin n → α) : Vector α n :=
  ⟨⟨List.ofFn f⟩, List.length_ofFn⟩

private def rotr (x : Word) (n : Nat) : Word := (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

private def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)

private def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def «Σ0» (x : Word) : Word := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

private def «Σ1» (x : Word) : Word := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

private def σ0 (x : Word) : Word := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

private def σ1 (x : Word) : Word := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

private def K : Vector Word 64 :=
  #v[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
     0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
     0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
     0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
     0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
     0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
     0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
     0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def H0 : St :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def scheduleInit (w : Vector Word 16) : Vector Word 64 :=
  ofFn fun i : Fin 64 => if h : i.val < 16 then w[i.val] else 0

private def scheduleStep (i : Nat) (hi : i < 48) (acc : Vector Word 64) : Vector Word 64 :=
  have h2 : i + 16 - 2 < 64 := by omega
  have h7 : i + 16 - 7 < 64 := by omega
  have h15 : i + 16 - 15 < 64 := by omega
  have h16 : i + 16 - 16 < 64 := by omega
  acc.set (i + 16)
    (σ1 acc[i + 16 - 2] + acc[i + 16 - 7] + σ0 acc[i + 16 - 15] + acc[i + 16 - 16])
    (by omega)

private def schedule (w : Vector Word 16) : Vector Word 64 :=
  Nat.fold 48 scheduleStep (scheduleInit w)

private def round (sched : Vector Word 64) (t : Nat) (ht : t < 64) (st : St) : St :=
  let a := st[0]
  let b := st[1]
  let c := st[2]
  let d := st[3]
  let e := st[4]
  let f := st[5]
  let g := st[6]
  let h := st[7]
  let T1 := h + «Σ1» e + Ch e f g + K[t] + sched[t]
  let T2 := «Σ0» a + Maj a b c
  #v[T1 + T2, a, b, c, d + T1, e, f, g]

private def compress (H : St) (w : Vector Word 16) : St :=
  let final := Nat.fold 64 (round (schedule w)) H
  ofFn fun i : Fin 8 =>
    have hi : i.1 < 8 := i.2
    H[i.1] + final[i.1]

private def byteAt (bs : ByteArray) (i : Nat) : UInt8 := if h : i < bs.size then bs[i] else 0

private def wordAt (bs : ByteArray) (off i : Nat) : Word :=
  ((byteAt bs (off + 4 * i)).toUInt32 <<< 24) |||
    (((byteAt bs (off + 4 * i + 1)).toUInt32 <<< 16) |||
      (((byteAt bs (off + 4 * i + 2)).toUInt32 <<< 8) |||
        (byteAt bs (off + 4 * i + 3)).toUInt32))

private def wordsAt (bs : ByteArray) (off : Nat) : Vector Word 16 :=
  ofFn fun i : Fin 16 => wordAt bs off i.1

private def lengthBytes (bitLength : Nat) : List UInt8 :=
  [UInt8.ofNat (bitLength >>> 56), UInt8.ofNat (bitLength >>> 48),
   UInt8.ofNat (bitLength >>> 40), UInt8.ofNat (bitLength >>> 32),
   UInt8.ofNat (bitLength >>> 24), UInt8.ofNat (bitLength >>> 16),
   UInt8.ofNat (bitLength >>> 8), UInt8.ofNat bitLength]

private def padSuffix (n : Nat) : ByteArray :=
  ((0x80 :: List.replicate ((119 - n % 64) % 64) (0 : UInt8)) ++
    lengthBytes (8 * n)).toByteArray

private def padBytes (msg : ByteArray) : ByteArray := msg ++ padSuffix msg.size

private def hashFrom (P : ByteArray) : St → Nat → Nat → St
  | H, 0, _ => H
  | H, m + 1, off => hashFrom P (compress H (wordsAt P off)) m (off + 64)

private def hashAll (P : ByteArray) : St := hashFrom P H0 (P.size / 64) 0

private def bytesOfWord (w : Word) : List UInt8 :=
  [UInt8.ofNat (w >>> 24).toNat, UInt8.ofNat (w >>> 16).toNat,
   UInt8.ofNat (w >>> 8).toNat, UInt8.ofNat w.toNat]

private def squeeze (H : St) : ByteArray :=
  ((List.finRange 8).flatMap fun i => bytesOfWord H[i]).toByteArray

def sha256 (msg : ByteArray) : ByteArray := squeeze (hashAll (padBytes msg))

end PddCore.Archive.Sha256
