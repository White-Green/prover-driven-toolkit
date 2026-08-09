import Base64
import Std

namespace PddCrypto.Encoding

private def hexDigit (value : Nat) : Char :=
  if value < 10 then
    Char.ofNat ('0'.toNat + value)
  else
    Char.ofNat ('a'.toNat + value - 10)

def encodeHex (bytes : ByteArray) : String :=
  String.ofList <| bytes.data.toList.flatMap fun byte =>
    let value := byte.toNat
    [hexDigit (value / 16), hexDigit (value % 16)]

private def hexValue? (character : Char) : Option Nat :=
  if '0' ≤ character && character ≤ '9' then
    some (character.toNat - '0'.toNat)
  else if 'a' ≤ character && character ≤ 'f' then
    some (10 + character.toNat - 'a'.toNat)
  else if 'A' ≤ character && character ≤ 'F' then
    some (10 + character.toNat - 'A'.toNat)
  else
    none

private def hexValue (character : Char) : Except String Nat :=
  match hexValue? character with
  | some value => pure value
  | none => throw s!"invalid hexadecimal digit `{character}`"

private def decodeHexCharacters : List Char -> Except String (List UInt8)
  | [] => pure []
  | high :: low :: rest => do
      let highValue ← hexValue high
      let lowValue ← hexValue low
      pure (UInt8.ofNat (highValue * 16 + lowValue) ::
        (← decodeHexCharacters rest))
  | [_] => throw "hexadecimal input must contain an even number of digits"

def decodeHex (source : String) : Except String ByteArray := do
  pure (← decodeHexCharacters source.toList).toByteArray

def encodeBase64Url (bytes : ByteArray) : String :=
  Base64.encodeUrl bytes

private def isBase64UrlCharacter (character : Char) : Bool :=
  character.isAlphanum || character = '-' || character = '_'

/-- Strict, unpadded RFC 4648 base64url decoding. -/
def decodeBase64Url (source : String) : Except String ByteArray := do
  unless source.toList.all isBase64UrlCharacter do
    throw "base64url input contains an invalid character"
  if source.length % 4 == 1 then
    throw "base64url input has an invalid length"
  match Base64.decode source with
  | none => throw "base64url input is malformed"
  | some bytes =>
      unless Base64.encodeUrl bytes == source do
        throw "base64url input is not canonical"
      pure bytes

end PddCrypto.Encoding
